module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CorePatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreDelivery
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreSinglePlateau
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.SingleTheory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build.API
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

open scoped Extensions.Matrix

/-!
# Final steps of the pulse placement proof
-/

set_option autoImplicit false

/-!
## Moving families of charts

We prepare the smooth dependence claims behind thread continuity,
at a selected finite order.
-/

section
namespace Workshop
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl Branching.Rig.Pulse SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section
open SmoothBranching.Extensions

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar Branching.Rig.Flight SmoothBranching.Rig.Flight

section
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {t : ι} {n : ℕ∞ω}

lemma at_jac {f : ι → E → V 4 → V 4} {x : ι → E → V 4} {z}
    (h : CAt n l t (fun u p => fderiv ℝ (f u p) (x u p)) z) :
    CAt n l t (fun u p => jacmat (f u p) (x u p)) z := by
  have e (f : V 4 → V 4) z : jacmat f z = (matCL 4 4).symm (fderiv ℝ f z) := by
    rw [← matCL_jacmat, ContinuousLinearEquiv.symm_apply_apply]
  simp only [e]
  exact h.post (matCL _ _).symm.contDiff.contDiffAt

end

variable [Zoom] [Depth] [Bench] [UIdx]

abbrev window (a : Lot) (i : Lift) (u : Param) : Desk := desk (a.d u) i

structure Lobby (n : ℕ∞ω) (a : Lot) (t : Param) (i : Lift) : Prop where
  moves : Moves n (𝓝[a.K] t) t (fun u => (window a i u).g) roof
  vertex : Tendsto (fun u => (window a i u).v) (𝓝[a.K] t) (𝓝 (window a i t).v)
  loc : (window a i t).v.x ∈ X
  length : 0 < (window a i t).v.L
  pole (x) : x ∈ X → CAt n (𝓝[a.K] t) t (fun u => (window a i u).pole) x
  rp : 0 < r
  gp : 0 < γ

namespace Lobby

variable {n : ℕ∞ω} {a : Lot} {t : Param} {i : Lift} (h : Lobby n a t i)
include h

local notation "D" => window a i
local notation "atN" => CAt n (𝓝[a.K] t) t

lemma scale : Tendsto (fun u => (D u).v.L) (𝓝[a.K] t) (𝓝 (D t).v.L) :=
  Vertex.continuous_L.continuousAt.tendsto.comp h.vertex

lemma met {x} (hx : x ∈ X) : atN (fun u => (D u).g) x :=
  (h.moves.met _ hx).of_le (self_le_add_right ..)

open SmoothBranching.Coord in
lemma normal {k : ℕ∞ω} (z) : CAt k (𝓝[a.K] t) t (fun u => (D u).N) z := by
  have x := Vertex.continuous_x.continuousAt.tendsto.comp h.vertex
  have y := Vertex.continuous_E.continuousAt.tendsto.comp h.vertex
  have c := (h.moves.met _ h.loc).christ le_rfl
    ((eventually_pure.mp (h.moves.props.filter_mono h.moves.point)).1 _ h.loc).sliced.det_ne
  have s : CAt k (𝓝[a.K] t) t (fun u z => (D u).v.L • ((D u).v.E *ᵥ z)) z :=
    (tendsCAt_const h.scale).smul
      (((tendsCAt_const y).prodMk tendsCAt_id).post (contDiffAt_fst.matrix_mulVec contDiffAt_snd))
  exact ((tendsCAt_const x).add s).sub (tendsCAt_fixed.smul
    (((tendsCAt_const (c.tendsto_apply x)).prodMk (s.prodMk s)).post contDiff_applyAlg.contDiffAt))

lemma key {z w} (v : (D t).View z) (p : w ≠ 0) :
    atN (fun u r => (D u).key r.1 r.2) (z,w) := by
  have j : atN (fun u => (D u).J (D u).N) z := by
    apply (tendsCAt_const (h.scale.inv₀ h.length.ne')).smul
    exact at_jac ((h.normal z).fderiv_right le_rfl)
  have g : atN (fun u => (D u).H (D u).N) z :=
    (((h.normal z).andThen (h.met v.loc)).prodMk j).post (contDiffAt_fst.pull contDiffAt_snd)
  exact (j.fst'.prodMk ((g.fst'.prodMk tendsCAt_snd.neg).post
    (cd_wav v.frame.source (neg_ne_zero.mpr p)))).post
    ((contDiffAt_fst.matrix_inv v.frame.det_ne).matrix_transpose.matrix_mulVec contDiffAt_snd)

lemma note {z w} (v : (D t).View z) (p : w ≠ 0) :
    atN (fun u r => (D u).note r.1 r.2) (z,w) :=
  (((h.normal z).post (contDiffAt_rad v.loc)).fst'.inv (rad_pos_iff.mpr v.loc).ne').smul
    (((h.key v p).post contDiffAt_id.sp).post (contDiffAt_dir (v.sp_ne p)))

lemma page {p z} (np : p ≠ 0)
    (img : (D t).Image ((D t).plane (dir p)) z (Desk.screen (dir p) z) (dir p) ((D t).N z 0)) :
    atN (fun u r => (D u).page r.1 r.2) (p,z) := by
  have w : atN (fun _ r => dir r.1) (p,z) := tendsCAt_fst.post (contDiffAt_dir np)
  have y : atN (fun _ r => Desk.screen (dir r.1) r.2) (p,z) :=
    (w.prodMk tendsCAt_snd).post (g:=fun r => Desk.screen r.1 r.2) (by
      unfold Desk.screen
      exact contDiffAt_snd.sub ((contDiffAt_fst.dotProduct contDiffAt_snd.sp).smul
        (contDiffAt_const.tx contDiffAt_fst)))
  exact (h.moves.pos_at (y.andThen (h.normal _))
    ((y.prodMk w).andThen (h.note img.view (rad_one_ne img.unit)))
    ((h.normal z).apply 0).snd' img.reach).1

lemma full {z} (hz : 0 < ρ z) {k : Half}
    (v : (D t).View (pin (s k z)))
    (r : Reach (D t).g ((D t).birth (s k z)) ((D t).aim (s k z) (bearing k z))
      ((D t).clockOn k (route k z)))
    (stop : Clipped roof k → ∃ c,
      Reach (D t).g ((D t).birth (s k z)) ((D t).aim (s k z) (bearing k z)) c ∧
      altitude (D t).g ((D t).birth (s k z)) ((D t).aim (s k z) (bearing k z)) c = roof) :
    atN (fun u => (D u).full k) z := by
  have e : atN (fun _ => route k) z := (route_cd k hz).tendsCAt
  have y := e.fst.smul (tendsCAt_fixed (c:=e₀))
  have b := y.andThen (h.normal _)
  have m := (y.prodMk e.snd.fst).andThen (h.note v (rad_one_ne (rad_bearing k hz)))
  have s0 : atN (fun u x => (D u).volume k (s k x) (bearing k x)) z := by
    simp only [Desk.volume]
    split
    next f =>
      obtain ⟨_,g,e⟩ := stop f
      exact (h.moves.crossing_at b m g e).sub (b.apply 0)
    next => exact tendsCAt_const h.scale
  have l : atN (fun _ x => roll γ (ρ x)) z :=
    e.snd.snd.post (g:=roll γ) (by
      refine ContDiffAt.of_le (n:=∞) ?_ ?_
      · unfold roll; fun_prop
      · rw [← WithTop.coe_untop _ h.moves.top]; exact WithTop.coe_le_coe.mpr le_top)
  have c : atN (fun u x => (D u).clockOn k (route k x)) z := by
    simp only [Desk.clockOn,route,Desk.clock,Desk.stride,Desk.first,put_s]
    exact (b.apply 0).add (tendsCAt_fixed.mul
      ((l.mul (s0.mul ((e.snd.snd.sub tendsCAt_fixed).post contDiffAt_id.exp))).add
        ((tendsCAt_fixed.sub l).mul (tendsCAt_fixed.mul (((h.normal z).apply 0).sub (b.apply 0))))))
  exact (h.moves.pos_at b m c r).1

omit h in
lemma source {z} {f : Param → V 4 → V 4} (j : atN f z)
    (e : ∀ᶠ x in 𝓝 z, ∀ u, (D u).ψ x = f u x) :
    atN (fun u => (D u).ψ) z :=
  j.congr ((tendsto_snd.eventually e).mono fun _ g => (g _).symm)
    (e.mono fun _ g => (g _).symm)

lemma off {z} (e : ∀ k, ¬eye r k z) : atN (fun u => (D u).ψ) z := by
  apply source (h.normal z)
  filter_upwards [blend_off (E:=V 4) h.rp e] with _ k u
  rw [Desk.ψ,show (D u).r=r from rfl,k,add_zero]

lemma short {k z} (e : eye r k z) (hz : 0 < ρ z) (l : ρ z < γ)
    (m : ContDiffAt ℝ n (mask r k) z)
    (p : atN (fun u x => (D u).page x.1 x.2) (bearing k z,z)) :
    atN (fun u => (D u).ψ) z := by
  apply source ((h.normal z).add (m.tendsCAt.smul
    ((((route_cd k hz).tendsCAt.snd.fst.prodMk tendsCAt_id).andThen p).sub (h.normal z))))
  filter_upwards [blend_on (E:=V 4) h.rp e, continuous_ρ.continuousAt.eventually
    (Ioo_mem_nhds hz l)] with _ g a u
  rw [Desk.ψ,show (D u).r=r from rfl,g,(D u).as_plane a.1 a.2]; rfl

lemma on {k z} (e : OnCone k r z) (p : atN (fun u => (D u).full k) z) :
    atN (fun u => (D u).ψ) z :=
  source p (e.eventually.mono fun _ c u => (D u).cone h.rp c)

end Lobby

section
omit [Zoom] [Depth] [Bench] [UIdx]

structure ReadyFrame (n : ℕ∞ω) (D : Desk) (x : V 4) (J : Mat 4 4) (w : V 3) : Prop where
  loc : x ∈ X
  det : J.det ≠ 0
  basis : ContDiffAt ℝ n (fun p : Sextant.Data => Sextant.basis p.1 p.2.1 p.2.2)
    (pull (D.g x) J, J⁻¹ *ᵥ D.pole x,w)

end

namespace Lobby

variable {n : ℕ∞ω} {a : Lot} {t : Param} {i : Lift} (h : Lobby n a t i)
include h

local notation "D" => window a i
local notation "atN" => CAt n (𝓝[a.K] t) t

variable {m : ℕ∞ω}
local notation "atM" => CAt m (𝓝[a.K] t) t

lemma frame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    {f J w} (x : atM f z) (j : atM J z) (b : atM w z)
    (r : ReadyFrame m (D t) (f t z) (J t z) (w t z)) (le : m ≤ n) :
    atM (fun u y => (D u).frame (f u y) (J u y) (w u y)) z := by
  have g := x.andThen ((h.met r.loc).of_le le)
  have p := x.andThen ((h.pole _ r.loc).of_le le)
  have q := (g.prodMk j).post (contDiffAt_fst.pull contDiffAt_snd)
  have v := (j.prodMk p).post ((contDiffAt_fst.matrix_inv r.det).matrix_mulVec contDiffAt_snd)
  exact (j.prodMk ((q.prodMk (v.prodMk b)).post r.basis)).post
    (contDiffAt_fst.matrix_mul contDiffAt_snd)

lemma skull {p z} (np : p ≠ 0)
    (j : atN (fun u r => (D u).page r.1 r.2) (p,z))
    (r : ReadyFrame m (D t) ((D t).page p z) ((D t).J ((D t).page p) z) (dir p))
    (le : m+1 ≤ n) :
    atM (fun u r => (D u).skull r.1 r.2) (p,z) :=
  let g := (self_le_add_right _ _).trans le
  h.frame (j.of_le g)
    ((tendsCAt_const (h.scale.inv₀ h.length.ne')).smul (at_jac (j.fderiv2 le)))
    (tendsCAt_fst.post (contDiffAt_dir np)) r g

lemma helmet {z} (j : atN (fun u => (D u).ψ) z)
    (l : ContDiffAt ℝ m (hike r) z) (b : ContDiffAt ℝ m (blend r bearing) z)
    (k : ReadyFrame m (D t) ((D t).ψ z) ((D t).normJ z) (blend r bearing z))
    (le : m+1 ≤ n) :
    atM (fun u => (D u).helmet) z := by
  have g := (self_le_add_right _ _).trans le
  exact h.frame (j.of_le g)
    ((((tendsCAt_const h.scale).mul l.tendsCAt).inv (mul_pos h.length (hike_pos ..)).ne').smul
      (at_jac (j.fderiv_right le))) b.tendsCAt k g

end Lobby
end
end Workshop
end

/-!
## Continuity and chart assembly
-/

section
namespace Workshop
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl Branching.Rig.Pulse SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar Branching.Rig.Flight SmoothBranching.Rig.Flight

section
variable [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [TrailTheory]

lemma Station.Gauge.ready {d : Hy Kit} {i : Hy Lift} {h : Station d i}
    {β} {x : Hy (V 4)} {J : Hy (Mat 4 4)} {w : Hy (V 3)} (g : h.Gauge β x J w) (n : ℕ) :
    Ev (ReadyFrame n h.D x J w) := by
  filter_upwards [g.land.loc,g.sound.ne,(g.local_jet.2 n).cd] with _ x n c using ⟨x,n,c⟩

variable {a : Hy Lot} {t : Hy Param} {i : Hy Lift}

structure Run (a : Hy Lot) (t : Hy Param) (i : Hy Lift) : Prop where
  hall : Chairs a
  mem : Ev (t ∈ a.K)
  home : Station (a.d t) i

lemma Chairs.run (h : Chairs a) (m : Ev (t ∈ a.K)) (g : Ev ((a.d t).has i)) :
    Run a t i := ⟨h,m,h.seat m,g⟩

namespace Run
open scoped Vec

variable (h : Run a t i)
include h

lemma slots : Ev (i.1 ∈ a.slots) := by
  filter_upwards [h.hall.steady 0,h.mem,h.home.has] with _ s m hi
  rw [← s.slots _ m]; exact hi

lemma visit {u : Hy Param} (m : Ev (u ∈ a.K)) : Station (a.d u) i := by
  refine ⟨h.hall.seat m,?_⟩
  filter_upwards [h.hall.steady 0,m,h.slots] with _ s m hi
  rwa [Kit.has,s.slots _ m]

lemma lobby (n : ℕ) : Ev (Lobby (n+1:ℕ) a t i) := by
  have f : Ev (∀ u ∈ a.K,
      ((∀ x ∈ X, Regular (window a i u).g x) ∧ Rising (window a i u).g roof) ∧
      (a.d u).period = period) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun m =>
      let k := h.visit m
      (k.air.reg.and k.ceiling).and k.period_eq
  filter_upwards [f,h.hall.steady (n+1+1),h.mem,h.home.vx,h.home.vp,h.hall.poles (n+1),
    r_pos,γ_tick.1,h.slots] with _ f s m vx vp p rp gp ii
  exact
    { moves :=
        { one := by norm_cast; omega
          top := by simp only [ne_eq]; exact WithTop.coe_ne_top
          point := pure_le_nhdsWithin m
          met := fun _ hx => by
            have g := tracks_metric s.f _ m _ hx
            rw [Nat.cast_add,Nat.cast_one] at g
            exact g
          props := by filter_upwards [self_mem_nhdsWithin] with _ e using (f _ e).1 }
      vertex := by
        change Tendsto (fun u => (a.d u).vertex i) _ (𝓝 ((a.d t).vertex i))
        unfold Kit.vertex
        rw [(f t m).2]
        refine ((Pole.scale_continuous _).continuousAt.tendsto.comp (s.v _ ii _ m)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u mu
        rw [(f u mu).2]; rfl
      loc := vx
      length := vp
      pole := p _ m
      rp := rp
      gp := gp }

local notation "D" => window a i

variable [CurvatureAPI] {z : Hy (V 4)} {p : Hy (V 3)}

omit h [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [TrailTheory] [CurvatureAPI] in
lemma off_center (b : Ev (p ∈ bearings)) : Ev (p ≠ 0) :=
  b.mono fun e => rad_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans e.1)

lemma page (n : ℕ) (b : Ev (p ∈ bearings)) (l : ‖z‖ ≺[light] 1) :
    Ev (CAt (n+1:ℕ) (𝓝[a.K] t) t (fun u r => (D u).page r.1 r.2) (p,z)) := by
  filter_upwards [h.lobby n,off_center b,h.home.image (z:=z) (by rigrow [l,low_light])
    (bearing_band b).2] with _ k nz img using k.page nz img

lemma skull (n : ℕ) (b : Ev (p ∈ bearings)) (l : ‖z‖ ≺[light] 1) :
    Ev (CAt n (𝓝[a.K] t) t (fun u r => (D u).skull r.1 r.2) (p,z)) := by
  filter_upwards [h.lobby n,h.page n b l,(h.home.page_gauge b l).ready n,off_center b]
    with _ k j r nz using k.skull nz j r (by simp)

lemma psi (n : ℕ) (m : Ev (z ∈ Ω (a.d t) i)) :
    Ev (CAt (n+1:ℕ) (𝓝[a.K] t) t (fun u => (D u).ψ) z) := by
  have o := h.lobby n
  by_cases l : ‖z‖ ≺[light] 1
  · by_cases e : Ev (∃ k, eye r k z)
    · obtain ⟨k,f⟩ := ev_exists.mp e
      have hz := (f.and r_pos).mono fun g => (g.1.sees g.2).2.1
      filter_upwards [o,f,hz,tiny_ρ l,(mask_reg low r_pos f).1.cd r_pos (n+1),
        h.page n (hz.mono fun p => one_bearing (rad_bearing k p)) l] with
        _ b e p l j r using b.short e p l j r
    · exact (o.and (ev_not.mpr e)).mono fun g => g.1.off (not_exists.mp g.2)
  obtain ⟨k,v⟩ := h.home.far_scope m (by rigrow [l])
  have w := v.fires (fun g => l (v.local_iff.mp g))
  have s := ev_imp.mpr (w.stop_at)
  filter_upwards [o,v.cone,h.home.view (pinned v.tiny),v.reach,s] with _ b c g r f
  exact b.on c (b.full c.pos g r fun i => ⟨_,seg_reach (f i).1,(f i).2.1⟩)

lemma helmet (n : ℕ) (m : Ev (z ∈ Ω (a.d t) i)) :
    Ev (CAt n (𝓝[a.K] t) t (fun u => (D u).helmet) z) := by
  filter_upwards [h.lobby n,h.psi n m,(hike_reg r_pos (Ω_R m)).cd r_pos n,
    (axis_reg subp (z:=z) r_pos).cd r_pos n,(h.home.fitted m).gauge.ready n]
    with _ b j l w g using b.helmet j l w g (by simp)

omit h [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Kind] [TrailTheory] [CurvatureAPI] in
lemma invertible {f : V 4 → V 4} {x} (d : (jacmat f x).det ≠ 0) :
    (fderiv ℝ f x).IsInvertible := by
  refine ⟨.equivOfInverse (fderiv ℝ f x) (matCL _ _ (jacmat f x)⁻¹) ?_ ?_,rfl⟩
  · exact fun y => by rw [matCL_apply,← jacmat_mulVec,inv_mulVec_mulVec₀ d]
  · exact fun y => by rw [matCL_apply,← jacmat_mulVec,mulVec_inv_mulVec₀ d]

variable [Print]

lemma ψ_c (n : ℕ) (m : Ev (z ∈ Ω (a.d t) i)) :
    Ev (CAt (n+1:ℕ) (𝓝[a.K] t) t (fun u => (chart (a.d u) i).ψ) z) := by
  simp only [Print.chart_eq]; exact h.psi n m

lemma plane_c (n : ℕ) (b : Ev (p ∈ bearings)) (m : Ev (z ∈ nook)) :
    Ev (CAt (n+1:ℕ) (𝓝[a.K] t) t (fun u r => (chart (a.d u) i).plane r.1 r.2) (p,z)) := by
  simp only [Print.chart_eq]; exact h.page n b (tiny_nook m)

variable [Lor.PathTheory]

lemma backward (n : ℕ) (m : Ev (z ∈ Ω (a.d t) i)) :
    Ev (CAt n (𝓝[a.K] t) t (fun u => back (a.d u) i) ((chart (a.d t) i).ψ z)) := by
  have f : Ev (∀ u ∈ a.K, InjOn (chart (a.d u) i).ψ (Ω (a.d u) i)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun m => (h.visit m).prism.inj
  filter_upwards [h.ψ_c n m,(h.home.prism.here m).jdet,f,Ω_open,m,h.mem,h.hall.steady 0]
    with _ j dt f o m e s
  have g := (o _ _).eventually_mem m
  refine (j.inverse (by norm_cast; omega) (invertible dt) ?_ ?_).of_le (by norm_cast; omega)
  · filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin, tendsto_snd.eventually g] with w hu hz
    apply (f _ hu).leftInvOn_invFunOn
    unfold Ω tube at hz ⊢
    rwa [s.beam _ hu, ← s.beam _ e]
  · exact g.mono fun _ m => (f _ e).leftInvOn_invFunOn m

lemma relative (n : ℕ) (b : Ev (p ∈ bearings)) (m : Ev (z ∈ center (a.d t) i)) :
    Ev (CAt n (𝓝[a.K] t) t (fun u r => into (a.d u) i r.1 r.2) (p,z)) := by
  have f : Ev (∀ u ∈ a.K, ∀ p ∈ bearings, InjOn ((chart (a.d u) i).plane p) nook) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun m => (h.visit m).prism.plane_inj
  have g := h.home.prism.through b m
  filter_upwards [g.mem,g.maps,h.ψ_c n m.left,h.plane_c n b g.mem,
    (h.home.prism.plane b g.mem).jdet,h.mem,f,b] with _ e s j k dt l f b
  refine (root_tends (x:=into (a.d t) i p z) (pure_le_nhdsWithin l) (by norm_cast; omega)
    (((tendsCAt_fst.fst.prodMk tendsCAt_snd).andThen k).sub
      (tendsCAt_fst.snd.andThen j)) (sub_eq_zero.mpr s) ?_ ?_).1.of_le (by norm_cast; omega)
  · dsimp only; rw [fderiv_sub_const]; exact invertible dt
  · have o : IsOpen nook := isOpen_lt continuous_rad continuous_const
    rw [nhds_prod_eq,nhds_prod_eq]
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
      tendsto_snd.fst.fst.eventually (bearings_open.eventually_mem b),
      tendsto_snd.snd.eventually (o.eventually_mem e)] with _ t p x h
    rw [into,Function.comp_apply,←sub_eq_zero.mp h]
    exact ((f _ t _ p).leftInvOn_invFunOn x).symm

end Run

lemma Chairs.thread [Print] [CurvatureAPI] [Lor.PathTheory] (h : Chairs a) : Prism.Thread a := by
  constructor
  all_goals
    intro n
    refine ev_forall.mpr fun t => ev_imp.mpr fun m => ev_forall.mpr fun i =>
      ev_imp.mpr fun g => ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    have k := h.run m g
  · exact (k.ψ_c n hz).mono fun j => j.of_le (by norm_cast; omega)
  · simp only [Print.chart_eq]; exact k.helmet n hz
  · obtain ⟨w,e⟩ := ev_exists.mp hz
    filter_upwards [k.backward n e.left,e] with _ b e
    exact e.2 ▸ b
  · exact (k.plane_c n hz.left hz.right).mono fun j => j.of_le (by norm_cast; omega)
  · simp only [Print.chart_eq]; exact k.skull n hz.left (tiny_nook hz.right)
  · exact k.relative n hz.left hz.right

end

theorem chart_plan [TrailTheory] [CurvatureAPI] [Lor.PathTheory] [Lor.PushAPI] :
    ChartPlan := by
  refine ⟨blueprint,?_⟩
  intro _ _ _ _ _ _ _ e
  let : Print := ⟨fun d i => congrFun (e d) i⟩
  exact ⟨fun _ h => h.deliver, fun _ h => h.thread⟩

end
end Workshop
end

/-!
## Conclusion of the pulse placement proof

The individual pulse result gives the models at any fixed depth.
For the chosen tests and geometry script, pass to a slowly growing depth
where we still have these models. At that depth we can build full
solutions.
-/

section
namespace Placement
open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench SmoothBranching.Rig.Depth Filter

lemma dispatch [Pulse.SingleTheory] [Build.Supply] : Dispatch := by
  intro _ _ J s a h
  have p : Plateau (fun k : Hy ℕ =>
      Ev (1 ≤ k ∧ (k:ℝ) ≤ (S:ℝ) ^ (0.001:ℝ) ∧ J ≤ k) ∧
      ∃ song : Hy Pulse.Songs, @Pulse.Singly _ ⟨k⟩ (@Script.bench s ⟨k⟩) (a k) song) :=
    Plateau.and (Plateau.ev (fun k : ℕ => 1 ≤ k ∧ (k:ℝ) ≤ (S:ℝ) ^ (0.001:ℝ) ∧ J ≤ k))
      (Plateau.ex (Pulse.plat_singly Prod.fst s.base.weak
        (fun _ => s.base.period) (fun _ => s.base.cap0) (fun _ => s.base.cap)
        (fun _ => s.base.budget) (fun _ => s.base.δ) (fun _ => s.base.cabin)
        (fun _ => s.base.charge) (fun _ => s.base.pole) (fun z => s.chart z.1)
        (fun z => a z.1) Prod.snd))
  obtain ⟨k,hk,d,y,f⟩ := p.overspill (by
    refine ((eventually_ge_atTop 1).and (eventually_ge_atTop J)).frequently.mono fun n g => ?_
    let : Depth := ⟨n⟩
    have kl : Ev ((K:ℝ) ≤ (S:ℝ) ^ (0.001:ℝ)) := by
      change Ev ((n:ℝ) ≤ _)
      ugrow [S_tick]
    let : Slow := ⟨.of_forall g.1,kl⟩
    let := s.bench
    obtain ⟨b,w⟩ := h (.of_forall g.2)
    exact ⟨kl.mono (fun k => ⟨g.1,k,g.2⟩),Pulse.SingleTheory.single (.const n) w⟩)
  let : Depth := ⟨k⟩
  let : Slow := ⟨d.left,d.right.left⟩
  have : Deep := ⟨by
    intro t
    obtain ⟨n,e⟩ := std_zero_iff.mp t
    obtain ⟨_,r,l⟩ := (e.and (near_atTop.mp hk (n+1))).exists
    exact n.not_succ_le_self (l.trans r.le)⟩
  let := s.bench
  obtain ⟨b,w⟩ := h d.right.right
  exact ⟨inferInstance,inferInstance,d.right.right,Build.Supply.finish w f⟩

public theorem makeTheory [Pulse.SingleTheory] [Build.Supply] [Flight.TrailTheory]
    [Render.UpgradeAPI] [EAlg.GeometryAPI] [CurvatureAPI] [Lor.PathTheory] [Lor.PushAPI] :
    Theory :=
  reduction (Workshop.preparation Workshop.chart_plan) dispatch

end Placement
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Placement.makeTheory

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
