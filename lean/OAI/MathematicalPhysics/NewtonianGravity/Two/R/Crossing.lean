module

public import OAI.MathematicalPhysics.NewtonianGravity.CAt
public import OAI.MathematicalPhysics.NewtonianGravity.Directional
public import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Reverse
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Join
public import OAI.MathematicalPhysics.NewtonianGravity.Two.ControlSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.OddZero.Odd
import OAI.MathematicalPhysics.NewtonianGravity.Hop

@[expose] public section
noncomputable section

/-! ## Helpers for smooth germ calculations -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.R

open Filter
open scoped ContDiff Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : F → G} {x v : E} {y w : F}

/-- Forward form of the chain rule with a point equality. -/
theorem chain {d : G} (hf : Dx x v f w) (hg : Dx y w g d)
    (he : f x = y := by rfl) : Dx x v (fun a => g (f a)) d :=
  he ▸ hg |>.comp hf

theorem move (hf : Dx x v f w) (hg : DifferentiableAt ℝ g y)
    (he : f x = y := by rfl) :
    Dx x v (fun a => g (f a)) (fderiv ℝ g y w) :=
  chain hf (.fderiv hg _) he

theorem deq {f' : E → F} {w' : F}
    (hf : Dx x v f w) (hg : Dx x v f' w')
    (he : f =ᶠ[𝓝 x] f' := by exact .of_forall fun _ => rfl) :
    w = w' := hf.eq.symm.trans (hg.congr_of_eventuallyEq he).eq

theorem cm {k : ℕ∞ω} (hf : CAt k f x) (hg : CAt k g y)
    (he : f x = y := by rfl) : CAt k (fun a => g (f a)) x :=
  CAt.comp _ (he ▸ hg) hf

theorem move_zero (hf : Dx x v f 0) (hg : DifferentiableAt ℝ g y)
    (he : f x = y := by rfl) :
    Dx x v (fun a => g (f a)) 0 :=
  (move hf hg he).congr (map_zero _)

theorem dx_smul (hf : Dx x v f w) (s : ℝ) :
    Dx x (s • v) f (s • w) :=
  .mk hf.diff (by rw [map_smul, hf.eq])

theorem i_ker [FiniteDimensional ℝ E] {A : E →L[ℝ] E}
    (h : ∀ v, A v = 0 → v = 0) : A.IsInvertible :=
  Symp.isInvertible_of_injective ((injective_iff_map_eq_zero A).mpr h) rfl

theorem cdif (hf : CAt ∞ f x) : DifferentiableAt ℝ f x :=
  hf.differentiableAt (by decide)

theorem dx (hf : CAt ∞ f x) (v : E) : Dx x v f (fderiv ℝ f x v) :=
  Dx.fderiv (cdif hf) v

theorem tends (hf : CAt ∞ f x) : Tendsto f (𝓝 x) (𝓝 (f x)) :=
  hf.continuousAt.tendsto

theorem tends' (hf : CAt ∞ f x) (he : f x = y) : Tendsto f (𝓝 x) (𝓝 y) :=
  he ▸ tends hf

theorem cont_ev (hf : CAt ∞ f x) : ∀ᶠ y in 𝓝 x, ContinuousAt f y :=
  hf.ev.mono fun _ h => h.continuousAt

theorem clm (hf : CAt ∞ f x) (L : F →L[ℝ] G) : CAt ∞ (fun a => L (f a)) x :=
  cm hf (ContDiff.cAt L.contDiff)

end OAI.MathematicalPhysics.NewtonianGravity.Two.R

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.R.Relay

open Filter Triple
open scoped Topology ContDiff FastNormed Pair PortCache

/-! ## Pulling through a passage

Run backward through a passage followed by a wind link (free to
begin with). We specify:

* `G`, the reversed passage;
* `z`, the point after the wind;
* `r`, the initial (outer) binding.

This determines both ports of the passage in terms of crossed coordinates.
-/

/-- Crossed input for `G`. -/
def req (z : Port 2) (r : ℝ) : Port 2 :=
  (Center.back 2 z.1, z.2.1, r)

/-- Outer port, i.e., initial inlet in forward time. -/
def outer (G : Cross 2) (z : Port 2) (r : ℝ) : Port 2 :=
  Port.back 2 (G.dst (req z r))

/-- Outlet, just before the wind. -/
def nearEnd (G : Cross 2) (z : Port 2) (r : ℝ) : Port 2 :=
  Port.back 2 (G.src (req z r))

/-- Desired momentum increment on the wind link. -/
def gap (G : Cross 2) (z : Port 2) (r : ℝ) : ℝ :=
  z.2.2 - (nearEnd G z r).2.2

variable {S : Station} {P G : Cross 2} {j : ℝ}

section
variable {z : Port 2} {r : ℝ}

theorem run (h : G.IsReverse P (req z r)) :
    P.dst ((outer G z r).1, r, z.2.1) = nearEnd G z r :=
  h.dst

theorem run_center (h : G.IsReverse P (req z r)) :
    (P ((outer G z r).1, r, z.2.1)).1 = z.1 :=
  (congrArg Prod.fst (run h)).trans (Center.back_back _)

theorem req_eq {x : Pair} (h : (P (x, r, z.2.1)).1 = z.1) :
    req z r = P.back (x, r, z.2.1) :=
  Prod.ext (congrArg (Center.back 2) h.symm) rfl

theorem outer_eq {x : Pair} (h : (P (x, r, z.2.1)).1 = z.1)
    (e : P.IsReverse G (x, r, z.2.1)) :
    (outer G z r).1 = x := by
  rw [outer, req_eq h, e.dst, Port.back_back]; rfl

theorem connects {η : Pair} (h : Wind.Matches S.par η z.2.1 (gap G z r)) (hm : Wind.IsMesh η) :
    Wind.Connects S.par (nearEnd G z r) z :=
  ⟨(Center.back_back _).symm, rfl, h.pos hm, h.phase hm⟩

end

theorem sm {u : Port 2} (h : S.Passes j G (𝓝 u)) : CAt ∞ G u :=
  h.smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

section
variable {z : E → Port 2} {r : E → ℝ}

theorem req_sm (hz : CAt ∞ z x) (hr : CAt ∞ r x) :
    CAt ∞ (fun a => req (z a) (r a)) x :=
  (clm hz.fst (Center.back 2)).prodMk (hz.snd.fst.prodMk hr)

theorem outer_sm_of {G : E → Cross 2}
    (hr : CAt ∞ r x) (hg : CAt ∞ (fun a => G a (req (z a) (r a))) x) :
    CAt ∞ (fun a => outer (G a) (z a) (r a)) x :=
  clm (hg.fst.prodMk (hr.prodMk hg.snd.snd)) _

theorem gap_sm_of {G : E → Cross 2}
    (hz : CAt ∞ z x) (hg : CAt ∞ (fun a => G a (req (z a) (r a))) x) :
    CAt ∞ (fun a => gap (G a) (z a) (r a)) x :=
  hz.snd.snd.sub hg.snd.fst.neg

theorem outer_sm (hg : CAt ∞ G (req (z x) (r x))) (hz : CAt ∞ z x) (hr : CAt ∞ r x) :
    CAt ∞ (fun a => outer G (z a) (r a)) x :=
  outer_sm_of hr (cm (req_sm hz hr) hg)

theorem gap_sm (hg : CAt ∞ G (req (z x) (r x))) (hz : CAt ∞ z x) (hr : CAt ∞ r x) :
    CAt ∞ (fun a => gap G (z a) (r a)) x :=
  gap_sm_of hz (cm (req_sm hz hr) hg)

end

/-- A path between ports at our station. -/
abbrev Path (S : Station) {E : Type} [TopologicalSpace E] (j : ℝ) (l : Filter E)
    (x y : E → Port 2) :=
  PortPath S.main S.main (fun _ => S.m) (fun _ => S.h) (fun _ => j) x y l

theorem path {z : E → Port 2} {r : E → ℝ}
    (hg : S.Passes j G (𝓝 (req (z x) (r x)))) (hz : CAt ∞ z x) (hr : CAt ∞ r x) :
    Path S j (𝓝 x) (fun a => outer G (z a) (r a)) (fun a => nearEnd G (z a) (r a)) := by
  have h := req_sm hz hr
  have pa := hg.path
  simp only [portScale_one] at pa
  have t := tends h
  exact (pa.comp t (cont_ev h)).back

/-- The differential of the matching equation: at actual meshes,
if the final point doesn't move, neither does the outer binding. -/
private theorem stationary {z : E → Port 2} {r : E → ℝ} {η : Pair} {v : E} {dr : ℝ}
    (hg : S.Passes j G (𝓝 (req (z x) (r x)))) (hz : Dx x v z 0) (hr : Dx x v r dr)
    (hm : Wind.IsMesh η)
    (h : ∀ᶠ a in 𝓝 x, Wind.Matches S.par η (z a).2.1 (gap G (z a) (r a))) :
    dr = 0 := by
  have dq : Dx x v (fun a => req (z a) (r a)) (dr • ((0, 0, 1) : Port 2)) :=
    ((hz.fst.clm_comp (Center.back 2)).prodMk (hz.snd.fst.prodMk hr)).congr (by simp)
  have d := chain dq (dx_smul (Dx.fderiv hg.diff (0, 0, 1)) dr)
  have dg : Dx x v (fun a => gap G (z a) (r a)) (dr * G.transit (req (z x) (r x))) :=
    (hz.snd.snd.sub d.snd.fst.neg).congr ((sub_neg_eq_add ..).trans (zero_add _))
  have e := Wind.fderiv_match dg.diff h v
  rw [hz.snd.fst.eq, dg.eq] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left
    (h.self_of_nhds.safe.deriv_wb_pos hm).ne')).resolve_right hg.transit_ne

/-! ## Oriented surface germs -/

def turn : Side → Port 2 →L[ℝ] Port 2
  | .past => .id ..
  | .future => Port.back 2

def flipCenter : Side → Pair →L[ℝ] Pair
  | .past => .id ..
  | .future => Center.back 2

theorem turn_center (s : Side) (z : Port 2) : (turn s z).1 = flipCenter s z.1 := by
  cases s <;> rfl

theorem turn_binding (s : Side) (z : Port 2) : (turn s z).2.1 = z.2.1 := by
  cases s <;> rfl

theorem turn_twice (s : Side) (z : Port 2) : turn s (turn s z) = z := by
  cases s
  · exact Port.back_back _
  · rfl

theorem flip_twice (s : Side) (y : Pair) : flipCenter s (flipCenter s y) = y := by
  cases s
  · exact Center.back_back _
  · rfl

variable {σs : ℕ → ℝ} {F : J.Fountain S σs} {s : Side} {u : Pair} {D : Pair → Port 2}

/-- An Emit represented as an inlet-port germ.
For ejection this involves reversal. -/
def Beam (F : J.Fountain S σs) (s : Side) (u : Pair) (D : Pair → Port 2) : Prop :=
  F.Emit s u (fun y => turn s (D y))

theorem beam (h : F.Emit s u D) : Beam F s u (fun y => turn s (D y)) :=
  F.congr h (.of_forall fun _ => turn_twice ..)

theorem Beam.eventually (h : Beam F s u D) : ∀ᶠ y in 𝓝 u, Beam F s y D :=
  F.eventually h

theorem Beam.smooth (h : Beam F s u D) : CAt ∞ D u := by
  have c : CAt ∞ (fun y => turn s (D y)) u :=
    h.eventually.mono fun _ a => F.smooth a
  exact (clm c (turn s)).congr_of_eventuallyEq (.of_forall fun _ => (turn_twice ..).symm)

private theorem Beam.comp {p : Pair → Pair} (h : Beam F s (p u) D)
    (hp : CAt ∞ p u) (hi : Function.Injective (fderiv ℝ p u)) :
    Beam F s u (fun y => D (p y)) :=
  F.comp h hp hi

/-- Pull a germ through a path and wind link. -/
private theorem carry {M Z : Pair → Port 2} (hs : S.Good)
    (hD : CAt ∞ D u)
    (path : Path S 0 (𝓝 u) D M)
    (hc : ∀ᶠ y in 𝓝 u, Wind.Connects S.par (M y) (Z y))
    (hz : Beam F s u Z) :
    Beam F s u D := by
  have move := hs.seam.flow_connects (m := fun _ => S.m)
    (h := fun _ => S.h) (j := fun _ => 0)
    ((path.cont.and path.safe).mono fun _ h =>
      ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.2, h.2.2⟩) hc
  have leg := path.flow.trans move (.of_forall fun _ => hs.pos) (.inl rfl)
  have safe := path.safe.self_of_nhds.1
  cases s with
  | past => exact F.push hz hD safe leg
  | future =>
    refine F.push hz (clm hD (Port.back 2)) (S.main.safe_back safe) ?_
    refine (leg.back (.of_forall fun _ => ⟨hs.pos, .inl rfl⟩)).congr ?_ ?_
    · filter_upwards [path.safe, hc] with y a c
      exact (S.main.shore_back ((hs.seam.safe_connects c).mpr a.2) .past).symm
    · exact path.safe.mono fun _ a => (S.main.shore_back a.1 .past).symm

/-- An oriented germ at binding zero, with binding as first parameter. -/
structure Regular (F : J.Fountain S σs) (s : Side) (D : Pair → Port 2) : Prop where
  beam : Beam F s 0 D
  binding : ∀ y, (D y).2.1 = y.1

theorem Regular.smooth (h : Regular F s D) : CAt ∞ D 0 :=
  h.beam.smooth

/-! ## Filling -/

def mismatch (S : Station) (G : Cross 2) (η : Pair) (r : ℝ) (z : Port 2) : ℝ :=
  z.2.1 - Wind.wb S.par η (gap G z r)

theorem mismatch_sm {z : E → Port 2} {η : E → Pair} {r : E → ℝ}
    (hg : CAt ∞ G (req (z x) (r x))) (hz : CAt ∞ z x)
    (hη : CAt ∞ η x) (hr : CAt ∞ r x)
    (hs : Wind.Safe S.par (η x) (gap G (z x) (r x))) :
    CAt ∞ (fun a => mismatch S G (η a) (r a) (z a)) x := by
  refine hz.snd.fst.sub ?_
  have hv := gap_sm hg hz hr
  have ev := hs.eventually tendsto_const_nhds (tends hη) (tends hv)
  unfold CAt
  filter_upwards [hη.ev, hv.ev, ev] with _ hη hv h
  exact Wind.contDiffAt_wb contDiffAt_const hη hv h

/-- When the matching condition has been attained, we obtain a
regular germ. Here the second coordinate is just a free parameter,
measured by `χ`. -/
private theorem filled {p : Pair → Pair} {χ : Pair → ℝ} {η : Pair} (hs : S.Good)
    (hp : CAt ∞ p 0)
    (hχ : DifferentiableAt ℝ χ (p 0))
    (he : ∀ᶠ y in 𝓝 0, χ (p y) = y.2)
    (hd : Beam F s (p 0) D)
    (hg : S.Passes 0 G (𝓝 (req (D (p 0)) 0)))
    (hm : Wind.IsMesh η)
    (h : ∀ᶠ y in 𝓝 0, Wind.Matches S.par η (D (p y)).2.1 (gap G (D (p y)) y.1)) :
    Regular F s (fun y => outer G (D (p y)) y.1) := by
  have hi : Function.Injective (fderiv ℝ p 0) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro v hv
    have dp := (dx hp v).congr hv
    exact Prod.ext
      (stationary hg (move_zero dp (cdif hd.smooth)) (Dx.id 0 v).fst hm h)
      (deq (move_zero dp hχ) (Dx.id 0 v).snd he).symm
  have hz := hd.comp hp hi
  refine ⟨carry hs (outer_sm (sm hg) hz.smooth cAt_fst) (path hg hz.smooth cAt_fst)
    ?_ hz, fun _ => rfl⟩
  exact h.mono fun _ h => connects h hm

/-- Solving one equation on a plane, also tracking a transverse coordinate. -/
private theorem slice_solve [CompleteSpace E] {f : E × Pair → ℝ} {w : Pair} {s : E → ℝ}
    (hf : CAt ∞ f (x, u)) (hf0 : f (x, u) = 0) (hs : CAt ∞ s x) (hs0 : s x = 0)
    (hv : fderiv ℝ (fun y => f (x, y)) u w ≠ 0) :
    ∃ p : E → Pair, p x = u ∧ CAt ∞ p x ∧
      ∀ᶠ y in 𝓝 x, f (y, p y) = 0 ∧ Pair.area w (p y) - Pair.area w u = s y := by
  let F (z : E × Pair) : Pair := (f z, Pair.area w z.2 - Pair.area w u - s z.1)
  have hF : CAt ∞ F (x, u) :=
    hf.prodMk (((clm cAt_snd (Pair.area w)).sub .const).sub (cm cAt_fst hs))
  have hF0 : F (x, u) = 0 := Prod.ext hf0 (sub_eq_zero.mpr ((sub_self _).trans hs0.symm))
  have hi : (fderiv ℝ (fun y => F (x, y)) u).IsInvertible := by
    have hslice : CAt ∞ (fun y => F (x, y)) u := cm (CAt.const.prodMk .id) hF
    refine i_ker fun v h => ?_
    have d := (dx hslice v).congr h
    have hw : w ≠ 0 := by rintro rfl; exact hv (map_zero _)
    have dv : Pair.area w v = 0 :=
      deq (((Dx.clm u v (Pair.area w)).sub_const (Pair.area w u)).sub_const (s x)) d.snd
    obtain ⟨c, rfl⟩ := (Pair.area_eq_zero_iff hw).mp dv
    have eq : fderiv ℝ (fun y => f (x, y)) u (c • w) = 0 := d.fst.eq
    rw [map_smul] at eq
    rw [(smul_eq_zero.mp eq).resolve_right hv, zero_smul]
  obtain ⟨p, h0, hp, h, _⟩ := hF.exists_implicit (by decide) hF0 hi
  exact ⟨p, h0, hp, h.mono fun _ h =>
    ⟨congrArg Prod.fst h, sub_eq_zero.mp (congrArg Prod.snd h)⟩⟩

private theorem fillFamily {η v : Pair} (hs : S.Good)
    (hd : Beam F s u D) (hg : S.Passes 0 G (𝓝 (req (D u) 0)))
    (safe : Wind.Safe S.par η (gap G (D u) 0))
    (match0 : mismatch S G η 0 (D u) = 0)
    (hv : fderiv ℝ (fun y => mismatch S G η 0 (D y)) u v ≠ 0) :
    ∃ (p : Pair × Pair → Pair), p (η, 0) = u ∧ CAt ∞ p (η, 0) ∧
      (∀ᶠ y in 𝓝 (η, (0 : Pair)), mismatch S G y.1 y.2.1 (D (p y)) = 0 ∧
        Pair.area v (p y) - Pair.area v u = y.2.2) ∧
      ∀ᶠ t in 𝓝 η, Wind.IsMesh t →
        Regular F s (fun y => outer G (D (p (t, y))) y.1) := by
  let f (z : (Pair × Pair) × Pair) := mismatch S G z.1.1 z.1.2.1 (D z.2)
  have hf : CAt ∞ f ((η, 0), u) :=
    mismatch_sm (sm hg) (cm cAt_snd hd.smooth) cAt_fst.fst cAt_fst.snd.fst safe
  obtain ⟨p, h0, hp, h⟩ := slice_solve hf match0 cAt_snd.snd rfl hv
  refine ⟨p, h0, hp, h, ?_⟩
  let x : Pair × Pair := (η, 0)
  let z : Pair × Pair → Port 2 := fun a => D (p a)
  have hz : CAt ∞ z x := cm hp hd.smooth h0
  have z0 : z x = D u := congrArg D h0
  have t : Tendsto (fun a => req (z a) a.2.1) (𝓝 x) (𝓝 (req (D u) 0)) :=
    tends' (req_sm hz cAt_snd.fst) (by rw [z0]; rfl)
  have t' : Tendsto (fun a => gap G (z a) a.2.1) (𝓝 x) (𝓝 (gap G (D u) 0)) :=
    tends' (gap_sm (by rw [z0]; exact sm hg) hz cAt_snd.fst) (by rw [z0]; rfl)
  have ev : ∀ᶠ a in 𝓝 x, CAt ∞ p a ∧ Beam F s (p a) D ∧
      S.Passes 0 G (𝓝 (req (z a) a.2.1)) ∧
      Pair.area v (p a) - Pair.area v u = a.2.2 ∧
      Wind.Matches S.par a.1 (z a).2.1 (gap G (z a) a.2.1) := by
    filter_upwards [hp.eventually, (tends' hp h0).eventually hd.eventually,
      t.eventually hg.eventually, h, safe.eventually tendsto_const_nhds continuousAt_fst t']
      with _ a b c d e using ⟨a, b, c, d.2, sub_eq_zero.mp d.1, e⟩
  filter_upwards [ev.curry_nhds] with t h hm
  obtain ⟨hp, hd, hg, _⟩ := h.self_of_nhds
  exact filled hs (cm (CAt.const.prodMk .id) hp)
    ((Pair.area v).differentiableAt.sub_const (Pair.area v u))
    (h.mono fun _ a => a.2.2.2.1) hd hg hm (h.mono fun _ a => a.2.2.2.2)

/-- If a wind match to the germ at a mesh setting is a regular equation
in the surface variables, we get a new germ with regular binding cut
at the outer port. -/
theorem fill {η v : Pair} (hs : S.Good)
    (hd : Beam F s u D) (hg : S.Passes 0 G (𝓝 (req (D u) 0))) (hm : Wind.IsMesh η)
    (safe : Wind.Safe S.par η (gap G (D u) 0))
    (match0 : mismatch S G η 0 (D u) = 0)
    (hv : fderiv ℝ (fun y => mismatch S G η 0 (D y)) u v ≠ 0) :
    ∃ E, Regular F s E ∧ E 0 = outer G (D u) 0 := by
  obtain ⟨p, hp, _, _, h⟩ := fillFamily hs hd hg safe match0 hv
  exact ⟨_, h.self_of_nhds hm, by rw [hp]; rfl⟩

/-- For an already regular germ with an opened (binding-zero) link,
filling gives a smoothly varying family regular at mesh settings.
At zero we know this family exactly: it's the transform through the
still open link, matching centers at binding zero with unrestricted
phase. -/
theorem fill_limit (hs : S.Good) (hd : Regular F s D)
    (hg : S.Passes 0 G (𝓝 (req (D 0) 0))) :
    ∃ E : Pair × Pair → Port 2, CAt ∞ E 0 ∧
      (∀ᶠ y in 𝓝 0, E (0, y) = outer G (D (0, y.2)) y.1) ∧
      ∀ᶠ η in 𝓝 0, Wind.IsMesh η → Regular F s (fun y => E (η, y)) := by
  have hr (r y) : mismatch S G 0 r (D y) = y.1 := by
    rw [mismatch, Wind.wb_zero, sub_zero, hd.binding]
  have hv : fderiv ℝ (fun y => mismatch S G 0 0 (D y)) 0 Pair.e₁ ≠ 0 := by
    rw [funext (hr 0), (Dx.id (0 : Pair) Pair.e₁).fst.eq]
    exact one_ne_zero
  obtain ⟨p, h0, hp, h, h'⟩ := fillFamily hs hd.beam hg (hs.par_pos.safe_zero _) (hr 0 0) hv
  have z : CAt ∞ (fun a => D (p a)) (0, 0) := cm hp hd.smooth h0
  change p 0 = 0 at h0
  refine ⟨_, outer_sm (by rw [h0]; exact sm hg) z cAt_snd.fst, ?_, h'⟩
  have area (y) : Pair.area Pair.e₁ y = y.2 := by simp [Pair.area_apply]
  filter_upwards [h.curry_nhds.self_of_nhds] with y h
  simp only [hr, area, Prod.snd_zero, sub_zero] at h
  rw [show p (0, y) = (0, y.2) from Prod.ext h.1 h.2]

end OAI.MathematicalPhysics.NewtonianGravity.Two.R.Relay

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.R.Relay

open Filter Triple
open scoped Topology ContDiff FastNormed Pair PortCache

variable {S : Station} {σs : ℕ → ℝ} {F : J.Fountain S σs} {s : Side} {C : Set Pair}

theorem clm_limit {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type} {l : Filter ι}
    {f : ι → E →L[ℝ] F} {A : E →L[ℝ] F} {v : ι → E} {x : E}
    (hf : Tendsto f l (𝓝 A)) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => f i (v i)) l (𝓝 (A x)) := by
  have h := ((continuousAt_fst (p := (A, x))).clm_apply continuousAt_snd).tendsto.comp
    (hf.prodMk_nhds hv)
  exact h

/-! ## Arranging centers in cones -/

private def Points (P : Pair → Prop) : Prop :=
  ∃ w : Pair, w ≠ 0 ∧ ∀ᶠ z in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w, P (z.1 • z.2)

private theorem points {f : Pair → Pair} (hf : CAt ∞ f 0) (hf0 : f 0 = 0)
    (hi : Function.Surjective (fderiv ℝ f 0)) (hc : IsCone C) {P : Pair → Prop}
    (hp : ∀ᶠ y in 𝓝 0, f y ∈ C → P y) : Points P := by
  obtain ⟨-, v, hv, c⟩ := hc
  obtain ⟨w, rfl⟩ := hi v
  refine ⟨w, by rintro rfl; exact hv (map_zero _), ?_⟩
  let l := (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w
  have ht : Tendsto Prod.fst l (𝓝[>] 0) := tendsto_fst
  have hz : Tendsto Prod.snd l (𝓝 w) := tendsto_snd
  have hy := (ht.mono_right nhdsWithin_le_nhds).smul hz
  rw [zero_smul] at hy
  have pair := (tendsto_const_nhds (x := (0 : Pair))).prodMk_nhds hy
  have hsec := hf.secantL (m := ∞) (by decide)
  have htsec := tends' hsec (show secantL f 0 0 = fderiv ℝ f 0 from secantL_self)
  have hm := htsec.comp pair
  filter_upwards [hy.eventually hp, (ht.prodMk (clm_limit hm hz)).eventually c,
    pair.eventually (ContDiffAt.eventually_secantL_apply hf.contDiffAt (by decide))] with z hp hc he
  rw [hf0, sub_zero, sub_zero, map_smul] at he
  exact hp (he ▸ hc)

private theorem sector {P : Pair → Prop} (hp : Points P) :
    ∃ w : Pair, w ≠ 0 ∧ ∃ ε > (0 : ℝ), ∀ᶠ y in 𝓝 w,
      ∀ t : ℝ, 0 < t → ‖t • y‖ < ε → P (t • y) := by
  obtain ⟨w, hw, h⟩ := hp
  obtain ⟨_, h₁, _, h₂, h⟩ := eventually_prod_iff.mp h
  obtain ⟨δ, hδ, h₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₁
  have hpos := norm_pos_iff.mpr hw
  refine ⟨w, hw, δ * (‖w‖ / 2), mul_pos hδ (half_pos hpos), ?_⟩
  filter_upwards [h₂, continuousAt_id.norm.eventually (lt_mem_nhds (half_lt_self hpos))]
    with y hy hnorm t ht he
  refine h (h₁ ⟨ht, ?_⟩) hy
  rw [norm_smul, Real.norm_of_nonneg ht.le] at he
  exact lt_of_mul_lt_mul_right (lt_trans (mul_lt_mul_of_pos_left hnorm ht) he) (half_pos hpos).le

private def Spot (S : Station) (G : Cross 2) (C : Set Pair) (z : Port 2) : Prop :=
  S.Passes 0 G (𝓝 (req z 0)) ∧ (outer G z 0).1 ∈ C

private theorem spot {G : Cross 2} (hg : S.Passes 0 G (𝓝 0)) (hg0 : (G 0).1 = 0)
    (hc : IsCone C) (s : Side) :
    Points (fun y => ∀ z : Port 2, z.1 = y → z.2.1 = 0 → Spot S G C (turn s z)) := by
  let q (y : Pair) : Port 2 := (Center.back 2 (flipCenter s y), 0)
  let f (y : Pair) : Pair := Center.back 2 (G (q y)).1
  have q0 : q 0 = 0 := Prod.ext (by simp [q]) rfl
  have hq : CAt ∞ q 0 := (clm (clm .id _) _).prodMk .const
  have hf : CAt ∞ f 0 := clm (cm hq (sm hg) q0).fst _
  refine points hf (by unfold f; rw [q0, hg0, map_zero]) ?_ hc ?_
  · intro y
    obtain ⟨w, hw⟩ := (hg.sympAt.isInvertible hg.ne).surjective (Center.back 2 y)
    let v := flipCenter s (Center.back 2 w)
    have dq : Dx 0 v q (w, 0) :=
      (((Dx.clm 0 v (flipCenter s)).clm_comp (Center.back 2)).prodMk
        (Dx.const _ _ (0 : Pair))).congr (by unfold v; rw [flip_twice, Center.back_back])
    have df : Dx 0 v f (Center.back 2 (G.block 0 w)) :=
      (move dq hg.diff q0).fst.clm_comp _
    exact ⟨v, df.eq.trans (by rw [hw, Center.back_back])⟩
  · filter_upwards [(tends' hq q0).eventually hg.eventually] with y hy h z hz hz'
    have e : req (turn s z) 0 = q y := by
      rw [req, turn_center, turn_binding, hz, hz']; rfl
    refine ⟨by rwa [e], ?_⟩
    rw [outer, e]
    exact h

/-! ## Unfolding an odd crossing -/

private theorem odd {G : Cross 2} {p : ℝ → Pair} {a : ℝ} {D : Pair → Port 2}
    (hs : S.Good) (hc : IsOpen C)
    (hp : CAt ∞ p a) (hd : Beam F s (p a) D)
    (ho : OddZero (fun t => (D (p t)).2.1) a)
    (spot : Spot S G C (D (p a))) :
    ∃ E, Regular F s E ∧ (E 0).1 ∈ C := by
  let z := fun t => D (p t)
  have hz : CAt ∞ z a := cm hp hd.smooth
  have hg := sm spot.1
  have hgap : CAt ∞ (fun t => gap G (z t) 0) a := gap_sm hg hz .const
  have ev : ∀ᶠ b in 𝓝 ((0 : Pair), a), Spot S G C (z b.2) ∧ CAt ∞ p b.2 ∧
      Beam F s (p b.2) D ∧ Wind.Safe S.par b.1 (gap G (z b.2) 0) := by
    have e : ∀ᶠ t in 𝓝 a, Spot S G C (z t) ∧ CAt ∞ p t ∧ Beam F s (p t) D := by
      have q : CAt ∞ (fun t => req (z t) 0) a := req_sm hz .const
      have o : CAt ∞ (fun t => outer G (z t) 0) a := outer_sm hg hz .const
      filter_upwards [(tends q).eventually spot.1.eventually,
        (tends o.fst).eventually (hc.mem_nhds spot.2),
        hp.eventually, (tends hp).eventually hd.eventually] with _ pass mem hp hd
      exact ⟨⟨pass, mem⟩, hp, hd⟩
    filter_upwards [continuousAt_snd.eventually e,
      (hs.par_pos.safe_zero _).eventually tendsto_const_nhds continuousAt_fst
        ((tends hgap).comp continuousAt_snd)] with _ e safe
    exact ⟨e.1, e.2.1, e.2.2, safe⟩
  have h := ho.wind hgap.contDiffAt hs.par_pos ev
  obtain ⟨n, ⟨t, ⟨spot, hp, hd, safe⟩, e, hne⟩, hn⟩ := (h.and (eventually_gt_atTop 0)).exists
  let r := fun y => mismatch S G (Wind.mesh n) 0 (D y)
  have hr : CAt ∞ r (p t) :=
    mismatch_sm (sm spot.1) hd.smooth .const .const safe
  have hv : fderiv ℝ r (p t) (fderiv ℝ p t 1) ≠ 0 := by
    rw [← (move (dx hp 1) (cdif hr)).eq]
    exact hne
  obtain ⟨E, hE, h⟩ := fill hs hd spot.1 (Wind.isMesh_mesh hn) safe (sub_eq_zero.mpr e) hv
  exact ⟨E, hE, by rw [h]; exact spot.2⟩

variable {B : Loss.Hol.Dock}

/-- Regular crossings in any cone (centers in oriented coordinates). -/
theorem regular (hs : S.Good) (hb : S.Collinear B) (F : J.Fountain S σs)
    (s : Side) (hc : IsCone C) :
    ∃ E, Regular F s E ∧ (E 0).1 ∈ C := by
  obtain ⟨_, ⟨f, hf, -⟩, -⟩ := hb.rich.unbounded 0
  obtain ⟨G, g⟩ := hb.reads f hf
  have h := spot g.passes.passes g.fix.self_of_nhds hc s
  obtain ⟨w, hw, ε, hε, he⟩ := sector h
  obtain ⟨_, D, hd, -, hlt, m, h0, a, p, rfl, hp, ho⟩ := F.cone s
    (fun y => ‖y‖ < ε → ∀ z : Port 2, z.1 = y → z.2.1 = 0 → Spot S (G 0) C (turn s z))
    hw he hε
  exact odd hs hc.1 hp (beam hd) (ho.congr (.of_forall fun _ => (turn_binding ..).symm))
    (m hlt _ rfl h0)

/-! ## Rank at an open link -/

private def endArc (D : Pair → Port 2) (t : ℝ) : Pair := (D (0, t)).1

private theorem tangent {D : Pair → Port 2} (hd : Regular F .past D) :
    deriv (endArc D) 0 ≠ 0 := by
  intro h
  let d := fderiv ℝ D 0
  have hz : (d Pair.e₂).1 = 0 := by
    have dv : Dx 0 1 (endArc D) (d Pair.e₂).1 :=
      (move ((Dx.const 0 1 (0 : ℝ)).prodMk (Dx.id 0 1)) (cdif hd.smooth)).fst
    exact dv.hasDerivAt.deriv.symm.trans h
  have db (v) : (d v).2.1 = v.1 :=
    deq (dx hd.smooth v).snd.fst (Dx.id _ v).fst (.of_forall hd.binding)
  have emit : F.Emit .past 0 D := hd.beam
  have he : portForm 2 (d Pair.e₁) (d Pair.e₂) = 0 := F.lag emit _ _
  rw [portForm, Symp.prodForm_apply, hz, map_zero, zero_add, Symp.canon_apply, db, db] at he
  have he' : (d Pair.e₂).2.2 = 0 := by simpa using he
  have dne : d Pair.e₂ = 0 := Prod.ext hz (Prod.ext (db _) he')
  have ez := F.inj emit (dne.trans (map_zero d).symm)
  exact one_ne_zero (congrArg Prod.snd ez)

/-- Running forward through two passages with middle binding varied
moves the final center transversally to an arc. Then the outer center
pulled back from the arc (parameters middle binding and arc parameter)
has full rank. -/
private theorem transversality {arc : ℝ → Pair} {f : Pair × ℝ → Pair} {g : Pair → Pair}
    (ha : DifferentiableAt ℝ arc 0)
    (hf : DifferentiableAt ℝ f (g 0, 0))
    (hg : DifferentiableAt ℝ g 0)
    (he : ∀ᶠ y in 𝓝 0, f (g y, y.1) = arc y.2)
    (ht : Pair.area (deriv arc 0) (deriv (fun r => f (g 0, r)) 0) ≠ 0) :
    (fderiv ℝ g 0).IsInvertible := by
  let A := deriv arc 0
  let L := fderiv ℝ f (g 0, 0)
  let V := L (0, 1)
  have hv : Pair.area A V ≠ 0 := by
    rw [(move ((Dx.const _ _ (g 0)).prodMk (Dx.id 0 (1 : ℝ))) hf).hasDerivAt.deriv] at ht
    exact ht
  refine i_ker fun v h => ?_
  have e : L (0, v.1) = v.2 • A :=
    deq (move (((Dx.fderiv hg v).congr h).prodMk (Dx.id _ _).fst) hf)
      (chain (Dx.id _ _).snd (Dx.of_hasDerivAt ha.hasDerivAt _)) he
  have ve : v.1 • V = v.2 • A := by
    rw [← e]
    unfold V
    rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  have az : A ≠ 0 := fun h => hv (by rw [h, map_zero]; rfl)
  have z : v.1 • Pair.area A V = 0 := by
    rw [← map_smul, ve, map_smul, Pair.area_self, smul_zero]
  have z₁ := (smul_eq_zero.mp z).resolve_right hv
  rw [z₁, zero_smul] at ve
  exact Prod.ext z₁ ((smul_eq_zero.mp ve.symm).resolve_right az)

private theorem pull {Z : Pair → Port 2} {r : Pair → ℝ} {P : ℝ → Cross 2} {x : Pair}
    (hz : CAt ∞ Z 0) (hr : CAt ∞ r 0)
    (hp : S.SpinPass P (𝓝 (0, x, 0)))
    (he : (P 0 (x, 0)).1 = (Z 0).1)
    (hb : (Z 0).2.1 = 0)
    (hr0 : r 0 = 0) :
    ∃ G : ℝ → Cross 2,
      S.SpinPass G (𝓝 (0, req (Z 0) (r 0))) ∧
      CAt ∞ (fun y => outer (G 0) (Z y) (r y)) 0 ∧
      (outer (G 0) (Z 0) (r 0)).1 = x ∧
      ∀ᶠ y in 𝓝 0,
        (P 0 ((outer (G 0) (Z y) (r y)).1, r y, (Z y).2.1)).1 = (Z y).1 := by
  let a := (x, r 0, (Z 0).2.1)
  have a0 : a = (x, 0) := by unfold a; rw [hb, hr0]; rfl
  rw [← a0] at hp he
  have e : req (Z 0) (r 0) = (P 0).back a := req_eq he
  obtain ⟨G, hg, h₁, h₂⟩ := hp.reverse
  have g : S.SpinPass G (𝓝 (0, req (Z 0) (r 0))) := by rw [e]; exact hg
  refine ⟨G, g, outer_sm (sm g.passes) hz hr, outer_eq he h₁.self_of_nhds, ?_⟩
  have t := (tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds (tends' (req_sm hz hr) e)
  exact (t.eventually h₂).mono fun _ h => run_center h

/-- Ready-made open link, given by the *reverse* passage `G`, and collapse
germ at its inner end. -/
structure Ready (F : J.Fountain S σs) (D : Pair → Port 2) (G : ℝ → Cross 2) : Prop where
  regular : Regular F .past D
  passes : S.SpinPass G (𝓝 (0, req (D 0) 0))
  rank : (fderiv ℝ (fun y => (outer (G 0) (D y) 0).1) 0).IsInvertible

private theorem persist {D : Pair → Port 2} {G : ℝ → Cross 2} {U : Pair × Pair → Port 2}
    (hg : S.SpinPass G (𝓝 (0, req (D 0) 0)))
    (hc : C ∈ 𝓝 (outer (G 0) (D 0) 0).1)
    (hi : (fderiv ℝ (fun y => (outer (G 0) (D y) 0).1) 0).IsInvertible)
    (hu : CAt ∞ U (0, 0)) (he : ∀ᶠ y in 𝓝 0, U (0, y) = D y)
    (hr : ∀ᶠ η in 𝓝 0, Wind.IsMesh η → Regular F .past (fun y => U (η, y))) :
    ∃ D, Ready F D G ∧ (outer (G 0) (D 0) 0).1 ∈ C := by
  let f (η y : Pair) : Pair := (outer (G 0) (U (η, y)) 0).1
  rw [← he.self_of_nhds] at hg hc
  have hf : CAt ∞ (Function.uncurry f) (0, 0) :=
    (outer_sm (sm hg.passes) hu .const).fst
  have hi' : ∀ᶠ η in 𝓝 0, (fderiv ℝ (f η) 0).IsInvertible := by
    have e : f 0 =ᶠ[𝓝 0] fun y => (outer (G 0) (D y) 0).1 :=
      he.mono fun _ h => by unfold f; rw [h]
    rw [← e.fderiv_eq] at hi
    have h := ContDiffAt.fderiv (m := 0) (g := fun _ => 0) (x₀ := 0)
      hf.contDiffAt contDiffAt_const (by decide)
    exact h.continuousAt (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  have hq : CAt ∞ (fun y => ((0 : ℝ), req (U y) 0)) (0, 0) :=
    CAt.const.prodMk (req_sm hu .const)
  have h : ∀ᶠ η in 𝓝 0, Wind.IsMesh η → Ready F (fun y => U (η, y)) G ∧ f η 0 ∈ C := by
    have t := (tendsto_id (x := 𝓝 (0 : Pair))).prodMk_nhds (tendsto_const_nhds (x := (0 : Pair)))
    filter_upwards [hr, hi', t.eventually ((tends hq).eventually hg.eventually),
      t.eventually ((tends hf).eventually hc)] with _ hr hi hp hc hm
    exact ⟨⟨hr hm, hp, hi⟩, hc⟩
  obtain ⟨n, h, hn⟩ := ((Wind.tendsto_mesh.eventually h).and (eventually_gt_atTop 0)).exists
  exact ⟨_, h (Wind.isMesh_mesh hn)⟩

theorem ready (hs : S.Good) (hb : S.Collinear B) (ctrl : Control S)
    (F : J.Fountain S σs) (hc : IsCone C) :
    ∃ D G, Ready F D G ∧ (outer (G 0) (D 0) 0).1 ∈ C := by
  obtain ⟨C', hc', dial⟩ := ctrl.dial C hc
  obtain ⟨E, hE, mem⟩ := regular hs hb F .past hc'
  obtain ⟨P, Q, x, hx, hp, hq, e, vel⟩ := dial _ mem _ (tangent hE)
  -- Pull through Q then P, keeping both links open initially.
  let Z (y : Pair) := E (0, y.2)
  have bz (y) : (Z y).2.1 = 0 := hE.binding _
  have hz : CAt ∞ Z 0 := cm (CAt.const.prodMk cAt_snd) hE.smooth
  obtain ⟨H, hh, hd, outH, eH⟩ := pull hz cAt_fst hq e (bz 0) rfl
  let D (y : Pair) := outer (H 0) (Z y) y.1
  change CAt ∞ D 0 at hd
  obtain ⟨G, hg, hu, outG, eG⟩ := pull hd (CAt.const (c := 0)) hp outH.symm rfl rfl

  let g (y : Pair) := (outer (G 0) (D y) 0).1
  let f (w : Pair × ℝ) := ((P 0).product (Q 0) (w.1, 0) w.2).1
  have e : ∀ᶠ y in 𝓝 0, f (g y, y.1) = endArc E y.2 := by
    filter_upwards [eG, eH] with y ep eq
    change (P 0 (g y, 0, y.1)).1 = (D y).1 at ep
    change (Q 0 ((P 0 (g y, 0, y.1)).1, y.1, 0)).1 = _
    rw [ep]
    rw [bz] at eq
    exact eq

  have hi : (fderiv ℝ g 0).IsInvertible := by
    have ha : CAt ∞ (endArc E) 0 :=
      (cm (CAt.const.prodMk (CAt.id (x := (0 : ℝ)))) hE.smooth).fst
    have h₁ : CAt ∞ (fun w : Pair × ℝ => P 0 (w.1, 0, w.2)) (x, 0) :=
      cm (cAt_fst.prodMk (CAt.const.prodMk cAt_snd)) (sm hp.passes)
    have h₂ : CAt ∞ f (x, 0) :=
      (cm (h₁.fst.prodMk (cAt_snd.prodMk .const)) (sm hq.passes)).fst
    change g 0 = x at outG
    refine transversality (cdif ha) ?_ (cdif hu.fst) e ?_
    · rw [outG]; exact cdif h₂
    · rw [outG]; exact vel

  -- Fill Q's link, retaining rank.
  obtain ⟨U, hU, h0, hr⟩ := fill_limit hs hE hh.passes
  obtain ⟨D, h⟩ := persist (D := D) hg (hc.1.mem_nhds (by rwa [outG])) hi hU h0 hr
  exact ⟨D, G, h⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.R.Relay
