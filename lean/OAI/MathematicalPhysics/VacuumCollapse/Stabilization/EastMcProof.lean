module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Mc
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBPrep
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.RecordApprox
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.CureAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.IVEastRebaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Device
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastMooring
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.MarkerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.DualDark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Ex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Tools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareSafety
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Starting point and bridges for Mc

This provides the east gauge, marker and transfer rules on the surgery
neighborhood. The gauge is not imported unchanged from elsewhere in the
construction. At the successful point, capture chamber fields in our
canonical chart, construct the equipment, smooth the prototype and use
matching with the other clock to get an identity packet. Choose a border
adapted to that packet.

At any common packet and primed border, the two comparison matrices are
continuous along returns compatible with the high norm topologies. By
openness of the mooring predicate and persistence of the frame and trim,
this gives left-right equivalence of linear obstructions at all nearby
points, and hence rank transfer.
-/

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

/-! ## Spectral/periodic ties -/

section

open Filter
open scoped Topology

/-- Rank transfer on a curve. A continuous-equivalence formula suffices;
we do not have to differentiate any spectral data. -/
theorem Trim.rank_transfer
    {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    {A M T B : ℝ → E} (hA : A 0 = 0) (hM : M 0 = 1)
    (hT : ContinuousAt T 0) (u : IsUnit (T 0))
    (hB : ContinuousAt B 0)
    (rel : ∀ᶠ t in 𝓝 0, (1 - M t) * B t = T t * A t ∧ IsUnit (B t))
    (x : E) (ha : HasDerivAt A (-(Ring.inverse (T 0) * x * B 0)) 0) :
    HasDerivAt M x 0 := by
  have v := rel.self_of_nhds.2
  have c : ContinuousAt Ring.inverse (B 0) :=
    NormedRing.inverse_continuousAt v.unit
  have h := ((hT.continuousWithinAt.tendsto.mul
    (hasDerivAt_iff_tendsto_slope.mp ha)).mul
      (c.comp hB).continuousWithinAt.tendsto).neg
  simp only [Function.comp_apply] at h
  rw [mul_neg, neg_mul, neg_neg, ← mul_assoc, ← mul_assoc,
    Ring.mul_inverse_cancel _ u, one_mul, mul_assoc, Ring.mul_inverse_cancel _ v,
    mul_one] at h
  refine hasDerivAt_iff_tendsto_slope.mpr (h.congr' ?_)
  filter_upwards [rel.filter_mono nhdsWithin_le_nhds] with t ht
  simp only [slope_def_module, hA, hM, sub_zero]
  rw [mul_smul_comm, ← ht.1, smul_mul_assoc, mul_assoc,
    Ring.mul_inverse_cancel _ ht.2, mul_one, ← smul_neg, neg_sub]

end

section
namespace Trim
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization SmoothBranching.Ultra Stabilization.Branching.Ultra Filter
open scoped Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "H" => Phase (Ten ℝ)

variable {d γ k : ℕ} {t : Trim d} {P β : ℝ} {h : Cell} {R : H →ₗ[ℝ] V d}
variable [Return.API] [API]
variable (hp : Square.Packet γ P β h k R) (ht : t.Primed γ P h k)
  {v : Hy Cell}

local notation "r" => h.ret γ P β

variable (hz : (h.ret γ P β).Limit (k-20) (v.ret γ P β))

-- For the finite-dimensional transition matrices, work pointwise.

omit [Return.API] [API] in
lemma pointwise {F : Hy (V d →L[ℝ] V d)} {f : V d →L[ℝ] V d}
    (h : ∀ x, Near (𝓝 (f x)) (F x)) : Near (𝓝 f) F := by
  let b := Pi.basisFun ℝ (Fin d)
  let e : (Fin d → V d) ≃L[ℝ] (V d →L[ℝ] V d) :=
    ((b.constr ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  exact e.symm.toHomeomorph.isInducing.tendsto_nhds_iff.mpr
    (tendsto_pi_nhds.mpr fun i => h (b i))

include hp hz

omit [API] in
lemma get_limit {a : H} {b : Hy H} (ha : ((r).X 32).mem a)
    (hb : b - a ≺₀g[(r).X 32] 1) :
    Near (𝓝 ((r).get R a)) ((v.ret γ P β).get R b) := by
  have lo : 32 ≤ (k : ℝ) - 20 := by
    have : (500100 : ℝ) ≤ k := by exact_mod_cast hp.firm.level
    linarith
  have f := (hp.frozen.spectral.atGap hp.gap).frame_nearby hp.reads hz
  have fixed : Near (𝓝 ((r).get R a)) ((v.ret γ P β).get R a) := by
    simpa only [near_nhds_iff, dist_eq_norm] using f.get ha
  have z : Near (𝓝 0) ((v.ret γ P β).get R (b - a)) := by
    obtain ⟨C,hC⟩ := f.bound le_rfl hp.frozen.toBase.high (.inl lo)
    have g : (v.ret γ P β).get R ≲g[((r).X 32).op Gauge.ofNorm] C := by
      apply GBound.of_ball
      exact (hC.and hz.shop).mono fun ⟨i,e⟩ => by
        change v.shop = h.shop at e
        simpa only [Return.X, e] using i.get
    rw [near_nhds_iff]
    simp only [dist_zero_right]
    rw [← little_one_iff, ← Budget.little_base]
    exact gbound_ofNorm_iff.mp ((g.apply_right hb).trans_base (Bound.const _))
  simpa only [zero_add, map_sub, sub_add_cancel] using z.add fixed

include ht

theorem aim_limit [LabelAPI] [RunAPI] [RegAPI] :
    Near (𝓝 (t.aim γ P β h R)) (t.aim γ P β v R) := by
  apply pointwise
  intro x
  have ff {s : ℝ} (hs : s ≤ (40 : ℕ)) : ((r).Y s).mem (t.emit x) :=
    Shop.force_mem_mono ((emit40 ht x).force (by decide) hs) (subset_univ _)
  have lo : 32 ≤ (k : ℝ) - 20 := by
    have : (500100 : ℝ) ≤ k := by exact_mod_cast hp.firm.level
    linarith
  have g := hp.frozen.toBase
  exact get_limit hp hz (g.kick_mem (by norm_num) g.high (ff (by norm_num)))
    ((g.dynamics.nearby hz).kick le_rfl g.high (.inl lo) (ff (by norm_num)))

theorem data_limit [RegAPI] [Micro.ParaPhysAPI] (hv : HubNear γ P h k v) :
    Near (𝓝 (t.data γ P β h R)) (t.data γ P β v R) := by
  apply pointwise
  intro x
  have tu := (ht.uses.one x).tube.of_le (show 40 ≤ k-100 from
    Nat.le_sub_of_add_le (le_trans (by decide) ht.firm.level))
  have mem : ((r).X 32).mem ((t.Y γ P h x).pair 0) := by
    obtain ⟨_, w : WaveBall ..⟩ := tu.wave (s := 32) (by decide) (by norm_num)
    have f := ht.firm.torus.fits .univ (tu.wave (by decide) (by norm_num))
      (fun s _ => tu.safe s)
    exact ⟨_, f 0 (mem_univ _), w.pair _ (mem_univ _)⟩
  rw [data_apply ht]
  apply (get_limit hp hz mem (ht.uses.Y_limit hv x)).congr
  exact (ht.uses.near hv).mono fun p => (data_apply p _).symm

end Trim
end

section
namespace East.Mc
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha Stabilization SmoothBranching.Ultra Stabilization.Branching.Ultra Filter SmoothBranching.Cyl Stabilization.Branching.Cyl SmoothBranching.Stab Stabilization.Branching.Stab
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

lemma count_around {E : Type} [AddCommGroup E] [Module ℝ E]
    {q : Gauge E} (h : q.Valid) {x} (hx : q.mem x) :
    IsCountablyGenerated (q.around x) := by
  let y : h.Space := ⟨x,hx⟩
  have e : (𝓝 y).map Gauge.Valid.Space.val = q.around x :=
    h.map_nhds_space _
  rw [← e]
  infer_instance

lemma line {E : Type} [AddCommGroup E] [Module ℝ E]
    {q : Gauge E} (h : q.Valid) (x) {v} (hv : q.mem v) :
    Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (q.around x) := by
  obtain ⟨C,hC⟩ := hv
  apply Gauge.tendsto_around_iff.mpr
  intro ε hε
  have e : Tendsto (fun t : ℝ => ‖t‖ * C) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_id.norm.mul_const C (x := 𝓝 (0 : ℝ))
  filter_upwards [e.eventually (Iio_mem_nhds hε)] with t ht
  rw [add_sub_cancel_left]
  exact h.mono (h.smul t hC) ht.le

variable {d : ℕ} (c : Config d) (t : Trim d) (θ : Turf) (p n : ℕ)

abbrev aim (g : Fabric) := t.aim c.γ (shift p) c.β (c.cell (shift p) (geP g)) c.R
abbrev data (g : Fabric) := t.data c.γ (shift p) c.β (c.cell (shift p) (geP g)) c.R

/-- Data for passing between spectral and periodic defect. -/
structure Knot (g : Fabric) : Prop where
  live : c.Live θ (shift p) (geP g)
  primed : t.Primed c.γ (shift p) (c.cell (shift p) (geP g)) 600000
  moored : t.Moored c.γ (shift p) c.β (c.cell (shift p) (geP g)) c.R

variable {c t θ p n}

namespace Knot

variable {g : Fabric} (h : Knot c t θ p g)

include h

theorem neutral [BaseAPI] [Trim.API] [Square.API] :
    A c t p g = 0 ↔ M c p g = 1 :=
  Trim.zero_iff h.live.frame.packet h.primed h.moored

variable [BaseAPI] [Trim.API] [MarkerAPI]
variable [Return.API] [LabelAPI] [RunAPI] [Ground.RegAPI] [Micro.ParaPhysAPI]

lemma limit (hm : (Cyc.gauge p n).mem g) (low : 700000 ≤ n)
    {v : Hy Fabric} (hv : Near ((Cyc.gauge p n).around g) v) :
    Ev (Knot c t θ p v) ∧
    Near (𝓝 (aim c t p g)) (aim c t p v) ∧
    Near (𝓝 (data c t p g)) (data c t p v) := by
  have hg : IsCd n g := CdBall.isCd hm.choose_spec.2
  have cd : (cdGauge n).Tendsto @v uf g :=
    fun _ h => (Gauge.tendsto_around_iff.mp hv _ h).mono fun _ a => a.2
  have tc := tendsCOn_back (WithTop.coe_le_coe.mpr le_top) (of_cdGauge_tendsto hg cd) .f
  have lo : (600100 : ℕ∞ω) ≤ n := by
    exact_mod_cast (show 600100 ≤ n from le_trans (by decide) low)
  have e := (tc.of_le lo).mono (subset_univ eastWindow)

  have close := h.live.sound.close (k := 600000) (by decide) e
  have frame := h.live.frame
  have hub := frame.toBase.hubNear close
  have r := frame.toBase.limit close c.β (r := (600000 : ℕ) - (20 : ℝ))
    (by norm_num [Machine.threshold]) (sub_add_cancel _ _).le
  have a := Trim.aim_limit frame.packet h.primed r
  have dlim := Trim.data_limit frame.packet h.primed r hub
  refine ⟨?_,a,dlim⟩
  filter_upwards [(h.live.persists e).1, h.primed.uses.near hub,
    a.ev (Units.isOpen.mem_nhds h.moored.1),
    dlim.ev (Units.isOpen.mem_nhds h.moored.2)] with _ live primed u w
  exact ⟨live,primed,u,w⟩

variable (hm : (Cyc.gauge p n).mem g) (low : 700000 ≤ n)
include hm low

theorem persists :
    ∀ᶠ v in (Cyc.gauge p n).around g, Knot c t θ p v := by
  have := count_around (Cyc.valid ..) hm
  exact eventually_iff_near.mpr fun _ hv => (h.limit hm low hv).1

variable [Square.API]

lemma along (u : ℝ → Fabric) (e : u 0 = g)
    (hu : Tendsto u (𝓝 0) ((Cyc.gauge p n).around g))
    (hz : A c t p g = 0) (x)
    (ha : HasDerivAt (fun s => A c t p (u s))
      (-(Ring.inverse (aim c t p g) * x * data c t p g)) 0) :
    HasDerivAt (fun s => M c p (u s)) x 0 := by
  subst g
  apply Trim.rank_transfer (A := fun s => A c t p (u s))
    (T := fun s => aim c t p (u s)) (B := fun s => data c t p (u s))
    hz (h.neutral.mp hz) _ h.moored.1 _ _ _ ha
  · exact tendsto_iff_near.mpr fun _ hs => (h.limit hm low (hs.map hu)).2.1
  · exact tendsto_iff_near.mpr fun _ hs => (h.limit hm low (hs.map hu)).2.2
  · exact (hu.eventually (h.persists hm low)).mono fun _ i =>
      ⟨Trim.action_tie i.live.frame.packet i.primed, i.moored.2⟩

/-- The ties hold given identification of successes by the spectral marker. -/
theorem bridge
    (id : Cyl.Base g → Render.Vac 2 g →
      ∀ w : West.Witness d, w.Perfect θ (shift p) (PRS.face true g) → M c p g = 1) :
    Bridge c t θ p n g where
  live := h.live
  success base vac _ hw := h.neutral.mpr (id base vac _ hw)
  mat := h.neutral.mp
  armed hz _ := Trim.armed h.live.frame.packet h.primed h.moored h.live.negative.le hz
  transfer hz x := by
    refine ⟨-(Ring.inverse (aim c t p g) * x * data c t p g), ?_⟩
    intro v hv
    exact h.along hm low _ (by simp) (line (Cyc.valid ..) _ hv) hz x

end Knot
end East.Mc
end

/-! ## Starting point and matching -/

section
namespace East.Mc
open scoped SmoothBranching.Ultra.UPar
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Cyl Stabilization.Branching.Cyl SmoothBranching.Stab Stabilization.Branching.Stab Stabilization.Branching.Cal Filter
open scoped Topology ContDiff ENat Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

variable {p k : ℕ} {g : Fabric}

/-- Supply the other chamber for the vacuum test and preparation. -/
lemma west [CureAPI] (hp : 0 < p) (echo : Echo p g) (base : Cyl.Base g)
    (cd : IsCd k g) (vac : Render.Vac 2 g)
    {m : ℕ} (lo : 2 ≤ m) (hi : m + 1 + 20 ≤ k)
    {v : U} (pv : Profile m v) (eq : EqOn (Ha.met v) (geP g) (sp ⁻¹' core)) :
    ∃ u : U, Profile m u ∧ Function.Periodic u (shift p) ∧
      Mantle 0.196 g u v ∧ VacPair 0.196 u v := by
  have hr : (0.196 : ℝ) ∈ Icc 0.193 0.202 := ⟨by norm_num, by norm_num⟩
  obtain ⟨u,_,ma,c⟩ := CureAPI.make hr hp hi base echo cd
  have cd' := (Iso_class c.iso_i.choose_spec isOpen_univ).contDiffOn
  have pu : Profile m u :=
    ⟨contDiffOn_univ.mp cd', fun t => c.per_i t (mem_univ _)⟩
  have mantle : Mantle 0.196 g u v := ⟨ma.i, fun _ hz => (eq hz).symm⟩

  have lo' : (2 : ℕ∞) ≤ m := by exact_mod_cast lo
  refine ⟨u,pu,c.time_i,mantle,?_⟩
  exact (CureAPI.vac_iff hr mantle base (cd.of_le (by exact_mod_cast (show 2 ≤ k by omega)))
    (pu.of_le lo').cd (pv.of_le lo').cd).mp (Render.Cap.of_full vac (by norm_num))

lemma agrees [Bank.LoadAPI] {c : Spec} (h : c.Clear (shift p) (geP g)) (echo : Echo p g) :
    EqOn (Ha.met (c.u (shift p) (geP g))) (geP g) (sp ⁻¹' core) :=
  eastWindow_eq ▸ h.agrees (echo.back .f) fun _ _ => back_symm .f _ _

variable {d : ℕ} {θ : Turf}

lemma core_to_ki : core ⊆ ki :=
  fun _ hx => ((le_radF_iff (a := 0.123) (by norm_num) (by norm_num)).mp hx.1).trans
    (by norm_num [rflip])

lemma matching [Bank.LoadAPI] [CureAPI] (hp : 0 < p)
    (echo : Echo p g) (base : Cyl.Base g) (cd : IsCd k g) (vac : Render.Vac 2 g) (low : 23 ≤ k)
    {w : West.Witness d} (hw : w.Perfect θ (shift p) (PRS.face true g))
    {c : Spec} (clear : c.Clear (shift p) (geP g))
    (h : Stable θ c.γ (shift p) 600000 (c.setup (shift p) (geP g)) (c.u (shift p) (geP g))) :
    Reflection.Match θ (shift p) w.u c.γ (c.setup (shift p) (geP g)) (c.u (shift p) (geP g)) := by
  have eq := agrees clear echo
  obtain ⟨_,_,_,_,v⟩ := west hp echo base cd vac le_rfl low
    (h.hall.profile.of_le (by norm_num)) eq

  refine ⟨h,c.C ..,fun _ hz => v.e _ hz,fun z hz => ?_⟩
  rw [eq hz, geP_mirror g, revMet,
    hw.same (revT z) (by rw [sp_revT]; exact core_to_ki hz)]
  rfl

/-- Neutrality does not depend on the chosen reading coordinates. -/
lemma switch {r : Return SymIx} {s : ℝ} {R R' : Reader d}
    (f : r.FrameFacts s R) (f' : r.FrameFacts s R')
    (neutral : ∀ x, r.action R' x = x) : r.action R = 1 := by
  ext x : 1
  change r.action R x = x
  rw [← f.auto]
  apply f.frames.injective
  change (r.frame R).emb ((r.frame R).action x) = _
  rw [f.frames.action]
  -- The embedded vector lies also in the other range.
  have mem : (r.frame R).emb x ∈ LinearMap.range (r.frame R').emb := by
    rw [f'.frames.range_emb, ← f.frames.range_emb]
    exact ⟨_,rfl⟩
  obtain ⟨y,ey⟩ := mem
  rw [← ey, ← f'.frames.action]
  exact congrArg _ ((f'.auto y).trans (neutral y))

/-- Reflection identifies successful inputs by neutrality of the return. -/
lemma success [Bank.LoadAPI] [CureAPI] [Reflection.BridgeAPI] [BaseAPI] [Return.API]
    (hp : 0 < p) (hm : (Cyc.gauge p k).mem g) (low : 700000 ≤ k)
    {c : Config d} (h : c.Live θ (shift p) (geP g)) (e : c.β = West.cut - 2)
    (base : Cyl.Base g) (vac : Render.Vac 2 g)
    (w : West.Witness d) (hw : w.Perfect θ (shift p) (PRS.face true g)) :
    M c p g = 1 := by
  obtain ⟨_,echo,ball : CdBall ..⟩ := hm
  obtain ⟨R,f,neutral⟩ := Reflection.BridgeAPI.transfer hw (matching hp echo base ball.isCd vac
    (le_trans (by decide) low) hw h.clear h.frame.toStable)
  rw [← e] at f neutral
  exact switch h.frame.facts f.facts neutral

lemma big (h : θ.Valid) : 1000000000 ≤ θ.S := by upar at h.tower

abbrev level (θ : Turf) := 7 * θ.S / 10 + 200

lemma big' (h : θ.Valid) : 600000 ≤ 7 * θ.S / 10 := by have := big h; omega

/-- It suffices to build this station, before introducing spectral coordinates. -/
structure Seed (φ : Farm) (s : Shell) (c : Spec) : Prop where
  sound : c.Sound s.P
  clear : c.Clear s.P (geP s.g)
  stable : Stable φ.θ c.γ s.P (level φ.θ) (c.setup s.P (geP s.g)) (c.u s.P (geP s.g))
  inside : Inside s c.prototype

lemma chooseTrim [Trim.API] [Machine.ColumnAPI] [Return.API] [Square.API] [BaseAPI] [FacingAPI]
    {γ : ℕ} {P β : ℝ} {s : Setup} {v : U} {R : Reader d}
    (h : Frame θ γ P (level θ) s v β R)
    (hb : β ≤ 0) (ha : (ret γ P β s v).action R = 1) :
    ∃ t : Trim d, t.Backed γ P (cell s v) (7 * θ.S / 10) opp ∧
      t.Moored γ P β (cell s v) R := by
  have lo := big' h.valid
  have h' := h.mono lo (Nat.le_add_right ..)
  obtain ⟨t,ht,moored,_⟩ := Trim.exists_aligned h.packet hb ha
    (le_trans (by decide) lo) le_rfl
    (h'.toBase.frozen (by norm_num)
      (by have : (600000 : ℝ) ≤ (7 * θ.S / 10 : ℕ) := by exact_mod_cast lo
          unfold Machine.threshold; linarith)
      (sub_add_cancel _ _).le)

  exact ⟨t,⟨ht,facing,h'.dual_frozen (by norm_num)⟩,moored⟩

lemma vacuum [SiteCore] [SiteBridge] {φ : Farm} {s : Shell}
    (h : Heart φ 0.196 s) : Render.Vac 2 s.g :=
  Render.Cap.of_full h.vac (cutAll_pos _)

section

variable [SiteCore] [SiteBridge] [Bank.LoadAPI] [CureAPI] [Reflection.BridgeAPI]
  [BaseAPI] [Return.API] [Trim.API] [Square.API] [MarkerAPI] [FacingAPI]
  [LabelAPI] [RunAPI] [RegAPI] [Micro.ParaPhysAPI] [Machine.ColumnAPI]
  [Pigment.Ex.API] [Reflection.DarkAPI]

/-- Complete the gauge and define the border. Transfer the illumination
using the matching supplied by reflection. Then propagate the tie and
the identification of success, obtaining all bridges on a neighborhood. -/
theorem Seed.opening {φ : Farm} {s : Shell} {z : Spec} (seed : Seed φ s z)
    (h : Heart φ 0.196 s) (hc : IsCd (90 * φ.θ.S / 100 : ℕ) s.g)
    {b : West.Beam d} (hb : b.Valid φ.θ s.P s.rev.g)
    (hl : b.Lights φ s.rev s.P) :
    ∃ c : Config d, ∃ t o, SetPre c t o φ s := by
  have low := big' seed.stable.valid
  have hh := h.header
  have m := matching hh.p_pos hh.echo hh.base hc (vacuum h) (by omega)
    hb.toPerfect seed.clear (seed.stable.mono le_rfl (low.trans (Nat.le_add_right ..)))
  obtain ⟨R,f,ha⟩ := Reflection.BridgeAPI.transfer hb.toPerfect m
  let c : Config d := ⟨z,West.cut - 2,R⟩
  have live : c.Live φ.θ s.P (geP s.g) :=
    ⟨seed.sound,seed.clear,f,by norm_num [c, West.cut]⟩
  have neutral : M c s.p s.g = 1 := ContinuousLinearMap.ext ha
  obtain ⟨t,back,moored⟩ := chooseTrim
    ⟨seed.stable,f.rate,f.gap,f.reads⟩ live.negative.le neutral

  have bk (j) (lo : 600000 ≤ j) (hi : j ≤ 7 * φ.θ.S / 10) :
      t.Backed c.γ s.P (c.cell s.P (geP s.g)) j opp :=
    back.tests.of_le (le_trans (by decide) lo) hi
  have knot : Knot c t φ.θ s.p s.g := ⟨live,(bk _ le_rfl low).toPrimed,moored⟩
  have zero := knot.neutral.mpr neutral
  refine ⟨c,t,opp,live,seed.inside,bk,zero,?_,?_⟩
  · obtain ⟨_,support,lace⟩ := Reflection.BridgeAPI.testers hb m (bk _ le_rfl low) zero
    exact Pigment.Ex.API.transfer
      ⟨⟨_,hh⟩,agrees live.clear hh.echo⟩
      (fun _ hx => (hb.same _ hx).symm)
      lace
      (Reflection.DarkAPI.dark support hb hl h.rev.header)
      (hl.lit _ support.test)
  · intro n high mem
    filter_upwards [knot.persists mem high, (Cyc.valid ..).around_mem mem] with g near mg
    exact near.bridge mg high (success hh.p_pos mg high near.live rfl)

end

section

open SmoothBranching.Ultra Stabilization.Branching.Ultra

/-- Approximate the station prototype by recordings to get a smooth
prototype. The capture remains unchanged. Pass stability by rebasing before
and after. -/
lemma refine_station [SiteCore] [Recorder] [RecordApprox] [RebaseAPI] [BaseAPI]
    [HeaderFace] [HeaderWorld] [HeaderStrong]
    {φ : Farm} {s : Shell} (hh : Header φ 0.196 s)
    {γ : ℕ} {e : Setup} {v : U} (low : 600000 ≤ k)
    (h : Stable φ.θ γ s.P (k+1) e v)
    (gauge : ∀ t x, x ∈ core → (e.expand 0).C v t x = 0)
    (inside : Inside s e)
    {i} (cipher : Cipher i e (k+1 : ℕ) s.P) :
    ∃ a : Setup, a.RightE ⊤ s.P ∧ a.na = 0 ∧ Inside s a ∧
      Stable φ.θ γ s.P k (a.rebase v) v := by
  have st := h.rebase low gauge
  obtain ⟨_,a,_,records,ha⟩ := RecordApprox.dense cipher
  have right (n) := (ha n).east
  obtain ⟨ε,hε,safe⟩ := inside.upper hh cipher.east
  have ev : ∀ᶠ n in atTop, Stable φ.θ γ s.P k ((a n).rebase v) v := by
    apply eventually_iff_near.mpr
    intro n hn
    have ref := h.close_self
    have approx := records.approx le_rfl hn
    exact st.persist (h.rebase_close
      ⟨approx.keys, Ev.of_forall ((right _).of_le le_top), approx.wires,
       ref.profile, ref.periodic, ref.field⟩)
  obtain ⟨n,p,q⟩ := (ev.and (records.upper _ hε)).exists
  exact ⟨_,right n,(records.keys n).na.symm.trans h.no_alloc,safe _ q,p⟩

end

/-- Initialize the canonical field; the prototype is a dummy here. -/
lemma capture [Bank.LoadAPI] [ClipAPI] (hp : 0 < shift p)
    (base : Cyl.Base g) (cd : IsCd k g) (echo : Echo p g) :
    ∃ c : Spec, c.Valid ∧ c.Clear (shift p) (geP g) ∧ Profile k (c.u (shift p) (geP g)) := by
  have smooth := contDiff_back (WithTop.coe_le_coe.mpr le_top)
    (fun _ hz => (cd.contDiffAt hz).contDiffWithinAt) .f
  let f := fun t x => geP g (tx t x)
  have hc : Continuous (Function.uncurry f) :=
    smooth.continuous.comp (txCLE 3).continuous
  have per : Function.Periodic f (shift p) := by
    intro t; funext x
    simpa only [f, ← tx_add, add_zero] using echo.back .f (tx t x)
  let K := {x : V 3 | 0.123 ≤ radF x}
  have compact : IsCompact K :=
    isCompact_le_radF (by norm_num) (by norm_num)
  have slice (t x) (hx : x ∈ K) : Sliced (f t x) :=
    base.sliced_eP (by rw [sp_tx]; exact le_trans (by norm_num) hx)
  obtain ⟨_,cap,_,valid,sharp⟩ :=
    (Capture.uniform compact hp f hc.continuousOn per slice).exists
  let c : Spec := ⟨cap,default⟩
  refine ⟨c,valid,(c.clear_iff (echo.back .f)).mpr ?_,
    c.u_profile valid hp (fun _ _ => smooth.contDiffAt)⟩
  intro z hz
  simpa [f] using sharp (z 0) (sp z) hz

section
variable [SiteCore] [SiteBridge] [Bank.LoadAPI] [ClipAPI] [PrepAPI] [CureAPI]
  [BaseAPI] [RebaseAPI] [HeaderFace] [HeaderWorld] [HeaderStrong] [Recorder] [RecordApprox]

lemma seed {φ : Farm} {s : Shell} (h : Heart φ 0.196 s) (hp : 1 ≤ s.P)
    (hc : IsCd (90 * φ.θ.S / 100 : ℕ) s.g) :
    ∃ c, Seed φ s c := by
  have hh := h.header
  have valid := hh.farm.turf
  have large := big valid
  let k := level φ.θ + 1
  have lo : 10000000 ≤ k := by unfold k level; omega
  have hi : 10 * k ≤ 8 * φ.θ.S := by unfold k level; omega
  let m := k + 10000
  have mi : m + 1 + 20 ≤ 90 * φ.θ.S / 100 := by unfold m; omega

  -- Capture exactly on the chamber and fill in the other chamber.
  obtain ⟨c,cv,clear,profile⟩ := capture hh.P_pos hh.base hc hh.echo
  let v := c.u s.P (geP s.g)
  have pv : Profile m v := profile.of_le (by exact_mod_cast le_trans (by omega) mi)
  obtain ⟨u,pu,uper,mantle,vac⟩ :=
    west hh.p_pos hh.echo hh.base hc (vacuum h) (by unfold m; omega) mi pv (agrees clear hh.echo)
  have up : Profile ((k : ℕ∞) + 10000) u := by simpa [m] using pu
  have vp : Profile ((k : ℕ∞) + 10000) v := by simpa [m] using pv

  -- Auxiliary-only preparation gives exactly chamber stability.
  obtain ⟨e,hall,na,gauge,damped,zephyr,armor,inside,_,cipher⟩ :=
    (PrepAPI.prepare ∅ k lo h hp (by simp) up vp uper (c.u_periodic hh.P_pos) mantle vac).2
  have ready : Ready c.γ univ v := fun _ _ _ => cv.safe _
  have st : Stable φ.θ c.γ s.P k e v :=
    ⟨⟨valid,by omega,hi,hp,na,hall,ready,damped,zephyr⟩,armor⟩

  obtain ⟨a,right,na,inside,stable⟩ :=
    refine_station hh (by omega) st gauge inside cipher
  exact ⟨{c with prototype := a}, ⟨cv,right,na⟩,clear,stable,inside⟩

end

public theorem api
    [SiteCore] [SiteBridge] [Bank.LoadAPI] [ClipAPI] [PrepAPI] [CureAPI]
    [BaseAPI] [RebaseAPI] [HeaderFace] [HeaderWorld] [HeaderStrong] [Recorder] [RecordApprox]
    [Return.API] [MarkerAPI] [FacingAPI] [Reflection.BridgeAPI] [Trim.API] [Square.API]
    [LabelAPI] [RunAPI] [RegAPI] [Micro.ParaPhysAPI] [Machine.ColumnAPI]
    [Pigment.Ex.API] [Reflection.DarkAPI] :
    McAPI where
  start h hc _ hb hl := by
    obtain ⟨_,s⟩ := seed h hb.one hc
    exact s.opening h hc hb hl

end East.Mc
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.East.Mc.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
