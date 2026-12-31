module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Path
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes

/-!
# Comoving analysis: applying the chord estimate (implementation)

From metric data to contact estimates.

* `Chord.Profile` describes the output for a contact residual,
  including first derivatives and the axial velocity. This is a
  general result on one displacement in contact phase space:
  `Model.profile` (regular metric on the chord) and
  `Ready.profile` (perturbation, which only requires measurements
  at the endpoint). Uses the Taylor lemma in Path.
* `phaseRange`, `axisRange` for our applications. With d=depth,
  a=smaller angular exponent, Taylor sizes are
  A=d^a, B=d^(1−1.01a), C=d^(1−0.01a).
  In particular AC and B² are dominated by d times the
  required gain, and A^(N+1) is dominated by C.
  For zero ratio momentum can restrict to B=C=d.
* `Shell.View` specializes to the comoving shell input with
  auxiliary variables (spacetime for metric estimates, spacetime
  and momentum for Hamiltonian estimates). See `Opens.profile`.
* At the end we collect consequences for the axial velocity
  and comparison to data on the axis, for use in covariant
  metric and wave estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

public section

open scoped Accelerate

noncomputable section

open scoped Dominance EO Est

open Cyl Gauge Source Chord Meter Set Filter Topology

variable {E F ι κ D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Axes E ι] {M : Meter E ι} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Axes D κ]

/-- Reserve at a slice measured with unit costs. -/
theorem Meter.Pack.once [Fintype κ] {l : ℕ} {s : ℋ ℝ}
    {U : ℋ (E → D)} {f : ℋ (D → F)} (hu : M.S U 1)
    (hf : M.G.Sym (M.k+l) f (U M.x) 1 s) :
    M.Pack l U (fun _ => f) s := by
  constructor
  · intro n hn
    evt [hf.uc n hn] with h
    exact h.comp (M.x, U M.x) contDiffAt_snd
  · intro w hw
    have h := hf.pds w (show M.k + w.length ≤ _ by enat_omega)
    simp only [Pi.one_def, List.prod_map_one, mul_one] at h
    exact h.comp hu.drift.fits_one

/-- Approaches a temporal matrix (even if the input is not symmetric). -/
@[expose] def AtTemp (m : ℋ (Mat 4)) : Prop :=
  ∃ a, Cv m a ∧ Temporal a

theorem AtTemp.of_size {m : ℋ (Mat 4)} (ht : Ev (Temporal m))
    (hb : ordinary.Dom (temporalSize m) 1) : AtTemp m := by
  obtain ⟨C, h⟩ := hb
  obtain ⟨a, ha, cv⟩ := exists_cv_mem (x := m) (isCompact_temporal 3 C) (by
    evt [ht, h]
    exact ⟨ht, (le_abs_self _).trans (by simpa using h)⟩)
  exact ⟨a, cv, ha.1⟩

theorem AtTemp.poised {m : ℋ (Mat 4)} (hm : AtTemp m)
    {φ : Mat 4 → F} (h : ∀ a, Temporal a → CAt ⊤ φ a) :
    Poised φ m := by
  obtain ⟨a, cv, ht⟩ := hm
  exact ⟨a, cv, h a ht⟩

theorem Shell.Tame.atTemp {n : ℕ} {T : Shell n} {g : ℋ (X n → GField)}
    {r : ℋ (X 4)} (h : T.Tame g r) : AtTemp (g T.p r) :=
  .of_size (by evt [h.temporal] with ht; exact ht.self_of_nhds) h.bounded

/-! ## Contact under bounded variation of the metric

In non-ordinary gauges the ratio momentum can be large. Normalize by
the size of its homogeneous lift at the test point to apply smooth
calculus on a compact set. -/

variable {s r : ℋ ℝ}

namespace Meter.Duo

variable {m n : ℋ (Bool → E → Mat 4)} {p : ℋ (E → X 2)}

private def ψ (z : Mat 4 × X 3) := -Ray.ham z.1 0 z.2

open scoped EstAuto in
private theorem normalize (hp : M.S p 1) :
    ∃ (q : ℋ (E → X 3)) (a : ℋ ℝ),
      M.S q 1 ∧ M.G.Dom a 1 ∧
      (∀ m : ℋ (Mat 4), AtTemp m → Poised ψ (m, q M.x)) ∧
      ∀ [Cur] z m, contact m (p z) = a * ψ (m, q z) := by
  let v : ℋ (E → X 3) := fun z => -X.cons 1 (p z)
  have hv : M.S v 1 := by dsimp only [v, S]; est
  let a : ℋ ℝ := ‖v M.x‖
  have lower : ∀ [Cur], 1 ≤ a := by
    intro
    simpa [a, v] using norm_le_pi_norm (v M.x) 0
  let q : ℋ (E → X 3) := fun z => a⁻¹ • v z
  have unit : Ev (‖q M.x‖ = 1) := by
    evt []
    have ha := zero_lt_one.trans_le lower
    rw [norm_smul]
    change ‖a⁻¹‖ * a = 1
    simp [abs_of_pos ha, ha.ne']
  obtain ⟨w, hw, cv⟩ := exists_cv_mem (x := q M.x) (isCompact_sphere 0 1) (by simpa)
  have ne : w ≠ 0 := by intro e; simp [e] at hw
  have inv : M.G.Dom (a⁻¹) 1 := by dominance only [Ev.all lower]
  refine ⟨q, a, ?_, by unfold a; dominance only [hv.val], ?_, ?_⟩
  · simpa using (Sym.const inv).smul hv
  · rintro m ⟨m₀, cm, ht⟩
    refine ⟨(m₀, w), cm.prodMk_nhds cv, ?_⟩
    exact ((Ray.ham_reg ht ((Ray.radicand_zero_pos ht).mpr ne)).chain (x := (m₀, w))
      (f := fun u => (u.1, 0, u.2)) (by est)).neg
  · intro _ z m
    have ha := zero_lt_one.trans_le lower
    have h := Ray.ham_dil m 0 ha.le (q z)
    rw [show a • q z = v z from smul_inv_smul₀ ha.ne' _, mul_zero] at h
    change -Ray.ham m 0 (v z) = a * -Ray.ham m 0 (q z)
    rw [h, mul_neg]

theorem contactPost (hm : M.Duo s m 1) (tm : ∀ i, AtTemp (m i M.x)) (hp : M.S p 1) :
    M.Duo s (fun i z => contact (m i z) (p z)) 1 := by
  obtain ⟨q, a, hq, ha, ph, eq⟩ := normalize hp
  have post := (hm.pair (refl hq)).smooth (fun i => ph _ (tm i))
  simpa only [eq, one_mul] using (refl (Sym.const ha)).mul post

theorem contactSub (hm : M.Duo s m 1) (tm : ∀ i, AtTemp (m i M.x))
    (hn : M.Duo s n 1) (tn : ∀ i, AtTemp (n i M.x)) (hp : M.S p 1)
    (hd : M.Duo s (fun i z => m i z - n i z) r) :
    M.Duo s (fun i z => contact (m i z) (p z) - contact (n i z) (p z)) r := by
  obtain ⟨q, a, hq, ha, ph, eq⟩ := normalize hp
  have post := (hm.pair (refl hq)).smooth_sub (hn.pair (refl hq))
    (r := r) (by simpa using hd.pair (zero (F := X 3)))
    (fun i => ph _ (tm i)) (fun i => ph _ (tn i))
  simpa only [eq, mul_sub, one_mul] using (refl (Sym.const ha)).mul post

end Meter.Duo

/-! ## Residual profiles -/

theorem dilator_eq {b : Rates} (hb : b.κ ≠ 0) (x : X 3) :
    dilator b x = b.κ • (wt b * (x - focus)) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [dilator]
  | succ i => simp [dilator, αs, ← mul_assoc, mul_div_cancel₀ _ hb]

namespace Chord

/-- Slice metric. -/
abbrev Slice := X 3 → Mat 4

/-- Residual in aligned coordinates. -/
@[expose] def res (b : Rates) (m : Slice) (u : Stage) : ℝ :=
  contact (m u.1) u.2 - fiber (dilator b) u

/-- Deviation of axial velocity from dilator. -/
@[expose] def slipV (b : Rates) (m : Slice) (x : X 3) : X 3 :=
  axialV (m x) - dilator b x

variable (M) (b : Rates) (c : Config)

variable (l : ℕ) (U : ℋ (E → Stage)) (s : ℋ ℝ)
variable (m : ℋ (Bool → E → Slice))

/-- Metric measurement with spatial reserve. -/
abbrev Tests (r : ℋ ℝ) :=
  M.Both l (fun z => (U z).1) s m r

/-- Measurements at one displacement, without smallness. -/
structure Ready : Prop where
  uc : UCAt (M.k+l) U M.x
  bound : M.S U 1
  tests : Tests M l U s m 1
  temp (i : Bool) : AtTemp (m i M.x (U M.x).1)

/-- Full regular test along the chord and alignment through the mask. -/
structure Model : Prop where
  along (t : ℋ ℝ) : UnitSeg t → Ready M (c.N+2) (stop U t) s m
  axis (i : Bool) : M.S (fun z => skew c b (m i z)) 0

/-- Output on a given displacement, with one spatial derivative when
reserve permits. Axial velocity error at zero ratio already when l=0.
Sizes correspond to `Range` in Path. -/
structure Profile (R A B C : ℋ ℝ) : Prop where
  val : M.Duo s (fun i z => res b (m i z) (U z)) R
  deriv (hl : 1 ≤ l) (a : Ix) :
    M.Duo s (fun i z => pd a (res b (m i z)) (U z)) (cost A B C a)
  slip (h : ∀ [Cur] z, (U z).2 = 0) :
    M.Duo s (fun i z => slipV b (m i z) (U z).1) B

variable {M b c l U s m} {R A B C : ℋ ℝ}

theorem slip_zero (b : Rates) (m : Slice) (x : X 3) :
    slipV b m x 0 = res b m (x, 0) := by
  simp only [slipV, res, Pi.sub_apply, axialV, X.cons_zero, fiber_zero]

private theorem dilator_cat {n : ℕ∞} (b : Rates) {x} : CAt n (dilator b) x := by
  unfold dilator; est

theorem fiber_reg {n : ℕ∞} (b : Rates) {u} : CAt n (fiber (dilator b)) u :=
  Source.fiber_reg (dilator_cat b)

private theorem body_reg {u} {m : Slice} {n : ℕ∞} (h : CAt n (res b m) u) :
    CAt n (fun z => contact (m z.1) z.2) u := by
  simpa only [res, sub_add_cancel] using h.add (fiber_reg b)

theorem slip_succ {b : Rates} {m : Slice} {x : X 3} (h : CAt 1 (res b m) (x, 0)) (j : Fin 2) :
    slipV b m x j.succ = pd (P j) (res b m) (x, 0) := by
  have hc := (body_reg h).diff1
  simp only [slipV, Pi.sub_apply, axialV, X.cons_succ]
  change _ = pd (.inr j) (fun z => contact (m z.1) z.2 - fiber (dilator b) z) (x, 0)
  rw [pd_sub _ hc (fiber_reg b).diff1, fiber_pd _ (dilator_cat b),
    pd_inr j hc]

private theorem slip_of_val
    (hv : M.Duo s (fun i z => res b (m i z) (U z)) R)
    (h : ∀ [Cur] z, (U z).2 = 0) :
    M.Duo s (fun i z => slipV b (m i z) (U z).1 0) R := by
  have e : ∀ [Cur] z, ((U z).1, (0 : X 2)) = U z := by
    intro _ z; rw [← h z]
  simpa only [slip_zero, e] using hv

theorem Profile.slip_zero (hp : Profile M b l U s m R A B C)
    (h : ∀ [Cur] z, (U z).2 = 0) :
    M.Duo s (fun i z => slipV b (m i z) (U z).1 0) R :=
  slip_of_val hp.val h

/-! ### Crude estimates at any one displacement -/

/-- Turning a spatial reserve into a stage reserve. -/
private theorem pack_stage {l : ℕ} {U : ℋ (E → Stage)} {f : ℋ (E → X 3 → F)}
    (hf : M.Pack l (fun z => (U z).1) f r) (hu : UCAt (M.k+l) U M.x) :
    M.Pack l U (fun z u => f z u.1) r := by
  refine ⟨?_, fun w hw => ?_⟩
  · intro j hj
    evt [hf.uc j hj] with h
    exact h.chain (f := fun p : E × Stage => (p.1, p.2.1)) (x := (M.x, U M.x)) (by est)
  have slice := hf.slices (by intro j hj; evt [hu j hj] with reg; exact reg.fst) w.length hw
  let σ : Ix → Option (Fin 3) := Sum.elim some (fun _ => none)
  by_cases h : ∀ i ∈ w, σ i ≠ none
  · apply (hf.bound (w.filterMap σ) ((List.length_filterMap_le ..).trans hw)).congr
    evt [slice]; filter_upwards [slice] with z hz
    exact (AxisMap.fst.pds_eq w hz).trans (ite_eq_left h)
  · apply Sym.zero.congr
    evt [slice]; filter_upwards [slice] with z hz
    exact (AxisMap.fst.pds_eq w hz).trans (ite_eq_right h)

private theorem Tests.openStage (h : Tests M l U s m r) (hu : UCAt (M.k+l) U M.x) :
    (M.dup l).Duo s (fun i z => m i z.1 (U z.1 + z.2).1) r := by
  have stage : M.Both l U s (fun i z u => m i z u.1) r :=
    ⟨fun i => pack_stage (h.single i) hu, pack_stage h.diff hu⟩
  exact (both_iff hu).mp stage

namespace Ready
variable (hm : Ready M l U s m)
include hm

private theorem coord : (M.dup l).S (fun z => U z.1 + z.2) 1 :=
  (pack_iff hm.uc).mp (Pack.once hm.bound (Drift.id.sym hm.bound.val))

private theorem tp (i : Bool) :
    let z : ℋ (E × Stage) := (M.dup (κ := Ix) l).x
    AtTemp (m i z.1 (U z.1 + z.2).1) := by
  simpa [dup] using hm.temp i

omit hm in
theorem dilator_s {f : ℋ (E → X 3)} (hf : M.S f 1) (b : Rates) :
    M.S (fun z => dilator b (f z)) 1 :=
  Sym.pi fun i => by
    simpa using! (Sym.fixed (X.cons b.κ b.b i)).mul ((hf.apply i).sub (Sym.fixed (focus i)))

open scoped EstAuto in
/-- Duplicate variables; get residual reserve simply by smooth postcomposition. -/
theorem residual (b : Rates) :
    M.Both l U s (fun i z => res b (m i z)) 1 := by
  have sy : (M.dup l).S (fun z : E × Stage => fiber (dilator b) (U z.1 + z.2)) 1 := by
    dsimp only [S, fiber]
    est [hm.coord, dilator_s hm.coord.fst b]
  apply (both_iff hm.uc).mpr
  exact ((hm.tests.openStage hm.uc).contactPost hm.tp hm.coord.snd).sub (Duo.refl sy)

/-- Regularity in transverse variables. -/
theorem slices (b : Rates) (j : ℕ) (hj : j ≤ l) (i : Bool) :
    Ev (∀ᶠ z in 𝓝 M.x, CAt j (res b (m i z)) (U z)) :=
  ((hm.residual b).single i).slices hm.uc j hj

theorem lower {j : ℕ} (hj : j ≤ l) : Ready M j U s m :=
  ⟨hm.uc.lower (by enat_omega), hm.bound,
    ⟨fun i => (hm.tests.single i).lower hj, hm.tests.diff.lower hj⟩, hm.temp⟩

theorem met :
    M.Duo s (fun i z => m i z (U z).1) 1 :=
  hm.tests.val

private theorem axial (i : Bool) : Poised axialV (m i M.x (U M.x).1) :=
  (hm.temp i).poised (fun _ => axialV_reg)

end Ready

theorem Ready.warm (hm : Ready M l U s m)
    (hw : Range M c U R A B C) (h : M.G.Dom (1 : ℋ ℝ) R) :
    Profile M b l U s m R A B C := by
  refine ⟨(hm.residual b).val.mono h, fun hl a => ?_, fun _ => ?_⟩
  · exact ((hm.residual b).deriv hm.uc hl a).mono (h.trans (hw.cost_bound a))
  · exact ((hm.met.smooth hm.axial).sub (Duo.refl (dilator_s hm.bound.fst b))).mono
      (h.trans (hw.rc.trans hw.cb))

/-! ### Estimates using alignment -/

namespace Model
variable (hm : Model M b c U s m)
include hm

theorem final : Ready M (c.N+2) U s m := by
  have h := hm.along 1 seg1
  unfold stop at h
  simpa only [one_smul, add_sub_cancel] using h

omit hm in
private theorem read_res {f : Slice} (h : CAt (c.N+1) (res b f) pole) :
    Source.read c (res b f) = skew c b f :=
  read_sub c (body_reg h) (fiber_reg b)

private theorem single (i : Bool) : Aligned M c U (fun z => res b (m i z)) 1 := by
  refine ⟨(hm.axis i).congr ?_, fun t ht => ((hm.along t ht).residual b).single i⟩
  evt [(hm.along 0 seg0).slices b (c.N+1) (by omega) i] with reg
  filter_upwards [reg] with z hz
  exact read_res (by simpa [stop] using hz)

private theorem diff :
    Aligned M c U ((fun z => res b (m false z)) - (fun z => res b (m true z))) s :=
  (hm.single false).diff (hm.single true) fun t ht => by
    simpa using ((hm.along t ht).residual b).diff

variable [Fintype ι]

/-- Applying the Taylor chord estimate. -/
theorem profile (hw : Range M c U R A B C) :
    Profile M b l U s m R A B C := by
  have val : M.Duo s (fun i z => res b (m i z) (U z)) R :=
    ⟨fun i => by simpa using (hm.single i).value hw, hm.diff.value hw⟩
  have deriv (a : Ix) :
      M.Duo s (fun i z => pd a (res b (m i z)) (U z)) (cost A B C a) :=
    (hm.final.residual b).of_pd hm.final.uc (by omega)
      (fun i => by simpa using (hm.single i).deriv hw a)
      (hm.diff.deriv hw a)
  refine ⟨val, fun _ => deriv, fun h => ?_⟩
  -- At zero ratio momentum, these give the slip estimate.
  apply Duo.pi
  intro a
  induction a using Fin.cases with
  | zero =>
    exact (slip_of_val val h).mono (hw.rc.trans hw.cb)
  | succ j =>
    apply (deriv (P j)).congr
    intro i
    evt [hm.final.slices b 1 (by omega) i] with reg
    filter_upwards [reg] with z hz
    have e : ((U z).1, (0 : X 2)) = U z := by rw [← h z]
    exact (slip_succ (by rw [e]; exact hz) _).trans (by rw [e])

end Model

namespace Ready

variable {n : ℋ (Bool → E → Slice)} (hm : Ready M l U s m)
variable (hn : Ready M l U s n) (hd : Tests M l U s (m - n) r)
include hm hn hd

theorem residual_sub (b : Rates) :
    M.Both l U s (fun i z u => res b (m i z) u - res b (n i z) u) r := by
  simp only [res, sub_sub_sub_cancel_right]
  apply (both_iff hm.uc).mpr
  exact (hm.tests.openStage hm.uc).contactSub hm.tp (hn.tests.openStage hn.uc) hn.tp
    hm.coord.snd (hd.openStage hm.uc)

theorem deriv_sub (b : Rates) (hl : 1 ≤ l) (a : Ix) :
    M.Duo s (fun i z => pd a (res b (m i z)) (U z) - pd a (res b (n i z)) (U z)) r := by
  apply ((hm.residual_sub hn hd b).deriv hm.uc hl a).congr
  intro i
  evt [hm.slices b 1 hl i, hn.slices b 1 hl i] with h k
  filter_upwards [h, k] with z hz kz
  exact (pd_sub a hz.diff1 kz.diff1).symm

theorem slip_sub (b : Rates) :
    M.Duo s (fun i z => slipV b (m i z) (U z).1 - slipV b (n i z) (U z).1) r := by
  simp only [slipV, sub_sub_sub_cancel_right]
  exact hm.met.smooth_sub hn.met hd.val hm.axial hn.axial

omit hn in
/-- Comparison to a model. No chord hypotheses for the actual metric. -/
theorem profile [Fintype ι] (hw : Range M c U R A B C)
    (model : Model M b c U s n) (hl : l ≤ c.N+2) (hr : M.G.Dom r R) :
    Profile M b l U s m R A B C := by
  have base := model.profile (l := l) hw
  have hn := model.final.lower hl
  constructor
  · simpa using ((hm.residual_sub hn hd b).val.mono hr).add base.val
  · intro hp a
    simpa using ((hm.deriv_sub hn hd b hp a).mono (hr.trans (hw.cost_bound a))).add (base.deriv hp a)
  · intro h
    simpa using ((hm.slip_sub hn hd b).mono (hr.trans (hw.rc.trans hw.cb))).add (base.slip h)

end Ready

/-! ## The rates and range of displacements -/

/-- Depth and rates at any of the scales used below. -/
structure Band (c : Config) (b : Rates) (G : Gauge) (d : ℋ ℝ) : Prop where
  good : Source.Good c b
  nonneg : Ev (0 ≤ d)
  small : G.Dom d 1

namespace Band
open scoped Price

variable {d : ℋ ℝ} {G : Gauge} (h : Band c b G d)
include h

theorem basic : Ev (0 ≤ d) ∧ G.Dom d 1 ∧ 0 < αs b 0 ∧ αs b 0 < 0.01 :=
  ⟨h.nonneg, h.small, h.good.weights 0⟩

theorem more (i : Fin 2) : αs b 0 ≤ αs b i ∧ αs b i ≤ 1.01 * αs b 0 := by
  constructor
  · fin_cases i
    · exact le_rfl
    · exact (div_lt_div_of_pos_right h.good.ordered.lt h.good.pos).le
  · rw [αs_eq]
    price only [c.α_pos, (h.good.α_bounds i).2, (h.good.α_bounds 0).1]

theorem order : 1 + 0.4 * αs b 0 ≤ (c.N + 1 : ℝ) * αs b 0 := by
  rw [αs_eq]
  price only [c.α_pos, (h.good.window₁ 0).1, (h.good.α_bounds 0).2]

private theorem high : G.Dom ((d ^ αs b 0) ^ (c.N+1)) d := by
  dominance only [h.order, h.basic]

theorem many : 1 ≤ c.N := by have := h.good.many; omega
end Band

/-- Comoving phase range. -/
abbrev phaseRange (M : Meter E ι) (c : Config) (b : Rates) (d : ℋ ℝ) (U : ℋ (E → Stage)) :=
  Range M c U (d * d ^ shellGain b) (d ^ αs b 0)
    (d ^ (1 - 1.01 * αs b 0)) (d ^ (1 - 0.01 * αs b 0))

/-- Axial range (at zero ratio). -/
abbrev axisRange (M : Meter E ι) (c : Config) (b : Rates) (d : ℋ ℝ) (U : ℋ (E → Stage)) :=
  Range M c U (d * d ^ shellGain b) (d ^ αs b 0) d d

namespace Band
variable {d : ℋ ℝ} (h : Band c b M.G d)
variable (hx : ∀ i, M.S (fun z => (U z).1 i - focus i) (d ^ wt b i))

include h hx

omit h in
private theorem vert : M.S (fun z => ((U z).1 - focus) 0) d := by
  simpa using! hx 0

private theorem ang : M.S (fun z => X.tail ((U z).1 - focus)) (d ^ αs b 0) := by
  refine Sym.pi fun i => (hx i.succ).mono ?_
  simp only [wt_succ]
  dominance only [h.basic, h.more i]

theorem phase (hp : ∀ i, M.S (fun z => (U z).2 i) (d ^ (1 - αs b i))) :
    phaseRange M c b d U := by
  have dc : M.G.Dom d (d ^ (1 - 0.01 * αs b 0)) := by dominance only [h.basic]
  have p (i : Fin 2) := (hp i).mono (t := d ^ (1 - 1.01 * αs b 0))
    (by dominance only [h.basic, h.more i])
  refine ⟨h.many, ?_, ?_, ?_, ?_, h.high.trans dc, ?_, ?_, ?_,
    (vert hx).mono dc, h.ang hx, Sym.pi p⟩
  all_goals (try unfold shellGain); dominance! only [h.basic]

theorem axis (hp : M.S (fun z => (U z).2) d) :
    axisRange M c b d U := by
  refine ⟨h.many, ?_, ?_, Dom.refl, ?_, h.high, ?_, ?_, ?_, vert hx, h.ang hx, hp⟩
  all_goals (try unfold shellGain); dominance! only [h.basic]
end Band

end Chord

namespace Shell

variable {n : ℕ} {T : Shell n}

/-! ## Returning to shell data -/

theorem Ok.band (hT : T.Ok) : Band T.c T.b T.G T.d :=
  ⟨hT.rates, (by evt [T.d_pos] with h; exact h.le), hT.depth⟩

theorem Main.skew {g : ℋ (X n → GField)} (hg : T.Main g) :
    T.TimeSym (fun p t => skew T.c T.b (fun y => g p (X.cons t y))) 0 := by
  refine ⟨?_, fun w hw hm => ?_⟩
  · intro j hj
    evt [hg.regular.uc _ T.on_root (j+T.c.N+1) (by enat_omega), (hg.tame _ T.on_root).temporal]
      with reg t
    push_cast at reg
    have metric := reg.chain (x := ((T.p, T.x 0), pole))
      (f := fun p => (p.1.1, X.cons p.1.2 p.2.1)) (by est)
    let f (z : X n × ℝ) (u : Stage) := contact (g z.1 (X.cons z.2 u.1)) u.2
    have h : CAt (j+T.c.N+1) (Function.uncurry f) ((T.p, T.x 0), pole) :=
      ((contact_reg t.self_of_nhds 0).lower le_top).chain (x := ((T.p, T.x 0), pole))
        (f := fun y => (Function.uncurry g (y.1.1, X.cons y.1.2 y.2.1), y.2.2))
        (metric.prodMk contDiffAt_snd.snd)
    exact (read_reg T.c h).sub contDiffAt_const
  · exact Dom.zero.congr (by evt [hg.aligns w hw hm] with h; exact h.symm)

/-! ## The comoving input, with the pair indexed by Bool throughout -/

/-- A pair of metrics for testing a difference estimate. Index false = left. -/
abbrev Two (n : ℕ) := Bool → X n → GField

@[expose] def duo (g h : ℋ (X n → GField)) : ℋ (Two n) :=
  fun i => cond i h g

abbrev Check (T : Shell n) (l : ℕ) (g : ℋ (Two n)) (s : ℋ ℝ) :=
  T.Compare l (g false) (g true) s

abbrev Match (T : Shell n) (l : ℕ) (g m : ℋ (Two n)) (s : ℋ ℝ) :=
  T.Pair l (g false) (m false) (g true) (m true) s

/-- Test on just the regular metric pair. -/
structure Base (T : Shell n) (m : ℋ (Two n)) (s : ℋ ℝ) : Prop where
  main (i : Bool) : T.Main (m i)
  regular : T.Regular (T.c.N+2) (m false - m true) s

variable {l : ℕ}

section
variable {g g₀ h h₀ : ℋ (X n → GField)}

theorem Compare.check (hg : T.Compare l g h s) : T.Check l (duo g h) s := hg

theorem Pair.toMatch (hg : T.Pair l g g₀ h h₀ s) : T.Match l (duo g h) (duo g₀ h₀) s := hg

theorem Main.base (hg : T.Main g) : T.Base (fun _ => g) 1 :=
  ⟨fun _ => hg, hg.regular.sub hg.regular⟩

theorem Input.toMatch (hg : T.Input l g g₀) :
    T.Match l (fun _ => g) (fun _ => g₀) 1 :=
  ⟨hg, hg, hg.main.base.regular, by simpa using hg.precision.fine.sub hg.precision.fine⟩

theorem Pass.check (hg : T.Pass l g) : T.Check l (fun _ => g) 1 := by
  refine ⟨hg, hg, hg.fine.sub hg.fine, fun h => ?_⟩
  obtain ⟨m, a⟩ := hg.cold h
  exact ⟨m, m, a.toMatch⟩

end

variable {g m : ℋ (Two n)}

theorem Check.pass (hg : T.Check l g s) (i : Bool) : T.Pass l (g i) := by
  cases i; exact hg.left; exact hg.right

theorem Check.partner (hg : T.Check l g s) (h : ¬T.Warm) :
    ∃ m : ℋ (Two n), T.Match l g m s := by
  obtain ⟨u, v, p⟩ := hg.cold h
  exact ⟨duo u v, p⟩

theorem Match.input (hp : T.Match l g m s) (i : Bool) : T.Input l (g i) (m i) := by
  cases i; exact hp.left; exact hp.right

theorem Match.base (hp : T.Match l g m s) : T.Base m s :=
  ⟨fun i => (hp.input i).main, hp.regular⟩

theorem Match.check (hp : T.Match l g m s) (hT : T.Ok)
    (hl : l ≤ T.c.N+2 := by omega) : T.Check l g s :=
  hp.compare hT hl

/-! ## Applying to shell tests -/

variable (T)

/-- Auxiliary variables E carrying the comoving event and possibly
momentum. -/
structure View (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] where
  event : E → X 4
  z : ℋ E
  c : ℋ (ι → ℝ)
  at_event : ∀ [Cur], event z = T.x
  smooth (x) : CAt ⊤ event x
  fits : T.G.Fits T.k event z c T.cap

abbrev field : T.View (X 4) (Fin 4) where
  event x := x
  z := T.x
  c := T.cap
  at_event := rfl
  smooth _ := contDiffAt_id
  fits := Fits.id

abbrev phase (ξ : ℋ (X 3)) : T.View (X 4 × X 3) (Fin 4 ⊕ Fin 3) where
  event := Prod.fst
  z := (T.x, ξ)
  c := Sum.elim T.cap 1
  at_event := rfl
  smooth _ := contDiffAt_fst
  fits := fits_fst

variable {T}

namespace View
variable (v : T.View E ι)

abbrev meter : Meter (X n × E) (Fin n ⊕ ι) :=
  ⟨T.G, T.k, (T.p, v.z), Sum.elim T.pc v.c, T.M.left⟩

@[expose] def slice (f : ℋ (X n → X 4 → F)) : ℋ (X n × E → X 3 → F) :=
  fun z y => f z.1 (X.cons (v.event z.2 0) y)

@[expose] def slices (g : ℋ (Two n)) : ℋ (Bool → X n × E → Slice) :=
  fun i z y => g i z.1 (X.cons (v.event z.2 0) y)

/-- A stage displacement to spatial part of event in aligned coordinates.
A maps comoving event to aligned event (final event or along the chord). -/
structure Opens (A : ℋ (X 4 → X 4)) (U : ℋ (X n × E → Stage)) : Prop where
  uc : UCAt ⊤ U v.meter.x
  shape : ∀ [Cur] z, X.cons (v.event z.2 0) (U z).1 = A (v.event z.2)

theorem lift [Fintype ι] {f : ℋ (X n → X 4 → F)} (hf : T.FieldSym f s) :
    v.meter.S (fun z => f z.1 (v.event z.2)) s :=
  sym_param (f := Function.uncurry f) v.event (by simpa only [at_event] using! hf) v.fits

variable {v} {U : ℋ (X n × E → Stage)}

namespace Opens
open scoped Entries

variable {f : ℋ (X n → X 4 → F)}

section
variable {A : ℋ (X 4 → X 4)} (ha : v.Opens A U)
include ha

private theorem center [Cur] :
    X.cons (v.event v.z 0) (U v.meter.x).1 = A T.x :=
  (ha.shape v.meter.x).trans (congrArg A v.at_event)

private theorem temp
    {i : Bool} (ht : T.Tame (g i) (A T.x)) :
    AtTemp (v.slices g i v.meter.x (U v.meter.x).1) := by
  obtain ⟨m, cv, hm⟩ := ht.atTemp
  refine ⟨m, cv.congr_ev ?_, hm⟩
  evt []; exact congrArg _ ha.center.symm

/-- Spatial reserve of aligned slice along the view. -/
private theorem pack [Fintype ι]
    (reg : UCAt (T.k+l) (Function.uncurry f) (T.p, A T.x))
    (hs : ∀ w : List (Fin 3), w.length ≤ l →
      T.FieldSym (fun p x => pds (w.map Fin.succ) (f p) (A x)) s) :
    v.meter.Pack l (fun z => (U z).1) (v.slice f) s := by
  refine ⟨?_, fun w hw => ?_⟩
  · intro j hj
    evt [reg j hj] with h
    rw [← ha.center] at h
    exact h.chain (x := (v.meter.x, (U v.meter.x).1))
      (f := fun p => (p.1.1, X.cons (v.event p.1.2 0) p.2)) (by est [v.smooth])
  apply (v.lift (hs w hw)).congr
  evt [ev_slice reg w.length (by enat_omega), ha.uc.continuous] with h hc
  have lim : Tendsto (fun z => (z.1, X.cons (v.event z.2 0) (U z).1))
      (𝓝 v.meter.x) (𝓝 (T.p, A T.x)) := by
    rw [← ha.center]
    change ContinuousAt (fun z => (z.1, X.cons (v.event z.2 0) (U z).1)) v.meter.x
    have : Continuous v.event := continuous_iff_continuousAt.mpr fun x => (v.smooth x).continuousAt
    fun_prop
  filter_upwards [lim.eventually h] with z hz
  exact (pds_spatial w hz).trans (congrArg _ (ha.shape z))

end

variable (hu : v.Opens T.map U)
include hu

private theorem atStop (t : ℋ ℝ) : v.Opens (T.chord t) (stop U t) := by
  refine ⟨uc_stop hu.uc t, ?_⟩
  intro _ z
  change _ = X.cons (v.event z.2 0) focus + t • (T.map _ - _)
  rw [← hu.shape z]
  simp only [stop, pole]
  entries

variable [Fintype ι]

private theorem fine (hf : T.Fine l f s) :
    v.meter.Pack l (fun z => (U z).1) (v.slice f) s :=
  hu.pack hf.uc hf.bound

private theorem regular (hT : T.Ok) {t : ℋ ℝ} (ht : UnitSeg t) (hf : T.Regular l f s) :
    v.meter.Pack l (fun z => (stop U t z).1) (v.slice f) s := by
  have on := chord_on (T := T) ht
  refine (hu.atStop t).pack (hf.uc _ on) (fun w hw => ?_)
  exact sym_param _ (hf.bound _ on w hw) (hT.chord_fits (seg_dom ht T.G))

private theorem fine_tests
    (hf : ∀ i, T.Fine l (g i) r) (hd : T.Fine l (g false - g true) (s*r)) :
    Tests v.meter l U s (v.slices g) r :=
  ⟨fun i => hu.fine (hf i), hu.fine hd⟩

theorem ready (hb : v.meter.S U 1) (hg : T.Check l g s) :
    Ready v.meter l U s (v.slices g) :=
  ⟨hu.uc.lower le_top, hb,
    hu.fine_tests (fun i => (hg.pass i).fine) (by simpa using hg.fine),
    fun i => hu.temp (hg.pass i).tame⟩

/-- Spatial displacement bound for an opened stage. -/
theorem spatial (hT : T.Ok) (i : Fin 3) :
    v.meter.S (fun z => (U z).1 i - focus i) (T.d ^ wt T.b i) := by
  have e : ∀ [Cur] z, (U z).1 = X.tail (T.map (v.event z.2)) := by
    intro _ z
    rw [← hu.shape z, X.tail_cons]
  simp only [e, X.tail_apply]
  apply v.lift (f := fun _ x => T.map x i.succ - focus i)
  exact sym_lift (((hT.map_coord i).lower le_top).cost hT.unit_cap)

variable {A B C : ℋ ℝ} (hT : T.Ok)
variable (hw : Range v.meter T.c U (T.d*T.gain) A B C)
include hT hw

theorem model (hm : T.Base m s) :
    Model v.meter T.b T.c U s (v.slices m) := by
  constructor
  · intro t ht
    have step := hu.atStop t
    refine ⟨step.uc.lower le_top, hw.stop ht, ⟨?_, ?_⟩, ?_⟩
    · exact fun i => regular hu hT ht (hm.main i).regular
    · simp only [mul_one]
      exact regular hu hT ht hm.regular
    · exact fun i => step.temp ((hm.main i).tame _ (chord_on ht))
  · exact fun i => v.lift (TimeSym.field (hm.main i).skew hT)

/-- Final profile for actual metrics.
When warm, no Taylor estimate needed. Otherwise use the regular partner
(to which `model` applies) and endpoint precision. -/
theorem profile (hg : T.Check l g s) (hl : l ≤ T.c.N+2 := by omega) :
    Profile v.meter T.b l U s (v.slices g) (T.d*T.gain) A B C := by
  have ready := hu.ready (g := g) hw.bounded hg
  by_cases w : T.Warm
  · apply ready.warm hw
    change T.G.Dom _ _
    unfold gain shellGain
    unfold Warm at w
    dominance only [w, hT.band.basic]
  obtain ⟨m, p⟩ := hg.partner w
  refine ready.profile (r := T.d^2) ?_ hw (hu.model hT hw p.base) hl ?_
  · exact fine_tests hu (g := g-m) (fun i => (p.input i).precision.fine) p.fine
  · change T.G.Dom _ _
    unfold gain shellGain
    dominance! only [hT.band.basic]

end Opens
end View

/-! ## Applying this on the axial displacement -/

@[expose] def axial (T : Shell n) : ℋ (X n × X 4 → Stage) :=
  fun z => (X.tail (T.map z.2), 0)

theorem axial_opens (T : Shell n) : T.field.Opens T.map T.axial := by
  refine ⟨UCAt.of_ev ?_, ?_⟩
  · evt []
    have : CAt ⊤ T.map (T.field.meter.x).2 := com_reg _ _ _ _
    unfold axial
    est
  · intro _ z
    simp [axial, map, com]

theorem Ok.axial_range (hT : T.Ok) :
    axisRange T.field.meter T.c T.b T.d T.axial :=
  Band.axis hT.band (T.axial_opens.spatial hT) Sym.zero

/-- Aligned metric at comoving event. -/
@[expose] def point (T : Shell n) (g : ℋ (Two n)) : ℋ (Bool → X n × X 4 → Mat 4) :=
  fun i z => g i z.1 (T.map z.2)

/-- Dilator at comoving event. -/
@[expose] def vel (T : Shell n) : ℋ (X n × X 4 → X 3) :=
  fun z => dilator T.b (X.tail (T.map z.2))

/-- The metric at axis point. -/
@[expose] def anchor (_T : Shell n) (g : ℋ (Two n)) : ℋ (Bool → X n × X 4 → Mat 4) :=
  fun i z => g i z.1 (X.cons (z.2 0) focus)

namespace Check
variable (hg : T.Check 0 g s)
include hg

theorem point : T.field.meter.Duo s (T.point g) 1 :=
  ⟨fun i => (hg.pass i).fine.sym, by simp only [mul_one]; exact hg.fine.sym⟩

theorem temp (i : Bool) : AtTemp (T.point g i T.field.meter.x) :=
  (hg.pass i).tame.atTemp

theorem temporal (i : Bool) :
    Ev (∀ᶠ z in 𝓝 T.field.meter.x, Temporal (T.point g i z)) := by
  evt [(hg.pass i).tame.temporal, T.map_lim] with h lim
  exact lim.eventually h

theorem post {φ : Mat 4 → F} [CompleteSpace F] (hf : ∀ a, Temporal a → CAt ⊤ φ a) :
    T.field.meter.Duo s (fun i z => φ (T.point g i z)) 1 :=
  hg.point.smooth fun i => (hg.temp i).poised hf

variable (hT : T.Ok)

omit hg in
private theorem slip_eq [Cur] (i : Bool) (z : X n × X 4) :
    axialV (T.point g i z) - T.vel z =
      slipV T.b (T.field.slices g i z) (T.axial z).1 := by
  simp only [Shell.point, vel, slipV, View.slices, axial, map, com, X.tail_cons]

include hT

theorem slip : T.field.meter.Duo s (fun i z => axialV (T.point g i z) - T.vel z) T.d := by
  simp only [slip_eq]
  exact (T.axial_opens.profile hT hT.axial_range hg).slip (fun _ => rfl)

theorem slip_zero :
    T.field.meter.Duo s (fun i z => (axialV (T.point g i z) - T.vel z) 0) (T.d*T.gain) := by
  simp only [slip_eq]
  exact (T.axial_opens.profile hT hT.axial_range hg).slip_zero (fun _ => rfl)

end Check

namespace Ok
variable (hT : T.Ok)
include hT

/-- Arithmetic for depth powers. -/
theorem sizes :
    Ev (0 < T.d) ∧ T.G.Dom T.d 1 ∧ 0 < αs T.b 0 ∧ αs T.b 0 < 0.01 ∧
      Ev (T.gain = T.d ^ (0.4 * αs T.b 0)) :=
  ⟨T.d_pos, hT.depth, (hT.rates.weights 0).1, (hT.rates.weights 0).2, Ev.all rfl⟩

theorem gain : T.G.Dom T.gain 1 := by dominance! only [hT.sizes]

end Ok

/-! ## Comparison to data on the axis -/

/-- Axis conditions, holding at the test and at its ordinary limit. -/
structure Axial (m : Mat 4) : Prop where
  temporal : Temporal m
  zero : axialV m = 0

theorem Main.axial {f : ℋ (X n → GField)} (hf : T.Main f) :
    Ev (Axial (f T.p T.root)) := by
  evt [hf.aligns [] (by simp) (Mask.nil _), (hf.tame _ T.on_root).temporal,
      hf.regular.uc _ T.on_root 1 (by enat_omega)] with ha ht reg
  let u := fun y => f T.p (X.cons (T.x 0) y)
  change Axial (u focus)
  change Wedge.skew T.c T.b u = 0 at ha
  have h : Temporal (u focus) := ht.self_of_nhds
  refine ⟨h, axialV_zero (g := u) ?_ h ha⟩
  exact reg.chain (x := focus) (f := fun y => (T.p, X.cons (T.x 0) y)) (by est)

theorem Main.limit {f : ℋ (X n → GField)} (hf : T.Main f) :
    ∃ a, Cv (f T.p T.root) a ∧ Axial a := by
  obtain ⟨a, cv, ht⟩ := (hf.tame _ T.on_root).atTemp
  refine ⟨a, cv, ht, tendsto_nhds_unique ?_ cv_const⟩
  refine Cv.congr_ev (Cv.post cv (axialV_reg ht).continuousAt) ?_
  evt [hf.axial] with h; exact h.zero

abbrev clock (T : Shell n) : Meter (X n × ℝ) (Fin n ⊕ Unit) :=
  ⟨T.G, T.k, (T.p, T.x 0), Sum.elim T.pc (fun _ => T.R), T.M.left⟩

theorem Base.time (hm : T.Base m s) :
    T.clock.Duo s (fun i z => m i z.1 (X.cons z.2 focus)) 1 :=
  ⟨fun i => (hm.main i).regular.time, by simp only [mul_one]; exact hm.regular.time⟩

theorem Base.anchor (hm : T.Base m s) (hT : T.Ok) :
    T.field.meter.Duo s (T.anchor m) 1 :=
  ⟨fun i => TimeSym.field (hm.main i).regular.time hT,
    by simp only [mul_one]; exact TimeSym.field hm.regular.time hT⟩

private theorem advance {g m : ℋ (X n → GField)} (hT : T.Ok)
    (hm : T.Regular (T.c.N+2) m s) (hg : T.Fine 0 (g-m) (s*T.d^2)) :
    T.field.meter.S (fun z => g z.1 (T.map z.2) - m z.1 (X.cons (z.2 0) focus)) (s*T.gain) := by
  have a := (hm.lower (by omega)).advance hT
  have a' := a.mono (t := s*T.gain) (by dominance! only [hT.sizes])
  have b := hg.sym.mono (t := s*T.gain) (by dominance! only [hT.sizes])
  simpa [Function.uncurry] using! b.add a'

/-- Comparison of actual metric to axial value of regular metric. -/
theorem Match.advance (p : T.Match 0 g m s) (hT : T.Ok) :
    T.field.meter.Duo s (fun i z => T.point g i z - T.anchor m i z) T.gain := by
  constructor
  · intro i
    simpa only [one_mul] using! Shell.advance (g := g i) hT (p.base.main i).regular
      (by simpa using (p.input i).precision.fine)
  · have e : ∀ [Cur], g false - g true - (m false - m true) =
        (g false - m false) - (g true - m true) := sub_sub_sub_comm ..
    refine (Shell.advance (g := g false - g true) hT p.regular (by simpa only [e] using p.fine)).congr ?_
    evt []
    exact Eventually.of_forall fun _ => sub_sub_sub_comm ..

end Shell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
