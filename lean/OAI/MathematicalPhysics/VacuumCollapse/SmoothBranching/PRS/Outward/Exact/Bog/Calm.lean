module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog.Canal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CylLocUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tube.RenderTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RenderWeakRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc

/-!
# A resilient parametrix

The exchange stress correction must work uniformly for large families
of metrics. Here is a quantitative continuation criterion in terms
of the error in a parametrix at one reference metric.

It suffices to contract on *continuous* supported fields, using just
the sup norm! All higher estimates will follow by bootstrap. In the
continuation the perturbation need be small only on the support and
only to low order, regardless of how high a Sobolev estimate we want;
higher derivatives enter only polynomially.
For a proof tour and comparison with PRS III.F, III.I and I.F.4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section

open _root_.Set Cyl Render Micro
open scoped _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

private lemma neumann {X : Type} [AddCommGroup X] [Module ℝ X] {p : Gauge X}
    (v : p.Valid) (hc : p.Complete) (hs : p.Separated) (e : X →ₗ[ℝ] X)
    (he : p.op p e (1/2)) :
    ∃ R : X →ₗ[ℝ] X, ∀ ⦃x r⦄, p x r → p (R x) (2*r) ∧ R x = x + e (R x) := by
  let i := v.dom.subtype
  obtain ⟨R, hR⟩ := (i - e ∘ₗ i).exists_leftInverse_of_injective (by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have b := v.norm_le (he.2 (v.self x.2))
    rw [← show x.1 = e x.1 from sub_eq_zero.mp hx] at b
    exact Subtype.ext (hs (v.mono (v.self x.2) (by linarith))))
  refine ⟨i ∘ₗ R, fun x r hx => ?_⟩
  obtain ⟨y, hy, h⟩ := v.contraction hc (g := fun y => x + e y) (R := 2*r) he.1 (by norm_num)
    (by rw [map_zero, add_zero, ← mul_assoc]; norm_num; exact hx)
    (fun _ _ _ _ _ h => by rw [add_sub_add_left_eq_sub, ← map_sub]; exact he.2 h)
  have h' : y = x + e y := sub_eq_zero.mp (hs h)
  have hy' : i (R (y - e y)) = y := congrArg i (DFunLike.congr_fun hR ⟨y, _, hy⟩)
  rw [sub_eq_iff_eq_add.mpr h'] at hy'
  rw [LinearMap.comp_apply, hy']
  exact ⟨hy, h'⟩

variable {S : Set (V 4)}

section
variable {X : Type} [NormedAddCommGroup X]

def Within (S : Set (V 4)) (f : V 4 → X) : Prop := ∀ ⦃x⦄, x ∉ S → f x = 0

variable {f g : V 4 → X}

lemma within_iff : Within S f ↔ Function.support f ⊆ S :=
  ⟨fun h _ hx => by_contra fun hn => hx (h hn),
   fun h _ hx => by_contra fun hn => hx (h hn)⟩

lemma Within.add (hf : Within S f) (hg : Within S g) : Within S (f + g) :=
  fun _ hx => by rw [Pi.add_apply, hf hx, hg hx, add_zero]

lemma Within.sub (hf : Within S f) (hg : Within S g) : Within S (f - g) :=
  fun _ hx => by rw [Pi.sub_apply, hf hx, hg hx, sub_self]

variable [NormedSpace ℝ X]

/-- Sup gauge, restricted to continuous inputs supported in S. -/
def dock (S : Set (V 4)) : Gauge (V 4 → X) :=
  (cdGauge 0).pullOn (Within S) id

lemma dock_iff {r} : dock S f r ↔ Within S f ∧ CdBall 0 f r := .rfl

lemma dock_valid : (dock (X := X) S).Valid :=
  (cdGauge_valid 0).pullOn (fun _ _ => rfl) (fun _ _ => Within.add)
    (fun _ _ hf _ hx => by rw [Pi.smul_apply, hf hx, smul_zero])
    (fun _ _ _ _ => rfl) fun _ _ _ => rfl

private lemma dock_complete [CompleteSpace X] : (dock (X := X) S).Complete := by
  intro u hu hc
  obtain ⟨v, ⟨r, hv⟩, ht⟩ := Cyc.cdGauge_complete (k := 0) u
    (fun i => (hu i).imp fun _ h => h.2)
    fun ε h => (hc ε h).imp fun _ h i hi j hj => (h i hi j hj).2
  have h (i) : Within S (u i) := (hu i).choose_spec.1
  have ws : Within S v := by
    intro x hx
    apply norm_le_zero_iff.mp
    apply le_of_forall_gt_imp_ge_of_dense
    intro ε hε
    obtain ⟨i, hi⟩ := (ht ε hε).exists
    simpa only [Pi.sub_apply, h i hx, zero_sub, norm_neg] using CdBall.eval hi x
  exact ⟨v, ⟨r, ws, hv⟩, fun ε hε => (ht ε hε).mono fun i hi => ⟨(h i).sub ws, hi⟩⟩

end

open _root_.Matrix

abbrev Force := VField →ₗ[ℝ] VField
abbrev Flux := VField →ₗ[ℝ] Tensor

def mv : Mat 4 10 →L[ℝ] V 10 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (mulVecBilin ℝ ℝ))

def wind (g : Tensor) : Tensor →ₗ[ℝ] VField :=
  LinearMap.pi fun x => (mv (gamma g x)).toLinearMap ∘ₗ LinearMap.proj x

lemma wind_apply (g t : Tensor) (x : V 4) :
    wind g t x = mv (gamma g x) (t x) := rfl

/-- Normalized divergence with no connection. -/
def flat (t : Tensor) : VField :=
  puncture fun x => (∑ i, EAlg.q i *ᵥ (rj1 t x).2 i) -
    (2 : ℝ) • ∑ i, dir x i • (EAlg.q i *ᵥ t x)

lemma divert_eq (g t : Tensor) : divert g t = wind g t + flat t := by
  funext x
  rw [divert, flat, Pi.add_apply, wind_apply, gamma]
  by_cases h : x = 0
  · subst x; simp
  simp only [puncture_eq _ h, Gravity.dJet, EAlg.dvg, add_sub_assoc]
  rfl

def Gain {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (P : VField →ₗ[ℝ] V 4 → X) : Prop :=
  ∀ k : ℕ, ((loc (sob k)).op (loc (sob (k+1)))).mem P

/-- Flux solver with gain, modulo regularizing error. -/
structure Weave (S : Set (V 4)) (P : Flux) (Q : Force) : Prop where
  dockP : ((dock S).op (dock S)).mem P
  gainP : Gain P
  gainQ : Gain Q
  identity {f : VField} : Within S f → (loc (sob 5)).mem f → flat (P f) = f - Q f

/-- Error in parametrix after including connection. -/
def eddy (P : Flux) (Q : Force) (g : Tensor) := Q - wind g ∘ₗ P

lemma cd_sup {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : V 4 → X} {r}
    (hf : IsCd 0 f) (hb : ∀ x, ‖f x‖ ≤ r) : CdBall 0 f r :=
  ⟨by simpa using hf, (norm_nonneg _).trans (hb 0), fun {x} _ => by rw [cnorm_zero]; exact hb x⟩

lemma Within.wind {t : Tensor} (h : Within S t) (g : Tensor) : Within S (Bog.wind g t) :=
  fun _ hx => by rw [wind_apply, h hx, map_zero]

private lemma wind_diff {g h t : Tensor} {ε r} (he : 0 ≤ ε)
    (hg : IsCd 0 (gamma g)) (hh : IsCd 0 (gamma h))
    (hb : ∀ x ∈ S, ‖gamma h x - gamma g x‖ ≤ ε)
    (ht : dock S t r) :
    dock S (wind h t - wind g t) (‖mv‖ * ε * r) := by
  obtain ⟨hw, c⟩ := dock_iff.mp ht
  have hc : IsCd 0 t := by simpa using c.isCd
  refine ⟨(hw.wind h).sub (hw.wind g),
    cd_sup ((hh.bilinear mv hc).sub (hg.bilinear mv hc)) ?_⟩
  intro x
  rw [id_eq, Pi.sub_apply, wind_apply, wind_apply, ← _root_.sub_apply, ← map_sub]
  by_cases hx : x ∈ S
  · exact (mv _).le_of_opNorm_le_of_le (mv.le_of_opNorm_le_of_le le_rfl (hb x hx)) (c.eval x)
  rw [hw hx, map_zero, norm_zero]
  have := c.nonneg
  positivity

variable {P : Flux} {Q : Force}

private lemma stable (w : Weave S P Q) {g : Tensor} (hg : IsCd 0 (gamma g))
    (he : (dock S).op (dock S) (eddy P Q g) (1/4)) :
    ∃ ε > 0, ∀ h : Tensor, IsCd 0 (gamma h) →
      (∀ x ∈ S, ‖gamma h x - gamma g x‖ ≤ ε) →
      (dock S).op (dock S) (eddy P Q h) (1/2) := by
  obtain ⟨C, hC, p⟩ := w.dockP
  let ε := (1/4) / (‖mv‖ * C + 1)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε, hε, fun h hh hb => Gauge.op_of_unit dock_valid dock_valid
    (fun a f _ => map_smul _ a f) ?_⟩
  intro f hf
  change dock S (Q f - wind h (P f)) _
  rw [← sub_sub_sub_cancel_right (Q f) (wind h (P f)) (wind g (P f))]
  refine dock_valid.mono (dock_valid.sub (he.2 hf) (wind_diff hε.le hg hh hb (p hf))) ?_
  rw [mul_one, mul_one, mul_right_comm]
  have : (‖mv‖ * C + 1) * ε = 1/4 := mul_div_cancel₀ _ (by positivity)
  linarith

variable [DilationAPI] [TorBoxAPI] {s : ℕ}

private lemma eddy_gain (w : Weave S P Q) (hs : 5 ≤ s) {k} (hk : k < s) :
    ∃ C > 0, ∀ h : Tensor, ∀ M : ℝ, 1 ≤ M → CdBall s (gamma h) M →
      (loc (sob k)).op (loc (sob (k+1))) (eddy P Q h) (C*M) := by
  obtain ⟨a, ha, ca⟩ := cd_loc_bound (n := 4) (E := Mat 4 10) s
  obtain ⟨b, hb, cb⟩ := w.gainP k
  obtain ⟨d, hd, cd⟩ := w.gainQ k
  have : (5 : ℝ) ≤ s := by exact_mod_cast hs
  have prod : SobProd 4 s (k+1) (k+1) :=
    .inl ⟨by positivity, by exact_mod_cast hk, le_rfl, by push_cast; linarith only [this]⟩
  obtain ⟨c, hc, cc⟩ := bilin_loc_bound mv prod
  refine ⟨d + c*a*b + 1, by positivity, fun h M hm cg =>
    Gauge.op_of_unit (loc_valid _) (loc_valid _) (fun _ _ _ => map_smul ..) ?_⟩
  intro f hf
  refine LocBall.mono (LocBall.sub (cd hf) (cc (ca cg) (cb hf))) ?_
  calc
    _ = d + c*a*b*M := by ring
    _ ≤ d*M + c*a*b*M := by gcongr; exact le_mul_of_one_le_right hd hm
    _ ≤ _ := by rw [← add_mul]; gcongr 1; linarith

private lemma bootstrap (w : Weave S P Q) (hs : 5 ≤ s) {a : ℝ} (ha : 0 < a)
    {k} (hk : k ≤ s) :
    ∃ C > 0, ∀ h : Tensor, ∀ M : ℝ, 1 ≤ M → CdBall s (gamma h) M →
      ∀ ⦃f y r⦄, LocBall (sob k) f r → CdBall 0 y (2*(a*r)) → y = f + eddy P Q h y →
        LocBall (sob k) y (C * M^k * r) := by
  induction k with
  | zero =>
    obtain ⟨b, hb, cb⟩ := cd_loc_bound (n := 4) (E := V 4) 0
    refine ⟨b*2*a, by positivity, fun _ _ _ _ _ _ _ _ hy _ => (cb hy).mono ?_⟩
    rw [pow_zero, mul_one, mul_assoc, mul_assoc]
  | succ k ih =>
    obtain ⟨b, hb, cb⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨c, hc, cc⟩ := eddy_gain w hs hk
    refine ⟨1+c*b, by positivity, fun h M hm cg f y r hf hy e => ?_⟩
    push_cast at hf ⊢
    have hy' := cb h M hm cg (hf.of_le (le_add_of_nonneg_right zero_le_one)) hy e
    rw [e]
    refine (hf.add ((cc h M hm cg).2 hy')).mono ?_
    rw [add_mul, one_mul, add_mul]
    exact add_le_add (le_mul_of_one_le_left hf.nonneg (one_le_pow₀ hm))
      (by rw [pow_succ]; exact le_of_eq (by ring))

/-- Resilience in a single cell. -/
def Calm (S : Set (V 4)) (s : ℕ) (g : Tensor) (ε C : ℝ) : Prop :=
  ∀ h : Tensor, ∀ M : ℝ, 1 ≤ M → CdBall s (gamma h) M →
    (∀ x ∈ S, ‖gamma h x - gamma g x‖ ≤ ε) → ∃ B, Inverse S h s B (C * M ^ s)

lemma Weave.calm (w : Weave S P Q) (hs : 5 ≤ s)
    {g : Tensor} (hg : IsCd 0 (gamma g)) (he : (dock S).op (dock S) (eddy P Q g) (1/4)) :
    ∃ ε > 0, ∃ C > 0, Calm S s g ε C := by
  obtain ⟨ε, hε, he⟩ := stable w hg he
  obtain ⟨a, ha, ca⟩ := loc_cd_bound (n := 4) (k := 0) (s := 5) (E := V 4) (by norm_num)
  choose b hb cb using fun k : Iic s => bootstrap w hs ha k.prop
  have gain := w.gainP
  unfold Gain Gauge.mem at gain
  choose c hc using gain
  obtain ⟨C, hC⟩ := _root_.Finite.exists_le fun k : Iic s => c k * b k
  refine ⟨ε, hε, max C 1, by positivity, fun h M hm cg hbnd => ?_⟩
  have hh : IsCd 0 (gamma h) := cg.isCd.of_le (by simp)
  obtain ⟨R, hR⟩ := neumann dock_valid dock_complete
    (fun _ h => cdGauge_separated 0 h.2) _ (he h hh hbnd)
  refine ⟨P ∘ₗ R, ⟨?_⟩⟩
  intro t ht hs f r hf bf
  rw [LinearMap.comp_apply]
  have low : (5 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨d, eq⟩ := hR (dock_iff.mpr ⟨within_iff.mpr hf, ca (bf.of_le low)⟩)
  let k : Iic s := ⟨t, hs⟩
  have br : LocBall (sob t) (R f) (b k * M^t * r) := cb k h M hm cg bf d.2 eq
  refine ⟨within_iff.mp (w.dockP.choose_spec.2 d).1,
    LocBall.mono ((hc t).2 br) ?_, ?_⟩
  · have := bf.nonneg
    rw [← mul_assoc, ← mul_assoc]
    gcongr
    exact (hC k).trans (le_max_left ..)
  · rw [divert_eq, w.identity d.1 (br.of_le low).mem,
      ← add_sub_assoc, add_comm, ← sub_sub_eq_add_sub]
    exact sub_eq_iff_eq_add.mpr eq

end

/-!
## Superposition of parametrices and the density argument

The parametrix is a pair (P, Q) producing a flux and a smooth error.
Apply the density lemma in **sup norm** just to finitely many markers
for that error. This lets us modify the pair by smooth finite-rank pieces
until the error after accounting for connection is contracting.
All support and higher mapping properties are preserved.
-/

section

open _root_.Set Cyl Render Micro
open scoped _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open _root_.Matrix

lemma flat_apply (t : Tensor) {x} (hx : x ≠ 0) :
    flat t x = (∑ i, EAlg.q i *ᵥ rpd i t x) -
      (2 : ℝ) • ∑ i, dir x i • (EAlg.q i *ᵥ t x) :=
  puncture_eq _ hx

lemma flat_add {t u : Tensor} (ht : IsCd 1 t) (hu : IsCd 1 u) :
    flat (t + u) = flat t + flat u := by
  funext x
  by_cases hx : x = 0
  · simp [hx, flat]
  simp only [Pi.add_apply, flat_apply _ hx, rpd_add _ ht hu, mulVec_add,
    smul_add, Finset.sum_add_distrib]
  exact add_sub_add_comm ..

lemma flat_smul (a : ℝ) (t : Tensor) : flat (a • t) = a • flat t := by
  funext x
  by_cases hx : x = 0
  · simp [hx, flat]
  simp only [Pi.smul_apply, flat_apply _ hx, rpd_const_smul, mulVec_smul, smul_comm _ a,
    ← Finset.smul_sum, smul_sub]

lemma flat_zero : flat 0 = 0 := by simpa using flat_smul 0 0

local notation "H" s:arg => loc (sob s)

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def Wipes (T : VField →ₗ[ℝ] V 4 → X) : Prop :=
  ∀ s, ((H 0).op (H s)).mem T

variable {T : VField →ₗ[ℝ] V 4 → X}

lemma Wipes.gain (h : Wipes T) : Gain T := by
  intro k
  obtain ⟨a, ha, h⟩ := h (k+1)
  exact ⟨a, ha, fun _ _ hf => h (LocBall.of_le hf k.cast_nonneg)⟩

lemma Wipes.cd (h : Wipes T) (k : ℕ) : ((H 0).op (cdGauge k)).mem T := by
  obtain ⟨a, ha, c⟩ := loc_cd_bound (n := 4) (E := X) (k := k) (s := k+3) (by push_cast; linarith)
  obtain ⟨b, hb, h⟩ := h (k+3)
  refine ⟨a*b, mul_nonneg ha.le hb, fun _ _ hf => ?_⟩
  rw [mul_assoc]
  exact c (h hf)

lemma Gain.cd (h : Gain T) {f : VField} (hf : (H 5).mem f) : IsCd 1 (T f) := by
  obtain ⟨a, h⟩ := h 5
  push_cast at h
  have hb := LocBall.isCd_of_lt (k := 1) (h.2 hf.choose_spec) (by norm_num)
  simpa using hb
end

/-- A local parametrix on one patch. -/
structure Spool (S U : Set (V 4)) (χ : V 4 → ℝ) (P : Flux) (Q : Force) : Prop where
  gain : Gain P
  wipes : Wipes Q
  cost : ((dock S).op (dock S)).mem P
  core : ∃ K, IsCompact K ∧ K ⊆ U ∧
    ∀ ⦃f : VField⦄, (dock S).mem f → Within K (Q f)
  identity ⦃f : VField⦄ : Within S f → (H 5).mem f → flat (P f) = χ • f - Q f

variable {S U : Set (V 4)} {χ χ' : V 4 → ℝ} {P P' : Flux} {Q Q' : Force}

lemma Spool.zero : Spool S U 0 0 0 where
  gain _ := ((loc_valid _).op (loc_valid _)).zero_mem
  wipes _ := ((loc_valid _).op (loc_valid _)).zero_mem
  cost := (dock_valid.op dock_valid).zero_mem
  core := ⟨∅, isCompact_empty, empty_subset _, fun _ _ _ _ => rfl⟩
  identity _ _ := by simp [flat_zero]

lemma Spool.add (h : Spool S U χ P Q) (k : Spool S U χ' P' Q') :
    Spool S U (χ+χ') (P+P') (Q+Q') where
  gain n := ((loc_valid _).op (loc_valid _)).add_mem (h.gain n) (k.gain n)
  wipes n := ((loc_valid _).op (loc_valid _)).add_mem (h.wipes n) (k.wipes n)
  cost := (dock_valid.op dock_valid).add_mem h.cost k.cost
  core := by
    obtain ⟨K, hK, s, t⟩ := h.core
    obtain ⟨L, hL, u, v⟩ := k.core
    refine ⟨_, hK.union hL, union_subset s u, ?_⟩
    intro f hf x hx
    rw [LinearMap.add_apply, Pi.add_apply, t hf (mt Or.inl hx), v hf (mt Or.inr hx), add_zero]
  identity _ hs hf := by
    rw [LinearMap.add_apply, LinearMap.add_apply, flat_add (h.gain.cd hf) (k.gain.cd hf),
      h.identity hs hf, k.identity hs hf, add_smul, add_sub_add_comm]

lemma Spool.one (h : Spool S U χ P Q) (eq : ∀ x ∈ S, χ x = 1) :
    Spool S U 1 P Q := { h with
      identity := fun {f} hs hf => by
        have : χ • f = f := by
          funext x
          change χ x • f x = _
          by_cases hx : x ∈ S
          · rw [eq x hx, one_smul]
          rw [hs hx, smul_zero]
        rw [h.identity hs hf, this, one_smul] }

lemma Spool.weave (h : Spool S U 1 P Q) : Weave S P Q :=
  ⟨h.cost, h.gain, h.wipes.gain, fun hs hf => by simpa only [one_smul] using h.identity hs hf⟩

private lemma dock_low : ((dock S).op (H 0)).mem (id : VField → VField) := by
  obtain ⟨a, ha, h⟩ := cd_loc_bound (n := 4) (E := V 4) 0
  push_cast at h
  exact ⟨a, ha.le, fun _ _ hf => h hf.2⟩

lemma Wipes.sup {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {T : VField →ₗ[ℝ] V 4 → X} (h : Wipes T) (k) :
    ((dock S).op (cdGauge k)).mem T := by
  obtain ⟨a, h⟩ := h.cd k
  obtain ⟨b, k⟩ := dock_low (S := S)
  exact ⟨_, Gauge.op_comp h k⟩

variable {g : Tensor}

private lemma eddy_mem (h : Spool S U χ P Q) (hs : U ⊆ S)
    (hg : (cdGauge 0).mem (gamma g)) {f} (hf : dock S f 1) :
    (dock S).mem (eddy P Q g f) := by
  obtain ⟨K, _, hK, k⟩ := h.core
  have hP := dock_iff.mp (h.cost.choose_spec.2 hf)
  apply dock_valid.sub_mem
  · exact ⟨_, fun _ hx => k ⟨_, hf⟩ (fun hk => hx (hs (hK hk))), (h.wipes.sup 0).choose_spec.2 hf⟩
  · exact ⟨_, hP.1.wind g, CdBall.bilinear mv hg.choose_spec hP.2⟩

private lemma eddy_add (P P' : Flux) (Q Q' : Force) (g : Tensor) (f : VField) :
    eddy (P+P') (Q+Q') g f = eddy P Q g f + eddy P' Q' g f := by
  change Q f + Q' f - wind g (P f + P' f) = _
  rw [map_add, add_sub_add_comm]
  rfl

/-- Can correct this target to arbitrarily small error. -/
private def Catch (S U : Set (V 4)) (g : Tensor) (A : VField → VField) : Prop :=
  ∀ ε > 0, ∃ P Q, Spool S U 0 P Q ∧ ∀ ⦃f⦄, dock S f 1 →
    ∀ x, ‖A f x + eddy P Q g f x‖ ≤ ε

private lemma Catch.add {A B} (h : Catch S U g A) (k : Catch S U g B) :
    Catch S U g (fun f x => A f x + B f x) := by
  intro ε he
  obtain ⟨P, Q, h, a⟩ := h _ (half_pos he)
  obtain ⟨R, T, k, b⟩ := k _ (half_pos he)
  refine ⟨P+R, Q+T, by simpa only [zero_add] using h.add k, fun f hf x => ?_⟩
  rw [eddy_add, Pi.add_apply, add_add_add_comm]
  exact (norm_add_le ..).trans (by simpa only [add_halves] using add_le_add (a hf x) (b hf x))

private lemma Catch.sum {ι : Type} (t : Finset ι) {A : ι → VField → VField}
    (h : ∀ i, Catch S U g (A i)) :
    Catch S U g (fun f x => ∑ i ∈ t, A i f x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro ε he
    exact ⟨0, 0, Spool.zero, by simpa [eddy] using fun (f : VField) (_ : dock S f 1) => he.le⟩
  | insert i t hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- Sup-norm density for smooth errors compactly supported in U. -/
def Drain (g : Tensor) (U : Set (V 4)) : Prop :=
  ∀ (χ : V 4 → ℝ), Mask χ → tsupport χ ⊆ U → ∀ v : V 4, ∀ ε > 0,
    ∃ t : Tensor,
      (∃ K, IsCompact K ∧ K ⊆ U ∧ Within K t ∧ Within K (-flat t)) ∧
      (∀ s, (H s).mem t ∧ (H s).mem (-flat t)) ∧
      (∀ x, ‖χ x • v - divert g t x‖ ≤ ε)

private lemma wipes_rank {L : VField →ₗ[ℝ] ℝ} (h : ((H 0).op Gauge.ofNorm).mem L)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {t : V 4 → X} (ht : ∀ s, (H s).mem t) :
    Wipes (L.smulRight t) := by
  intro s
  obtain ⟨a, ha⟩ := ht s
  obtain ⟨b, hb, h⟩ := h
  refine ⟨a*b, mul_nonneg (LocBall.nonneg ha) hb, ?_⟩
  intro f r hf
  rw [mul_assoc, mul_comm]
  exact (LocBall.smul ha (L f)).mono (mul_le_mul_of_nonneg_right (h hf) (LocBall.nonneg ha))

private lemma Catch.rank (hd : Drain g U) (hs : U ⊆ S)
    {L : VField →ₗ[ℝ] ℝ} (h : ((H 0).op Gauge.ofNorm).mem L)
    (hc : Mask χ) (hu : tsupport χ ⊆ U) (v : V 4) :
    Catch S U g (fun f x => L f • (χ x • v)) := by
  intro ε he
  have h' : ((dock S).op Gauge.ofNorm).mem L :=
    ⟨_, Gauge.op_comp h.choose_spec dock_low.choose_spec⟩
  obtain ⟨a, ha, b⟩ := h'
  obtain ⟨t, ⟨K, hK, k, sj, sk⟩, ht, eq⟩ := hd χ hc hu v (ε / (a+1)) (by positivity)
  have w := wipes_rank h (fun s => (ht s).1)
  refine ⟨L.smulRight t, L.smulRight (-flat t),
    ⟨w.gain, wipes_rank h (fun s => (ht s).2), ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨c, cp, w⟩ := w.sup (S := S) 0
    refine ⟨c, cp, fun f _ hf => ⟨fun x hx => ?_, w hf⟩⟩
    change L f • t x = 0
    rw [sj (fun hy => hx (hs (k hy))), smul_zero]
  · refine ⟨_, hK, k, fun f _ x hx => ?_⟩
    change L f • (-flat t) x = 0
    rw [sk hx, smul_zero]
  · intro f _ _
    simp [flat_smul]
  · intro f hf x
    have hL : ‖L f‖ ≤ a + 1 :=
      (show ‖L f‖ ≤ a * 1 from b hf).trans (by rw [mul_one]; exact (lt_add_one a).le)
    change ‖L f • (χ x • v) + (L f • -flat t - wind g (L f • t)) x‖ ≤ ε
    rw [map_smul, ← smul_sub, sub_eq_add_neg, ← neg_add_rev, ← divert_eq, Pi.smul_apply,
      Pi.neg_apply, ← smul_add,
      ← sub_eq_add_neg, norm_smul]
    exact (mul_le_mul hL (eq x) (norm_nonneg _) (by positivity)).trans
      (mul_div_cancel₀ _ (by positivity)).le

private lemma Catch.marker (hd : Drain g U) (hs : U ⊆ S) (h : Wipes Q)
    (hc : Mask χ) (hu : tsupport χ ⊆ U) (y : V 4) :
    Catch S U g (fun f x => χ x • Q f y) := by
  have eq (a : ℝ) (z : V 4) : a • z = ∑ i, z i • (a • Pi.single i (1 : ℝ) : V 4) := by
    ext
    simp [Finset.sum_apply, Pi.single_apply, mul_comm]
  conv => arg 4; ext f x; rw [eq]
  refine Catch.sum _ fun i => ?_
  let L := LinearMap.proj i ∘ₗ LinearMap.proj y ∘ₗ Q
  refine Catch.rank hd hs (L := L) ?_ hc hu _
  obtain ⟨a, ha, h⟩ := h.cd 0
  exact ⟨_, ha, fun _ _ hf => (norm_le_pi_norm _ i).trans (CdBall.eval (h hf) y)⟩

open _root_.Filter Topology

private lemma oscill (a : ℝ) {ε} (he : 0 < ε) {y : V 4} (hy : y ≠ 0) :
    ∀ᶠ x in 𝓝 y, ∀ q : VField, CdBall 1 q a → ‖q x - q y‖ ≤ ε := by
  let b (z : V 4) := max 1 (rad z)⁻¹ ^ 1 * a
  have hc : ContinuousAt b y :=
    ((continuousAt_const.max
      (continuous_rad.continuousAt.inv₀ (rad_pos_iff.mpr hy).ne')).pow 1).mul continuousAt_const
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_ne_nhds hy).and (hc.eventually (gt_mem_nhds (lt_add_one _))))
  have ht : Tendsto (fun x => (b y + 1)*‖x-y‖) (𝓝 y) (𝓝 0) := by
    simpa using ((show Tendsto id (𝓝 y) _ from tendsto_id).sub
      (tendsto_const_nhds (x := y))).norm.const_mul (b y + 1)
  filter_upwards [Metric.ball_mem_nhds y hr, ht.eventually (gt_mem_nhds he)] with x hx hε q hq
  refine ((convex_ball y r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hq.isCd.differentiableAt (h z hz).1 (by decide)) ?_
    (Metric.mem_ball_self hr) hx).trans hε.le
  intro z hz
  obtain ⟨hne, hb⟩ := h z hz
  refine le_trans ?_ hb.le
  refine (fderiv_le_jnorm le_rfl).trans ((jnorm_le_cnorm hq.isCd hne).trans ?_)
  exact mul_le_mul_of_nonneg_left (hq.bound hne) (by positivity)

private lemma Spool.catch (h : Spool S U χ P Q) (hc : Canal S U) (hd : Drain g U) :
    Catch S U g Q := by
  obtain ⟨K, hK, k, s⟩ := h.core
  obtain ⟨a, _, b⟩ := h.wipes.sup (S := S) 1
  intro ε he
  let A (y : K) := U ∩ {x | ∀ q : VField, CdBall 1 q (a*1) → ‖q x - q y‖ ≤ ε/2}
  have hk := k.trans hc.inner
  obtain ⟨t, φ, one, le, hn, mask, sub⟩ := bank_partition hK (hk.trans hc.bank) A fun y =>
    inter_mem (hc.core.mem_nhds (k y.prop))
      (oscill _ (half_pos he) (hc.punctured (hk y.prop)))
  let y (i : t) : V 4 := (i : K)
  let B (f : VField) (x) := ∑ i, φ i x • Q f (y i)
  have hb : Catch S U g B :=
    Catch.sum _ fun i => .marker hd hc.inner h.wipes (mask i) ((sub i).trans inter_subset_left) _
  obtain ⟨R, T, hr, bound⟩ := hb _ (half_pos he)
  refine ⟨_, _, hr, fun f hf x => ?_⟩
  have eq : (∑ i, φ i x) • Q f x = Q f x := by
    by_cases hx : x ∈ K
    · rw [one x hx, one_smul]
    rw [s ⟨_, hf⟩ hx, smul_zero]
  have close : ‖Q f x - B f x‖ ≤ ε/2 := by
    rw [← eq, Finset.sum_smul]
    unfold B
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ (fun i _ => ?_)).trans (show ∑ i, φ i x * (ε/2) ≤ _ from by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (half_pos he).le (le x))
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hn i x)]
    by_cases hz : φ i x = 0
    · rw [hz, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left ((sub i (subset_closure hz)).2 _ (b hf)) (hn i x)
  rw [← sub_add_cancel (Q f x) (B f x), add_assoc]
  exact (norm_add_le ..).trans ((add_le_add close (bound hf x)).trans_eq (add_halves ε))

/-- Short fluxes modulo smooth errors. -/
def Threaded (S U : Set (V 4)) (χ : V 4 → ℝ) : Prop :=
  ∀ ε > 0, ∃ P Q, Spool S U χ P Q ∧ (dock S).op (dock S) P ε

lemma Threaded.calm [DilationAPI] [TorBoxAPI] (ht : Threaded S U 1) (hc : Canal S U)
    (hd : Drain g U) (hg : (cdGauge 0).mem (gamma g)) {s : ℕ} (hs : 5 ≤ s) :
    ∃ ε > 0, ∃ C > 0, Calm S s g ε C := by
  obtain ⟨a, b⟩ := hg
  have ha := CdBall.nonneg b
  obtain ⟨P, Q, h, p⟩ := ht ((1/8) / (‖mv‖ * a + 1)) (by positivity)
  obtain ⟨R, T, k, q⟩ := h.catch hc hd (1/8) (by norm_num)
  have w := h.add k
  rw [add_zero] at w
  refine w.weave.calm hs (by simpa using CdBall.isCd b) ?_
  refine Gauge.op_of_unit dock_valid dock_valid (fun _ _ _ => map_smul ..) ?_
  intro f hf
  obtain ⟨r, d⟩ := eddy_mem w hc.inner ⟨_, b⟩ hf
  obtain ⟨supp, cd⟩ := dock_iff.mp d
  refine dock_iff.mpr ⟨supp, cd_sup (by simpa using cd.isCd) ?_⟩
  intro x
  have low : ‖wind g (P f) x‖ ≤ 1/8 := by
    refine ((CdBall.bilinear mv b (dock_iff.mp (p.2 hf)).2).eval x).trans ?_
    rw [pow_zero, one_mul, mul_one, ← mul_assoc, ← mul_div_assoc]
    rw [div_le_iff₀ (by positivity)]
    linarith only
  rw [eddy_add, Pi.add_apply]
  change ‖Q f x - wind g (P f) x + _‖ ≤ _
  rw [sub_add_eq_add_sub]
  exact (norm_sub_le ..).trans ((add_le_add (q hf x) low).trans (by norm_num))

lemma Threaded.add (h : Threaded S U χ) (k : Threaded S U χ') :
    Threaded S U (χ+χ') := by
  intro ε he
  obtain ⟨_, _, h, p⟩ := h _ (half_pos he)
  obtain ⟨_, _, k, q⟩ := k _ (half_pos he)
  exact ⟨_, _, h.add k, (add_halves ε) ▸ (dock_valid.op dock_valid).add p q⟩

lemma Threaded.glue {ι : Type} [Fintype ι] {χ : ι → V 4 → ℝ}
    (eq : ∀ x ∈ S, ∑ i, χ i x = 1) (h : ∀ i, Threaded S U (χ i)) :
    Threaded S U 1 := by
  have sum (t : Finset ι) : Threaded S U (∑ i ∈ t, χ i) := by
    classical
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact fun _ he => ⟨_, _, Spool.zero, (dock_valid.op dock_valid).zero_of_nonneg he.le⟩
    | insert i t hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih
  intro ε he
  obtain ⟨_, _, k, p⟩ := sum Finset.univ _ he
  exact ⟨_, _, k.one (by simpa only [Finset.sum_apply] using eq), p⟩

end

/-!
## Building the parametrix

We adapt the advancing-tube divergence correction (also used
for cap stresses). Transport a short distance along a smooth family
of straight velocities. There is an explicit construction respecting
symmetry, with a derivative gain (`Tube`). It leaves a smooth error
in the interior. The direction of travel is localization-dependent;
also at corners it was essential to find a common inward direction.

Apply density, from regularity for the weak Killing operator and
exclusion of Killing fields.
-/

section

open _root_.Set Cyl Render Micro
open scoped _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open _root_.Matrix _root_.Filter Topology EAlg

variable {S U : Set (V 4)} {x : V 4} {t u g : Tensor}

lemma flat_congr (h : t =ᶠ[𝓝 x] u) : flat t x = flat u x := by
  by_cases hx : x = 0
  · simp [hx, flat]
  unfold flat
  rw [puncture_eq _ hx, puncture_eq _ hx, rj1_congr h, h.eq_of_nhds]

lemma Within.flat (ht : Within S t) (hc : IsClosed S) : Within S (Bog.flat t) := by
  intro x hx
  have h : t =ᶠ[𝓝 x] 0 := (hc.isOpen_compl.eventually_mem hx).mono fun _ hy => ht hy
  rw [flat_congr h, flat_zero]
  rfl

private def scale (u : Tensor) : Tensor := fun x => rad x ^ 2 • u x

lemma flat_phys (hx : x ≠ 0) (hu : DifferentiableAt ℝ u x) :
    flat (fun y => rad y ^ 2 • u y) x = rad x ^ 3 • ∑ i, q i *ᵥ pd i u x := by
  have h := divert_physical hx 0 hu
  rw [divert_eq, Pi.add_apply, wind_apply, gamma, puncture_eq _ hx] at h
  change (chr (rj1 0 x)) *ᵥ (rad x ^ 2 • u x) + _ = _ at h
  rw [rj1, chr_scale, mulVec_smul, smul_mulVec, ← mul_smul, ← pow_succ, dvg, smul_add] at h
  exact add_left_cancel h

private lemma smooth_flat (hx : x ≠ 0) (hu : ContDiff ℝ ∞ u) :
    ContDiffAt ℝ ∞ (flat (scale u)) x := by
  have eq := (eventually_ne_nhds hx).mono fun y hy =>
    flat_phys hy (hu.differentiable (by decide) y)
  refine ContDiffAt.congr_of_eventuallyEq ?_ eq
  exact ((contDiffAt_rad hx).pow 3).smul (.sum fun i _ =>
    (mv (q i)).contDiff.comp_contDiffAt _ (hu.pd i (by simp)).contDiffAt)

private lemma smooth_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : V 4 → E}
    (hf : Annular f) (cd : ∀ x : V 4, x ≠ 0 → ContDiffAt ℝ ∞ f x) (s : ℝ) :
    (loc (sob s)).mem f := by
  obtain ⟨n, hn⟩ := exists_nat_ge s
  exact loc_mem_of_cd (hf.cd_mem ((hf.isCd (hf.smooth_off cd)).of_le
    (show (n : ℕ∞ω) ≤ ∞ by exact WithTop.coe_le_coe.mpr le_top))) hn

private def inner (χ : V 4 → ℝ) : V 4 → ℝ := fun x => χ x * (rad x ^ 3)⁻¹

variable {χ : V 4 → ℝ}

private lemma inner_mask (h : Mask χ) : Mask (inner χ) :=
  h.mul_off (θ := fun x => (rad x ^ 3)⁻¹) fun _ hx =>
    ((contDiffAt_rad hx).pow 3).inv (pow_ne_zero _ (rad_pos_iff.mpr hx).ne')

private lemma inner_mul (h : Mask χ) (x : V 4) : rad x ^ 3 * inner χ x = χ x := by
  by_cases hx : x = 0
  · simp [hx, h.at_zero]
  rw [inner, mul_comm (χ x), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (rad_pos_iff.mpr hx).ne'), one_mul]

private lemma larger [Coord.KillingAPI] (hc : Canal S U) (hg : Good g)
    (hd : IsCd 16 g) (hw : Witness g U) : Coord.NoKilling (met g) U := by
  obtain ⟨x, r, hr, hs, hw⟩ := hw
  refine Coord.NoSymmetry.larger hw Metric.isOpen_ball ⟨x, Metric.mem_ball_self hr⟩
    hc.core hc.connected.isPreconnected ?_ hs
  intro y hy
  have hn := hc.punctured (hc.inner hy)
  exact ⟨(EAlg.mat.contDiff.comp_contDiffAt _ (hd.contDiffAt hn)).of_le (by decide),
    .of_forall fun _ => isSymm_mat _, det_ne_of_good hg hn⟩

lemma drain [Coord.KillingAPI] (hc : Canal S U) (hg : Good g) (hd : IsCd 16 g)
    (hw : Witness g U) : Drain g U := by
  intro χ hχ hsub v ε he
  have nz := hc.inner.trans hc.punctured
  have ok : Weak.Healthy 16 U g :=
    ⟨fun _ hx => hd.contDiffAt (nz hx), fun _ hx => det_ne_of_good hg (nz hx)⟩
  have hv : Weak.Test 0 U (fun x => inner χ x • v) := by
    refine ⟨((inner_mask hχ).smooth.smul contDiff_const).of_le (by decide), ?_⟩
    have sub : tsupport (fun x => inner χ x • v) ⊆ tsupport χ := by
      refine closure_mono ?_
      intro x hx hz
      exact hx (by dsimp [inner]; rw [hz, zero_mul, zero_smul])
    exact ⟨hχ.annular.compact.of_isClosed_subset (isClosed_tsupport _) sub, sub.trans hsub⟩
  obtain ⟨u, hu, h, -⟩ := Weak.density_zero hc.core ok (larger hc hg hd hw) hv 0
    (fun _ => hc.connected.nonempty) he
  obtain ⟨K, k⟩ := hu.inside
  have z : (0 : V 4) ∉ tsupport u := fun hz => nz (k hz) rfl
  have s : Within (tsupport u) (scale u) := by
    intro x hx
    rw [scale, image_eq_zero_of_notMem_tsupport hx, smul_zero]
  have t : Within (tsupport u) (-flat (scale u)) :=
    fun _ hx => by rw [Pi.neg_apply, s.flat (isClosed_tsupport _) hx, neg_zero]
  refine ⟨_, ⟨_, K, k, s, t⟩, fun a =>
    ⟨smooth_mem ⟨_, K, z, within_iff.mp s⟩
      (fun _ hx => ((contDiffAt_rad hx).pow 2).smul hu.cd.contDiffAt) _,
     smooth_mem ⟨_, K, z, within_iff.mp t⟩ (fun _ hx => (smooth_flat hx hu.cd).neg) _⟩, ?_⟩
  intro x
  rw [norm_sub_rev]
  by_cases hx : x ∈ U
  · have hr := (rad_pos_iff.mpr (nz hx)).le
    have hb : rad x ≤ 1 := by
      have h := rad_le x
      norm_num at h
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)] at h
      linarith only [h, hc.small (hc.inner hx)]
    unfold scale
    rw [divert_physical (nz hx) _ (hu.cd.differentiable (by decide) x),
      ← inner_mul hχ x, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hr _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr hb)).trans (h x)
  · have hs : x ∉ tsupport u := fun h => hx (k h)
    have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsub h))
    rw [divert_eq, Pi.add_apply, s.flat (isClosed_tsupport _) hs, s.wind g hs,
      hz, zero_smul, add_zero, sub_zero, norm_zero]
    exact he.le

/-! ## One chute -/

abbrev Walls := V 4 → Mat 4 4

/-- Data on one patch. Transport in directions from K for a short time;
the plate will cut off the output. -/
structure Shuttle (S U : Set (V 4)) (χ : V 4 → ℝ) where
  D : Set (V 4)
  K : Set (V 4)
  compact : IsCompact K
  sub : K ⊆ D
  chute : Chute S U (tsupport χ) D
  mask : Mask χ
  η : V 4 → ℝ
  plate : Mask η
  cut : ∀ᶠ x in 𝓝ˢ S, η x = 1
  P : ℝ → VField →ₗ[ℝ] Walls
  Q : ℝ → Force
  pipe : Tube.Pipe K P Q

namespace Shuttle

local notation "H" s:arg => loc (sob s)
local notation "T" s:arg => torGauge (sob s)

private def feed (χ : V 4 → ℝ) : Force := look 0 (inner χ)

variable (w : Shuttle S U χ)

private def out (n : ℕ) : V 4 → ℝ := fun x => w.η x * rad x ^ n

private def wrap : Walls →ₗ[ℝ] Tensor :=
  (LinearMap.pi fun x => dualTen.toLinearMap ∘ₗ LinearMap.proj x) ∘ₗ patch 0 (w.out 2)

private def flux (r : ℝ) : Flux := w.wrap ∘ₗ w.P r ∘ₗ feed χ

private def tail (r : ℝ) : Force := patch 0 (w.out 3) ∘ₗ w.Q r ∘ₗ feed χ

private lemma outer (n : ℕ) : Mask (w.out n) :=
  w.plate.mul_off (θ := fun x => rad x ^ n) fun _ hx => (contDiffAt_rad hx).pow n

variable {r : ℝ} {f : VField}

section
variable [DilationAPI]

private lemma feed_est (h : Mask χ) (s : ℝ) : ((H s).op (T s)).mem (feed χ) := by
  obtain ⟨a, ha, b⟩ := look_loc_bound (E := V 4) (inner_mask h) s
  exact ⟨_, ha.le, fun _ _ hf => b hf _⟩

private lemma wrap_est (s : ℝ) : ((T s).op (H s)).mem w.wrap := by
  obtain ⟨a, ha, b⟩ := patch_loc_bound (E := Mat 4 4) (w.outer 2) s
  refine ⟨‖dualTen‖ * a, by positivity, fun _ _ hf => ?_⟩
  rw [mul_assoc]
  exact (b hf 0).clm dualTen

private lemma gain (hr : r ∈ Ioc 0 1) : Gain (w.flux r) := by
  intro k
  have h := Gauge.op_comp (w.wrap_est _).choose_spec
    (Gauge.op_comp ((w.pipe.gain k).choose_spec.2 _ hr) (feed_est w.mask _).choose_spec)
  exact ⟨_, h⟩

private lemma wipes (hr : r ∈ Ioc 0 1) : Wipes (w.tail r) := by
  intro s
  have p : ((T s).op (H s)).mem (patch (E := V 4) 0 (w.out 3)) := by
    obtain ⟨a, ha, b⟩ := patch_loc_bound (E := V 4) (w.outer 3) s
    exact ⟨_, ha.le, fun _ _ hf => b hf _⟩
  have h := Gauge.op_comp p.choose_spec (Gauge.op_comp
    (w.pipe.smoothing 0 s hr).choose_spec (feed_est w.mask _).choose_spec)
  exact ⟨_, h⟩

end

private lemma feed_eq (hx : ‖x‖ < 1/2) : feed χ f x = inner χ x • f x := by
  rw [feed, look_eq _ _ _ hx, dy_zero]

private lemma per : TPer (feed χ f) := tPer_look _ _ _

private lemma cont (h : Mask χ) (hf : IsCd 0 f) : Continuous (feed χ f) :=
  (contDiff_look (inner_mask h) (by decide) 0 hf).continuous

private lemma wrap_eq (m : Walls) (x : V 4) :
    w.wrap m x = w.out 2 x • dualTen (m x) := by
  change dualTen (patch 0 _ _ _) = _
  rw [patch_apply, neg_zero, dy_zero, map_smul]

private lemma tail_eq :
    w.tail r f x = w.out 3 x • w.Q r (feed χ f) x := by
  change patch 0 _ _ _ = _
  rw [patch_apply, neg_zero, dy_zero]
  rfl

private lemma origin (hf : Within S f) (hx : ‖x‖ ≤ 1/4)
    {v : V 4} (hv : v ∈ w.K) (hr : r ∈ Icc 0 1)
    (h : feed χ f (x - r • v) ≠ 0) :
    x - r • v ∈ S ∩ tsupport χ := by
  have hn : ‖x - r • v‖ < 1/2 := by
    refine (norm_sub_le ..).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    have h₁ := mul_le_of_le_one_left (norm_nonneg v) hr.2
    linarith only [hx, h₁, w.chute.short (w.sub hv)]
  rw [feed_eq hn, inner, Ne, smul_eq_zero, mul_eq_zero, not_or, not_or] at h
  exact ⟨within_iff.mp hf h.2, subset_closure h.1.1⟩

private lemma stays (hr : r ∈ Ioc 0 1) (hs : U ⊆ S)
    (hf : Within S f) (cd : IsCd 0 f) :
    Within S (w.flux r f) := by
  apply within_iff.mpr
  intro x hx
  change w.wrap (w.P r (feed χ f)) x ≠ 0 at hx
  rw [wrap_eq, Ne, smul_eq_zero, not_or] at hx
  obtain ⟨v, hv, t, ht, h⟩ := w.pipe.prop_P hr per (cont w.mask cd)
    (fun e => hx.2 (by rw [e, map_zero]))
  obtain ⟨a, b⟩ := w.origin hf ((w.outer 2).short hx.1) hv ⟨ht.1, ht.2.trans hr.2⟩ h
  rcases ht.1.eq_or_lt with rfl | ht₀
  · simpa using a
  · simpa only [sub_add_cancel] using hs (w.chute.advance b a (w.sub hv) ⟨ht₀, ht.2.trans hr.2⟩)

private lemma core (hr : r ∈ Ioc 0 1) (hc : Canal S U) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧
      ∀ ⦃f : VField⦄, Within S f → IsCd 0 f → Within K (w.tail r f) := by
  let F (p : V 4 × V 4) := p.1 + r • p.2
  refine ⟨F '' ((S ∩ tsupport χ) ×ˢ w.K),
    ((hc.compact.inter_right (isClosed_tsupport χ)).prod w.compact).image (by unfold F; fun_prop),
    ?_, ?_⟩
  · rintro _ ⟨_, ⟨⟨a, b⟩, hv⟩, rfl⟩
    exact w.chute.advance b a (w.sub hv) hr
  intro f hf cd
  apply within_iff.mpr
  intro x hx
  change w.tail r f x ≠ 0 at hx
  rw [tail_eq, Ne, smul_eq_zero, not_or] at hx
  obtain ⟨v, hv, h⟩ := w.pipe.prop_B hr per (cont w.mask cd) hx.2
  exact ⟨(x - r • v, v), ⟨w.origin hf ((w.outer 3).short hx.1) hv ⟨hr.1.le, hr.2⟩ h, hv⟩,
    sub_add_cancel ..⟩

private lemma center (m : Walls) (hm : DifferentiableAt ℝ m x)
    (hs : ∀ y, (m y).IsSymm) (hx : x ∈ S) (hz : x ≠ 0) :
    flat (w.wrap m) x =
      rad x ^ 3 • (fun j => ∑ i, pd i m x j i) := by
  let u y := dualTen (m y)
  have hu : DifferentiableAt ℝ u x := dualTen.differentiableAt.comp x hm
  have eq : (fun y => dualMat (u y)) = m :=
    funext fun y => dualMat_dualTen_of_isSymm (hs y)
  have he : w.wrap m =ᶠ[𝓝 x] fun y => rad y ^ 2 • u y := by
    filter_upwards [w.cut.filter_mono (nhds_le_nhdsSet hx)] with y hy
    rw [wrap_eq, out, hy, one_mul]
  rw [flat_congr he, flat_phys hz hu]
  congr 1
  funext j
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [q_mulVec, (isSymm_dualMat _).apply, ← pd_clm_comp _ hu, eq]

private lemma identity [DilationAPI] (hr : r ∈ Ioc 0 1) (hc : Canal S U)
    (hf : Within S f) (bf : (H 5).mem f) :
    flat (w.flux r f) = χ • f - w.tail r f := by
  have cd := LocBall.isCd bf.choose_spec
  funext x
  change _ = χ x • f x - w.tail r f x
  by_cases hx : x ∈ S
  · have b := (feed_est w.mask 5).choose_spec.2 bf.choose_spec
    have c := (w.pipe.gain 5).choose_spec.2 _ hr |>.2 b
    have eq : (fun j => ∑ i, pd i (w.P r (feed χ f)) x j i) =
        feed χ f x - w.Q r (feed χ f) x := by
      have h := TorBall.contDiff (k := 1) b (by norm_num)
      exact funext (w.pipe.identity hr per (by simpa using h) x)
    have de := (TorBall.contDiff (k := 1) c (by norm_num)).differentiable (by decide) x
    have cut : w.η x = 1 := (w.cut.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
    change flat (w.wrap (w.P r (feed χ f))) x = _
    rw [w.center _ de (w.pipe.symm _ _) hx (hc.punctured hx), eq,
      feed_eq ((hc.small hx).trans (by norm_num)), smul_sub, ← mul_smul, inner_mul w.mask,
      tail_eq, out, cut, one_mul]
  · obtain ⟨K, _, k, h⟩ := w.core hr hc
    rw [(w.stays hr hc.inner hf cd).flat hc.compact.isClosed hx,
      hf hx, h hf cd (fun hy => hx (hc.inner (k hy))), smul_zero, sub_zero]

private lemma small (hc : Canal S U) {ε} (he : 0 < ε) :
    ∃ r ∈ Ioc (0 : ℝ) 1, (dock S).op (dock S) (w.flux r) ε := by
  obtain ⟨a, _, ca⟩ := look_cd_bound (E := V 4) (inner_mask w.mask) 0
  obtain ⟨b, _, cb⟩ := w.pipe.sup
  obtain ⟨c, _, cc⟩ := patch_cd_bound (E := Mat 4 4) (l := 0)
    (w.outer 2).annular ((w.outer 2).isCd.of_le (by decide))
  let cost r := ‖dualTen‖ * (c * (b*r*(a*1)))
  have cl : Continuous cost := by unfold cost; fun_prop
  have hl : cost 0 < ε := by simpa [cost] using he
  have n : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨r, hr, h⟩ := (n.and ((cl.continuousWithinAt).eventually (gt_mem_nhds hl))).exists
  refine ⟨r, hr, Gauge.op_of_unit dock_valid dock_valid (fun _ _ _ => map_smul ..) ?_⟩
  intro f hf
  obtain ⟨s, d⟩ := dock_iff.mp hf
  have cd : IsCd 0 f := by simpa using d.isCd
  obtain ⟨⟨hm, _⟩, hb⟩ := cb _ hr per (cont w.mask cd)
    (fun x => (norm_le_jnorm ..).trans (ca 0 _ _ d x))
  have out := cc 0 _ _ (by simpa using hm) (fun x => by rw [jnorm_zero]; exact hb x)
  exact ⟨w.stays hr hc.inner s cd, (out.clm_comp dualTen).mono h.le⟩

include w in
private lemma threaded [DilationAPI] (hc : Canal S U) : Threaded S U χ := by
  intro ε he
  obtain ⟨r, hr, p⟩ := w.small hc he
  refine ⟨_, _, ⟨w.gain hr, w.wipes hr, ⟨_, p⟩, ?_, fun _ => w.identity hr hc⟩, p⟩
  obtain ⟨K, hK, k, h⟩ := w.core hr hc
  refine ⟨K, hK, k, fun f hf => ?_⟩
  obtain ⟨s, d⟩ := dock_iff.mp hf.choose_spec
  exact h s (by simpa using d.isCd)

end Shuttle

variable [Tube.API] [DilationAPI]

lemma Canal.threaded (hc : Canal S U) : Threaded S U 1 := by
  choose A ha D h using fun z : S => hc.cone z z.prop
  obtain ⟨t, χ, one, _, _, mask, sub⟩ := bank_partition hc.compact hc.bank _ ha
  obtain ⟨η, plate, cut, _⟩ := exists_mask hc.compact hc.bank
  refine Threaded.glue one fun i => ?_
  obtain ⟨K, hK, k, P, Q, pipe⟩ := Tube.API.pipe (by decide) (h i).directions (h i).exists_dir
  have chute : Chute S U (tsupport (χ i)) (D i) := { h i with
    advance := fun _ _ _ hx => (h i).advance (sub i hx) }
  exact Shuttle.threaded ⟨_, K, hK, k, chute, mask i, η, plate, cut, P, Q, pipe⟩ hc

end

/-! ## Local and compact clearance -/

section

open _root_.Set Cyl Render Micro
open scoped _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open _root_.Filter Topology

variable {g : Tensor} {p s : ℕ}

lemma gamma_scroll (j : ℤ) (g : Tensor) : gamma (scroll j g) = scroll j (gamma g) := by
  funext x
  rw [gamma, scroll_apply, gamma]
  by_cases hx : x = 0
  · simp [hx]
  rw [puncture_eq _ hx, puncture_eq _ ((dy_eq_zero _).not.mpr hx)]
  rw [scroll, rj1_dilate (by positivity)]
  rfl

private lemma echo_iff {E : Type} [AddCommGroup E] [Module ℝ E] {f : V 4 → E} :
    Echo p f ↔ scroll p f = f := funext_iff.symm

private lemma gamma_mem (hp : 0 < p) (he : Echo p g) (hg : Good g)
    (hd : IsCd (s+1) g) : (cdGauge s).mem (gamma g) := by
  have eq : Echo p (gamma g) := by rw [echo_iff, ← gamma_scroll, echo_iff.mp he]
  exact eq.cd_mem hp (isCd_puncture fun _ hx =>
    EAlg.chr_cd ((rj1_isCd hd le_rfl).contDiffAt hx) (det_ne_of_good hg hx))

private lemma gamma_close {ι : Type} {l : Filter ι} {f : ι → Tensor} {ε : ℝ}
    (hg : Good g) (hd : IsCd 16 g) (h : (cdGauge 1).Tendsto f l g) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ lock, ‖gamma (f i) x - gamma g x‖ ≤ ε := by
  apply lock_canal.compact.eventually_all
  intro x hx
  have hn : x ≠ 0 := lock_canal.punctured hx
  have d := of_cdGauge_tendsto (hd.of_le (by decide)) h x hn
  have der := (d.fderiv_right (m := 0) (by decide)).tendsto
  have j : Tendsto (fun z => rj1 (f z.1) z.2) (l ×ˢ 𝓝 x) (𝓝 (rj1 g x)) := by
    simp only [rj1_eq]
    exact d.tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun i =>
      (continuous_rad.continuousAt.tendsto.comp tendsto_snd).smul
        (((ContinuousLinearMap.apply ℝ _ (Pi.single i 1)).continuous.tendsto _).comp der))
  have j₀ := (rj1_cd (l := 0) hn (hd.contDiffAt hn) (by decide)).continuousAt.tendsto
  have c := (Gravity.chr_diff (g := rj1 g x) (det_ne_of_good hg hn)).continuousAt.tendsto
  have ht := ((c.comp j).sub ((c.comp j₀).comp tendsto_snd)).norm
  filter_upwards [ht.eventually_le_const (u := ε) (by simpa using he),
    tendsto_snd.eventually (eventually_ne_nhds hn)] with z hz hne
  rw [gamma, gamma, puncture_eq _ hne, puncture_eq _ hne]
  exact hz

lemma Inverse.mono {S} {B} {a b} (h : Inverse S g s B a) (le : a ≤ b) : Inverse S g s B b := by
  constructor
  intro t ht hs _ _ hf bf
  obtain ⟨i, j, k⟩ := h.solves ht hs hf bf
  exact ⟨i, j.mono (mul_le_mul_of_nonneg_right le bf.nonneg), k⟩

private lemma Calm.shift {f : Tensor} {ε δ C D} (h : Calm lock s g ε C)
    (le : δ ≤ ε/2) (hd : C ≤ D)
    (hf : ∀ x ∈ lock, ‖gamma f x - gamma g x‖ ≤ ε/2) :
    Calm lock s f δ D := by
  intro u M hm hu e
  obtain ⟨B, i⟩ := h u M hm hu fun x hx =>
    (norm_sub_le_norm_sub_add_norm_sub ..).trans
      ((add_le_add ((e x hx).trans le) (hf x hx)).trans_eq (add_halves ε))
  exact ⟨_, i.mono (mul_le_mul_of_nonneg_right hd (by positivity))⟩

section
variable [Coord.KillingAPI] [Tube.API] [DilationAPI] [TorBoxAPI]

lemma Canal.calm {S U} (hc : Canal S U) (hg : Good g) (hp : 0 < p) (he : Echo p g)
    (hd : IsCd 16 g) (hw : Witness g U) (hs : 5 ≤ s) :
    ∃ ε > 0, ∃ C > 0, Calm S s g ε C :=
  hc.threaded.calm hc (drain hc hg hd hw) (gamma_mem hp he hg (hd.of_le (by decide))) hs

/-- Compact clearance on a cell for all scrolls of the reference.
Contradiction with shrinking clearance along an ultrafilter; we may
restrict to finitely many scrolls. -/
private lemma calm_all {K : Set Tensor} (hp : 0 < p) (hs : 5 ≤ s) (hk : (cdGauge 1).Compact K)
    (ok : ∀ g ∈ K, Good g ∧ Echo p g ∧ IsCd 16 g ∧ SeamWitness g) :
    ∃ ε > 0, ∃ C > 0, ∀ g ∈ K, ∀ j, Calm lock s (scroll j g) ε C := by
  by_contra! h
  let d (n : ℕ) : ℝ := n + 1
  have pos (n) : 0 < d n := by unfold d; positivity
  choose f k j bad using fun n => h _ (inv_pos.mpr (pos n)) _ (pos n)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨g, kg, c⟩ := hk.lim (u := l) (.of_forall k)
  obtain ⟨hg, he, hd, hw⟩ := ok g kg
  have td : Tendsto d l atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).mono_left
    (Ultrafilter.of_le _)
  let I := Ico 0 (p : ℤ)
  have ev : ∀ᶠ n in (l : Filter ℕ), ∀ i : I, Calm lock s (scroll i (f n)) (d n)⁻¹ (d n) := by
    refine eventually_all.mpr fun i => ?_
    have gi : Good (scroll i g) := fun _ hx => hg _ ((dy_eq_zero _).not.mpr hx)
    have ei : Echo p (scroll i g) := by rw [echo_iff, scroll_comm, echo_iff.mp he]
    have ci : (cdGauge 1).Tendsto (fun n => scroll i (f n)) l (scroll i g) := by
      intro ε he
      filter_upwards [c ε he] with n hn
      rw [← map_sub]
      exact CdBall.recenter hn _
    obtain ⟨ε, he, C, _, calm⟩ := lock_canal.calm gi hp ei (hd.recenter i) (hw i) hs
    filter_upwards [gamma_close gi (hd.recenter i) ci (half_pos he),
      (tendsto_inv_atTop_zero.comp td).eventually_le_const (half_pos he),
      td.eventually (eventually_ge_atTop C)] with n h h' h''
    exact calm.shift h' h'' h
  obtain ⟨n, hn⟩ := ev.exists
  apply bad n
  have hp' : 0 < (p : ℤ) := by exact_mod_cast hp
  rw [← Int.emod_add_mul_ediv (j n) p, mul_comm, scroll_add,
    scroll_mul_of_fixed (echo_iff.mp (ok _ (k n)).2.1)]
  exact hn ⟨_, Int.emod_nonneg _ hp'.ne', Int.emod_lt_of_pos _ hp'⟩

end

/-! ## Sewing the full seam -/

private def cell (j : ℤ) : Force := putSpot 0 ∘ₗ spot j

private lemma unroll (j : ℤ) (f : VField) :
    scroll (-j) (cell j f) = putSpot j (spot j f) := by
  rw [cell, LinearMap.comp_apply, putSpot, scroll_field, recenter_patch, zero_sub, neg_neg]
  rfl

variable {f : VField}

private lemma seam_dy {x} (hx : x ∈ seam) (j : ℤ) : dy j x ∈ seam :=
  seam_smul hx (by positivity : 0 < (2 : ℝ) ^ j)

private lemma cell_within (hf : Within seam f) (j : ℤ) :
    Within lock (cell j f) := by
  apply within_iff.mpr
  intro x hx
  have h : putSpot j (spot j f) (dy j x) ≠ 0 := by
    rw [← unroll, scroll_apply, dy_neg_dy]
    exact hx
  rw [putSpot_spot, dy_neg_dy, Ne, smul_eq_zero, sq, mul_self_eq_zero, not_or] at h
  have b := mem_spotBand.mp (support_spotMask h.1)
  exact ⟨by simpa [dy_neg_dy] using seam_dy (within_iff.mp hf h.2) (-j),
    Icc_subset_Icc (by norm_num) (by norm_num) b⟩

/-- Patch so as to be linear on raw input and equivariant; when
support hypotheses hold, simply unroll and sum. -/
private def sew (η : V 4 → ℝ) : (ℤ → Tensor) →ₗ[ℝ] Tensor :=
  patchSum η ∘ₗ LinearMap.pi (fun j => look 0 η ∘ₗ LinearMap.proj j)

variable {η : V 4 → ℝ}

private lemma sew_patch (hη : Mask η) (cut : ∀ x ∈ lock, η x = 1)
    {t : Tensor} (ht : Within lock t) (j : ℤ) :
    patch j η (look 0 η t) = scroll (-j) t := by
  have eq : patch 0 η (look 0 η t) = t := by
    funext x
    rw [patch_look hη.short, neg_zero, dy_zero]
    by_cases hx : x ∈ lock
    · rw [cut x hx, one_mul, one_smul]
    rw [ht hx, smul_zero]
  simpa only [recenter_patch, scroll_field, zero_sub, neg_neg] using congrArg (recenter (-j)) eq

private lemma sew_within (hη : Mask η) (cut : ∀ x ∈ lock, η x = 1)
    {u : ℤ → Tensor} (hu : ∀ j, Within lock (u j)) :
    Within seam (sew η u) := by
  intro x hx
  change patchSum η (fun j => look 0 η (u j)) x = _
  rw [patchSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [sew_patch hη cut (hu j), scroll_apply]
  exact hu j (fun h => hx (by simpa [dy_dy_neg] using seam_dy h.1 j))

lemma divert_sum {u : ℤ → Tensor} (hu : ∀ j, IsCd 1 (u j)) (t : Finset ℤ) :
    divert g (∑ j ∈ t, u j) = ∑ j ∈ t, divert g (u j) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, (divert_linear g).zero]
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      (divert_linear g).add (hu j) (.sum (fun i _ => hu i)), ih]

lemma divert_scroll (g u : Tensor) (j : ℤ) :
    divert (scroll j g) (scroll j u) = scroll j (divert g u) :=
  divert_dilate (by positivity) g u

private lemma sew_divert (hη : Mask η) (cut : ∀ x ∈ lock, η x = 1)
    (zero : f 0 = 0) {u : ℤ → Tensor}
    (hu : ∀ j, Within lock (u j)) (hd : ∀ j, IsCd 1 (u j))
    (eq : ∀ j, divert (scroll j g) (u j) = cell j f) :
    divert g (sew η u) = f := by
  funext x
  by_cases hx : x = 0
  · rw [hx, zero, divert, puncture_at_zero]
  obtain ⟨K, n, c, z⟩ := tile_nhds hx
  obtain ⟨a, ha⟩ := hη.annular.overlaps c z
  obtain ⟨b, hb⟩ := mask_spotOut.annular.overlaps c z
  let t := a ∪ b
  have he : sew η u =ᶠ[𝓝 x] ∑ j ∈ t, scroll (-j) (u j) := by
    filter_upwards [n] with y hy
    change patchSum η (fun j => look 0 η (u j)) y = _
    rw [patchSum_eq hη.annular _ (t := t) (fun j h => Finset.mem_union_left _ (ha j y hy h)),
      Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => congrFun (sew_patch hη cut (hu j) j) y
  rw [divert_congr .rfl he,
    divert_sum (u := fun j => scroll (-j) (u j)) (fun j => (hd j).recenter _),
    Finset.sum_apply]
  refine Eq.trans ?_ (congrFun (putSpots_spot zero) x)
  rw [putSpots, patchSum_eq mask_spotOut.annular _ (t := t)
    (fun j h => Finset.mem_union_right _ (hb j x (mem_of_mem_nhds n) h))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← scroll_neg_scroll j g, divert_scroll, eq, unroll]
  rfl

private def loom (η : V 4 → ℝ) (B : Tensor → Flux) (g : Tensor) : Flux :=
  sew η ∘ₗ LinearMap.pi (fun j => B (scroll j g) ∘ₗ cell j)

private lemma loom_scroll (hη : Mask η) (B : Tensor → Flux) (he : Echo p g) (f : VField) :
    loom η B g (scroll p f) = scroll p (loom η B g f) := by
  let u (f) j := look 0 η (B (scroll j g) (putSpot 0 (spot j f)))
  change patchSum η (u (recenter p f)) = recenter p (patchSum η (u f))
  rw [recenter_patchSum hη.annular]
  exact congrArg _ (funext fun j => by
    dsimp only [u]
    rw [spot_recenter, scroll_add, echo_iff.mp he])

variable [DilationAPI]

private lemma sew_bound (hη : Mask η) (t : ℝ) :
    ∃ C > 0, ∀ (u : ℤ → Tensor) {r}, (∀ j, LocBall (sob t) (u j) r) →
      LocBall (sob t) (sew η u) (C * r) := by
  obtain ⟨a, ha, x⟩ := look_loc_bound (E := V 10) hη t
  obtain ⟨b, hb, y⟩ := patchSum_loc_bound (E := V 10) hη t
  refine ⟨b*a, by positivity, fun _ _ hu => ?_⟩
  rw [mul_assoc]
  exact y (fun j => x (hu j) _)

private lemma loom_bound (hη : Mask η) (cut : ∀ x ∈ lock, η x = 1) (s : ℕ) :
    ∃ C > 0, ∀ (g : Tensor) (B : Tensor → Flux) M, 0 ≤ M →
      (∀ j, Inverse lock (scroll j g) s (B (scroll j g)) M) →
      Inverse seam g s (loom η B g) (C*M) := by
  choose a ha x using fun t : ℕ => patch_loc_bound (n := 4) (E := V 4) mask_spotOut t
  choose b hb y using fun t : ℕ => sew_bound hη (t+1)
  obtain ⟨c, hc⟩ := _root_.Finite.exists_le fun t : Iic s => b t * a t
  refine ⟨max c 1, by positivity, fun g B M hm h => ⟨?_⟩⟩
  intro t ht hs f r hf bf
  let u j := B (scroll j g) (cell j f)
  have info (j) := (h j).solves ht hs
    (within_iff.mp (cell_within (within_iff.mpr hf) j)) (x t (bf.bound j) 0)
  have hu (j) : Within lock (u j) := within_iff.mpr (info j).1
  have hd (j) : IsCd 1 (u j) := by
    have : (5 : ℝ) ≤ t := by exact_mod_cast ht
    simpa using (info j).2.1.isCd_of_lt (k := 1) (by push_cast; linarith only [this])
  refine ⟨within_iff.mp (sew_within hη cut hu),
    (y t _ (fun j => (info j).2.1)).mono ?_,
    sew_divert hη cut bf.at_zero hu hd (fun j => (info j).2.2)⟩
  have := bf.nonneg
  rw [mul_left_comm M, ← mul_assoc, ← mul_assoc]
  gcongr
  exact (hc ⟨t, hs⟩).trans (le_max_left ..)

theorem makeAPI [Tube.API] [TorBoxAPI] [Coord.KillingAPI] : API where
  annulus {a b g p s} ha hab hb hg hp he hs hd hw := by
    have hc := band_canal ha hab hb
    obtain ⟨ε, hε, C, hC, h⟩ := hc.calm hg hp he (hd.of_le (by exact_mod_cast hs)) hw
      (show 5 ≤ s-1 by omega)
    have hi : IsCd ((↑(s-1 : ℕ)) + 1) g := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ s)]
      exact hd
    obtain ⟨r, hr⟩ := gamma_mem hp he hg hi
    obtain ⟨B, i⟩ := h g (max r 1) (le_max_right ..) (CdBall.mono hr (le_max_left ..))
      (fun _ _ => by rw [sub_self, norm_zero]; exact hε.le)
    exact ⟨B, _, by positivity, i⟩
  resilient {p s K} hp hs hk ok := by
    obtain ⟨ε, hε, C, hC, h⟩ := calm_all hp hs hk ok
    obtain ⟨η, hη, cut, _⟩ := exists_mask lock_canal.compact lock_canal.bank
    obtain ⟨D, hD, loom_est⟩ := loom_bound hη
      (fun _ hx => (cut.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds) s
    refine ⟨ε, hε, D*C, by positivity, fun g kg u M hm hu d => ?_⟩
    let B (g : Tensor) := Classical.epsilon (fun B => Inverse lock g s B (C*M^s))
    rw [mul_assoc]
    refine ⟨_, loom_est u B _ (by positivity) ?_, fun p he => loom_scroll hη B he⟩
    intro j
    refine Classical.epsilon_spec (h g kg j (scroll j u) M hm ?_ ?_)
    · rw [gamma_scroll]
      exact hu.recenter j
    · rw [gamma_scroll, gamma_scroll]
      exact fun _ hx => d _ (seam_dy hx.1 j)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Outward.Exact.Bog.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog
