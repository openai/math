module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabFrameZoomGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.BoostAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TaylorTendsJet

/-!
# Boosted jets at the red source (Mt4)

Proof of `BoostAPI`. We use the conjugacy in full phase space from Zoom.
Rather than solving directly for graph jets, we solve for jets of the
parametrization of that graph by spatial ray labels. These labels are
normalized using first-order data. In higher orders we solve the
parametrized invariance equation coefficient by coefficient; this version
of the argument uses also the nonresonance *within* the tangent action.
Finally we reparametrize back to the graph via ordinary jet inversion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Boost

set_option autoImplicit false

@[expose] public section

noncomputable section
section
open SmoothBranching.Extensions Zoom.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Zoom Taylor

variable {ι : Type} {L : Filter ι} {a k : ℕ} {P : ℝ} {r : Rates}

/-! ## Nonresonance -/

lemma b_min (hr : r.Valid a) (j : Fin 3) : r.b 0 ≤ r.speed j := by
  rw [← hr.κ_mul_α, ← hr.κ_mul_weight]
  exact mul_le_mul_of_nonneg_left (hr.weight_min j) hr.κ_pos.le

lemma lower (hr : r.Valid a) (m : Multiset (Fin 3)) :
    r.b 0 * m.card ≤ weight r.speed m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i m ih =>
    rw [weight_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]
    exact add_le_add (b_min hr i) ih

lemma upper (hr : r.Valid a) (m : Multiset (Fin 3)) (hp : 0 ∉ m) :
    weight r.speed m ≤ r.b 1 * m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i m ih =>
    rw [weight_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    rw [Multiset.mem_cons, not_or] at hp
    rw [add_comm]
    refine add_le_add (ih hp.2) ?_
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm hp.1)
    rw [Rates.speed_succ, ← hr.κ_mul_α, ← hr.κ_mul_α]
    exact mul_le_mul_of_nonneg_left (hr.α_max j) hr.κ_pos.le

lemma longitudinal (hr : r.Valid a) (m : Multiset (Fin 3)) (hw : weight r.speed m = r.κ) :
    m = {0} := by
  by_cases hp : 0 ∈ m
  · obtain ⟨m, rfl⟩ := Multiset.exists_cons_of_mem hp
    rw [weight_cons, Rates.speed_zero, add_eq_left] at hw
    by_cases hz : m = 0
    · simp [hz]
    have hm : 0 < (m.card : ℝ) := by exact_mod_cast Multiset.card_pos.mpr hz
    exact ((lt_of_lt_of_le (mul_pos (hr.b_pos _) hm) (lower hr m)).ne' hw).elim
  exfalso
  rcases le_or_gt m.card a with hlo|hhi
  · have := (upper hr m hp).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlo) (hr.b_pos _).le)
    have hu : r.α 1 * a < 1 := by linarith only [hr.α_mul_a 1, common_pos a]
    rarith [hw, this, hr.κ_pos * hu, hr.κ_mul_α 1 * (a : ℝ)]
  · have hx : (a : ℝ) + 1 ≤ m.card := by exact_mod_cast hhi
    have hu : 1 < r.α 0 * (a + 1) := by linarith only [hr.α_mul_a_add_one 0, common_pos a]
    rarith [hw, lower hr m, hr.κ_pos * hu, hr.b_pos 0 * hx, hr.κ_mul_α 0 * ((a : ℝ) + 1)]

lemma speed_injective (hr : r.Valid a) : Function.Injective r.speed := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun _ => rfl
  · exact fun h => ((gap hr _).ne h.symm).elim
  · exact fun h => ((gap hr _).ne h).elim
  · rw [Rates.speed_succ, Rates.speed_succ, ← hr.κ_mul_α, ← hr.κ_mul_α]
    exact fun h => congrArg _ (hr.α_injective (mul_left_cancel₀ hr.κ_pos.ne' h))

@[simp] lemma weight_single (d : V 3) (j : Fin 3) : weight d {j} = d j := by simp [weight]

lemma resonance (hr : r.Valid a) (m : Multiset (Fin 3)) (j : Fin 3)
    (hw : weight r.speed m = r.speed j) : m = {j} := by
  cases j using Fin.cases with
  | zero => exact longitudinal hr m hw
  | succ j =>
    rcases lt_trichotomy m.card 1 with h|h|h
    · rw [Multiset.card_eq_zero.mp (Nat.lt_one_iff.mp h), weight_zero] at hw
      exact ((hr.speed_pos _).ne hw).elim
    · obtain ⟨i, rfl⟩ := Multiset.card_eq_one.mp h
      rw [weight_single] at hw
      rw [speed_injective hr hw]
    · rw [Rates.speed_succ] at hw
      have hh := hr.α_mul_lt j 0 ((by decide : 1 ≤ 100).trans hr.large) h
      rw [Nat.cast_one] at hh
      exfalso
      rarith [hw, lower hr m, hr.κ_mul_α 0 * (m.card : ℝ), hr.κ_mul_α j, hr.κ_pos * hh]

def dual (r : Rates) : V 3 := fun i => r.κ - r.speed i

lemma dual_ne (hr : r.Valid a) (m : Multiset (Fin 3)) (hm : 0 < m.card) (i : Fin 3) :
    dual r i ≠ weight r.speed m := by
  intro he
  have he := longitudinal hr (i ::ₘ m) (by rw [weight_cons, ← he]; exact add_sub_cancel _ _)
  have := congrArg Multiset.card he
  rw [Multiset.card_cons, Multiset.card_singleton] at this
  omega

/-! ## The tangent systems -/

abbrev Multi := Multiset (Fin 3)
abbrev Op := Phase →L[ℝ] Phase

def diag (d : V 3) := ContinuousLinearMap.mul ℝ (V 3) d

def insertL : V 3 →L[ℝ] Phase := ContinuousLinearMap.inl ℝ _ _

def action (r : Rates) (t : ℝ) : Op :=
  (diag (r.dil t)).prodMap (diag (factors (dual r) t))

lemma act_left (x : V 3) :
    action r P (insertL x) = insertL (r.dil P * x) := Prod.ext rfl (mul_zero _)

structure Tangent (P : ℝ) (r : Rates) (A M : Op) : Prop where
  iso : M.IsInvertible
  conjugate : ∀ z, A (M z) = M (action r P z)

def mask (m : Multi) : V 3 := fun j => if m = {j} then 1 else 0

def μ (P : ℝ) (r : Rates) (m : Multi) : ℝ := Real.exp (P * weight r.speed m)

/-- Add a correction in case of a first-order resonance. -/
def system (M : Op) (m : Multi) (P : ℝ) (r : Rates) (A : Op) : Op :=
  A - μ P r m • ContinuousLinearMap.id ℝ _ +
    (M ∘L insertL ∘L diag (mask m) ∘L ContinuousLinearMap.fst .. ∘L M.inverse)

variable {A M : Op} {m : Multi}

lemma sys (x : Phase) : system M m P r A x =
    A x - μ P r m • x + M (insertL (mask m * (M.inverse x).1)) := rfl

lemma invertible (h : Tangent P r A M) (hp : 0 < P) (hr : r.Valid a) (hm : 0 < m.card) :
    (system M m P r A).IsInvertible := by
  apply invertible_of_injective
  refine (injective_iff_map_eq_zero _).mpr fun x hh => ?_
  obtain ⟨z, rfl⟩ := h.iso.surjective x
  rw [sys, h.conjugate, h.iso.inverse_apply_eq.mpr rfl, ← map_smul, ← map_sub, ← map_add] at hh
  have hh := h.iso.injective (hh.trans (map_zero M).symm)
  suffices z = 0 by rw [this, map_zero]
  apply Prod.ext <;> funext i
  · have e := congrFun (congrArg Prod.fst hh) i
    change r.dil P i * z.1 i - μ P r m * z.1 i + mask m i * z.1 i = 0 at e
    rw [← sub_mul, ← add_mul] at e
    refine (mul_eq_zero.mp e).resolve_left ?_
    by_cases he : m = {i}
    · subst m
      simp [μ, Rates.dil, mask]
    · rw [mask, ite_eq_right he, add_zero, sub_eq_zero]
      exact fun ex => he (resonance hr m i (mul_left_cancel₀ hp.ne' (Real.exp_injective ex.symm)))
  · have e := congrFun (congrArg Prod.snd hh) i
    change factors _ P i * z.2 i - μ P r m * z.2 i + 0 = 0 at e
    rw [add_zero, ← sub_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr fun ex =>
      dual_ne hr m hm i (mul_left_cancel₀ hp.ne' (Real.exp_injective ex)))

lemma high (hm : 2 ≤ m.card) (x : Phase) :
    system M m P r A x = A x - μ P r m • x := by
  have e : mask m = 0 := by
    funext j
    exact ite_eq_right fun h => by rw [h, Multiset.card_singleton] at hm; omega
  rw [sys, e, zero_mul, map_zero, map_zero, add_zero]

def unit (j : Fin 3) : V 3 := Pi.single j 1

lemma on_unit (d : V 3) (j : Fin 3) : d * unit j = d j • unit j := by
  funext i
  change d i * _ = d j * _
  by_cases hi : i = j
  · rw [hi]
  · simp [unit, hi]

def columnM (M : Op) (j : Fin 3) := M (insertL (unit j))

/-- Row of diagonal normalizers (using the *limiting* M). -/
def gauge (M N : Op) : V 3 := fun j => ((M.inverse (columnM N j)).1 j)⁻¹

lemma level {N : Op} (h : Tangent P r A N) (j : Fin 3) :
    system M {j} P r A (columnM N j) =
      (M.inverse (columnM N j)).1 j • columnM M j := by
  have proj (v : V 3) : mask {j} * v = v j • unit j := by
    rw [mul_comm, show mask {j} = unit j from ?_, on_unit]
    funext i
    simp [mask, unit, Pi.single_apply, eq_comm]
  rw [sys, proj, map_smul, map_smul, columnM, h.conjugate, act_left,
    on_unit, map_smul, map_smul, show μ P r {j} = r.dil P j by simp [μ, Rates.dil],
    sub_self, zero_add]
  rfl

lemma leveled {N : Op} (h : Tangent P r A N) (j : Fin 3)
    (hi : (system M {j} P r A).IsInvertible) :
    system M {j} P r A (gauge M N j • columnM N j) = columnM M j := by
  rw [map_smul, level h, gauge, smul_smul, inv_mul_cancel₀, one_smul]
  intro he
  have := level (M := M) h j
  rw [he, zero_smul] at this
  have c := hi.injective (this.trans (map_zero _).symm)
  have e := congrFun (congrArg Prod.fst (h.iso.injective (c.trans (map_zero N).symm))) j
  change unit j j = 0 at e
  simp [unit] at e

lemma tends_sys {Pi : ι → ℝ} {ri : ι → Rates} {Ai : ι → Op}
    (hP : Tendsto Pi L (𝓝 P)) (hs : Tendsto (fun i => (ri i).speed) L (𝓝 r.speed))
    (hA : Tendsto Ai L (𝓝 A)) (m : Multi) (M : Op) :
    Tendsto (fun i => system M m (Pi i) (ri i) (Ai i)) L (𝓝 (system M m P r A)) := by
  have cw : Continuous (weight · m) := by
    induction m using Multiset.induction_on <;> simp only [weight_zero, weight_cons]
    · exact continuous_const
    · exact (continuous_apply _).add ‹_›
  exact (hA.sub ((hP.mul (cw.continuousAt.tendsto.comp hs)).rexp.smul tendsto_const_nhds)).add
    tendsto_const_nhds

lemma solves {Bi : ι → Op} {B : Op} {ui : ι → Phase} {u : Phase}
    (hb : Tendsto Bi L (𝓝 B)) (hi : B.IsInvertible)
    (hw : Tendsto (fun i => Bi i (ui i)) L (𝓝 (B u))) :
    Tendsto ui L (𝓝 u) := by
  have h := (hi.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp hb
  have c : Continuous (fun z : Op × Phase => z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have h : Tendsto (fun i => (Bi i).inverse (Bi i (ui i))) L (𝓝 (B.inverse (B u))) :=
    c.continuousAt.tendsto.comp (h.prodMk_nhds hw)
  rw [hi.inverse_apply_eq.mpr rfl] at h
  have e : ∀ᶠ i in L, (Bi i).IsInvertible :=
    hb.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  exact h.congr' (e.mono fun _ hi => hi.inverse_apply_eq.mpr rfl)

/-! ## Removing the top order -/

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

open Asymptotics

lemma prev_bound {n : ℕ} {u : V 3 → E} (hu : ContDiffAt ℝ n u 0) (hn : 1 ≤ n) :
    (u - Taylor.cut (n - 1) u) =O[𝓝 0] fun x => ‖x‖ ^ n := by
  have p : piece n u =O[𝓝 0] fun x => ‖x‖ ^ n := by
    refine isBigO_iff.mpr ⟨‖iteratedFDeriv ℝ n u 0‖ / n.factorial,
      .of_forall fun x => (piece_bound hu x).trans ?_⟩
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  have h := (isLittleO_sub_cut hu).isBigO.add p
  refine h.congr' (.of_forall fun x => ?_) .rfl
  simp [cut_succ, ← sub_sub]

lemma prev {u : V 3 → E} {f : E → F}
    (hu : ContDiffAt ℝ m.card u 0) (hf : ContDiffAt ℝ m.card f 0)
    (hz : u 0 = 0) (hm : 1 ≤ m.card) :
    coeff (f ∘ u) m =
      coeff (f ∘ Taylor.cut (m.card - 1) u) m + fderiv ℝ f 0 (coeff u m) := by
  let v := Taylor.cut (m.card - 1) u
  let A := fderiv ℝ f 0
  have hv : ContDiffAt ℝ m.card v 0 := isPoly_cut.contDiffAt
  have h0 : v 0 = 0 := cut_at_zero.trans hz
  have hfu := (hz.symm ▸ hf).comp _ hu
  have hfv := (h0.symm ▸ hf).comp _ hv
  have hc := A.contDiff.comp_contDiffAt _ (hu.sub hv)
  have hh : coeff (f ∘ u) m = coeff (fun x => (f ∘ v) x + A (u x - v x)) m := by
    refine cut_eq_iff.mp ((cut_congr_iff hfu (hfv.add hc)).mpr ?_) m le_rfl
    have hs := (hf.hasStrictFDerivAt (by exact_mod_cast Nat.ne_zero_of_lt hm)).isLittleO
    have hb := hu.continuousAt.tendsto.prodMk_nhds hv.continuousAt.tendsto
    rw [hz, h0] at hb
    exact ((hs.comp_tendsto hb).trans_isBigO (prev_bound hu hm)).congr'
      (.of_forall fun _ => sub_sub ..) .rfl
  simp only [Function.comp_def] at hc
  rw [hh, coeff_add hfv hc, coeff_clm A (hu.sub hv), coeff_sub hu hv,
    coeff_cut, ite_eq_right (by omega), sub_zero]

lemma Dafter {x : E} {y : F} {u : E → F} {v : F → G} {U : E →L[ℝ] F} {V : F →L[ℝ] G}
    (hu : HasFDerivAt u U x) (he : u x = y) (hv : HasFDerivAt v V y) :
    HasFDerivAt (fun z => v (u z)) (V ∘L U) x := (he.symm ▸ hv).comp _ hu

lemma Dcompare {x : E} {u v : E → F} {U V : E →L[ℝ] F}
    (hu : HasFDerivAt u U x) (hv : HasFDerivAt v V x) (e : u =ᶠ[𝓝 x] v) (z : E) :
    U z = V z := by rw [hu.unique (hv.congr_of_eventuallyEq e)]

lemma ne0 (hk : 1 ≤ k) : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hk

lemma single {u : V 3 → E} (hu : ContDiffAt ℝ 1 u 0) (j : Fin 3) :
    coeff u {j} = fderiv ℝ u 0 (unit j) := by
  rw [← Multiset.cons_zero, ← coeff_pd _ (by simpa using hu), coeff_empty]
  rfl

/-! ## Charts -/

structure Chart (k : ℕ) (P : ℝ) (r : Rates) (f : Phase → Phase) (p : V 3 → V 3)
    (C : Phase → Phase) : Prop where
  zero : C 0 = 0
  cd : ContDiffAt ℝ k C 0
  iso : (fderiv ℝ C 0).IsInvertible
  intertwine : ∀ᶠ z in 𝓝 0, f (C z) = C (action r P z)
  graph : ∀ᶠ x in 𝓝 0, (C (insertL x)).2 = p (C (insertL x)).1

def embed (M : Op) (C : Phase → Phase) : V 3 → Phase :=
  C ∘ insertL ∘ diag (gauge M (fderiv ℝ C 0))

variable {f C : Phase → Phase} {p : V 3 → V 3}

namespace Chart

variable (h : Chart k P r f p C) (hk : 1 ≤ k)
include h

lemma base : embed M C 0 = 0 := by simp [embed, h.zero]

lemma smooth : ContDiffAt ℝ k (embed M C) 0 :=
  ContDiffAt.comp _ (by simpa using h.cd)
    (insertL.contDiff.comp (diag (gauge M (fderiv ℝ C 0))).contDiff).contDiffAt

lemma surf : ∀ᶠ x in 𝓝 0, (embed M C x).2 = p (embed M C x).1 := by
  have hq := (diag (gauge M (fderiv ℝ C 0))).continuous.continuousAt.tendsto (x := 0)
  rw [map_zero] at hq
  exact hq.eventually h.graph

lemma echo : f ∘ embed M C =ᶠ[𝓝 0] fun x => embed M C (r.dil P * x) := by
  let d := gauge M (fderiv ℝ C 0)
  have hq := (insertL ∘L diag d).continuous.continuousAt.tendsto (x := 0)
  rw [map_zero] at hq
  refine (hq.eventually h.intertwine).mono fun x he => he.trans ?_
  change C (action r P (insertL (d * x))) = C (insertL (d * (r.dil P * x)))
  rw [act_left, mul_left_comm]

include hk
lemma dc : HasFDerivAt C (fderiv ℝ C 0) 0 := (h.cd.differentiableAt (ne0 hk)).hasFDerivAt

lemma tangent (hf : HasFDerivAt f A 0) : Tangent P r A (fderiv ℝ C 0) :=
  ⟨h.iso, Dcompare (Dafter (h.dc hk) h.zero hf)
    (Dafter (action r P).hasFDerivAt (map_zero _) (h.dc hk)) h.intertwine⟩

lemma dgraph (hp : DifferentiableAt ℝ p 0) (x : V 3) :
    (fderiv ℝ C 0 (insertL x)).2 = fderiv ℝ p 0 (fderiv ℝ C 0 (insertL x)).1 := by
  have d := Dafter insertL.hasFDerivAt (map_zero _) (h.dc hk)
  exact Dcompare d.snd (Dafter d.fst (by simp [h.zero]) hp.hasFDerivAt) h.graph x

lemma linearize (hf : HasFDerivAt f A 0) (hp : DifferentiableAt ℝ p 0) :
    Chart k P r A (fderiv ℝ p 0) (fderiv ℝ C 0) :=
  ⟨map_zero _, (fderiv ℝ C 0).contDiff.contDiffAt,
    by rw [ContinuousLinearMap.fderiv]; exact h.iso,
    .of_forall (h.tangent hk hf).conjugate, .of_forall (h.dgraph hk hp)⟩

lemma dembed :
    HasFDerivAt (embed M C)
      (fderiv ℝ C 0 ∘L insertL ∘L diag (gauge M (fderiv ℝ C 0))) 0 :=
  Dafter (insertL ∘L diag _).hasFDerivAt (map_zero _) (h.dc hk)

lemma coeff_unit (j : Fin 3) :
    coeff (embed M C) {j} = gauge M (fderiv ℝ C 0) j • columnM (fderiv ℝ C 0) j := by
  rw [single (h.smooth.of_le (by exact_mod_cast hk)), (h.dembed hk).fderiv]
  change fderiv ℝ C 0 (insertL (gauge _ _ * unit j)) = _
  rw [on_unit, map_smul, map_smul]; rfl

lemma xi (hp : DifferentiableAt ℝ p 0) :
    (fderiv ℝ (fun x => (embed (fderiv ℝ C 0) C x).1) 0).IsInvertible := by
  let N := fderiv ℝ C 0
  have one : gauge N N = 1 := by
    funext i
    rw [gauge, columnM, h.iso.inverse_apply_eq.mpr rfl]
    change (unit i i)⁻¹ = 1
    simp [unit]
  rw [(h.dembed hk).fst.fderiv]
  refine invertible_of_injective ((injective_iff_map_eq_zero _).mpr fun x hx => ?_)
  change (N (insertL (gauge N N * x))).1 = 0 at hx
  rw [one, one_mul] at hx
  have g := h.dgraph hk hp x
  rw [hx, map_zero] at g
  have z : N (insertL x) = 0 := Prod.ext hx g
  exact congrArg Prod.fst (h.iso.injective (z.trans (map_zero N).symm))

lemma first (hf : ContDiffAt ℝ k f 0) (j : Fin 3)
    (hi : (system M {j} P r (fderiv ℝ f 0)).IsInvertible) :
    system M {j} P r (fderiv ℝ f 0) (coeff (embed M C) {j}) = columnM M j := by
  rw [h.coeff_unit hk]
  exact leveled (h.tangent hk (hf.differentiableAt (ne0 hk)).hasFDerivAt) j hi

omit hk in
lemma higher (hf : ContDiffAt ℝ k f 0) (hm : 2 ≤ m.card) (hle : m.card ≤ k) :
    system M m P r (fderiv ℝ f 0) (coeff (embed M C) m) =
      -coeff (f ∘ Taylor.cut (m.card - 1) (embed M C)) m := by
  have le : (m.card : ℕ∞ω) ≤ k := by exact_mod_cast hle
  have hu := (h.smooth (M := M)).of_le le
  have e := congrFun (coeff_congr (h.echo (M := M))) m
  rw [prev hu (hf.of_le le) h.base (by omega), coeff_diag _ hu,
    ← factors_speed, powMon_factors] at e
  rw [high hm, μ, ← e, add_comm (coeff _ _), ← sub_sub, sub_self, zero_sub]

end Chart

/-! ## Stability of invariant sheets -/

section
variable {Pi : ι → ℝ} {ri : ι → Rates} {fi Ci : ι → Phase → Phase} {pi : ι → V 3 → V 3}
    (hk : 1 ≤ k) (hP : 0 < P) (hr : r.Valid a)
    (hp : Tendsto Pi L (𝓝 P))
    (hs : Tendsto (fun i => (ri i).speed) L (𝓝 r.speed))
    (hf : TendsJet k L fi (fun _ => 0) f 0)

include hk hP hr hp hs hf

lemma parametrizations
    (hc : Chart k P r f p C)
    (hi : ∀ᶠ i in L, Chart k (Pi i) (ri i) (fi i) (pi i) (Ci i)) :
    let M := fderiv ℝ C 0
    TendsJet k L (fun i => embed M (Ci i)) (fun _ => 0) (embed M C) 0 := by
  intro M
  apply TendsJet.of_coeff (hi.mono fun i h => h.smooth) hc.smooth
  intro m le
  induction m using (measure Multiset.card).wf.induction with
  | h m ih =>
    rcases eq_or_ne m 0 with rfl|hm
    · rw [coeff_empty, hc.base]
      exact tendsto_const_nhds.congr' (hi.mono fun i h => by simp only [coeff_empty, h.base])
    have ht := tends_sys hp hs (hf.tendsto_fderiv hk) m M
    have pos := Multiset.card_pos.mpr hm
    have inv := invertible (hc.tangent hk (hf.cd.differentiableAt (ne0 hk)).hasFDerivAt) hP hr pos
    apply solves ht inv
    by_cases one : m.card = 1
    · obtain ⟨j, rfl⟩ := Multiset.card_eq_one.mp one
      rw [hc.first hk hf.cd j inv]
      apply tendsto_const_nhds.congr'
      filter_upwards [hi, hf.eventually_cd, ht.eventually (ContinuousLinearEquiv.isOpen.mem_nhds inv)]
        with i ch cd ii
      exact (ch.first hk cd j ii).symm
    have high : 2 ≤ m.card := by omega
    have prev : TendsJet k L (fun i => Taylor.cut (m.card - 1) (embed M (Ci i))) (fun _ => 0)
        (Taylor.cut (m.card - 1) (embed M C)) 0 := by
      refine TendsJet.of_coeff (.of_forall fun _ => isPoly_cut.contDiffAt) isPoly_cut.contDiffAt
        fun n hn => ?_
      simp only [coeff_cut]
      split
      · exact ih n (show n.card < m.card by omega) hn
      · exact tendsto_const_nhds
    rw [hc.higher hf.cd high le]
    have limit := (prev.andThen (hf.congr_point
      (hi.mono fun i h => (cut_at_zero.trans h.base).symm)
      (cut_at_zero.trans hc.base).symm)).tendsto_coeff le
    exact limit.neg.congr' ((hi.and hf.eventually_cd).mono fun i h => (h.1.higher h.2 high le).symm)

theorem stability (dp : DifferentiableAt ℝ p 0)
    (hc : ∃ C, Chart k P r f p C)
    (hi : ∀ᶠ i in L, ∃ C, Chart k (Pi i) (ri i) (fi i) (pi i) C) :
    TendsJet k L pi (fun _ => 0) p 0 := by
  obtain ⟨C, hc⟩ := hc
  classical
  let Ci i := Classical.epsilon (Chart k (Pi i) (ri i) (fi i) (pi i))
  have hi : ∀ᶠ i in L, Chart k (Pi i) (ri i) (fi i) (pi i) (Ci i) :=
    hi.mono fun i h => Classical.epsilon_spec h
  have e := parametrizations hk hP hr hp hs hf hc hi
  exact (e.fst.pull hk (hc.xi hk dp) (e.snd.congr (hi.mono fun i h => h.surf) hc.surf)).congr_point
    (hi.mono fun i h => congrArg Prod.fst h.base) (congrArg Prod.fst hc.base)

end

/-! ## Charts at writes -/

variable {g : Met} {s : ℝ → Slot a} {t c : ℝ} {e l : Phase}

def freq (r : Rates) (t : ℝ) := Real.exp (t * r.κ)
lemma freq_pos : 0 < freq r t := Real.exp_pos _

def freqOp (r : Rates) (t : ℝ) : Op :=
  (ContinuousLinearMap.id ℝ _).prodMap (freq r t • ContinuousLinearMap.id ℝ _)

lemma action_eq (z : Phase) :
    action r t z = rescale (freq r t) (r.dilPhase t z) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change Real.exp (t * (r.κ - _)) * _ = Real.exp (t * r.κ) * ((Real.exp _)⁻¹ * _)
  rw [mul_sub, sub_eq_add_neg, Real.exp_add, Real.exp_neg, mul_assoc]
  rfl

def flat (c : ℝ) (x : V 3) : Phase := rescale c (plain x)

lemma action_flat (x : V 3) : action r t (flat c x) = flat c (r.dil t * x) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change Real.exp (t * (r.κ - r.speed i)) * (c * Zoom.axis i) = c * Zoom.axis i
  cases i using Fin.cases <;> simp

def originPhase (r : Rates) (s : ℝ → Slot a) (c t : ℝ) := rescale c (center r s t)

lemma trajectory [ReadingAPI] (h : Aligned P g r s) (hc : 0 < c) (t u : ℝ) :
    Lives g t (originPhase r s c t) u ∧
    ray g t (originPhase r s c t) u = originPhase r s c u := by
  obtain ⟨live, ray⟩ := center_line h t u
  unfold originPhase
  rw [lives_rescale hc, ray_rescale hc, ray]
  exact ⟨live, rfl⟩

section
variable [ZoomAPI]

lemma label_flat (h : Ready P g r s) (hc : 0 < c) (t : ℝ) :
    Label g r s t (originPhase r s c t) (flat c 0) :=
  ((h.facts.label_center t).facts h).rescaled hc

lemma label_echo (h : Ready P g r s) (hl : Label g r s t e l)
    (n : ℤ) (d : ℝ) (hd : d = n • P) :
    Label g r s (t - d) (freqOp r d e) (action r d l) := by
  have echo := (hl.facts h).echo (-n)
  rw [neg_smul, neg_neg, ← hd, ← sub_eq_add_neg] at echo
  rw [action_eq]
  exact (echo.facts h).rescaled freq_pos

lemma label_pass (h : Ready P g r s) (hl : Label g r s t e l)
    (life : Lives g t e (t + P)) :
    Label g r s t (freqOp r P (ray g t e (t + P))) (action r P l) := by
  have q := label_echo h ((hl.facts h).shift life) 1 P (one_smul ℤ P).symm
  rwa [add_sub_cancel_right] at q

lemma labels_near (h : Ready P g r s) (hl : Label g r s t e l) :
    ∀ᶠ y in 𝓝 l, Label g r s t (ofLabel g r s t y) y :=
  ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (hl.facts h).eventually_reaches).mono fun _ hm => hm.spec

lemma cd_origin [ReadingAPI] (h : Ready P g r s) (hk : 1 ≤ k)
    (hr : RayReg P g (seam s) (k + a + 4 : ℕ)) (hc : 0 < c) (t : ℝ) :
    ContDiffAt ℝ k (fun y => label g r s y.1 y.2) (t, originPhase r s c t) ∧
    ContDiffAt ℝ k (fun y => ofLabel g r s y.1 y.2) (t, flat c 0) := by
  have win := h.toAligned.zoomPlot_const (L := (⊤ : Filter ℝ)) (x := (0 : ℝ)) hk hr
  have q := (win.facts hk).labeled (label_flat h hc t) (fun u _ => by
    rw [(trajectory h.toAligned hc t u).2]
    exact (win.plot u).of_le (Nat.cast_le.mpr (by omega)))
  exact ⟨Zoom.cut q.tends_label.contDiffAt, Zoom.cut q.tends_ofLabel.contDiffAt⟩

lemma ofLabel_iso (h : Ready P g r s) (hl : Label g r s t e l) :
    (fderiv ℝ (ofLabel g r s t) l).IsInvertible := by
  have f := hl.facts h
  have d := Dafter ((Zoom.cut f.cd_ofLabel).differentiableAt one_ne_zero).hasFDerivAt
    f.ofLabel_eq ((Zoom.cut f.cd_label).differentiableAt one_ne_zero).hasFDerivAt
  exact invertible_of_injective (Function.LeftInverse.injective
    (g := fderiv ℝ (label g r s t) e)
    (Dcompare d (hasFDerivAt_id _) ((labels_near h hl).mono fun _ hy => hy.label_eq)))

end

section
variable {x : E} {f : E → F} {ε : ℝ}

lemma Dboost (hf : DifferentiableAt ℝ f x) (hne : ε ≠ 0) :
    HasFDerivAt (boost ε f x) (fderiv ℝ f x) 0 := by
  have add := ((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_smul ε).const_add x
  have d := ((Dafter add (by simp) hf.hasFDerivAt).sub_const (f x)).const_smul ε⁻¹
  refine d.congr_fderiv ?_
  ext y
  simp [smul_smul, hne]

lemma cd_boost (hf : ContDiffAt ℝ k f x) (ε : ℝ) :
    ContDiffAt ℝ k (boost ε f x) 0 :=
  contDiffAt_const.smul (((contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id)).followZ
    (g := f) (by simpa using hf)).sub contDiffAt_const)

lemma boost_zero : boost ε f x 0 = 0 := by simp [boost]

end

structure Portrait (w : Write) (k : ℕ) (s : ℝ → Slot a) (c : ℝ) : Prop where
  ready : Ready w.P w.g w.r s
  reg : RayReg w.P w.g (seam s) (k + a + 4 : ℕ)
  pos : 0 < c
  pt : tx w.t w.x = (s w.t).pt w.t
  pen : ∀ᶠ y in 𝓝 w.x, w.p y = c • pen w.g w.r s (tx w.t y)

variable {w : Write}

lemma portrait [ReadingAPI] [ZoomAPI] (h : w.Valid a k) :
    ∃ s : ℝ → Slot a, ∃ c, Portrait w k s c := by
  obtain ⟨c, hc, wv⟩ := h.optical
  obtain ⟨ready, seam⟩ := h.red.ready (h.reg.mono (Nat.cast_le.mpr (by omega))) unitNorms_OK
  have pt := ready.toAligned.facts.pt w.t
  rw [seam] at pt
  refine ⟨_, _, ready, ?_, hc, pt.symm, ?_⟩
  · rw [seam]
    exact h.reg.mono (Nat.cast_le.mpr (by omega))
  · have t : Tendsto (tx w.t) (𝓝 w.x) (𝓝 (point w.g w.e w.t)) := by
      exact (continuous_const.tx continuous_id).continuousAt
    have co := ready.facts.coordinatesAt w.t
    rw [pt] at co
    filter_upwards [t.eventually wv.eventually_nhds, t.eventually co] with y e cy
    have gr := (grad_congr e).trans (grad_const_smul c _ _)
    rw [cy.gradient] at gr
    rw [Write.p, gr]
    rfl

def returnMap (w : Write) (ε : ℝ) (z : Phase) :=
  freqOp w.r w.P (boost ε w.passage w.center z)

def returnLin (w : Write) :=
  freqOp w.r w.P ∘L fderiv ℝ w.passage w.center

namespace Portrait
variable [ZoomAPI] (h : Portrait w k s c)
include h

lemma center_eq : w.center = originPhase w.r s c w.t := by
  apply Prod.ext (congrArg sp h.pt)
  have p := h.pen.self_of_nhds
  rw [h.pt, h.ready.facts.pen_center] at p
  exact p

lemma dp : DifferentiableAt ℝ w.p w.x := by
  have dx : ContDiffAt ℝ 1 (tx w.t) w.x := contDiffAt_const.tx contDiffAt_id
  have co := dx.followZ (g := coords w.g w.r s) (h.pt ▸ h.ready.facts.cd_coords w.t)
  have lab := Zoom.cut ((h.ready.facts.label_center w.t).facts h.ready).cd_ofLabel
  have u := (plain_cd.comp_contDiffAt _ co).followZ (g := ofLabel w.g w.r s w.t)
    (by rw [Function.comp_apply, h.pt, h.ready.facts.coords_zero]; exact lab)
  exact (((contDiffAt_const (c := c)).smul u.snd).congr_of_eventuallyEq h.pen).differentiableAt one_ne_zero

local notation "K" => ofLabel w.g w.r s w.t
local notation "o" => flat c 0

lemma label0 : Label w.g w.r s w.t w.center o :=
  h.center_eq ▸ label_flat h.ready h.pos w.t

lemma base : K o = w.center := (h.label0.facts h.ready).ofLabel_eq
lemma cd : ContDiffAt ℝ 1 K o := Zoom.cut (h.label0.facts h.ready).cd_ofLabel

lemma cont : Tendsto K (𝓝 o) (𝓝 w.center) := by
  rw [← h.base]; exact h.cd.continuousAt

lemma graph : ∀ᶠ x in 𝓝 0, (K (flat c x)).2 = w.p (K (flat c x)).1 := by
  have u : Tendsto (flat c) (𝓝 0) (𝓝 o) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have pr := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (h.ready.facts.eventually_projects w.t)
  filter_upwards [pr, (h.cont.fst_nhds.comp u).eventually h.pen] with x hx p
  have e : K (flat c x) = rescale c (sheet w.g w.r s w.t x) :=
    (((hx.1.spec.facts h.ready).rescaled h.pos).facts h.ready).ofLabel_eq
  dsimp only [Function.comp_def, id] at p hx
  rw [p, e, rescale_fst, Frame.pen, hx.2]
  rfl

variable [ReadingAPI]

lemma life : Lives w.g w.t w.center (w.t + w.P) := by
  rw [h.center_eq]; exact (trajectory h.ready.toAligned h.pos ..).1

lemma passage : DifferentiableAt ℝ w.passage w.center :=
  (h.life.cd1.differentiableAt one_ne_zero).comp (f := fun x => (w.t, x, w.t + w.P)) _
    (differentiableAt_const _ |>.prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))

lemma conjugate : ∀ᶠ z in 𝓝 o,
    freqOp w.r w.P (w.passage (K z)) = K (action w.r w.P z) := by
  have l := (tendsto_const_nhds.prodMk_nhds (h.cont.prodMk_nhds tendsto_const_nhds)).eventually
    h.life.eventually
  filter_upwards [l, labels_near h.ready h.label0] with z live label
  exact ((label_pass h.ready label live).facts h.ready).ofLabel_eq.symm

lemma chart (hk : 1 ≤ k) {ε : ℝ} (hne : ε ≠ 0) :
    Chart k w.P w.r (returnMap w ε) (boost ε w.p w.x) (boost ε K o) := by
  refine ⟨boost_zero, cd_boost (Zoom.cut (cd_origin h.ready hk h.reg h.pos w.t).2) ε, ?_, ?_, ?_⟩
  · rw [(Dboost (h.cd.differentiableAt one_ne_zero) hne).fderiv]
    exact ofLabel_iso h.ready h.label0
  · have fix := h.conjugate.self_of_nhds
    rw [action_flat, mul_zero, h.base] at fix
    have u := (tendsto_const_nhds (x := o)).add ((tendsto_id (x := 𝓝 (0 : Phase))).const_smul ε)
    rw [smul_zero, add_zero] at u
    refine (u.eventually h.conjugate).mono fun z hz => ?_
    dsimp only [id] at hz
    simp only [returnMap, boost, h.base, smul_smul, mul_inv_cancel₀ hne, one_smul,
      add_sub_cancel, map_smul, map_sub, hz, fix, map_add, action_flat, mul_zero]
  · have u : Tendsto (fun x : V 3 => ε • x) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : V 3))).const_smul ε
    refine (u.eventually h.graph).mono fun x hx => ?_
    have e : o + ε • insertL x = flat c (ε • x) := by
      apply Prod.ext
      · exact zero_add _
      · change _ + ε • (0 : V 3) = _
        rw [smul_zero, add_zero]; rfl
    simp only [boost, e, h.base, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_smul, mul_inv_cancel₀ hne, one_smul, Write.center, add_sub_cancel, hx]

lemma lin_chart (hk : 1 ≤ k) :
    ∃ C, Chart k w.P w.r (returnLin w) (fderiv ℝ w.p w.x) C := by
  have d := Dboost h.passage one_ne_zero
  have v := Dboost h.dp one_ne_zero
  rw [← v.fderiv]
  exact ⟨_, (h.chart hk one_ne_zero).linearize hk
    ((freqOp w.r w.P).hasFDerivAt.comp _ d) v.differentiableAt⟩

end Portrait

/-! ## Contract -/

theorem provideBoost [ReadingAPI] [ZoomAPI] : BoostAPI where
  boost_write {ι a k L wi ε w} hk h := by
    have scale : Tendsto (fun i => freq (wi i).r (wi i).P) L (𝓝 (freq w.r w.P)) :=
      (h.periods.mul (tendsto_pi_nhds.mp h.speeds 0)).rexp
    have ret : TendsJet k L (fun i => returnMap (wi i) (ε i)) (fun _ => 0) (returnLin w) 0 :=
      h.passage.fst.prodMk ((TendsJet.const scale).smul h.passage.snd)
    obtain ⟨_, _, pic⟩ := portrait h.valid
    refine stability hk h.valid.red.pos h.valid.red.valid h.periods h.speeds ret
      (fderiv ℝ w.p w.x).differentiableAt (pic.lin_chart hk) ?_
    filter_upwards [h.eventually_valid, h.ne] with i hi hne
    obtain ⟨_, _, p⟩ := portrait hi
    exact ⟨_, p.chart hk hne⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Frame.Boost.provideBoost

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Boost
