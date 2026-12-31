module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Medium
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Polarization spanned by aperture waves

Admissible homogeneous derivative slots are spanned by the Ward-compatible
plane waves in any open aperture of frequencies.

The argument uses five channels: a basis of tracefree symmetric matrices
made of rank-one tensors. In those channels the symbol of the divergence
factors as a constant rectangular matrix times a diagonal matrix of linear
forms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Polar

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ### Preliminaries: symmetric arrays spanned by pure powers -/

public abbrev Idx (k : ℕ) := Fin k → Fin 3

variable {k : ℕ} {E : Type} {ξ : V 3}

@[expose] public def prod (ξ : V 3) (l : Idx k) := ∏ i, ξ (l i)

lemma prod_snoc (l : Idx k) (i : Fin 3) :
    prod ξ (Fin.snoc l i) = prod ξ l * ξ i := by
  simp [prod, Fin.prod_univ_castSucc]

def Sym (A : Idx k → E) :=
  ∀ (σ : Equiv.Perm (Fin k)) l, A (l ∘ σ) = A l

lemma Sym.slice {A : Idx (k+1) → E} (s : Sym A) (i : Fin 3) :
    Sym (fun l => A (Fin.snoc l i)) := by
  intro σ l
  let f (τ : Equiv.Perm (Fin k)) : Fin (k+1) → Fin (k+1) :=
    Fin.snoc (fun j => (τ j).castSucc) (Fin.last k)
  let g : Equiv.Perm (Fin (k+1)) :=
    ⟨f σ, f σ.symm, by intro t; cases t using Fin.lastCases <;> simp [f],
      by intro t; cases t using Fin.lastCases <;> simp [f]⟩
  have e : Fin.snoc (l ∘ σ) i = (Fin.snoc l i : Idx (k+1)) ∘ g := by
    funext t
    cases t using Fin.lastCases <;> simp [g, f]
  dsimp only
  rw [e]
  exact s g _

lemma Sym.swap {A : Idx (k+2) → E} (s : Sym A) (l : Idx k) (i j : Fin 3) :
    A (Fin.snoc (Fin.snoc l i) j) = A (Fin.snoc (Fin.snoc l j) i) := by
  let σ := Equiv.swap (Fin.last (k+1)) (Fin.last k).castSucc
  have e : Fin.snoc (Fin.snoc l i) j = (Fin.snoc (Fin.snoc l j) i : Idx (k+2)) ∘ σ := by
    funext t
    cases t using Fin.lastCases with
    | last => simp [σ]
    | cast t =>
      cases t using Fin.lastCases with
      | last => simp [σ]
      | cast t =>
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
        simp
  rw [e]
  exact s σ _

def drop (l : Idx (k+1)) (i : Fin (k+1)) : Idx k :=
  fun j => l (Equiv.swap i (Fin.last k) j.castSucc)

lemma Sym.fit {A : Idx (k+1) → E} (s : Sym A) (l : Idx (k+1)) (i : Fin (k+1)) :
    A (Fin.snoc (drop l i) (l i)) = A l := by
  have e : Fin.snoc (drop l i) (l i) = l ∘ Equiv.swap i (Fin.last k) := by
    funext j
    cases j using Fin.lastCases <;> simp [drop]
  rw [e, s]

lemma erase (l : Idx (k+1)) (i : Fin (k+1)) :
    ∏ j ∈ Finset.univ.erase i, ξ (l j) = prod ξ (drop l i) := by
  let f j := if j = i then 1 else ξ (l j)
  calc
    _ = ∏ j ∈ Finset.univ.erase i, f j :=
      Finset.prod_congr rfl (fun j hj => (ite_eq_right (Finset.mem_erase.mp hj).1).symm)
    _ = ∏ j, f j := by
      rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i), show f i = 1 from ite_eq_left rfl, one_mul]
    _ = _ := by
      rw [← Equiv.prod_comp (Equiv.swap i (Fin.last k)), Fin.prod_univ_castSucc,
        Equiv.swap_apply_right, show f i = 1 from ite_eq_left rfl, mul_one]
      refine Finset.prod_congr rfl fun j _ => ite_eq_right ?_
      rw [← Equiv.eq_symm_apply]
      simp

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] public def pureSlot (ξ : V 3) (z : E) (l : Idx k) := prod ξ l • z

def insert (η : V 3) : (Idx k → E) →ₗ[ℝ] (Idx (k+1) → E) where
  toFun A l := ∑ i, η (l i) • A (drop l i)
  map_add' _ _ := funext fun _ => by simp [smul_add, Finset.sum_add_distrib]
  map_smul' c _ := funext fun _ => by simp [smul_comm _ c, Finset.smul_sum]

lemma insert_deriv (η : V 3) (z : E) :
    HasDerivAt (fun t : ℝ => pureSlot (ξ + t • η) z)
      (insert (k := k) η (pureSlot ξ z)) 0 := by
  refine hasDerivAt_pi.mpr fun l => ?_
  have d (i) : HasDerivAt (fun t : ℝ => (ξ + t • η) (l i)) (η (l i)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const _).congr_deriv (one_mul _)).const_add _
  refine ((HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun i _ => d i)).smul_const z).congr_deriv ?_
  simp only [zero_smul, add_zero, erase, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm, mul_smul]; rfl

/-- Inserting a derivative after reindexing by a projected frame reproduces
the array, once for each leg. -/
def Reproduce (P : Fin 3 → V 3) : {k : ℕ} → (Idx k → E) → Prop
  | 0, _ => True
  | _+1, A => ∀ l i, ∑ j, P j i • A (Fin.snoc l j) = A (Fin.snoc l i)

lemma insert_sum {A : Idx (k+1) → E} {P : Fin 3 → V 3} (s : Sym A) (r : Reproduce P A) :
    ∑ j, insert (P j) (fun l => A (Fin.snoc l j)) = ((k+1 : ℕ) : ℝ) • A := by
  funext l
  simp only [Finset.sum_apply, insert, LinearMap.coe_mk, AddHom.coe_mk]
  unfold Reproduce at r
  rw [Finset.sum_comm]
  simp only [r, s.fit, Pi.smul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact (Nat.cast_smul_eq_nsmul ..).symm

lemma Reproduce.slice {A : Idx (k+1) → E} {P} (r : Reproduce P A) (s : Sym A) (i) :
    Reproduce P (fun l => A (Fin.snoc l i)) := by
  cases k with
  | zero => trivial
  | succ k =>
    intro l u
    simp only [s.swap _ _ i]
    exact r _ _

variable [FiniteDimensional ℝ E]

lemma test_ker (S : Submodule ℝ E) :
    ∃ L : E →L[ℝ] E, ∀ x, L x = 0 ↔ x ∈ S := by
  obtain ⟨T, t⟩ := S.exists_isCompl
  exact ⟨(T.projection S t.symm).toContinuousLinearMap,
    fun x => (LinearMap.mem_ker (f := T.projection S t.symm)).symm.trans
      (by rw [Submodule.ker_projection])⟩

lemma deriv_mem (S : Submodule ℝ E) {f : ℝ → E} {a : ℝ} {d : E}
    (df : HasDerivAt f d a) (h : ∀ᶠ t in 𝓝 a, f t ∈ S) : d ∈ S := by
  obtain ⟨L, e⟩ := test_ker S
  exact (e d).mp ((L.hasFDerivAt.comp_hasDerivAt a df).unique
    ((hasDerivAt_const a 0).congr_of_eventuallyEq (h.mono fun _ => (e _).mpr)))

lemma pure_span (W : Set (V 3)) (P : Fin 3 → V 3) (Q : E → Prop)
    (ne : W.Nonempty) (move : ∀ ξ ∈ W, ∀ j, ∀ᶠ t in 𝓝 (0 : ℝ), ξ + t • P j ∈ W)
    {S : Submodule ℝ (Idx k → E)}
    (h : ∀ ξ ∈ W, ∀ z, Q z → pureSlot ξ z ∈ S)
    {A : Idx k → E} (s : Sym A) (r : Reproduce P A) (q : ∀ l, Q (A l)) :
    A ∈ S := by
  induction k with
  | zero =>
    obtain ⟨ξ, w⟩ := ne
    have i : Idx 0 := Fin.elim0
    have e : pureSlot ξ (A i) = A := by
      funext l; simp [pureSlot, prod, Subsingleton.elim l i]
    rw [← e]
    exact h ξ w _ (q i)
  | succ k ih =>
    apply (S.smul_mem_iff (show ((k+1 : ℕ) : ℝ) ≠ 0 by positivity)).mp
    rw [← insert_sum s r]
    refine S.sum_mem fun j _ =>
      ih (S := S.comap (insert (P j))) ?_ (s.slice j) (r.slice s j) (fun _ => q _)
    intro ξ w z t
    exact deriv_mem S (insert_deriv ..) ((move ξ w j).mono fun _ u => h _ u z t)

/-- No projection needed if there is no hyperplane constraint. -/
lemma pure_span_open {W : Set (V 3)} (Q : E → Prop) (w : Aperture W)
    {S : Submodule ℝ (Idx k → E)}
    (h : ∀ ξ ∈ W, ∀ z, Q z → pureSlot ξ z ∈ S)
    {A : Idx k → E} (s : Sym A) (q : ∀ l, Q (A l)) :
    A ∈ S := by
  refine pure_span W (fun j => Pi.single j 1) Q w.nonempty ?_ h s ?_ q
  · intro ξ m j
    refine (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
      (w.isOpen.eventually_mem ?_)
    simpa
  · cases k with
    | zero => trivial
    | succ k =>
      intro l i
      simp [Pi.single_apply]

end

/-! ### Five channels -/

def n : Fin 5 → V 3 :=
  ![![1,1,0], ![1,-1,0], ![1,0,1], ![1,0,-1], ![5,3,4]]

def pack : V 5 →ₗ[ℝ] Mat 3 3 where
  toFun a := .of fun i j => ∑ p, a p * n p i * n p j
  map_add' _ _ := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum, mul_assoc]

lemma pack_apply (a : V 5) (i j : Fin 3) :
    pack a i j = ∑ p, a p * n p i * n p j := rfl

def unpack (T : Mat 3 3) : V 5 :=
  let c := T 1 2 / 12
  ![(T 1 1 + T 0 1 - 24*c)/2, (T 1 1 - T 0 1 + 6*c)/2,
    (T 2 2 + T 0 2 - 36*c)/2, (T 2 2 - T 0 2 + 4*c)/2, c]

lemma sign_eq : sign = ![-1,1,1] := by
  funext i; fin_cases i <;> rfl

lemma pack_unpack {T : Mat 3 3} (s : T.IsSymm) (t : ∑ i, sign i * T i i = 0) :
    pack (unpack T) = T := by
  simp [Fin.sum_univ_succ, sign_eq] at t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pack_apply, n, unpack, Fin.sum_univ_succ] <;>
    linarith only [t, s.apply 1 0, s.apply 2 0, s.apply 2 1]

def mix : V 5 →ₗ[ℝ] V 3 where
  toFun a j := ∑ p, a p * n p j
  map_add' _ _ := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum, mul_assoc]

lemma mix_apply (a : V 5) (j : Fin 3) : mix a j = ∑ p, a p * n p j := rfl

def μ : V 5 := ![-1,2,-5,-1,1]

lemma μ_ne (p : Fin 5) : μ p ≠ 0 := by
  fin_cases p <;> norm_num [μ]

lemma mix_μ : mix μ = 0 := by
  ext j; fin_cases j <;> norm_num [mix_apply, μ, n, Fin.sum_univ_succ]

lemma mix_kernel {a : V 5} (m : mix a = 0) (x : a 3 = 0) (y : a 4 = 0) :
    a = 0 := by
  have h := And.intro (congrFun m 0) (And.intro (congrFun m 1) (congrFun m 2))
  simp [mix_apply, n, Fin.sum_univ_succ] at h
  funext i; fin_cases i <;> simp <;> linarith

def wall (p : Fin 5) : V 3 →ₗ[ℝ] ℝ where
  toFun ξ := ∑ i, (sign i * n p i) * ξ i
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a _ := by simp [Finset.mul_sum, mul_left_comm _ a]

lemma wall_apply (p : Fin 5) (ξ : V 3) :
    wall p ξ = ∑ i, sign i * n p i * ξ i := rfl

def wallVec (p : Fin 5) := ![if p = 4 then (-1/5 : ℝ) else -1, 0, 0]

lemma wall_one (p : Fin 5) : wall p (wallVec p) = 1 := by
  fin_cases p <;> norm_num [wall_apply, wallVec, sign_eq, n, Fin.sum_univ_succ]

lemma wall_n (p q : Fin 5) : wall p (n q) = 0 ↔ p = q := by
  simp [wall_apply, sign_eq, Fin.sum_univ_succ]
  have two (a b c : ℝ) : ![a,b,c] 2 = c := rfl
  fin_cases p <;> fin_cases q <;> norm_num [n, two]

def Regular (ξ : V 3) : Prop := ∀ p, wall p ξ ≠ 0

lemma open_wall (p : Fin 5) : IsOpen {ξ | wall p ξ ≠ 0} :=
  isOpen_ne_fun (wall p).continuous_of_finiteDimensional continuous_const

lemma dense_wall (p : Fin 5) : Dense {ξ | wall p ξ ≠ 0} := by
  intro x
  by_cases h : wall p x = 0
  · have t : Tendsto (fun y : ℝ => x + y • wallVec p) (𝓝[≠] 0) (𝓝 x) := by
      have t : Continuous (fun y : ℝ => x + y • wallVec p) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using (t.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine mem_closure_of_tendsto t ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    change wall p (x + y • _) ≠ 0
    rw [map_add, map_smul, wall_one, h, zero_add, smul_eq_mul, mul_one]
    exact hy
  · exact subset_closure h

lemma cut {W : Set (V 3)} (w : Aperture W) : Aperture (W ∩ {ξ | Regular ξ}) := by
  unfold Regular
  rw [ofPred_forall]
  exact ⟨w.isOpen.inter (isOpen_iInter_of_finite open_wall),
    (dense_iInter_of_isOpen open_wall dense_wall).inter_open_nonempty W w.isOpen w.nonempty⟩

abbrev Channels (k : ℕ) := Idx k → V 5

def build : Channels k →ₗ[ℝ] Slot k where
  toFun A l := pack (A l)
  map_add' _ _ := funext fun _ => map_add pack ..
  map_smul' _ _ := funext fun _ => map_smul pack ..

lemma build_pure (ξ : V 3) (a : V 5) :
    build (pureSlot (k := k) ξ a) = pureSlot ξ (pack a) :=
  funext fun _ => map_smul pack ..

/-- Contract last leg by the relevant channel wall. -/
def contract : Channels (k+1) →ₗ[ℝ] Channels k where
  toFun A l p := ∑ i, sign i * n p i * A (Fin.snoc l i) p
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c _ := by ext; simp [mul_left_comm _ c, Finset.mul_sum]

lemma contract_eq (A : Channels (k+1)) (l) (p) :
    contract A l p = ∑ i, sign i * n p i * A (Fin.snoc l i) p := rfl

lemma Sym.contract_sym {A : Channels (k+1)} (s : Sym A) : Sym (contract A) := by
  intro σ l
  ext p
  have e (i) : A (Fin.snoc (l ∘ σ) i) = A (Fin.snoc l i) := s.slice i σ l
  simp only [contract_eq, e]

lemma contract_mix {A : Channels (k+1)} (h : Slot.Div (build A)) (l) :
    mix (contract A l) = 0 := by
  ext j
  simp only [mix_apply, contract_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h l j)
  rw [show build A _ = pack _ from rfl, pack_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def pass (ξ : V 3) : V 5 →ₗ[ℝ] V 5 where
  toFun a p := wall p ξ * a p
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

lemma contract_pure (ξ : V 3) (a : V 5) :
    contract (pureSlot (k := k+1) ξ a) = pureSlot ξ (pass ξ a) := by
  ext l p
  simp only [contract_eq, pureSlot, prod_snoc, Pi.smul_apply, smul_eq_mul]
  change _ = _ * (wall p ξ * a p)
  rw [wall_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma sym_pure (ξ : V 3) (a : V 5) : Sym (pureSlot (k := k) ξ a) :=
  fun σ l => congrArg (fun t : ℝ => t • a) (Equiv.prod_comp σ (ξ ∘ l))

lemma pass_onto (r : Regular ξ) : Function.Surjective (pass ξ) := by
  intro z
  refine ⟨fun p => z p / wall p ξ, funext fun p => ?_⟩
  exact mul_div_cancel₀ _ (r p)

/-- In-channel polynomial test packet. -/
def packet (ξ : V 3) : V 5 :=
  fun p => (∏ q ∈ Finset.univ.erase p, wall q ξ) * μ p

lemma packet_ok : mix (pass ξ (packet ξ)) = 0 := by
  have e : pass ξ (packet ξ) = (∏ q, wall q ξ) • μ := by
    funext p
    change wall p ξ * ((∏ q ∈ Finset.univ.erase p, _) * μ p) = _ * μ p
    rw [← mul_assoc, Finset.mul_prod_erase _ (fun q => wall q ξ) (Finset.mem_univ p)]
  rw [e, map_smul, mix_μ, smul_zero]

lemma analytic_packet : ContDiff ℝ ω (fun ξ => pureSlot (k := k) ξ (packet ξ)) := by
  have cp : ContDiff ℝ ω packet := by
    unfold packet
    refine contDiff_pi.mpr fun p => (contDiff_prod fun q _ => ?_).mul contDiff_const
    exact (wall q).toContinuousLinearMap.contDiff
  exact contDiff_pi.mpr fun l =>
    (contDiff_prod fun i _ => contDiff_apply ℝ ℝ (l i)).smul cp

/-- Coverage on an open aperture. -/
structure Covers (W : Set (V 3)) (S : Submodule ℝ (Channels k)) : Prop where
  ap : Aperture W
  reg : ∀ ξ ∈ W, Regular ξ
  wave : ∀ ξ ∈ W, ∀ a, mix (pass ξ a) = 0 → pureSlot ξ a ∈ S

variable {W : Set (V 3)} {p : Fin 5}

lemma Covers.packet_mem {S : Submodule ℝ (Channels k)} (c : Covers W S) (ξ : V 3) :
    pureSlot ξ (packet ξ) ∈ S := by
  obtain ⟨L, e⟩ := test_ker S
  obtain ⟨x, m⟩ := c.ap.nonempty
  refine (e _).mp ((L.contDiff.comp analytic_packet).analyticOnNhd
    |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x) ?_
      (mem_univ ξ))
  exact (c.ap.isOpen.eventually_mem m).mono fun _ w =>
    (e _).mpr (c.wave _ w _ packet_ok)

/-- Regular part of a channel hyperplane. -/
def Own (p : Fin 5) (ξ : V 3) := ∀ q, wall q ξ = 0 ↔ q = p

lemma own_n (p : Fin 5) : Own p (n p) := fun q => wall_n q p

def proj (p : Fin 5) (j : Fin 3) : V 3 :=
  Pi.single j 1 - (sign j * n p j) • wallVec p

lemma Own.move (h : Own p ξ) (j : Fin 3) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Own p (ξ + t • proj p j) := by
  unfold Own
  refine eventually_all.mpr fun q => ?_
  by_cases e : q = p
  · subst q
    have z : wall p (proj p j) = 0 := by
      rw [proj, map_sub, map_smul, wall_one, wall_apply]
      simp [Pi.single_apply]
    exact .of_forall fun _ => by rw [map_add, map_smul, z, smul_zero, add_zero]; exact h _
  · have l : Tendsto (fun t : ℝ => ξ + t • proj p j) (𝓝 0) (𝓝 ξ) := by
      simpa using! ((continuous_const (y := ξ)).add
        (continuous_id.smul (continuous_const (y := proj p j)))).tendsto (0 : ℝ)
    exact (l.eventually ((open_wall q).eventually_mem (show wall q ξ ≠ 0 from
      (h q).not.mpr e))).mono fun _ ne => iff_of_false ne e

def Single (p : Fin 5) (z : V 5) := ∀ q, q ≠ p → z q = 0

lemma Own.ratio (h : Own p ξ) (z : V 5) (s : Single p z) :
    ∃ a : ℝ, z = a • packet ξ := by
  refine ⟨z p / packet ξ p, funext fun q => ?_⟩
  by_cases e : q = p
  · subst q
    have ne : packet ξ p ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i m => (h i).not.mpr
        (Finset.mem_erase.mp m).1) (μ_ne p)
    exact (div_mul_cancel₀ _ ne).symm
  · have k : packet ξ q = 0 := by
      have z := Finset.prod_eq_zero (f := fun i => wall i ξ)
        (Finset.mem_erase.mpr ⟨Ne.symm e, Finset.mem_univ _⟩) ((h p).mpr rfl)
      rw [packet, z, zero_mul]
    rw [s q e, Pi.smul_apply, k, smul_zero]

lemma Covers.one {S : Submodule ℝ (Channels k)} (c : Covers W S)
    {A : Channels k} (s : Sym A) (r : Reproduce (proj p) A)
    (q : ∀ l, Single p (A l)) : A ∈ S := by
  refine pure_span {ξ | Own p ξ} _ (Single p) ⟨_, own_n p⟩
    (fun _ => Own.move) ?_ s r q
  intro ξ h z hz
  obtain ⟨a, rfl⟩ := Own.ratio h z hz
  have e : pureSlot ξ (a • packet ξ) = a • pureSlot (k := k) ξ (packet ξ) :=
    funext fun _ => smul_comm _ _ _
  rw [e]
  exact S.smul_mem _ (c.packet_mem ξ)

def Dry : {k : ℕ} → Channels k → Prop
  | 0, _ => True
  | _+1, A => contract A = 0

def alone (p : Fin 5) (A : Channels k) : Channels k :=
  fun l => Pi.single p (A l p)

lemma reproduce_alone {A : Channels k} (h : Dry A) :
    Reproduce (proj p) (alone p A) := by
  cases k with
  | zero => trivial
  | succ k =>
    intro l i
    ext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, alone]
    by_cases e : q = p
    · subst q
      have z : ∑ j, sign j * n p j * A (Fin.snoc l j) p = 0 :=
        congrFun (congrFun (show contract A = 0 from h) l) p
      simp only [Pi.single_eq_same, proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib]
      have sw (a b : ℝ) : a * wallVec p i * b = wallVec p i * (a * b) := by ring
      simp only [sw, ← Finset.mul_sum, z, mul_zero, sub_zero]
      simp [Pi.single_apply]
    · simp [e]

lemma Covers.dry {S : Submodule ℝ (Channels k)} (c : Covers W S)
    {A : Channels k} (s : Sym A) (d : Dry A) : A ∈ S := by
  have e : A = ∑ p, alone p A := by ext; simp [alone, Pi.single_apply]
  rw [e]
  refine S.sum_mem fun p _ => c.one ?_ (reproduce_alone d) ?_
  · intro σ l
    rw [alone, alone, s]
  · intro l q ne
    simp [alone, ne]

def symmetric (k : ℕ) : Submodule ℝ (Channels k) where
  carrier := {A | Sym A}
  zero_mem' := fun _ _ => rfl
  add_mem' h g σ l := by rw [Pi.add_apply, Pi.add_apply, h σ l, g σ l]
  smul_mem' _ _ h σ l := by rw [Pi.smul_apply, Pi.smul_apply, h σ l]

lemma Covers.full {S : Submodule ℝ (Channels k)} (c : Covers W S)
    {A : Channels k} (s : Sym A) (d : Slot.Div (build A)) : A ∈ S := by
  cases k with
  | zero => exact c.dry s trivial
  | succ k =>
    have m : contract A ∈ (S ⊓ symmetric _).map contract := by
      refine pure_span_open (fun z => mix z = 0) c.ap ?_ s.contract_sym (contract_mix d)
      intro ξ m z hz
      obtain ⟨a, rfl⟩ := pass_onto (c.reg _ m) z
      exact ⟨_, ⟨c.wave _ m a hz, sym_pure ξ a⟩, contract_pure ξ a⟩
    obtain ⟨B, ⟨b, t⟩, e⟩ := m
    have dry : contract (A-B) = 0 := by rw [map_sub, e, sub_self]
    rw [← sub_add_cancel A B]
    exact S.add_mem (c.dry ((symmetric _).sub_mem s t) dry) b

def two (ξ : V 3) : V 5 →ₗ[ℝ] V 2 :=
  LinearMap.pi ![(LinearMap.proj 3).comp (pass ξ), (LinearMap.proj 4).comp (pass ξ)]

lemma recover_two (r : Regular ξ) {a : V 5} (ok : mix (pass ξ a) = 0)
    (z : two ξ a = 0) : a = 0 := by
  have w := mix_kernel ok (congrFun z 0) (congrFun z 1)
  funext p
  exact (mul_eq_zero.mp (show wall p ξ * a p = 0 from congrFun w p)).resolve_left (r p)

lemma channel_basis (r : Regular ξ) (u : Fin 2 → V 5)
    (ind : LinearIndependent ℝ (pack ∘ u)) (ok : ∀ i, mix (pass ξ (u i)) = 0)
    (a : V 5) (ha : mix (pass ξ a) = 0) :
    ∃ b : V 2, a = ∑ i, b i • u i := by
  let J : V 2 →ₗ[ℝ] V 5 := ∑ i, (LinearMap.proj i).smulRight (u i)
  have apply (b) : J b = ∑ i, b i • u i := by simp [J]
  have ko (b) : mix (pass ξ (J b)) = 0 := by simp [apply, ok]
  have inj : Function.Injective ((two ξ).comp J) := by
    refine (injective_iff_map_eq_zero _).mpr fun b e => ?_
    have z := congrArg pack (recover_two r (ko b) e)
    simp only [apply, map_sum, map_smul, map_zero] at z
    exact funext (Fintype.linearIndependent_iff.mp ind b z)
  obtain ⟨b, e⟩ := LinearMap.surjective_of_injective inj (two ξ a)
  change two ξ (J b) = _ at e
  refine ⟨b, ?_⟩
  rw [← apply]
  exact sub_eq_zero.mp (recover_two r (by rw [map_sub, map_sub, ha, ko, sub_self])
    (by rw [map_sub, e, sub_self]))

/-- An aperture tests the whole homogeneous admissible slot. -/
public lemma span {S : Submodule ℝ (Slot k)} (w : Aperture W)
    (h : ∀ ξ ∈ W, ∃ T : Fin 2 → Mat 3 3, LinearIndependent ℝ T ∧ ∀ i,
      Slot.Admissible (pureSlot (k := 0) ξ (T i)) ∧
      Slot.Admissible (pureSlot (k := 1) ξ (T i)) ∧
      pureSlot ξ (T i) ∈ S)
    {A : Slot k} (d : Slot.Admissible A) : A ∈ S := by
  have c : Covers (W ∩ {ξ | Regular ξ}) (S.comap build) := by
    refine ⟨cut w, fun _ m => m.2, ?_⟩
    intro ξ m a ha
    obtain ⟨T, ind, spec⟩ := h _ m.1
    let u := unpack ∘ T
    have eq (i) : pack (u i) = T i := by
      have s := (spec i).1.symm Fin.elim0
      have t := (spec i).1.trace Fin.elim0
      simp [pureSlot, prod] at s t
      exact pack_unpack s t
    have ok (i) : mix (pass ξ (u i)) = 0 := by
      have di : Slot.Div (build (pureSlot (k := 1) ξ (u i))) := by
        rw [build_pure, eq]; exact (spec i).2.1.div
      have z := contract_mix di Fin.elim0
      rw [contract_pure] at z
      simpa [pureSlot, prod] using z
    have i' : LinearIndependent ℝ (pack ∘ u) :=
      (show pack ∘ u = T from funext eq).symm ▸ ind
    obtain ⟨b, rfl⟩ := channel_basis m.2 u i' ok a ha
    have lin : pureSlot ξ (∑ i, b i • u i) = ∑ i, b i • pureSlot (k := k) ξ (u i) := by
      funext l
      rw [pureSlot, Finset.smul_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    rw [lin]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
    rw [Submodule.mem_comap, build_pure, eq]
    exact (spec i).2.2
  have e : build (unpack ∘ A) = A :=
    funext fun l => pack_unpack (d.symm l) (d.trace l)
  rw [← e]
  exact c.full (A := unpack ∘ A) (fun σ l => congrArg unpack (d.perm σ l))
    (by rw [e]; exact d.div)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Polar
