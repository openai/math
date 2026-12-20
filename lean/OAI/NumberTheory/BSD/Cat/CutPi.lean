module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Pi

/-!
# Rectangular cuts in finite sums

Further API for `OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut.pi`. In particular lattice operations,
adjunctions (`pi_le`, `le_pi`), distance, continuity, behavior under
`Hom.piMap`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut

variable {C : Stage} {ι : Type} {A B : ι → C.Obj}

section basic
variable [Finite ι]
variable {U V : ∀ i, (A i).Cut} {W : (C.pi A).Cut}

theorem pi_mono : Monotone (pi (A := A)) := fun _ _ h _ hx =>
  mem_pi.mpr fun i => h i (mem_pi.mp hx i)

theorem le_pi : W ≤ pi U ↔ ∀ i, (eval A i).map W ≤ U i := by
  constructor
  · intro h i
    simpa using (eval A i).map_mono h
  · intro h x hx
    exact mem_pi.mpr fun i => h i ((eval A i).map_mem hx)

theorem pi_le_pi : pi U ≤ pi V ↔ ∀ i, U i ≤ V i := by
  rw [le_pi]
  simp only [eval_map_pi]

theorem pi_injective : Function.Injective (pi (A := A)) := by
  intro U V h
  exact funext fun i => le_antisymm (pi_le_pi.mp h.le i) (pi_le_pi.mp h.ge i)

section single
variable [DecidableEq ι]

theorem single_mem_pi {i : ι} {x : A i} :
    single A i x ∈ pi U ↔ x ∈ U i := by
  rw [mem_pi]
  constructor
  · intro h; simpa using h i
  · intro h j
    obtain rfl|hn := eq_or_ne j i
    · simpa
    · simp [hn]

theorem single_comap_pi (U : ∀ i, (A i).Cut) (i : ι) :
    (single A i).comap (pi U) = U i :=
  Cut.ext fun _ => Hom.mem_comap.trans single_mem_pi

theorem single_map_le_pi (U : ∀ i, (A i).Cut) (i : ι) :
    (single A i).map (U i) ≤ pi U := by rw [Hom.gc, single_comap_pi]

theorem pi_le : pi U ≤ W ↔ ∀ i, (single A i).map (U i) ≤ W := by
  constructor
  · exact fun h i => (single_map_le_pi U i).trans h
  · intro h x hx
    cases nonempty_fintype ι
    rw [← sum_single x]
    exact W.sg.sum_mem fun i _ => h i ((single A i).map_mem (mem_pi.mp hx i))

theorem gc_pi_comap :
    GaloisConnection pi (fun W i => (single A i).comap W) := by
  intro U W
  rw [pi_le]
  exact forall_congr' fun i => (single A i).gc _ _

end single

theorem gc_map_pi :
    GaloisConnection (fun W i => (eval A i).map W) pi :=
  fun _ _ => le_pi.symm

theorem pi_sup (U V : ∀ i, (A i).Cut) :
    pi (fun i => U i ⊔ V i) = pi U ⊔ pi V := by
  classical
  exact gc_pi_comap.l_sup

theorem pi_inf (U V : ∀ i, (A i).Cut) :
    pi (fun i => U i ⊓ V i) = pi U ⊓ pi V :=
  gc_map_pi.u_inf

theorem pi_iSup [C.Full] {κ : Sort*} (U : κ → ∀ i, (A i).Cut) :
    pi (fun i => ⨆ j, U j i) = ⨆ j, pi (U j) := by
  classical
  simpa only [← iSup_apply] using gc_pi_comap.l_iSup (f := U)

theorem pi_iInf [C.Full] {κ : Sort*} (U : κ → ∀ i, (A i).Cut) :
    pi (fun i => ⨅ j, U j i) = ⨅ j, pi (U j) := by
  simpa only [← iInf_apply] using gc_map_pi.u_iInf (f := U)

theorem pi_finset_sup {κ : Type*} (s : Finset κ) (U : κ → ∀ i, (A i).Cut) :
    pi (fun i => s.sup fun j => U j i) = s.sup fun j => pi (U j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s _ ih => simp only [Finset.sup_insert, pi_sup, ih]

theorem pi_finset_inf {κ : Type*} (s : Finset κ) (U : κ → ∀ i, (A i).Cut) :
    pi (fun i => s.inf fun j => U j i) = s.inf fun j => pi (U j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s _ ih => simp only [Finset.inf_insert, pi_inf, ih]

theorem pi_eq_iSup [C.Full] [DecidableEq ι] (U : ∀ i, (A i).Cut) :
    pi U = ⨆ i, (single A i).map (U i) :=
  le_antisymm (pi_le.mpr fun i => le_iSup_of_le i le_rfl) (iSup_le (single_map_le_pi U))

theorem pi_eq_iInf [C.Full] (U : ∀ i, (A i).Cut) :
    pi U = ⨅ i, (eval A i).comap (U i) := by
  apply eq_of_forall_le_iff
  intro W
  rw [le_pi, le_iInf_iff]
  exact forall_congr' fun i => (eval A i).gc _ _

theorem piMap_map_pi (f : ∀ i, A i ⟶ₒ B i) (U : ∀ i, (A i).Cut) :
    (Hom.piMap f).map (pi U) = pi fun i => (f i).map (U i) := by
  ext y
  simp only [mem_pi, Hom.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    exact ⟨x i, hx i, rfl⟩
  · intro h
    choose x hx e using h
    exact ⟨x, hx, funext e⟩

theorem piMap_comap_pi (f : ∀ i, A i ⟶ₒ B i) (U : ∀ i, (B i).Cut) :
    (Hom.piMap f).comap (pi U) = pi fun i => (f i).comap (U i) :=
  Cut.ext fun _ => Iff.rfl

theorem piMap_range (f : ∀ i, A i ⟶ₒ B i) :
    (Hom.piMap f).range = pi fun i => (f i).range := by
  simpa using piMap_map_pi f fun _ => ⊤

theorem piMap_ker (f : ∀ i, A i ⟶ₒ B i) :
    (Hom.piMap f).ker = pi fun i => (f i).ker := by
  simpa using piMap_comap_pi f fun _ => ⊥

section update
variable [DecidableEq ι]

theorem single_map_eq_pi (i : ι) (u : (A i).Cut) :
    (single A i).map u = pi (Function.update (fun _ => ⊥) i u) := by
  apply eq_of_forall_ge_iff
  intro W
  rw [pi_le]
  constructor
  · intro h j
    obtain rfl|hn := eq_or_ne j i
    · simpa
    · simp [hn]
  · intro h
    simpa using h i

theorem eval_comap_eq_pi (i : ι) (u : (A i).Cut) :
    (eval A i).comap u = pi (Function.update (fun _ => ⊤) i u) := by
  apply eq_of_forall_le_iff
  intro W
  rw [le_pi, ← Hom.gc]
  constructor
  · intro h j
    obtain rfl|hn := eq_or_ne j i
    · simpa
    · simp [hn]
  · intro h
    simpa using h i

end update

/-- If all coordinates but `i` are unchanged between two rectangles,
every intermediate cut is also a rectangle. -/
theorem eq_pi_of_between (i : ι) (h : ∀ j ≠ i, U j = V j)
    (hlo : pi U ≤ W) (hhi : W ≤ pi V) :
    W = pi fun j => (eval A j).map W := by
  classical
  apply le_antisymm (le_pi.mpr fun _ => le_rfl)
  rw [pi_le]
  intro j
  obtain rfl|hne := eq_or_ne j i
  · rw [← Hom.comp_map]
    refine Hom.map_le.mpr fun x hx => ?_
    have hmem : x - single A j (x j) ∈ pi U := by
      rw [mem_pi]
      intro k
      change x k - _ ∈ U k
      obtain rfl|hne := eq_or_ne k j
      · simp
      · rw [single_apply_of_ne hne, sub_zero, h _ hne]
        exact mem_pi.mp (hhi hx) k
    simpa using W.sub_mem hx (hlo hmem)
  · have hj : (eval A j).map W ≤ U j := by rw [h _ hne]; exact le_pi.mp hhi j
    exact ((single A j).map_mono hj).trans (pi_le.mp hlo j)

end basic

section quantitative
variable [Fintype ι]

theorem pi_eq_sup [DecidableEq ι] (U : ∀ i, (A i).Cut) :
    pi U = Finset.univ.sup fun i => (single A i).map (U i) := by
  apply eq_of_forall_ge_iff
  intro W
  rw [pi_le, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_const]

theorem pi_eq_inf (U : ∀ i, (A i).Cut) :
    pi U = Finset.univ.inf fun i => (eval A i).comap (U i) := by
  apply eq_of_forall_le_iff
  intro W
  rw [le_pi, Finset.le_inf_iff]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun i => (eval A i).gc _ _

theorem gap_pi (U V : ∀ i, (A i).Cut) :
    gap (pi U) (pi V) = ∑ i, gap (U i) (V i) := by
  simp only [gap_eq, ← pi_inf, len_pi, Finset.sum_sub_distrib]

theorem d1_pi (U V : ∀ i, (A i).Cut) :
    d1 (pi U) (pi V) = ∑ i, d1 (U i) (V i) := by
  simp only [d1, gap_pi, Finset.sum_add_distrib]

theorem dist_pi [C.Strict] (U V : ∀ i, (A i).Cut) :
    dist (pi U) (pi V) = ∑ i, dist (U i) (V i) :=
  d1_pi U V

end quantitative

@[fun_prop] theorem continuous_pi [C.Strict] [Finite ι] : Continuous (pi (A := A)) := by
  cases nonempty_fintype ι
  rw [continuous_iff_continuousAt]
  intro U
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_pi]
  have hc : Continuous fun V : ∀ i, (A i).Cut => ∑ i, dist (V i) (U i) := by fun_prop
  simpa using hc.tendsto U

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut
