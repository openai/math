module

public import OAI.NumberTheory.BSD.C11.D.Display.Render
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Diagonalizing evaluation images

On a finite detection set, if the codeword dimensions are constant by
summand, change of coordinates by an invertible sitewise matrix puts the
sampled code into prescribed coordinate subspaces. On vector codes this
yields a cut description, by testing on the pure columns generating the codes.
-/

public section
noncomputable section
set_option autoImplicit false
open Function OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C11.D.Display

variable {C : Stage} {V : C.Obj} {ι S J : Type} (g : Display V ι S)

@[expose]
def Diagonal [Finite J] (d : S → ℤ) (Y : (C.copies J V).Cut) : Prop :=
  ∃ (I : J → Set S) (f : (C.copies J V).End),
    (∀ s, (Nat.card {j // s ∈ I j} : ℤ) = d s) ∧
    Injective f ∧
    (∀ i j, ∃ a b, f.entry i j = g.shift b * g.ρ a) ∧
    f.map (Cut.pi fun j => g.sector (I j)) = Y

attribute [local instance 10000] Submodule.module

section Pure

variable [Fintype J]

/-- Pure column. -/
private def vector (c : Site ι S → J → Kalg) (v : V) : C.copies J V :=
  fun j => g.ρ (fun p => c p j) v

private def op (M : Site ι S → (J → Kalg) ≃ₗ[Kalg] (J → Kalg))
    [DecidableEq J] : (C.copies J V).End :=
  Hom.matrix fun i j => g.ρ (fun p => M p (Pi.single j 1) i)

variable [DecidableEq J]
variable (M : Site ι S → (J → Kalg) ≃ₗ[Kalg] (J → Kalg))

private lemma op_vector (c : Site ι S → J → Kalg) (v : V) :
    g.op M (g.vector c v) = g.vector (fun p => M p (c p)) v := by
  funext i
  simp only [op, Hom.matrix_apply, vector, ← Hom.mul_apply,
    ← map_mul, ← Hom.sum_apply, ← map_sum]
  congr 2
  funext p
  have h : ∑ j, c p j • Pi.single j (1 : Kalg) = c p := by
    funext k
    simp [Pi.single_apply]
  have h' := congrFun (congrArg (M p) h) i
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.mul_apply, mul_comm] using h'

private lemma vector_single (a : Site ι S → Kalg) (j : J) (v : V) :
    g.vector (fun p => Pi.single j (a p)) v =
      single (fun _ => V) j (g.ρ a v) := by
  funext k
  by_cases h : k = j
  · subst k
    simp [vector]
  · simp only [single_apply_of_ne h, vector, Pi.single_eq_of_ne h]
    rw [show (fun _ : Site ι S => (0 : Kalg)) = 0 from rfl, map_zero]
    rfl

private lemma op_inj : Injective (g.op M) := by
  apply LeftInverse.injective (g := g.op fun p => (M p).symm)
  intro v
  rw [← sum_single v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := g.vector_single 1 i (v i)
  rw [map_one, Hom.one_apply] at h
  rw [← h]
  simp [op_vector]

end Pure

variable [Fintype J]

private lemma le_rect_test (I : J → Set S) (Y : (C.copies J V).Cut) :
    (Cut.pi fun j => g.sector (I j)) ≤ Y ↔
      ∀ c, (∀ p, c p ∈ Pi.spanSubset Kalg {j | p.1 ∈ I j}) → ∀ v, g.vector c v ∈ Y := by
  classical
  constructor
  · intro h c hc v
    apply h
    intro j
    change g.vector c v j ∈ _
    rw [mem_sector]
    simp only [proj, vector, ← Hom.mul_apply, ← map_mul]
    congr 2
    funext p
    by_cases hp : p.1 ∈ I j
    · simp [hp]
    · simp [Pi.mem_spanSubset_iff.mp (hc p) j hp]
  · intro h v hv
    rw [← sum_single v]
    refine sum_mem (S := Y.sg) (fun j _ => ?_)
    rw [← g.mem_sector.mp (Cut.mem_pi.mp hv j), proj, ← vector_single]
    apply h
    intro p
    rw [Pi.mem_spanSubset_iff]
    intro k hk
    by_cases hj : k = j
    · subst k
      simp [show p.1 ∉ I j from hk]
    · simp [hj]

variable {T : Type}
variable (L : Code Kalg (Site ι S) T)

private lemma le_eval_test (J : Finset T) (Y : (C.copies J V).Cut) :
    (Hom.pi fun j : J => g.grid.eval L j).range ≤ Y ↔
      ∀ c, (∀ p, c p ∈ LinearMap.range (L.restr J p)) → ∀ v, g.vector c v ∈ Y := by
  have e (s : L.Sec) (v) :
      Hom.pi (fun j : J => g.grid.eval L j) (g.grid.col L s v) =
        g.vector (fun p => L.restr J p (s p)) v :=
    funext fun _ => Grid.eval_col ..
  constructor
  · intro h c hc v
    choose s hs using hc
    rw [← show (fun p => L.restr J p (s p)) = c from funext hs, ← e]
    exact h (Hom.range_mem ..)
  · intro h w hw
    obtain ⟨u,rfl⟩ := Hom.mem_range.mp hw
    clear hw
    induction u using g.grid.induction L with
    | col s v =>
      rw [e]
      exact h _ (fun _ => ⟨_, rfl⟩) v
    | add _ _ a b =>
      rw [map_add]
      exact Y.add_mem a b

private lemma exists_gl {k E : Type} [Field k] [AddCommGroup E] [Module k E]
    [Module.Finite k E] (A B : Submodule k E)
    (h : Module.finrank k A = Module.finrank k B) :
    ∃ f : E ≃ₗ[k] E, ∀ x, f x ∈ B ↔ x ∈ A := by
  let e := LinearEquiv.ofFinrankEq A B h
  obtain ⟨f,hf⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨f, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨a,ha⟩ := e.surjective ⟨_,hx⟩
    have hv : a.val = x := f.injective ((hf a).symm.trans (congrArg Subtype.val ha))
    exact hv ▸ a.prop
  · rw [← hf ⟨x,hx⟩]
    exact Subtype.prop _

lemma diagonal_render {J : Finset T} (hJ : L.Detects J)
    (x : T → ι → Tors) (d : S → ℤ)
    (hd : ∀ p, (Module.finrank Kalg (L p) : ℤ) = d p.1) :
    g.Diagonal d (Hom.pi fun j : J => (g.render L x).eval j).range := by
  classical
  have hs (s : S) : ∃ A : Set J, (A.ncard : ℤ) = d s := by
    have h : Module.finrank Kalg (L (s,0)) ≤ (Set.univ : Set J).ncard := by
      simpa [Nat.card_eq_fintype_card] using
        LinearMap.finrank_le_finrank_of_injective (hJ.injective (s,0))
    obtain ⟨A,_,hA⟩ := Set.exists_subset_card_eq h
    exact ⟨A, by rw [hA]; exact hd _⟩
  choose A hA using hs
  choose M hM using fun p : Site ι S =>
    exists_gl (Pi.spanSubset Kalg (A p.1)) (LinearMap.range (L.restr J p)) (by
      rw [Pi.dim_spanSubset, LinearMap.finrank_range_of_inj (hJ.injective p)]
      exact_mod_cast (hA _).trans (hd p).symm)
  let I (j : J) := {s | j ∈ A s}
  have e : (g.op M).map (Cut.pi fun j => g.sector (I j)) =
      (Hom.pi fun j : J => g.grid.eval L j).range := by
    apply eq_of_forall_ge_iff
    intro Y
    rw [(g.op M).gc, g.le_rect_test, g.le_eval_test]
    simp only [Hom.mem_comap, op_vector]
    constructor
    · intro h c hc v
      choose a ha using fun p => (M p).surjective (c p)
      have ha' p := (hM p (a p)).mp (by rw [ha]; exact hc p)
      simpa only [ha] using h a ha' v
    · exact fun h c hc => h _ (fun p => (hM p _).mpr (hc p))
  let shiftRows := Hom.piMap fun j : J => g.shift (-(x j))
  refine ⟨I, shiftRows.comp (g.op M), fun s => ?_, ?_, ?_, ?_⟩
  · change (Nat.card (A s) : ℤ) = _
    simpa only [Nat.card_coe_set_eq] using hA s
  · intro a b h
    exact g.op_inj M (funext fun j => (g.shift_bijective _).injective (congrFun h j))
  · intro i j
    refine ⟨fun p => M p (Pi.single j 1) i, -(x i), Hom.ext fun v => ?_⟩
    rw [Hom.entry_apply, Hom.comp_apply]
    simp only [shiftRows, op, Hom.piMap_apply, Hom.matrix_single, Hom.mul_apply]
  · rw [Hom.comp_map, e, Hom.range, ← Hom.comp_map]
    rfl

end OAI.NumberTheory.BSD.C11.D.Display
