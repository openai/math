module

public import OAI.NumberTheory.Langlands.Cube.Total
public import OAI.NumberTheory.Langlands.TriCat.Ribbon
import OAI.NumberTheory.Langlands.DG.Postnikov

/-!
# Cube to Postnikov ribbon

The total complex comes with its stupid layer filtration. Under any exact
functor that kills this object we obtain a ribbon on the signed layer
differential.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cube

open CategoryTheory.Langlands

open _root_.CategoryTheory DG
universe u v
variable {n : ℕ} {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℚ C]
variable (X : Vtx n ⥤ C)

open Limits

variable {D : TriCat.{v}}

/-- Having a Postnikov ribbon on cube layers. -/
def Resolved (Y : Vtx n ⥤ D) : Prop :=
  ∃ (L : ℕ → D)
    (inc : ∀ k (s : Layer n k), Y.obj s ⟶ L k)
    (out : ∀ k (s : Layer n k), L k ⟶ Y.obj s)
    (d : ∀ k, L k ⟶ L (k+1)),
    (∀ k s, inc k s ≫ out k s = 𝟙 _) ∧
    (∀ k s t, s ≠ t → inc k s ≫ out k t = 0) ∧
    (∀ k, ∑ s, out k s ≫ inc k s = 𝟙 _) ∧
    (∀ k s t, inc k s ≫ d k ≫ out (k+1) t = delta Y s.val t.val) ∧
    TriCat.Resolved d n

variable (F : (cpx C).Obj ⥤ D) [F.Additive]
  (hf : ∀ ⦃A B T : (cpx C).Obj⦄ ⦃f : A ⟶ B⦄ ⦃g : B ⟶ T⦄,
    (cpx C).Tri f g → D.tri (F.map f) (F.map g))

private theorem via_equiv {Y : Vtx n ⥤ D} {I : ℕ → Type} [∀ k, Fintype (I k)]
    (e : ∀ k, I k ≃ Layer n k)
    (L : ℕ → D)
    (d : ∀ k, L k ⟶ L (k+1))
    (inc : ∀ k i, Y.obj (e k i) ⟶ L k)
    (out : ∀ k i, L k ⟶ Y.obj (e k i))
    (diag : ∀ k i, inc k i ≫ out k i = 𝟙 _)
    (off : ∀ k i j, i ≠ j → inc k i ≫ out k j = 0)
    (tot : ∀ k, ∑ i, out k i ≫ inc k i = 𝟙 _)
    (entry : ∀ k i j, inc k i ≫ d k ≫ out (k+1) j =
      delta Y (e k i).val (e (k+1) j).val)
    (h : TriCat.Resolved d n) :
    Resolved Y := by
  refine ⟨L, fun k => (e k).piCongrLeft _ (inc k), fun k => (e k).piCongrLeft _ (out k),
    d, ?_, ?_, ?_, ?_, h⟩
  · intro k s
    obtain ⟨i,rfl⟩ := (e k).surjective s
    simp only [Equiv.piCongrLeft_apply_apply, diag]
  · intro k s t
    obtain ⟨i,rfl⟩ := (e k).surjective s
    obtain ⟨j,rfl⟩ := (e k).surjective t
    intro w
    simp only [Equiv.piCongrLeft_apply_apply]
    exact off _ _ _ (fun z => w (congrArg _ z))
  · intro k
    rw [← (e k).sum_comp]
    simp only [Equiv.piCongrLeft_apply_apply, tot]
  · intro k s t
    obtain ⟨i,rfl⟩ := (e k).surjective s
    obtain ⟨j,rfl⟩ := (e _).surjective t
    simp only [Equiv.piCongrLeft_apply_apply, entry]

include hf

/-- A general complexes version with explicit layer indexing. -/
private theorem resolved_cpx (A : (cpx C).Obj)
    (L : ∀ k : ℕ, cpx.Layer A (n - (k : ℤ)))
    (high : ∀ i, A.shift i ≤ n) (low : ∀ i, 0 ≤ A.shift i)
    (h : IsZero (F.obj A)) :
    TriCat.Resolved (fun k => F.map ((L k).d (L (k+1)))) n := by
  obtain ⟨Z,f,g,z,⟨tip⟩,t,cmp⟩ := cpx.postnikov n L high low
  refine ⟨{
    Z k := F.obj (Z k)
    f k := F.map (f k)
    g k := F.map (g k)
    tri k := hf (t k)
    comp k := by rw [← F.map_comp, cmp]
    zero := F.map_isZero z }, ?_⟩
  change ∀ k, n + 1 ≤ k → IsZero (F.obj (Z k))
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h.of_iso (F.mapIso tip)
  | succ k hk ih =>
    have := D.iso₂' (hf (t k)) ih
    have hemp : IsEmpty (L k).idx := ⟨fun i => by
      have := low ((L k).ix i)
      have := (L k).eq i
      omega⟩
    have z : IsZero (cpx.flat (L k).cell) := by
      rw [IsZero.iff_id_eq_zero, ← cpx.flat_total]
      exact Finset.sum_eq_zero isEmptyElim
    exact (F.map_isZero z).of_iso (asIso (F.map (g k))).symm

theorem resolved_of_zero (h : IsZero (F.obj (tot X))) :
    Resolved (X ⋙ (cpx.ι C ⋙ F)) := by
  let I (k) := Fidx.fin (Fintype.card (Layer n k))
  let e (k) : I k ≃ Layer n k := (Fintype.equivFin _).symm
  let L (k : ℕ) : cpx.Layer (tot X) (n - (k : ℤ)) := {
    idx := I k, ix := fun i => e k i
    inj := Subtype.val_injective.comp (e k).injective
    ran s := by
      constructor
      · rintro ⟨i,rfl⟩
        rw [shift_tot]
        change (codim (e k i).val : ℤ) = _
        have h := level_add_codim (e k i).val
        rw [(e k i).property] at h
        omega
      · rw [shift_tot]
        intro hs
        have : level s = k := by have := level_add_codim s; omega
        obtain ⟨i,hi⟩ := (e k).surjective ⟨s,this⟩
        exact ⟨i, congrArg Subtype.val hi⟩ }
  have r := resolved_cpx F hf (tot X) L
    (fun s => by rw [shift_tot]; have := level_add_codim s; omega)
    (fun s => by rw [shift_tot]; omega) h
  refine via_equiv e (fun k => F.obj (cpx.flat (L k).cell)) _
    (fun k i => F.map (cpx.flatIn (L k).cell i))
    (fun k i => F.map (cpx.flatOut (L k).cell i))
    ?_ ?_ ?_ ?_ r
  · intro k i
    have t := congrArg F.map (cpx.flat_diag (L k).cell i)
    rw [F.map_comp, F.map_id] at t
    exact t
  · intro k i j w
    have t := congrArg F.map (cpx.flat_off (L k).cell w)
    rw [F.map_comp, F.map_zero] at t
    exact t
  · intro k
    have t := congrArg F.map (cpx.flat_total (L k).cell)
    simp only [F.map_sum, F.map_comp, F.map_id] at t
    exact t
  · intro k i j
    have t := congrArg F.map (cpx.flat_entry (L k).cell (L (k+1)).cell
      (fun i j => delta X (e _ i).val (e _ j).val) i j)
    rw [F.map_comp, F.map_comp] at t
    exact t.trans (map_delta X (cpx.ι C ⋙ F) _ _)

end OAI.NumberTheory.Langlands.Cube
