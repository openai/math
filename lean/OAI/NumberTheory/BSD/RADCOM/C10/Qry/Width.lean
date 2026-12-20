module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cat
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Kit

/-!
# Plug invariance under embeddings

The uncolored plug of a retained vertex really does not change; this uses
actual width (not effective width), unchanged by installing or lifting
pins, and zero costs on unused anchors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10

open scoped Classical

private lemma sum_more {I I' R : Type} [Fintype I] [Fintype I'] [AddCommMonoid R]
    (f : I ↪ I') {a : I → R} {b : I' → R}
    (h : ∀ i, b (f i) = a i) (h0 : ∀ i ∉ Set.range f, b i = 0) :
    ∑ i, b i = ∑ i, a i := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))]
  · simp [h]
  · intro i _ hi
    exact h0 i (by rintro ⟨j,rfl⟩; exact hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ j,rfl⟩))

variable {I I' : Type} [Fintype I] [Fintype I']

namespace Fees

variable (s : Fees)

lemma one_le_sprWidth (P : Pins I) (j) : 1 ≤ s.sprWidth P j :=
  le_add_of_nonneg_right <| Finset.sum_nonneg fun _ _ => s.sprFee_nonneg _

lemma le_indWidth (v : Ind I) (x) : v.b ≤ s.indWidth v x :=
  (le_add_of_nonneg_right <|
    (Finset.sum_nonneg fun i _ => s.indFee_nonneg (v.ask i)) x)

lemma indWidth_passive {v : Ind I} (h : v.ask = 0) : s.indWidth v = (fun _ => v.b) := by
  simp [indWidth, h, indFee_zero]

lemma indWidth_map (v : Ind I) (f : I ↪ I') :
    s.indWidth (v.map f) = s.indWidth v := by
  unfold indWidth
  rw [Ind.b_map]
  exact congrArg _ (sum_more f (fun _ => by rw [Ind.ask_map])
    fun _ h => by rw [Ind.ask_off _ _ h, indFee_zero])

lemma indPlug_map (v : Ind I) (f : I ↪ I') (l r) :
    s.indPlug (v.map f) l r = s.indPlug v l r := by
  simp [indPlug, indWidth_map]

end Fees

namespace PinEmb

variable {P : Pins I} {Q : Pins I'} (e : PinEmb P Q) (s : Fees)

lemma sprWidth (j : P.J) : s.sprWidth Q (e.pin j) = s.sprWidth P j := by
  unfold Fees.sprWidth
  exact congrArg _ (sum_more e.anc (fun _ => by rw [mat_at])
    fun _ h => by rw [mat_off e h, Fees.sprFee_zero])

lemma sprPlug (j : P.J) (r : ℝ) : s.sprPlug Q (e.pin j) r = s.sprPlug P j r := by
  simp [Fees.sprPlug, e.sprWidth]

end PinEmb

namespace AtomEmb

variable {A : Atom I} {B : Atom I'} {f : I ↪ I'} (e : AtomEmb f A B) (s : Fees)

lemma sprPlug (j : A.spr.J) (r : ℝ) :
    s.sprPlug B.spr (e.spr j) r = s.sprPlug A.spr j r :=
  e.pins.sprPlug ..

lemma indPlug (k : A.K) (l r : ℝ) :
    s.indPlug (B.ind (e.ind k)) l r = s.indPlug (A.ind k) l r := by
  rw [e.verts, Fees.indPlug_map]

end AtomEmb

end OAI.NumberTheory.BSD.RADCOM.C10
