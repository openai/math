module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetLaws

/-!
# A row in de Rham coordinates at thickness two

On a leg, an operation with values in the last layer, vanishing on
filtration vectors, factors through Lie. In particular its expression
uses only its values on a list lifting a tangent basis.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Module Common P4 Log Hodge
open scoped _root_.Matrix ComplexConjugate

namespace Petal

section
variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {𝓐 : Type*} [Category* 𝓐] [Preadditive 𝓐] [Linear K 𝓐]
  {S T X J Y : 𝓐} (c : Columns K V S X) (r : Columns K W T J)
  {ι : Type*} [Fintype ι] (b : Basis ι K W) (t : V →ₗ[K] W)

lemma expand (d : ι → V) (hd : ∀ i, t (d i) = b i) (m : X ⟶ Y)
    (h : ∀ y, t y = 0 → c.col y ≫ m = 0) (x : V) :
    c.col x ≫ m = ∑ i, b.repr (t x) i • (c.col (d i) ≫ m) := by
  let u := ∑ i, b.repr (t x) i • d i
  have e : t u = t x := by
    simp only [u, map_sum, map_smul, hd, b.sum_repr]
  conv => lhs; rw [← sub_add_cancel x u, c.col_add, Preadditive.add_comp]
  rw [h _ (by rw [map_sub, e, sub_self]), zero_add]
  simp [u, Columns.col_sum, Preadditive.sum_comp]

lemma expand_rows (d : ι → V) (hd : ∀ i, t (d i) = b i) (m : X ⟶ Y)
    (h : ∀ y, t y = 0 → c.col y ≫ m = 0)
    (a : X ⟶ J) (s : S ⟶ T) (ha : ∀ x, c.col x ≫ a = s ≫ r.col (t x))
    (v : ι → (T ⟶ Y)) (hv : ∀ i, c.col (d i) ≫ m = s ≫ v i) :
    m = ∑ i, a ≫ r.row (b.coord i) ≫ v i := by
  apply c.col_ext
  intro x
  rw [expand c b t d hd m h x, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hv, ← Category.assoc (c.col x), ha, Category.assoc,
    r.col_row_assoc, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Basis.coord_apply]
end

lemma keep {𝓐 : Type*} [Category* 𝓐] [Preadditive 𝓐]
    {S T H : 𝓐} {s : S ⟶ T} {u : T ⟶ S} {i : H ⟶ S} {r : S ⟶ H}
    (b : Bead.Bipro i u r s) (l : T ≅ H) (f : S ⟶ S)
    (h : (s ≫ l.hom ≫ i) ≫ f = 0) :
    f = s ≫ u ≫ f := by
  have e : i ≫ f = 0 := by
    rw [← cancel_epi l.hom, Limits.comp_zero]
    rw [Category.assoc, Category.assoc] at h
    rw [← Category.id_comp (l.hom ≫ _), ← b.jp, Category.assoc, h, Limits.comp_zero]
  conv => lhs; rw [← Category.id_comp f, ← b.sum]
  rw [Preadditive.add_comp, Category.assoc, e, Limits.comp_zero, zero_add, Category.assoc]

variable {C : Context} (B : Bead C) (V : Primary) (p : Nat.Primes)

abbrev ink (z : GJet p 2) : (B.S 2).finite p ⟶ (B.S 2).finite p := (B.jet p 2 z).coeHom

lemma keep_ink (z : GJet p 2) (h : z * GJet.t p 2 = 0) :
    ink B p z = B.shortS.finite p ≫ B.liftS.finite p ≫ ink B p z := by
  have L := (B.layers.map (Log.Raw.baseChange C.R.W.aAQ)).map (Log.Raw.baseChange (C.R.af p))
  refine keep L (B.layerT p) _ ?_
  have m := (map_mul (B.jet p 2) z (GJet.t p 2)).symm
  rw [h, map_zero] at m
  exact (congrArg (· ≫ ink B p z) (B.jet_t p).symm).trans (congrArg End.coeHom m)

/-- Tate-square reading without choosing arithmetic coordinates. -/
abbrev dir : (B.D double 2).finite p ⟶ (B.S 2).finite p :=
  (B.jetD double p 2).row ((doubleBasis p).coord ())

lemma direction : (B.jetD double p 2).col (doubleCol p) ≫ dir B p = 𝟙 _ :=
  ((B.jetD double p 2).col_row ..).trans (by simp [doubleCol])

abbrev low : (B.D V 2).finite p ⟶ (B.J V).finite p :=
  (B.shortD V).finite p ≫ (B.projJ V).finite p

lemma low_col (x) :
    (B.jetD V p 2).col x ≫ low B V p =
      B.shortS.finite p ≫ (B.jetJ V p).col (V.tan p x) := by
  rw [low, B.jetD_shortD_assoc, B.jetD_projJ]

structure Falls (m : (B.D V 2).finite p ⟶ (B.D double 2).finite p)
    (z : V.dR p → GJet p 2) : Prop where
  measure x : (B.jetD V p 2).col x ≫ m =
    ink B p (z x) ≫ (B.jetD double p 2).col (doubleCol p)
  last x : z x * GJet.t p 2 = 0
  vanish x : V.tan p x = 0 → z x = 0

variable {ι : Type} [Fintype ι]
variable {m : (B.D V 2).finite p ⟶ (B.D double 2).finite p}
variable {z : V.dR p → GJet p 2} (h : Falls B V p m z)
include h

lemma touch (x) :
    (B.jetD V p 2).col x ≫ m ≫ dir B p = ink B p (z x) := by
  rw [← Category.assoc, h.measure, Category.assoc, direction, Category.comp_id]

/-- Local finite column formula on a leg. -/
lemma petals (b : Basis ι ℚ_[p] (V.tangent p))
    (d : ι → V.dR p) (hd : ∀ i, V.tan p (d i) = b i) :
    m ≫ dir B p = ∑ i, low B V p ≫ (B.jetJ V p).row (b.coord i) ≫
      B.liftS.finite p ≫ ink B p (z (d i)) := by
  refine expand_rows (B.jetD V p 2) (B.jetJ V p) b (V.tan p) d hd (m ≫ dir B p) ?_
    (low B V p) _ (low_col B V p) (fun i => B.liftS.finite p ≫ ink B p (z (d i))) ?_
  · intro x e
    rw [touch B V p h, h.vanish x e]
    exact congrArg End.coeHom (map_zero (B.jet p 2))
  · exact fun i => (touch B V p h _).trans (keep_ink B p _ (h.last _))

end Petal

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
