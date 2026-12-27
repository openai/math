module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AxBlock.Single
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Inflate

/-!
# A unary twist and its complementary block
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open SharedCat

variable {I J : Type} {P S : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]

namespace AxBlock

/-- Complementary axis type. -/
abbrev Elsewhere (i : I) := {j : I // j ≠ i}

/-- Inclusion of the complement of one axis. -/
def rest (i : I) : Elsewhere i ↪ I := Function.Embedding.subtype _

@[simp] lemma rest_apply (i : I) (j) : rest i j = j := rfl

lemma rest_disjoint (i : I) : Disjoint (Set.range (spot i)) (Set.range (rest i)) :=
  Set.disjoint_range_iff.mpr fun _ j => j.prop.symm

variable {A : Type}

/-- The complementary block (minimal support). -/
abbrev without (B : AxBlock A I) (i : I) := B.select (rest i)

lemma without_sub (B : AxBlock A I) (i : I) :
    (B.without i).Sub (rest i) B :=
  B.select_sub _

lemma single_disjoint {B : AxBlock A I} {i : I} {a} (h : B.k i = a) :
    Disjoint (single a).s (B.without i).s := by
  subst a
  exact B.only_select_disjoint _ i fun j => j.property

end AxBlock

namespace Twist

variable (r : P) (i : I)

/-- A unary pole in a reference box. -/
@[instance_reducible]
def spotMap : TMap P (Twist I P S) :=
  (TMap.ofHom (unaryHom ())).trans (inflateMap r (AxBlock.spot i))

theorem spotMap_apply (p : P) :
    spotMap (S := S) r i p = (unary () p).inflate r (AxBlock.spot i) := rfl

@[simp] theorem seam_spotMap (p : P) : (spotMap (S := S) r i p).seam = 0 := by
  simp [spotMap_apply]

@[simp] theorem pole_spotMap_self (p : P) : (spotMap (S := S) r i p).pole i = p := by
  calc
    _ = (unary (S := S) () p).pole () := pole_inflate r (AxBlock.spot i) _ ()
    _ = p := by simp

@[simp] theorem pole_spotMap_ne (p : P) {j : I} (h : j ≠ i) :
    (spotMap (S := S) r i p).pole j = r :=
  pole_inflate_outside _ _ _ (by rintro ⟨_,rfl⟩; exact h rfl)

@[simp] theorem spotMap_lin :
    (spotMap (S := S) r i).lin = unaryHom i := by
  ext p : 1
  exact extend_unary (AxBlock.spot i) () p

@[simp] theorem spotMap_r : (spotMap (S := S) r i) r = base r := by
  ext j
  · by_cases h : j = i <;> simp [h]
  · simp

@[simp] theorem spotMap_inflate (p : P) (e : I ↪ J) :
    ((spotMap (S := S) r i) p).inflate r e = spotMap r (e i) p := by
  simp [spotMap_apply]

@[simp] theorem spotMap_unit (r p : P) :
    (spotMap (S := S) r ()) p = unary () p :=
  inflate_refl ..

open AxBlock

/-- Spectator rectangle. -/
def backdrop (x : I → P) : Twist (Elsewhere i) P S :=
  rectangle (x ∘ rest i)

omit [AddCommGroup P] in
lemma backdrop_mono : Monotone (backdrop (S := S) (P := P) i) :=
  fun _ _ h => ⟨fun _ => h _, le_rfl⟩

@[simp] lemma backdrop_spotMap (p : P) :
    backdrop (S := S) i (spotMap (S := S) r i p).pole = base r :=
  Twist.ext (funext fun j => pole_spotMap_ne _ _ _ j.property) rfl

lemma join_backdrop (x : I → P) :
    joinMap (S := S) r (spot i) (rest i) (unary () (x i)) (backdrop i x) = rectangle x := by
  let D := unary (S := S) () (x i)
  let E := backdrop (S := S) i x
  ext j
  · by_cases h : j = i
    · subst j
      have := congrArg (fun d => d.pole ()) (boxplus_restrict_inflate r (spot i) D (rest i) E
        (rest_disjoint _))
      dsimp only [restrict,spot_apply] at this
      simpa [joinMap_apply,D,E] using this
    · rw [joinMap_apply,boxplus_comm]
      exact congrArg (fun d => d.pole ⟨j,h⟩)
        (boxplus_restrict_inflate r (rest i) E (spot i) D (rest_disjoint _).symm)
  · simp [backdrop]

lemma join_backdrop_put {x : I → P} (p : P) (y : I → P)
    (h : y i = p) (k : ∀ j ≠ i, y j = x j) :
    joinMap (S := S) r (spot i) (rest i) (unary () p) (backdrop i x) = rectangle y := by
  have e : backdrop (S := S) i y = backdrop i x :=
    Twist.ext (funext fun j => k _ j.property) rfl
  rw [← e, ← h, join_backdrop]

lemma backdrop_fee {x y : I → P} (d : P) (h : x + (unary (S := S) i d).pole ≤ y) :
    x i + d ≤ y i ∧ backdrop (S := S) i x ≤ backdrop i y := by
  refine ⟨by simpa using h i, ?_, le_rfl⟩
  intro j
  simpa [backdrop, j.property] using h j

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

lemma spotMap_fee {p q d : P} (h : p + d ≤ q) :
    spotMap (S := S) r i p + unary i d ≤ spotMap r i q := by
  simpa only [(spotMap r i).add, spotMap_lin, unaryHom_apply] using (spotMap (S := S) r i).monotone h

@[simp] lemma spotMap_le_spotMap {p q : P} :
    spotMap (S := S) r i p ≤ spotMap r i q ↔ p ≤ q :=
  ⟨fun h => by simpa using h.1 i, fun h => (spotMap _ _).monotone h⟩

@[simp] lemma spotMap_cut (p : Cut P) :
    (spotMap (S := S) r i).cut p = unaryCut i p :=
  Subtype.ext (by rw [TMap.coe_cut,spotMap_lin]; rfl)

variable {W : Type*} [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]

omit [IsOrderedAddMonoid P] in
lemma spotMap_wide [Apart S] [Nulls S] [IsOrderedAddMonoid W]
    {p : P} (hr : 0 ≤ mass r) (hp : 0 ≤ mass p) :
    (spotMap (S := S) r i p).Wide := by
  refine Wide.inflate _ ((wide_rectangle _).mpr ?_) hr
  rintro ⟨⟩
  simpa

end Twist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
