module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Carry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo

/-!
# Realization of component cuts

Interface for the degree and specialization compatibility between old
indicators (in metric system of H4, normalized per copy) and new cuts
(in arithmetic category of H5, after reversal).

For the hypotheses under which such a realization exists, see
[`exists_realization`](Exists.lean).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite MonoidalCategory Functor.LaxMonoidal

namespace BSD.H.Bundles

open SharedCat CAT H2 P2.H

variable {P : Places} {R : Rig}

structure Horizontal (S : System P R)
    (h : ∀ {X : R}, S.gen.pt X → WithTop ℝ)
    (A : Arith.{0}) where
  -- Use exactly F.obj (op X)
  F : (R : Type)ᵒᵖ ⥤ A.C
  [additive : F.Additive]
  [braided : F.Braided]
  neutral' (X : (R : Type)ᵒᵖ) : Neutral (F.obj X)
  mass_obj (X : R) : P2.H.mass (F.obj (op X)) = wt X

  Matches {X : R} : S.gen.pt X → Cut (F.obj (op X)) → Prop
  exists_matches {X : R} {x : S.gen.pt X} : IsInd x → h x ≠ ⊤ → ∃ U, Matches x U
  ind' {X : R} {x : S.gen.pt X} {U} (hx : Matches x U) : IsInd x
  rational' {X : R} {x : S.gen.pt X} {U} (hx : Matches x U) : Rational U
  size_cut' {X : R} {x : S.gen.pt X} {U} (hx : Matches x U) :
      size U = wt X * (1 - vol x)
  price' {X : R} {x : S.gen.pt X} {U} (hx : Matches x U) {r : ℝ} (hh : h x ≤ ↑r) :
      -cutDeg U ≤ wt X * r
  carry_iff' {X Y : R} {x : S.gen.pt X} {U} (hx : Matches x U)
      {y : S.gen.pt Y} {V} (hy : Matches y V) (f : X ⟶ Y) :
      Raw.Carry x f y ↔ V.MapsTo (A.η.map (F.map f.op)) U
  inf' {X : R} {x y : S.gen.pt X} {U V}
      (hx : Matches x U) (hy : Matches y V) : Matches (x ⊓ y) (U ⊔ V)
  sup' {X : R} {x y : S.gen.pt X} {U V}
      (hx : Matches x U) (hy : Matches y V) : Matches (x ⊔ y) (U ⊓ V)
  act' {X Y : R} {x : S.gen.pt X} {U}
      (hx : Matches x U) (e : X ≅ Y) :
      Matches (e ◃ x) (pushCut (F.map e.inv.op) U)
  blk' {X Y Z : R} {x : S.gen.pt X} {y : S.gen.pt Y} {U V}
      (hx : Matches x U) (hy : Matches y V) (s : SumFrame X Y Z) :
      Matches s⟬x,y⟭
        (pushCut (F.map s.fst.op) U ⊔ pushCut (F.map s.snd.op) V)
  left' {X : R} {x : S.gen.pt X} {U}
      (hx : Matches x U) (Y : R) :
      Matches (x ⊗ₛ (0 : S.gen.pt Y))
        (pushCut (μ F (op X) (op Y)) (U ⊗ₖ ⊤))
  right' {Y : R} {y : S.gen.pt Y} {V}
      (hy : Matches y V) (X : R) :
      Matches ((0 : S.gen.pt X) ⊗ₛ y)
        (pushCut (μ F (op X) (op Y)) (⊤ ⊗ₖ V))
  matches_zero (X : R) : Matches (0 : S.gen.pt X) ⊤
  matches_one (X : R) : Matches (shift 1 (0 : S.gen.pt X)) ⊥

attribute [instance] Horizontal.additive Horizontal.braided Horizontal.neutral'

structure Realization (S : System P R)
    (h : ∀ {X : R}, S.gen.pt X → WithTop ℝ)
    (A : Arith.{0}) extends Horizontal S h A where
  place : P → Shift A
  weight (v : P) : (place v).weight = P.weight v
  coprm {v w : P} : v ≠ w → (place v).Coprm (place w)
  dirDist_spec_sup {X : R} {x y k : S.gen.pt X} {U V K} :
    Matches x U → Matches y V → Matches k K → ∀ (v : P) {t : ℝ}, 0 ≤ t →
    dirDist ((place v t).spec K) ((place v t).spec U ⊔ (place v t).spec V) =
    wt X * P.weight v *
      gap (S.R v (scale t x) ⊓ S.R v (scale t y)) (S.R v (scale t k))

variable {S : System P R} {h : ∀ {X : R}, S.gen.pt X → WithTop ℝ} {A : Arith.{0}}

namespace Horizontal.Matches

variable {r : Horizontal S h A}

lemma ind {X : R} {x : S.gen.pt X} {U} (hx : r.Matches x U) : IsInd x :=
  r.ind' hx

lemma rational {X : R} {x : S.gen.pt X} {U} (hx : r.Matches x U) : Rational U :=
  r.rational' hx

lemma size_cut {X : R} {x : S.gen.pt X} {U} (hx : r.Matches x U) :
    size U = wt X * (1 - vol x) :=
  r.size_cut' hx

lemma price {X : R} {x : S.gen.pt X} {U} (hx : r.Matches x U) {a : ℝ} (hh : h x ≤ ↑a) :
    -cutDeg U ≤ wt X * a :=
  r.price' hx hh

lemma carry_iff {X Y : R} {x : S.gen.pt X} {U} (hx : r.Matches x U)
    {y : S.gen.pt Y} {V} (hy : r.Matches y V) (f : X ⟶ Y) :
    Raw.Carry x f y ↔ V.MapsTo (A.η.map (r.F.map f.op)) U :=
  r.carry_iff' hx hy f

lemma inf {X : R} {x y : S.gen.pt X} {U V}
    (hx : r.Matches x U) (hy : r.Matches y V) : r.Matches (x ⊓ y) (U ⊔ V) :=
  r.inf' hx hy

lemma sup {X : R} {x y : S.gen.pt X} {U V}
    (hx : r.Matches x U) (hy : r.Matches y V) : r.Matches (x ⊔ y) (U ⊓ V) :=
  r.sup' hx hy

lemma act {X Y : R} {x : S.gen.pt X} {U}
    (hx : r.Matches x U) (e : X ≅ Y) :
    r.Matches (e ◃ x) (pushCut (r.F.map e.inv.op) U) :=
  r.act' hx e

lemma blk {X Y Z : R} {x : S.gen.pt X} {y : S.gen.pt Y} {U V}
    (hx : r.Matches x U) (hy : r.Matches y V) (s : SumFrame X Y Z) :
    r.Matches s⟬x,y⟭
      (pushCut (r.F.map s.fst.op) U ⊔ pushCut (r.F.map s.snd.op) V) :=
  r.blk' hx hy s

lemma left {X : R} {x : S.gen.pt X} {U}
    (hx : r.Matches x U) (Y : R) :
    r.Matches (x ⊗ₛ (0 : S.gen.pt Y))
      (pushCut (μ r.F (op X) (op Y)) (U ⊗ₖ ⊤)) :=
  r.left' hx Y

lemma right {Y : R} {y : S.gen.pt Y} {V}
    (hy : r.Matches y V) (X : R) :
    r.Matches ((0 : S.gen.pt X) ⊗ₛ y)
      (pushCut (μ r.F (op X) (op Y)) (⊤ ⊗ₖ V)) :=
  r.right' hy X

variable {X : R} {x y : S.gen.pt X} {U V : Cut (r.F.obj (op X))}

lemma le_iff (hx : r.Matches x U) (hy : r.Matches y V) :
    U ≤ V ↔ y ≤ x := by
  simpa [Raw.carry_id, Subobject.MapsTo.id_iff] using (hy.carry_iff hx (𝟙 X)).symm

lemma eq_iff (hx : r.Matches x U) (hy : r.Matches y V) :
    U = V ↔ x = y := by
  rw [le_antisymm_iff, hx.le_iff hy, hy.le_iff hx, ← le_antisymm_iff]
  exact eq_comm

lemma uniq (hx : r.Matches x U) (hy : r.Matches x V) : U = V :=
  (hx.eq_iff hy).mpr rfl

lemma clear (hx : r.Matches x U) (hh : h x ≤ 0) : Clear U := by
  refine ⟨hx.rational, le_antisymm (Neutral.deg_sub (sat U)) ?_⟩
  simpa using hx.price (a := 0) hh

lemma dirDist_cut (hx : r.Matches x U) (hy : r.Matches y V) :
    dirDist U V = wt X * gap y x := by
  rw [dirDist, hx.size_cut, (hx.sup hy).size_cut, gap, sup_comm]
  ring

end Horizontal.Matches

namespace Realization

variable (r : Realization S h A)
variable {X : R} {x y : S.gen.pt X} {U V : Cut (r.F.obj (op X))}

lemma dirDist_spec (hx : r.Matches x U) (hy : r.Matches y V)
    (v : P) {t : ℝ} (ht : 0 ≤ t) :
    dirDist ((r.place v t).spec U) ((r.place v t).spec V) =
    wt X * P.weight v * gap (S.R v (scale t y)) (S.R v (scale t x)) := by
  simpa only [sup_idem, inf_idem] using r.dirDist_spec_sup hy hy hx v ht

lemma spec_le (hx : r.Matches x U) (hy : r.Matches y V)
    (v : P) {t : ℝ} (ht : 0 ≤ t) (h : S.R v (scale t y) ≤ S.R v (scale t x)) :
    (r.place v t).spec U ≤ (r.place v t).spec V := by
  rw [← dirDist_eq_zero, r.dirDist_spec hx hy v ht, gap, sup_eq_right.mpr h,
    sub_self, mul_zero]

lemma spec_eq (hx : r.Matches x U) (hy : r.Matches y V)
    (v : P) {t : ℝ} (ht : 0 ≤ t) (h : S.R v (scale t x) = S.R v (scale t y)) :
    (r.place v t).spec U = (r.place v t).spec V :=
  le_antisymm (r.spec_le hx hy v ht h.ge) (r.spec_le hy hx v ht h.le)

end Realization

end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
