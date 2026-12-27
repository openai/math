module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Tack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt.Gild

/-!
# Prescribed target lifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Deep

open _root_.CategoryTheory CategoryTheory Limits Category
open P3.Paired Splice Soundings Basin SharedCat

set_option maxHeartbeats 40000

variable {B : Basin} {p : Nat.Primes} {S Ω : Finset Nat.Primes} {Y : Primary}
  {m : Marking Y} {s : Soundings}

variable (h : Deep B S Ω m s) (g : Guarded Ω) (hp : p ∈ Ω)
  (e : B.Windrose p m.E)

local notation "Q" => Frac.functor (some p.val)
local notation "T" => Reflex.Torch B.toContext p
local notation "E" => h.extension.wedge e g hp

private lemma inc_f {C : Type*} [Category* C] [Abelian C] {X : Pair C ℤ} {u v : Cove X}
    (le : u.lan ≤ v.lan) :
    (Cove.inc le).f 0 = Subobject.ofLE _ _ (X.totals_mono le 1) :=
  u.stable.isSub.ofLE_f v.stable.isSub (X.totals_mono le) 1

lemma foil (q : Ω) :
    Gilt.foilIncl s S p q (B.pair m.E) ≫ ((E).printHead q).f 0 = 0 := by
  have k : ((E).inc q).f 0 = Gilt.foilIncl s S p q (B.pair m.E) :=
    inc_f (u := (E).c q) (v := (E).o q) ((E).le q)
  erw [← k]
  exact (((E).head_ses q).f 0).zero

/-- Finite lift for the five-target construction. -/
abbrev gamma (q : Ω) :=
  Gilt.halo B s S p q m _ (h.foil g hp e q)

section
variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
  {X L R T' : C} {W : D} (x : W ⟶ F.obj X)

private lemma post {f : X ⟶ L} {g : L ⟶ T'} {i : X ⟶ R} {j : R ⟶ T'} (k : f ≫ g = i ≫ j) :
    (x ≫ F.map f) ≫ F.map g = (x ≫ F.map i) ≫ F.map j := by
  rw [assoc, assoc, ← F.map_comp, ← F.map_comp, k]

private lemma post_zero [HasZeroMorphisms C] [HasZeroMorphisms D] [F.PreservesZeroMorphisms]
    {f : X ⟶ L} {g : L ⟶ T'} (k : f ≫ g = 0) :
    (x ≫ F.map f) ≫ F.map g = 0 := by
  rw [assoc, ← F.map_comp, k, F.map_zero, comp_zero]
end

variable (r : B.Touch m)

abbrev sectionAt (q : Ω) : (Q).obj T ⟶ (term Q 0).obj ((E).o q).cx :=
  yarn B p r ≫ (Q).map (launch S (B.pair m.E) p q)

variable {e}
  (sub : S ⊆ Ω)
  (closed : B.wisp p m ≫ (veil (B.pair m.E) p).complex.d 1 (1+1) = 0)
  (low : launch S (B.pair m.E) p p ≫ (h.extension.wedge e g hp).residue.f 1 = 0)
  (hr : B.Flush s S r)

include sub closed low hr

lemma fits {w : B.Windrose p Y} {i} (k : Windrose.Natural m.ι w e i) :
    Wedge.Fits Q (h.base.map h.extension k g hp) ((Q).map (B.wisp p m))
      (h.gamma g hp e) (B.bleu p r) (yarnG B p r g h.extension.entry)
      (h.sectionAt g hp e r) where
  closed := by erw [← (Q).map_comp, closed, (Q).map_zero]
  difference := (silk_bleu B p r).trans (silk_arch B p r g _)
  short q := (h.short hr).corner B p r g _ sub closed (E) q rfl
  loc q := post Q (yarn B p r) (strand_loc (B.enter g h.extension.entry) p S q)
  lift q := by
    erw [sectionAt, assoc]
    exact Gilt.thrust_halo B s S p q _ _ r (hr q) (lash_yarn B p r)
  residue := post_zero Q (yarn B p r) low

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Deep
