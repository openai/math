module

public import OAI.NumberTheory.Langlands.ActionA.ModData.Zipped
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Fresh matrix decompositions

Spectators can (actively) be split up via rank-one columns. We
often ask the entries in such a splitting to commute with a
prescribed family.

The notation below works also with non-strict unit/associativity.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Active

open CategoryTheory.Langlands
open scoped Ac

variable {A C : Ac} [Tensor A] {F : AF A C}
  (D : Active F) {X Y a b : A}

/-- A seed bank of arrows, closed under composition and left prefixing. -/
structure Bank where
  ok {a b : A} : Mor (F a) (F b) → Prop
  map {a b : A} (f : Mor a b) : ok (F.map f)
  seq {a b c : A} {f : Mor (F a) (F b)} {g : Mor (F b) (F c)} :
    ok f → ok g → ok (f ≫ₐ g)
  wl (X : A) {a b : A} {f : Mor (F a) (F b)} : ok f → ok (D.wl X f)

abbrev Out (F : AF A C) (a : A) := Mor (F a) (F (tUnit A))

abbrev In (F : AF A C) (a : A) := Mor (F (tUnit A)) (F a)

def headOut (X : A) (p : Out F a) : Mor (F (X ⊗ₒ a)) (F X) :=
  D.wl X p ≫ₐ F.map (tRUnit X).hom

def headIn (X : A) (p : In F a) : Mor (F X) (F (X ⊗ₒ a)) :=
  F.map (tRUnit X).inv ≫ₐ D.wl X p

lemma head_pair (X : A) (p : Out F a) (q : In F b) :
    D.headOut X p ≫ₐ D.headIn X q = D.wl X (p ≫ₐ q) := by
  rw [headOut,headIn,Mor.seq_assoc,← raₐ% AF.map_seq,IsoA.hom_inv,AF.map_aid,
      Mor.aid_seq,wl_seq]

lemma slide_out {p : Out F a} {f : Mor (F X) (F Y)} (h : D.Commute f p) :
    D.wr f a ≫ₐ D.headOut Y p = D.headOut X p ≫ₐ f := by
  unfold Commute at h
  rw [headOut,headOut, raₐ% h,wr_unit,Mor.seq_assoc]

lemma slide_in {q : In F a} {f : Mor (F X) (F Y)} (h : D.Commute f q) :
    f ≫ₐ D.headIn Y q = D.headIn X q ≫ₐ D.wr f a := by
  apply (F.map_isIso (tRUnit X).hom_isIso).cancel_left.mp
  unfold Commute at h
  rw [headIn,headIn, ← raₐ% wr_unit,← raₐ% AF.map_seq,IsoA.hom_inv,AF.map_aid,
      Mor.aid_seq,h]
  rw [Mor.seq_assoc (F.map (tRUnit X).inv),← raₐ% AF.map_seq,IsoA.hom_inv,
      AF.map_aid,Mor.aid_seq]

lemma headIn_assoc (X a : A) (q : In F b) :
    D.headIn (X ⊗ₒ a) q ≫ₐ F.map (tAssoc X a b).hom = D.wl X (D.headIn a q) := by
  rw [headIn,Mor.seq_assoc,wl_assoc,headIn,wl_seq,wl_passive,← raₐ% AF.map_seq]
  congr 2

  apply (tRUnit (X ⊗ₒ a)).hom_isIso.cancel_left.mp
  rw [raₐ% IsoA.hom_inv]
  conv => rhs; lhs; rw [← tAssoc_tRUnit]
  rw [Mor.seq_assoc,← Langlands.wl_seq,IsoA.hom_inv,tMap_aid,Mor.seq_aid]

namespace Bank
variable {D} (B : D.Bank)

/-- Every additively stable property containing the indicated matrix units
holds of identity. -/
def Split (a) (Fresh : Out F a → In F a → Prop) : Prop :=
  ∀ P : Mor (F a) (F a) → Prop, P 0 →
    (∀ f g, P f → P g → P (f+g)) →
    (∀ p q, B.ok p → B.ok q → Fresh p q → P (p ≫ₐ q)) → P (aid _)

def Rich : Prop := ∀ a, B.Split a (fun _ _ => True)

lemma aid_ok (a) : B.ok (aid (F a)) := by simpa using B.map (aid a)

end Bank
end OAI.NumberTheory.Langlands.Active

namespace OAI.NumberTheory.Langlands.Active
open scoped Ac

variable {A C : Ac} [Tensor A] {F : AF A C} {D : Active F}
  (B : D.Bank) (I M : Type)

/-- A family of ambient wires. The arrows we can lift are postulated
to be closed under addition and composition (when alive). -/
structure Rack (F : AF A C) (I M : Type) where
  W : I → M → A
  live : I → M → Prop
  lift {x y} : ((m : M) → Mor (F (W x m)) (F (W y m))) → Prop
  zero (x y : I) : @lift x y (fun _ => 0)
  add {x y f g} : @lift x y f → @lift x y g → lift (fun m => f m + g m)
  seq {x y z f g} : (∀ m, live x m → live z m → live y m) →
    @lift x y f → @lift y z g → lift (fun m => f m ≫ₐ g m)
  of_eq {x y f g} : @lift x y f → (∀ m, live x m → live y m → g m = f m) → lift g
  aid (x : I) : @lift x x (fun _ => Langlands.aid _)

variable {I M} (R : Rack F I M)

/-- Condition of commuting with components of fresh matrix resolutions. -/
def Clears {U V : M → A} (p : M → Prop) (f : ∀ m, Mor (F (U m)) (F (V m))) : Prop :=
  ∀ a, B.Split a (fun _ q => ∀ m, p m → D.Commute (f m) q)

/-- Proxy y for x · a. The static assumption (`out_` and `in_`) supplies
lifts for rank-one columns between x and y. -/
structure Hook (x : I) (a : A) (y : I) where
  live (m : M) : R.live x m ↔ R.live y m
  hom (m : M) : Mor (F (R.W x m ⊗ₒ a)) (F (R.W y m))
  inv (m : M) : Mor (F (R.W y m)) (F (R.W x m ⊗ₒ a))
  hom_inv (m : M) : R.live x m → hom m ≫ₐ inv m = aid _
  inv_hom (m : M) : R.live x m → inv m ≫ₐ hom m = aid _
  out_ (p : Out F a) : B.ok p → R.lift (fun m => inv m ≫ₐ D.headOut _ p)
  in_ (q : In F a) : B.ok q → R.lift (fun m => D.headIn _ q ≫ₐ hom m)

namespace Hook
variable {B R} {x y z w : I} {a b : A}

lemma unit (H : Hook B R x (tUnit A) y) :
    R.lift (fun m => H.inv m ≫ₐ F.map (tRUnit _).hom) :=
  R.of_eq (H.out_ _ (B.aid_ok _)) (by intros; simp [headOut])

/-- Universal row trick. To lift an arrow out of a proxy, test on
rank-one columns. -/
lemma pass (H : Hook B R x a y)
    (k : ∀ m, Mor (F (R.W x m ⊗ₒ a)) (F (R.W z m)))
    {Fresh} (s : B.Split a Fresh)
    (h : ∀ p q, B.ok p → B.ok q → Fresh p q → R.lift (fun m => D.headIn _ q ≫ₐ k m)) :
    R.lift (fun m => H.inv m ≫ₐ k m) := by
  let P (f) := R.lift (fun m => H.inv m ≫ₐ D.wl _ f ≫ₐ k m)
  have r : P (aid _) := s P
    (R.of_eq (R.zero y z) (by intros; simp))
    (fun f g d e => R.of_eq (R.add d e) (by intros; rw [wl_add,Mor.add_seq,Mor.seq_add]))
    (fun p q hp hq hpq => R.of_eq
      (R.seq (fun m hy _ => (H.live m).mpr hy) (H.out_ p hp) (h p q hp hq hpq))
      (by intros; rw [Mor.seq_assoc,raₐ% head_pair]))
  exact R.of_eq r (by intros; simp)

/-- Lifting between proxies over a common vertex. -/
lemma cross (rich : B.Rich) (H : Hook B R x a y) (G : Hook B R x b z)
    (f : Mor (F a) (F b)) (hf : B.ok f) :
    R.lift (fun m => H.inv m ≫ₐ D.wl _ f ≫ₐ G.hom m) := by
  apply H.pass _ (rich a)
  intro _ q _ hq _
  exact R.of_eq (G.in_ _ (B.seq hq hf)) (by intros; simp [headIn, wl_seq, Mor.seq_assoc])

lemma edge (H : Hook B R x a y) (G : Hook B R z a w)
    (f : ∀ m, Mor (F (R.W x m)) (F (R.W z m))) (hf : R.lift f)
    (hc : Clears B (fun m => R.live x m ∧ R.live z m) f) :
    R.lift (fun m => H.inv m ≫ₐ D.wr (f m) a ≫ₐ G.hom m) := by
  apply H.pass _ (hc a)
  intro _ q _ hq c
  exact R.of_eq
    (R.seq (fun m _ hw => (G.live m).mpr hw) hf (G.in_ q hq))
    (fun m hx hw => by rw [raₐ% D.slide_in (c m ⟨hx,(G.live m).mpr hw⟩)])

lemma chain (rich : B.Rich)
    (H : Hook B R x a y) (G : Hook B R y b z) (K : Hook B R x (a ⊗ₒ b) w)
    (hc : Clears B (R.live x) H.inv) :
    R.lift (fun m => G.inv m ≫ₐ D.wr (H.inv m) b ≫ₐ
      F.map (tAssoc _ a b).hom ≫ₐ K.hom m) := by
  apply G.pass _ (hc b)
  intro _ q _ hq c
  have t := H.cross rich K (D.headIn a q) (B.seq (B.map _) (B.wl a hq))
  exact R.of_eq t (fun m hy _ => by
    rw [← raₐ% D.slide_in (c m ((H.live m).mpr hy)), raₐ% headIn_assoc])

end Hook
end OAI.NumberTheory.Langlands.Active
