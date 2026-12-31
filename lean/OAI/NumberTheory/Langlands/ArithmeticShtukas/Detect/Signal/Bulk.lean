module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BeaconAPI
public import OAI.NumberTheory.Langlands.BUP.Matches.UltraRank
import OAI.NumberTheory.Langlands.Price.RCost

/-!
# Bows obtained by assembling components in a BUP
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

open CategoryTheory

/-- Iso-square. -/
def EqArrow {D : Type} [Category* D] {A B X Y : D} (f : A ⟶ X) (g : B ⟶ Y) : Prop :=
  ∃ (e : A ≅ B) (i : X ≅ Y), f ≫ i.hom = e.hom ≫ g

section
variable {C : TriCat.{0}} {A B X Y W Z : C} {f : A ⟶ X} {g : B ⟶ Y} {r : W ⟶ Z}

lemma EqArrow.act (h : EqArrow f g) (a : Bow C) :
    EqArrow (a.act f) (a.act g) := by
  obtain ⟨e,i,eq⟩ := h
  refine ⟨a.A.mapIso e, a.T.mapIso i, ?_⟩
  unfold Bow.act
  simp only [Functor.mapIso_hom]
  rw [Category.assoc, ← a.β.naturality, ← Category.assoc,
    ← a.A.map_comp, eq, a.A.map_comp, Category.assoc]

lemma EqArrow.rk (h : EqArrow f g) (P : Price C) (p : ℝ) : P.rk p f = P.rk p g := by
  obtain ⟨e,i,eq⟩ := h
  rw [← P.rk_comp_iso p f i.hom, eq, P.rk_iso_comp]

end

lemma EqArrow.refl {D : Type} [Category* D] {A X : D} (f : A ⟶ X) :
    EqArrow f f := ⟨.refl _,.refl _,by simp⟩

lemma EqArrow.trans {D : Type} [Category* D] {A B X Y W Z : D}
    {f : A ⟶ X} {g : B ⟶ Y} {r : W ⟶ Z}
    (h : EqArrow f g) (k : EqArrow g r) : EqArrow f r := by
  obtain ⟨e,i,eq⟩ := h
  obtain ⟨t,j,hj⟩ := k
  refine ⟨e ≪≫ t,i ≪≫ j,?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, eq, Category.assoc, hj, Category.assoc]

lemma act_one {C : TriCat.{0}} {X Y : C} (f : X ⟶ Y) :
    (1 : Bow C).act f = f := Category.comp_id f

lemma act_id {C : TriCat.{0}} (a : Bow C) (X : C) :
    a.act (𝟙 X) = a.β.app X := by rw [Bow.act, a.A.map_id, Category.id_comp]

lemma act_mul {C : TriCat.{0}} (a b : Bow C) {X Y : C} (f : X ⟶ Y) :
    (a*b).act f = b.act (a.act f) := by
  unfold Bow.act
  rw [Bow.mul_beta, b.A.map_comp, Category.assoc]
  rfl

open DG Filter Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  (K : BUP U C)

/-- Compatibility of a target Bow on representatives. -/
def Raises (a : ∀ i, Bow (C i).triCat) (b : Bow K.cat.triCat) : Prop :=
  ∀ ⦃x y : K.pre.Obj⦄ (f : x ⟶ y), ∃ (x' y' : K.pre.Obj) (g : x' ⟶ y'),
    EqArrow (K.q.h.map g) (b.act (K.q.h.map f)) ∧
    ∀ᶠ i in U.f, EqArrow ((K.eval i).h.map g) ((a i).act ((K.eval i).h.map f))

namespace Raises

variable {K}
  {a c : ∀ i, Bow (C i).triCat} {b d : Bow K.cat.triCat}

lemma mul (h : Raises K a b) (k : Raises K c d) :
    Raises K (fun i => a i * c i) (b*d) := by
  intro x y f
  obtain ⟨_,_,g,e,ei⟩ := h f
  obtain ⟨_,_,r,u,ui⟩ := k g
  refine ⟨_,_,r,?_⟩
  simp only [act_mul]
  exact ⟨u.trans (e.act d), (ei.and ui).mono fun i w => w.2.trans (w.1.act _)⟩

lemma pow (h : Raises K a b) (j : ℕ) : Raises K (fun i => (a i)^j) (b^j) := by
  induction j with
  | zero =>
    simp only [pow_zero]
    intro x y f
    refine ⟨_,_,f,?_⟩
    simp only [act_one]
    exact ⟨.refl _,Eventually.of_forall fun _ => .refl _⟩
  | succ j ih => simpa only [pow_succ] using ih.mul h

lemma rank [BUP.Law] [U.CI] (h : Raises K a b) {P : BUP.Prices C} (m : K.MatchesNow P)
    (x : K.pre.Obj) (j : ℕ) (p : ℝ) :
    Tendsto (fun i => ρ (P i) (a i) j p (x.1 i)) U.f
      (𝓝 (ρ (K.nowPrice P m.priced) b j p (K.ob x))) := by
  obtain ⟨_,_,g,e,ei⟩ := h.pow j (𝟙 x)
  rw [K.q.h.map_id, act_id] at e
  unfold ρ
  rw [← e.rk _ p]
  refine (m.tendsto_rk p g).congr' (ei.mono ?_)
  intro i w
  rw [(K.eval i).h.map_id, act_id] at w
  exact w.rk _ p

end Raises
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
