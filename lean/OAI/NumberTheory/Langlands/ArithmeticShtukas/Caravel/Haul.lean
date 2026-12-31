module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Pass
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Shield
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Sample
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Fork
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-! # Harvest a test that works simultaneously for all inputs -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open CategoryTheory

open DG Filter Topology Confluence Energy

variable {A : TriCat.{0}} {P : Price A} {u : A → ℝ}

namespace Pass

variable {B : TriCat.{0}} {Q : Price B} {v : B → ℝ} {F : A ⥤ B}

theorem cut (p : Pass P u Q v F) {b L X R} (h : P.IsCut b L X R) :
    Q.IsCut b (F.obj L) (F.obj X) (F.obj R) :=
  ⟨p.high h.1, p.low h.2.1, h.2.2.map p.exact⟩

theorem ioc (p : Pass P u Q v F) {a b X} (h : P.Ioc a b X) :
    Q.Ioc a b (F.obj X) :=
  ⟨p.high h.1, p.low h.2⟩

theorem display (p : Pass P u Q v F) (h : IsCharge v)
    {X Y : A} (f : X ⟶ Y) {X' Y' : B} (g : X' ⟶ Y')
    (a : F.obj X ≅ X') (b : F.obj Y ≅ Y')
    (e : F.map f ≫ b.hom = a.hom ≫ g) :
    screen P u f = screen Q v g := by
  funext c
  unfold screen
  rw [← Q.readIm_iso h c a b e, ← Q.readIm_iso Q.isCharge c a b e,
    Price.readIm_map p.exact p.cut h p.fee, Price.readIm_map p.exact p.cut Q.isCharge p.charge]

end Pass

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {Q : BUP.Prices C} {v : ∀ i, (C i).Obj → ℝ}

variable {J : Graph}

def Floats (P : Price A) (u : A → ℝ) (X : J.Rep A) (Q : BUP.Prices C)
    (v : ∀ i, (C i).Obj → ℝ) (W : J.Rep K.pre.Obj) : Prop :=
  ∃ (m : K.MatchesNow Q) (w : K.cat.Obj → ℝ),
    IsCharge (C := K.cat.triCat) w ∧
    (∀ Z : K.pre.Obj, Tendsto (fun i => v i (Z.1 i)) U.f (𝓝 (w (K.ob Z)))) ∧
    Links P u X (K.nowPrice Q m.priced) w (W.post K.q.h)

variable {X : J.Rep A} {W : J.Rep K.pre.Obj} {k : J.Obj} {Y : A}

def Soundings (P : Price A) (u : A → ℝ) (X : J.Rep A) (f : X.obj k ⟶ Y)
    (Q : BUP.Prices C) (v : ∀ i, (C i).Obj → ℝ)
    (W : J.Rep K.pre.Obj) {Z : K.pre.Obj} (g : W.obj k ⟶ Z) : Prop :=
  ∀ {lo hi s M α : ℝ} {e : I → ℝ}, -3 / 4 ≤ lo → hi ≤ -1 / 4 →
    Resolution lo hi s M α → Tendsto e U.f (𝓝 0) →
    ∀ {j} (l r : J.edge j k),
    Conflict lo hi s α
      (screen P u (X.map l ≫ f)) (screen P u (X.map r ≫ f)) →
    ¬ ∀ᶠ i in U.f, Shield (Q i) (v i) M α (e i)
      ((K.eval i).h.map (W.map l ≫ g)) ((K.eval i).h.map (W.map r ≫ g))

theorem Floats.haul [BUP.Law] [U.CI] (h : Floats P u X Q v W)
    {a b b' : ℝ}
    (hx : ∀ᶠ i in U.f, (Q i).High a ((W.obj k).1 i))
    (hy : P.Ioc a b Y) (hb : b < b')
    (f : X.obj k ⟶ Y) :
    ∃ (Z : K.pre.Obj) (g : W.obj k ⟶ Z),
      (∀ i, (Q i).Ioc a b' (Z.1 i)) ∧ Soundings P u X f Q v W g := by
  obtain ⟨m, w, hw, lim, F, p, ⟨e⟩⟩ := h
  let R := K.nowPrice Q m.priced
  let a' := Graph.Rep.isoAt e
  obtain ⟨Z, g, d, sq, hz⟩ := sample_test m hx (p.ioc hy) hb ((a' k).inv ≫ F.map f)
  refine ⟨Z, g, hz, ?_⟩
  intro lo hi s M α ε bot top res small j l r conf sh
  have eq (r : J.edge j k) :
      screen P u (X.map r ≫ f) = screen R w (K.q.h.map (W.map r ≫ g)) := by
    apply p.display hw _ _ (a' j) d
    have es : F.map (X.map r) ≫ (a' k).hom = (a' j).hom ≫ K.q.h.map (W.map r) :=
      e.hom.naturality r
    rw [Functor.map_comp, Functor.map_comp, ← sq]
    simp only [Category.assoc]
    rw [← Category.assoc (a' j).hom, ← es, Category.assoc, Iso.hom_inv_id_assoc]
  rw [eq, eq] at conf
  exact conf.no_shield bot top res (shield m hw lim small sh)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
