module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Needle
public import OAI.NumberTheory.Langlands.ED.PencilBasic

/-!
# Transporting diagrams with needles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED ED.Torsion ED.Code
open scoped Ac

variable [Division] [TorsionData] [Phases]


namespace Wire

variable {d : Type} [Fintype d] {C D : Ac.{0}}
  {A B : Diagram d C} {p : d → P}

lemma post (g : AF C D) (ha : Denominators A p) :
    Denominators (A.post g) p :=
  fun W => g.map_isIso (ha W)

lemma post_ratio (g : AF C D) (ha : Denominators A p) (s W) :
    ratio (A.post g) p s W = g.map (ratio A p s W) := by
  apply (post g ha W).cancel_right.mp
  rw [ratio_comp (post g ha) s (add_sub_cancel_left ..)]
  change g.map (A.act _ _ _) = g.map _ ≫ₐ g.map (A.act _ _ _)
  rw [← g.map_seq,ratio_comp ha s (add_sub_cancel_left ..)]

lemma natural {f} (hn : A.Natural B Set.univ f)
    (ha : Denominators A p) (hb : Denominators B p) (s W) :
    ratio A p s W ≫ₐ f W = f W ≫ₐ ratio B p s W := by
  have e t : A.act W (W+_) (thetaAlong p t) ≫ₐ f (W+Width.sq p) =
      f W ≫ₐ B.act W _ (thetaAlong p t) := hn trivial trivial _
  apply (hb W).cancel_right.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, ← e, ← Mor.seq_assoc,
    ratio_comp ha s (add_sub_cancel_left ..),ratio_comp hb s (add_sub_cancel_left ..),e]

omit [TorsionData] [Phases] in
lemma replacement {X : C} (e : IsoA X (A 0)) :
    ∃ (U : Width d → C) (i : ∀ W, IsoA (U W) (A W)) (h : X = U 0),
      (IsoA.ofEq h).hom ≫ₐ (i 0).hom = e.hom := by
  classical
  let b : ∀ W, Σ Y, IsoA Y (A W) :=
    Function.update (fun W => ⟨_,IsoA.refl _⟩) 0 ⟨_,e⟩
  have eq : b 0 = ⟨_,e⟩ := Function.update_self ..
  refine ⟨fun W => (b W).1,fun W => (b W).2,?_⟩
  change ∃ h : X = (b 0).1, (IsoA.ofEq h).hom ≫ₐ (b 0).2.hom = _
  rw [eq]
  exact ⟨rfl,Mor.aid_seq _⟩

variable [MatchingLaw]

/-- Match while keeping the base object exactly. -/
lemma matching {T : Target C} (ht : T.Effective)
    {X : C} [Algebra K0 (Mor X X)]
    (hs : ∀ c, T.scalar c X = algebraMap K0 _ c)
    {F : (d → ℤ) → P → Mor X X} (h : Coordinates F) :
    ∃ (A : Diagram d C) (e : X = A 0), IsPencil T Set.univ A ∧
      ∀ p, p ≠ 0 → Matches A (.ofEq e) (vp p) (F p) := by
  obtain ⟨A,e,pen,m⟩ := MatchingLaw.exists_matches ht hs h
  obtain ⟨U,i,k,eq⟩ := replacement e
  let B : Diagram d C := ⟨U, fun {W V} f => (i W).hom ≫ₐ A.map f ≫ₐ (i V).inv⟩
  have hn : B.Natural A Set.univ (fun W => (i W).hom) := by
    intro W V _ _ f
    change ((i W).hom ≫ₐ A.map f ≫ₐ (i V).inv) ≫ₐ (i V).hom = (i W).hom ≫ₐ A.map f
    simp
  have iso := hn.isoOn (fun W _ => (i W).hom_isIso)
  refine ⟨B,k,pen.iso ht iso.symm,fun p hp => ?_⟩
  have ha := (m p hp).denominators
  have hb : Denominators B (vp p) :=
    fun W => (i W).hom_isIso.seq ((ha W).seq (i _).inv_isIso)
  refine ⟨hb,fun s => (i 0).hom_isIso.cancel_right.mp ?_⟩
  rw [Mor.seq_assoc,Mor.seq_assoc,natural hn hb ha,← Mor.seq_assoc]
  erw [eq]
  exact (m p hp).commute s

end Wire

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
