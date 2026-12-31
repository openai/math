module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.GapTile
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Objective
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Mates

/-!
# Pulling the root gap

At the empty (unit) seed. Entry-invariance for a horizontal torch.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
open LatticeModifications Pair Supply Oriel PIT Emission XP _root_.CategoryTheory DG Filter
open scoped Ac


section
variable {A B C : DGCat.{0}}

/-- A transfer respects a pair of gap functionals. -/
def Carries [Stable B]
    (g : (A.Obj → ℂ) →ₗ[ℂ] ℂ) (h : (B.Obj → ℂ) →ₗ[ℂ] ℂ)
    (u : A ⟶ B) : Prop :=
  ∀ ⦃φ⦄, IsCharge (C := B.triCat) φ → g (u.pull φ) = h φ

variable {g : (A.Obj → ℂ) →ₗ[ℂ] ℂ}
    {h : (B.Obj → ℂ) →ₗ[ℂ] ℂ} {k : (C.Obj → ℂ) →ₗ[ℂ] ℂ}
    {u : A ⟶ B} {v : B ⟶ C}

lemma Carries.id [Stable A] : Carries g g (𝟙 A) := by
  intro φ p
  rw [p.pull_id]

lemma Carries.comp [Stable B] [Stable C]
    (a : Carries g h u) (b : Carries h k v) :
    Carries g k (u ≫ v) := by
  intro φ p
  rw [p.pull_comp, a (p.pull v), b p]

lemma Carries.symm [Stable A] [Stable B] [IsIso u] (a : Carries g h u) :
    Carries h g (inv u) := by
  intro φ p
  rw [← a (p.pull _), ← p.pull_comp, IsIso.hom_inv_id, p.pull_id]

end

/-- Entry on bare venues knows the seed embedding along an augmentation. -/
class RootAPI : Prop where
  points [Serre.Available.{0}] {I : Type} {L : Ac.{0}} [Tensor L]
      {U : UFrame I} {S : Theme I} {x : Years L S} {b s c F G m n} :
    x.Grown U b s F m → x.Grown U b s G n →
    Theme.Records.Augment U F m G n 1 →
    (x.stage U).Admits c F G n →
    ∃ j, (x.scene U F m).Points c (x.venue U c G n) (F.route G)
      (via U c F m G n j) 1 (x.next U c F m G n)

variable [Serre.Available.{0}] {I : Type} {L : Ac.{0}} [Tensor L]
  {S : Theme I} {x : Years L S}

section
variable (U : UFrame I) (b : x.Buttons) (s : ℕ → ℕ)
  (c : Seal.Mode) (t : Narrow x) (F : Face) (m : S.Records) (y : ℚ)

abbrev hi := (t.duo F 0 m).hi y

abbrev rootGap :=
  gap x U b s c F m (Illum.Objective.bare x U F m c).root (hi t F m y)

/-- Backed at some aperture (need not be that of the partner). -/
def Kindled := ∃ a, t.Backed U F a m b s

def Aligned := ∀ ⦃m n⦄, x.Incl U b s F m n 1 →
  ∀ᶠ i in U.f, (t i).Aligns F (m i) (n i)

end

variable {U : UFrame I} {b : x.Buttons} {s : ℕ → ℕ}
  {c : Seal.Mode} {t : Narrow x} {F G : Face} {m n : S.Records} {y : ℚ}

omit [Serre.Available] in
lemma Kindled.backed (h : Kindled U b s t F m) (y0 : 0 ≤ y) :
    BackedPaint U b s F m (hi t F m y) :=
  let ⟨_,h⟩ := h; ⟨_,_,_,y0,h,rfl⟩

variable [WhAPI] [BureauAPI] [TileAPI] [RootAPI]

lemma carries_next (hc : c.up) (y0 : 0 ≤ y)
    (gf : x.Grown U b s F m) (gg : x.Grown U b s G n)
    (a : Theme.Records.Augment U F m G n 1)
    (ad : (x.stage U).Admits c F G n)
    (hf : Kindled U b s t F m) (hg : Kindled U b s t G n)
    (o : Overlap U F m n (hi t F m y) (hi t G n y)) :
    Carries (rootGap U b s c t F m y) (rootGap U b s c t G n y) (x.next U c F m G n) := by
  intro φ p
  obtain ⟨j,pt⟩ := RootAPI.points gf gg a ad
  have k := gap_tile a ad hc hc j pt (hf.backed y0) (hg.backed y0) o
    (Illum.Objective.bare x U F m c).root p 1
  rw [DMap.collect_one, inv_one, one_smul] at k
  exact k

lemma carries_enter (hc : c.up) (y0 : 0 ≤ y)
    (g : (bareDepot L c).Gate U x b s F G m)
    (hf : Kindled U b s t F m) (hg : Kindled U b s t G m) :
    Carries (rootGap U b s c t F m y) (rootGap U b s c t G m y)
      ((bareDepot L c).enter U x F G m) :=
  carries_next hc y0 g.src g.tgt (.self _ g.le g.slots) g.admits hf hg
    ⟨_,.refl _,.of_forall (fun _ _ _ _ _ => HEq.rfl)⟩

lemma carries_incl (hc : c.up) (y0 : 0 ≤ y)
    (i : x.Incl U b s F m n 1)
    (hf : Kindled U b s t F m) (hg : Kindled U b s t F n)
    (al : Aligned U b s t F) :
    Carries (rootGap U b s c t F m y) (rootGap U b s c t F n y)
      ((bareDepot L c).incl U x F m n) :=
  carries_next hc y0 i.src i.tgt i.aug (i.tgt.gate (bareDepot L c)).admits hf hg
    ⟨_,.refl _,(al i).mono fun _ a A => a.heq y false A⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
