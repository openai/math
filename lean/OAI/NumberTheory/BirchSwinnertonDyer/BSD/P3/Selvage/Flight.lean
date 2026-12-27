module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Recover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Shears
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch

/-!
# Read slot vanishing off the event parts

Apply Survey. In particular transfer inertia using the free-axis shape.
This layer is agnostic how `R` is assembled (next files).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P3.Selvage
open P2 SharedCat Track
open scoped Cut RootOrder
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} [Fintype I] [LinearOrder I] {p : Nat.Primes}
variable {A : Type*} [Category* A] [Abelian A]

variable {D : Type*} [Category* D] [Abelian D]
variable {b : ℝ}

/-- What we need per event part. `large s U` says that a twist of shape
`s` is big on the (free) axes `U`, with margin zero. -/
abbrev large (s : Shape I) (U : Set I) : Prop := s.2.Fits U (s.1 - 0)

structure Primed (Y : Sh (Option I) (Root I) A) : Prop where
  cr : Chinese (RΓ Y)
  lower {d U} : large (-shapeZ d) U → ((KSlot (RΓ Y) []).obj d).IsGE U.ncard
  upper {d U} : large (shapeZ d) U →
    ((KSlot (RΓ Y) []).obj d).IsLE (Nat.card I - (U.ncard : ℤ))

variable {E : ∀ {n}, PhaseBlock p n → Sh (Option I) (Root I) A}

/-- The slot vanishing property of taking a limit. -/
def Displays (E : ∀ {n}, PhaseBlock p n → Sh (Option I) (Root I) A)
    (ρ : Hanger I) (R : ChDiagram (Tag p I b) D) : Prop :=
  ∀ ps n {x y} (f : x ⟶ y),
    (∀ᶠ k in mesh, ∀ B,
      (cohom (KSlot (RΓ (E B)) (ps.map (Tag.read ρ k B).cut)) n).map
        ((Tag.read ρ k B).functor.map f) = 0) →
      (cohom (KSlot R ps) n).map f = 0

open Tag

namespace Displays

variable {ρ : Hanger I} {R : ChDiagram (Tag p I b) D} (h : Displays E ρ R)
variable (good : ∀ n B, Primed (@E n B))

private lemma exact_iff {T : Type*} [Category* T] (K : ChDiagram T D) (x n) :
    (K.obj x).ExactAt n ↔ (cohom K n).map (𝟙 x) = 0 := by
  rw [(cohom K n).map_id, HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  rfl

include h
private lemma exact_of (ps : List (Cut (Tag p I b))) (n) (x) (z : ∀ᶠ k in mesh, ∀ B,
    ((KSlot (RΓ (E B)) (ps.map (Tag.read ρ k B).cut)).obj (Tag.read ρ k B x)).ExactAt n) :
    ((KSlot R ps).obj x).ExactAt n :=
  (exact_iff ..).mpr (h _ _ _ (z.mono fun _ hk B => (exact_iff ..).mp (hk B)))

include good

private lemma ge (x) : (R.obj x).IsGE 0 := by
  have : ((KSlot R []).obj x).IsGE 0 := by
    rw [CochainComplex.isGE_iff]
    intro j hj
    refine h.exact_of _ _ _ (Eventually.of_forall fun k B => ?_)
    exact (CochainComplex.isGE_iff _ _).mp ((good _ B).lower (U := ∅) (.empty)) j (by simpa)
  exact CochainComplex.isGE_of_iso ((KSlot.nil R).app _) 0

private lemma lower {x} (hx : Below x) {U} (u : (-drop x).BigOn U 0) :
    ((KSlot R []).obj x).IsGE U.ncard := by
  rw [CochainComplex.isGE_iff]
  intro j hj
  refine h.exact_of _ _ _ ?_
  filter_upwards [shape_eq ρ hx] with k hk B
  exact (CochainComplex.isGE_iff _ _).mp
    ((good _ B).lower (U := U) (by rw [hk, ← map_neg]; exact u)) j hj

private lemma upper {x} (hx : Below x) {U} (u : (drop x).BigOn U 0) :
    ((KSlot R []).obj x).IsLE (Nat.card I - (U.ncard : ℤ)) := by
  rw [CochainComplex.isLE_iff]
  intro j hj
  refine h.exact_of _ _ _ ?_
  filter_upwards [shape_eq ρ hx] with k hk B
  exact (CochainComplex.isLE_iff _ _).mp
    ((good _ B).upper (U := U) (by rw [hk]; exact u)) j hj

private lemma recovers : Tag.rays.Recovers R := by
  intro i a b x j
  refine h.exact_of _ _ _ (Eventually.of_forall fun k B => ?_)
  simp only [List.map_cons, List.map_nil, read_rayCut]
  exact (good _ B).cr.recovers (ordinaryAtlas Pole) _ a b _ j

variable {F : A ⥤ D} {Q : Fine p I ⥤ A}
variable (u : Nonempty (includePred Below ⋙ H0 R ≅ includePred Below ⋙ drop.functor ⋙ Q ⋙ F))

include u

private lemma survey :
    Survey drop Below Tag.rays ((ordinaryAtlas _).rays _ _) Q F R where
  down := Tag.down
  bumps := Tag.bumps
  onto := Tag.onto
  step := Tag.step
  ge := h.ge good
  recovers := h.recovers good
  match_h0 := u
  high {x} hx := by
    let s := (ordinaryAtlas (RefinedPole p)).rays I Seam
    filter_upwards [s.bump_eventually (Atlas.wide_high _) (drop x)] with w hw c
    refine ⟨h.ge good _, ?_⟩
    have k := h.upper good (bumps hx c w) (U := Set.univ) (by rw [step]; exact hw c)
    rw [Set.ncard_univ, sub_self] at k
    exact CochainComplex.isLE_of_iso ((KSlot.nil R).app _) _

variable [HasColimitsOfShape (Cut ℝ) A] [HasExactColimitsOfShape (Cut ℝ) A]
variable [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Faithful]

local notation "r" => Atlas.rays I Seam (ordinaryAtlas (RefinedPole p))

private lemma exact_target {x} (hx : Below x) (ps) (j) (z : ((KSlot R ps).obj x).ExactAt j) :
    ((KSlot (RΓ ((r).loc Q)) (ps.map drop.cut)).obj (drop x)).ExactAt j :=
  (exact_iff ..).mpr (((h.survey good u).zero hx (𝟙 x) _ _).mp ((exact_iff ..).mp z))

private lemma inertia : Inertia 0 0 (RΓ ((r).loc Q)) where
  lower {d U} k := by
    obtain ⟨x, hx, rfl⟩ := onto (b := b) d
    have : ((KSlot (RΓ ((r).loc Q)) []).obj (drop x)).IsGE U.ncard :=
      (CochainComplex.isGE_iff _ _).mpr fun j hj => h.exact_target good u hx [] j
        ((CochainComplex.isGE_iff _ _).mp (h.lower good hx k) j hj)
    exact CochainComplex.isGE_of_iso ((KSlot.nil _).app _) _
  upper {d U} k := by
    obtain ⟨x, hx, rfl⟩ := onto (b := b) d
    have : ((KSlot (RΓ ((r).loc Q)) []).obj (drop x)).IsLE (Nat.card I - (U.ncard : ℤ)) :=
      (CochainComplex.isLE_iff _ _).mpr fun j hj => h.exact_target good u hx [] j
        ((CochainComplex.isLE_iff _ _).mp (h.upper good hx k) j hj)
    exact CochainComplex.isLE_of_iso ((KSlot.nil _).app _) _

omit good u h [LinearOrder I] in
private lemma guardLift (d : Fine p I) (g : Cut (Tag p I b)) :
    ∃ x : Tag p I b, drop x = d ∧ Below (x + g.val) := by
  obtain ⟨y, hy, e⟩ := onto (b := b) (d + drop.lin g.val)
  exact ⟨y - g.val, by rw [TMap.sub, e, add_sub_cancel_right], by simpa⟩

lemma finish : IsIso ((r).unit Q) ∧ Liftable b E ((r).loc Q) := by
  refine ⟨(h.survey good u).unit, h.inertia good u, ?_, ?_⟩
  · intro ps ps' l j z d
    obtain ⟨cs, rfl, e⟩ := liftList ρ l
    obtain ⟨x, hx, rfl⟩ := onto (b := b) d
    apply h.exact_target good u hx
    refine h.exact_of cs j x ?_
    filter_upwards [z] with k hk B
    rw [e]
    exact hk B _
  · intro ps ps' l g G m z d j
    obtain ⟨cs, rfl, e⟩ := liftList ρ l
    obtain ⟨a, rfl, s⟩ := liftCut ρ m
    obtain ⟨x, rfl, hx⟩ := guardLift d a
    let f : x ⟶ x + a.val := homOfLE (le_add_of_nonneg_right a.2)
    -- forget is additive by definition.
    apply ((h.survey good u).zero hx f cs j).mp
    refine h cs j f ?_
    filter_upwards [z] with k hk B
    rw [e]
    exact (hk B).map_eq_zero (by simp [← s, TMap.add]) _ _

end Displays
end BSD.P3.Selvage

end OAI.NumberTheory.BirchSwinnertonDyer
