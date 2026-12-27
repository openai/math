module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Receipt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Deck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.LawCore

/-!
# Bit decks in rank ultralimits

Take a family of decks. All their objects are neutral of mass 1, so pass
to the limit and inherit the coherences via `Receipt.F`. Since the scores
have fixed laws, they pass to the limit level-by-level everywhere, not
just at continuity points of a limiting law.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit

open SharedCat P2 P2.H
open Filter Topology MeasureTheory
open _root_.CategoryTheory CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal
open scoped Score

section
variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]

private lemma copyScore
    {K : Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]
    {u : ℝ → K} (hu : Antitone u) (f : Score L)
    (hs : ∀ a, size (u a) = size (f.level a)) (ht : size (⊤ : K) = size (⊤ : L)) :
    ∃ g : Score K, g.level = u ∧ g.law = f.law := by
  have valid : Score.Valid u := by
    refine Score.valid_of_limits hu (fun a ↦ ?_) ?_ ?_
    · refine tendsto_iff_dist_tendsto_zero.mpr
        ((tendsto_iff_dist_tendsto_zero.mp (f.tendsto_level_left a)).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with b (h : b < a)
      rw [dist_eq_size_sub (hu h.le), hs, hs, dist_eq_size_sub (f.antitone h.le)]
    · refine tendsto_iff_dist_tendsto_zero.mpr
        ((tendsto_iff_dist_tendsto_zero.mp f.tendsto_level_atBot).congr fun b ↦ ?_)
      rw [dist_comm (u b), dist_comm (f.level b), dist_eq_size_sub le_top,
        dist_eq_size_sub le_top, hs, ht]
    · refine tendsto_iff_dist_tendsto_zero.mpr
        ((tendsto_iff_dist_tendsto_zero.mp f.tendsto_level_atTop).congr fun b ↦ ?_)
      rw [dist_eq_size_sub bot_le, dist_eq_size_sub bot_le, hs, size_bot, size_bot]
  exact ⟨Score.ofValid u valid, rfl, Score.ext_real_Ici fun a ↦ by rw [Score.law_Ici, Score.law_Ici]; exact hs a⟩
end

universe v
variable {I : Type v} {A : I → Arith.{v}} {u : Ultrafilter I}
  [CountablyIncomplete u] [∀ i, FrameCompat (A i)]
  (r : Receipt A u)

namespace DeckLim

section
variable (X : Fam A u)

def Tracks (f : Score (Cut (r.F.obj X))) (g : ∀ i, Score (Cut (X.rep i))) : Prop :=
  ∀ a, f.level a = r.cut X (fun i ↦ (g i).level a)

lemma exists_tracks [Neutral (r.F.obj X)] {μ : Measure ℝ}
    (g : ∀ i, Score (Cut (X.rep i))) (hg : ∀ i, (g i).law = μ)
    (hc : ∀ i, (g i).Hyaline) :
    ∃ f, Tracks r X f g ∧ f.law = μ ∧ f.Hyaline := by
  obtain ⟨i, _⟩ := (show ∀ᶠ _i in (u : Filter I), True from .of_forall (fun _ ↦ trivial)).exists
  rw [← hg i]
  suffices ∃ f : Score (Cut (r.F.obj X)),
      (f.level = fun a ↦ r.cut X (fun j ↦ (g j).level a)) ∧ f.law = (g i).law by
    obtain ⟨f, level, law⟩ := this
    refine ⟨f, congrFun level, law, ?_⟩
    intro a
    rw [level]
    exact r.clear X _ (.of_forall fun j ↦ hc j a)
  apply copyScore
  · intro a b h; exact r.cut_le X (.of_forall fun j ↦ (g j).antitone h)
  · intro a
    apply tendsto_nhds_unique (r.tendsto_size X _)
    apply tendsto_const_nhds.congr
    intro j
    rw [← Score.law_Ici, ← Score.law_Ici, hg, hg]
  · rw [← r.cut_top X]
    apply tendsto_nhds_unique (r.tendsto_size X _)
    apply tendsto_const_nhds.congr
    intro j
    rw [← Score.law_univ (g i), ← Score.law_univ (g j), hg, hg]

lemma tracks_zero : Tracks r X 0 (fun _ ↦ 0) := by
  intro a
  by_cases h : a ≤ 0 <;> simp only [Score.level_zero, h, ↓reduceIte, r.cut_top, r.cut_bot]

variable {r X}

variable {f : Score (Cut (r.F.obj X))} {f' : ∀ i, Score (Cut (X.rep i))}

lemma add {g k : Score (Cut (r.F.obj X))} {g' k' : ∀ i, Score (Cut (X.rep i))}
    (hf : Tracks r X f f') (hg : Tracks r X g g') (hk : Tracks r X k k')
    (h : ∀ i, f' i + g' i = k' i) : f + g = k := by
  rw [Score.add_eq_iff']
  intro a b
  rw [hf, hg, hk, ← r.cut_inf, ← r.cut_sup]
  have eq i := Score.add_eq_iff'.mp (h i) a b
  exact ⟨r.cut_le X (.of_forall fun i ↦ (eq i).1), r.cut_le X (.of_forall fun i ↦ (eq i).2)⟩

variable {Y : Fam A u} {g : Score (Cut (r.F.obj Y))} {g' : ∀ i, Score (Cut (Y.rep i))}

lemma slide (e : ∀ i, X.rep i ≅ Y.rep i) (hf : Tracks r X f f') :
    Tracks r Y (r.F.mapIso (Fam.iso X Y e) ▶ₛ f) (fun i ↦ e i ▶ₛ f' i) := by
  intro a
  rw [Score.level_slideIso, Functor.mapIso_hom, hf, ← r.cut_pushCut]
  rfl

lemma move (e : ∀ i, X.rep i ≅ Y.rep i) (hf : Tracks r X f f') (hg : Tracks r Y g g')
    (h : ∀ i, e i ▶ₛ f' i = g' i) :
    r.F.mapIso (Fam.iso X Y e) ▶ₛ f = g := by
  refine Score.ext fun a ↦ ?_
  rw [slide e hf, hg]
  simp only [h]

lemma left (Y : Fam A u) (hf : Tracks r X f f') :
    Tracks r (X ⊗ Y) (μIso r.F X Y ▶ₛ f.leftCy (r.F.obj Y))
      (fun i ↦ (f' i).leftCy (Y.rep i)) := by
  intro a
  rw [Score.level_slideIso, μIso_hom, Score.level_leftCy, hf, ← r.cut_top Y, r.cut_tensor]
  rfl

lemma right (X : Fam A u) (hg : Tracks r Y g g') :
    Tracks r (X ⊗ Y) (μIso r.F X Y ▶ₛ g.rightCy (r.F.obj X))
      (fun i ↦ (g' i).rightCy (X.rep i)) := by
  intro a
  rw [Score.level_slideIso, μIso_hom, Score.level_rightCy, hg, ← r.cut_top X, r.cut_tensor]
  rfl

lemma pair {Z : Fam A u} {k : Score (Cut (r.F.obj Z))} {k' : ∀ i, Score (Cut (Z.rep i))}
    (e : ∀ i, X.rep i ⊗ Y.rep i ≅ Z.rep i)
    (hf : Tracks r X f f') (hg : Tracks r Y g g') (hk : Tracks r Z k k')
    (h : ∀ i, e i ▶ₛ (f' i ⊠ₛ g' i) = k' i) :
    (μIso r.F X Y ≪≫ r.F.mapIso (Fam.iso (X ⊗ Y) Z e)) ▶ₛ (f ⊠ₛ g) = k := by
  rewrite [Score.slideIso_trans, Score.boxtimes, Score.slideIso_add, Score.slideIso_add]
  refine add (slide (X := X ⊗ Y) (Y := Z) e (left Y hf))
    (slide (X := X ⊗ Y) (Y := Z) e (right X hg)) hk fun i ↦ ?_
  rw [← Score.slideIso_add]
  exact h i

end

/- Rack coherences pass through braided monoidal functors. -/
section
variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided]
variable {X Y Z U V W : C}

def joinIso (p : X ⊗ Y ≅ Z) := μIso F X Y ≪≫ F.mapIso p

lemma natural {p : X ⊗ Y ≅ Z} {q : U ⊗ V ≅ W}
    {a : X ≅ U} {b : Y ≅ V} {c : Z ≅ W}
    (h : p.hom ≫ c.hom = (a.hom ⊗ₘ b.hom) ≫ q.hom) :
    joinIso F p ≪≫ F.mapIso c = (F.mapIso a ⊗ᵢ F.mapIso b) ≪≫ joinIso F q := by
  apply Iso.ext
  simp only [Iso.trans_hom, joinIso, μIso_hom, Functor.mapIso_hom, tensorIso_hom, Category.assoc]
  rw [μ_natural_assoc, ← F.map_comp, h, F.map_comp]

lemma comm {p : X ⊗ Y ≅ Z} {q : Y ⊗ X ≅ W} {c : Z ≅ W}
    (h : p.hom ≫ c.hom = (β_ X Y).hom ≫ q.hom) :
    joinIso F p ≪≫ F.mapIso c = β_ _ _ ≪≫ joinIso F q := by
  apply Iso.ext
  simp only [Iso.trans_hom, joinIso, μIso_hom, Functor.mapIso_hom, Category.assoc]
  rw [← F.map_comp, h, F.map_comp, Functor.LaxBraided.braided_assoc]

lemma assoc {W' : C} {p : X ⊗ Y ≅ U} {q : U ⊗ Z ≅ W} {p' : Y ⊗ Z ≅ V}
    {q' : X ⊗ V ≅ W'} {c : W ≅ W'}
    (h : p.hom ▷ Z ≫ q.hom ≫ c.hom = (α_ _ _ _).hom ≫ X ◁ p'.hom ≫ q'.hom) :
    joinIso F p ▷ᵢ F.obj Z ≪≫ joinIso F q ≪≫ F.mapIso c =
      α_ _ _ _ ≪≫ F.obj X ◁ᵢ joinIso F p' ≪≫ joinIso F q' := by
  apply Iso.ext
  simp only [Iso.trans_hom, joinIso, μIso_hom, Functor.mapIso_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp, ← F.map_comp,
    h, F.map_comp, F.map_comp, associativity_assoc]

lemma lunit {u : 𝟙_ C ≅ U} {p : U ⊗ X ≅ W} {c : W ≅ X}
    (h : u.hom ▷ X ≫ p.hom ≫ c.hom = (λ_ X).hom) :
    (εIso F ≪≫ F.mapIso u) ▷ᵢ F.obj X ≪≫ joinIso F p ≪≫ F.mapIso c = λ_ _ := by
  apply Iso.ext
  simp only [Iso.trans_hom, joinIso, μIso_hom, εIso_hom, Functor.mapIso_hom,
    whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  rw [μ_natural_left_assoc, ← F.map_comp, ← F.map_comp, h, ← left_unitality]

lemma runit {u : 𝟙_ C ≅ U} {p : X ⊗ U ≅ W} {c : W ≅ X}
    (h : X ◁ u.hom ≫ p.hom ≫ c.hom = (ρ_ X).hom) :
    F.obj X ◁ᵢ (εIso F ≪≫ F.mapIso u) ≪≫ joinIso F p ≪≫ F.mapIso c = ρ_ _ := by
  apply Iso.ext
  simp only [Iso.trans_hom, joinIso, μIso_hom, εIso_hom, Functor.mapIso_hom,
    whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
  rw [μ_natural_right_assoc, ← F.map_comp, ← F.map_comp, h, ← right_unitality]
end

open Obs
variable (D : ∀ i, BitDeck (A i))

variable (u) in
@[instance_reducible] def row (α : Type) [FinAlphabet α] : Fam A u :=
  Fam.ofNeutral (fun i ↦ (D i).obj α) ⟨1, .of_forall fun i ↦ ((D i).mass_obj α).le⟩

lemma clearRow (α : Type) [FinAlphabet α] : Neutral (r.F.obj (row u D α)) :=
  r.neutral _ (.of_forall fun i ↦ (D i).neutral α)

@[instance_reducible] def rack : BitRack r.arith where
  obj α := r.F.obj (row u D α)
  mass_obj α := tendsto_nhds_unique (r.tendsto_mass _) (tendsto_const_nhds.congr
    (fun i ↦ ((D i).mass_obj α).symm))
  neutral α := clearRow r D α
  move e := r.F.mapIso (Fam.iso _ _ (fun i ↦ (D i).move e))
  unit := εIso r.F ≪≫ r.F.mapIso (Fam.iso _ _ (fun i ↦ (D i).unit))
  pair α β := joinIso r.F (Fam.iso _ _ (fun i ↦ (D i).pair α β))
  move_refl α _ := by
    rewrite [← r.F.mapIso_refl]
    refine congrArg _ (Iso.ext (Fam.hom_ext fun i ↦ ?_))
    exact congrArg Iso.hom ((D i).move_refl α)
  move_trans e d := by
    rewrite [← r.F.mapIso_trans]
    refine congrArg _ (Iso.ext (Fam.hom_ext fun i ↦ ?_))
    exact congrArg Iso.hom ((D i).move_trans e d)
  pair_nat e d := natural _ (Fam.hom_ext fun i ↦ congrArg Iso.hom ((D i).pair_nat e d))
  pair_assoc α β γ := assoc _ (Fam.hom_ext fun i ↦ congrArg Iso.hom ((D i).pair_assoc α β γ))
  pair_comm α β := DeckLim.comm _ (Fam.hom_ext fun i ↦ congrArg Iso.hom ((D i).pair_comm α β))
  pair_left α := lunit _ (Fam.hom_ext fun i ↦ congrArg Iso.hom ((D i).pair_left α))
  pair_right α := runit _ (Fam.hom_ext fun i ↦ congrArg Iso.hom ((D i).pair_right α))

attribute [local instance] clearRow

include D in
lemma result : Nonempty (BitDeck r.arith) := by
  choose read rt rl rh using fun α [FinAlphabet α] (o : Obs α) ↦
    exists_tracks r (row u D α) (fun i ↦ (D i).read o)
      (fun i ↦ (D i).read_law o) (fun i ↦ (D i).read_hyaline o)
  choose minus mt ml mh using fun α [FinAlphabet α] ↦
    exists_tracks r (row u D α) (fun i ↦ (D i).minus α)
      (fun i ↦ (D i).minus_law α) (fun i ↦ (D i).minus_hyaline α)
  exact ⟨{
    toBitRack := rack r D
    read o := read _ o
    read_law o := rl _ o
    read_hyaline o := rh _ o
    minus := minus
    minus_law := ml
    minus_hyaline := mh
    move_read e o := move _ (rt _ o) (rt _ _) (fun i ↦ (D i).move_read e o)
    move_minus e := move _ (mt _) (mt _) (fun i ↦ (D i).move_minus e)
    pair_read o p := pair _ (rt _ o) (rt _ p) (rt _ _) (fun i ↦ (D i).pair_read o p)
    pair_minus α β := pair _ (mt _) (mt _) (mt _) (fun i ↦ (D i).pair_minus α β)
    full_add_minus α := add (rt α _) (mt α) (tracks_zero _ _) (fun i ↦ (D i).full_add_minus α)
  }⟩

end DeckLim

/-- Decks persist under ultralimits. -/
public theorem Receipt.nonempty_bitDeck (h : ∀ i, Nonempty (BitDeck (A i))) :
    Nonempty (BitDeck r.arith) :=
  DeckLim.result r (fun i ↦ (h i).some)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit
