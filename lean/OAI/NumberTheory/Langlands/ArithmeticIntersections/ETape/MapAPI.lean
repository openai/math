module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Map
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Map extension theorem interface
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac

/-- Consequences for maps of emitter tapes. -/
class MapTheory : Prop where
  /-- Compatibility with crossings. -/
  cross {R : Arith} {P : PrimePlaces R} {L : ℝ} {t t' : ETape P L} {f : Map t t'}
    (hp : P.Valid) (ht : t.Laws) (ht' : t'.Laws) (hf : f.Valid)
    {p j B C a b} (h : Cross p j B C a b) (w) :
    t.cross p B C w a b ≫ₐ (P.reduce p a b).map (f.S B w) =
      (P.reduce p a b).map (f.S C w) ≫ₐ t'.cross p B C w a b
  /-- Extension. -/
  extend_valid {R : Arith} {P : PrimePlaces R} {L : ℝ} {t t' : ETape P L}
    {g : TArrow t t'} (hp : P.Valid) (ht : t.Laws) (ht' : t'.Laws) (hg : g.Carries) :
    (extendMap t t' g).Valid

noncomputable section

open Filter

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t t' t'' : ETape P L}

namespace TArrow

@[instance_reducible]
def seq (f : TArrow t t') (g : TArrow t' t'') : TArrow t t'' :=
  fun w ↦ f w ≫ₐ g w

def IsIso (f : TArrow t t') : Prop :=
  ∀ w, 0 ≤ w → (f w).IsIso

theorem Respects.seq {f : TArrow t t'} {g : TArrow t' t''}
    (hf : f.Respects) (hg : g.Respects) : (f.seq g).Respects := by
  intro p u w hu huw
  unfold TArrow.seq
  rw [← Mor.seq_assoc, hf p hu huw, Mor.seq_assoc, hg p hu huw, Mor.seq_assoc]

end TArrow

namespace Map

@[instance_reducible]
def id (t : ETape P L) : Map t t where
  T _ := aid _
  S _ _ := aid _

theorem valid_id (t : ETape P L) : (id t).Valid where
  radT := by intro _ _ _ _ _; simp [id]
  radS := by intros; simp [id]
  ev := by intros; simp [id]
  res := by intros; simp [id]

@[instance_reducible]
def seq (f : Map t t') (g : Map t' t'') : Map t t'' where
  T := f.T.seq g.T
  S B w := f.S B w ≫ₐ g.S B w

theorem Valid.seq {f : Map t t'} {g : Map t' t''} (hf : f.Valid) (hg : g.Valid) :
    (f.seq g).Valid where
  radT := hf.radT.seq hg.radT
  radS p B u w h := by
    dsimp [Map.seq]
    rw [← Mor.seq_assoc, hf.radS p B h, Mor.seq_assoc, hg.radS p B h, Mor.seq_assoc]
  ev B w h := by
    dsimp [Map.seq, TArrow.seq]
    rw [← Mor.seq_assoc, hf.ev B h, Mor.seq_assoc, hg.ev B h, Mor.seq_assoc]
  res {B C} w h := by
    dsimp [Map.seq]
    rw [← Mor.seq_assoc, hf.res w h, Mor.seq_assoc, hg.res w h, Mor.seq_assoc]

def IsIso (f : Map t t') : Prop :=
  f.T.IsIso ∧ ∀ B w, (f.S B w).IsIso

/-- Uniqueness of slot extension. -/
theorem Valid.unique {f g : Map t t'} (hf : f.Valid) (hg : g.Valid)
    (ht : t.Laws) (ht' : t'.Laws) (h : ∀ w, 0 ≤ w → f.T w = g.T w) : f.S = g.S := by
  funext B u
  obtain ⟨w, hw, hu, hw'⟩ := ((eventually_gt_atTop B.mass).and
    ((eventually_ge_atTop u).and (eventually_ge_atTop 0))).exists
  have he : f.S B w = g.S B w := (ht'.ev_sat hw).monic.cancel.mp (by
    rw [← hf.ev B hw', ← hg.ev B hw', h w hw'])
  have h' : t.radS default B u w ≫ₐ f.S B u = t.radS default B u w ≫ₐ g.S B u := by
    rw [hf.radS default B hu, hg.radS default B hu, he]
  have hh : R.η.map (f.S B u) = R.η.map (g.S B u) :=
    (ht.sharp default B hu).generic.cancel_left.mp (by rw [← AF.map_seq, ← AF.map_seq, h'])
  apply (t.S B u).map_injective (t'.S B u)
  simp only [Arith.Bundle.map, hh]

theorem Valid.seq_S_eq_aid {f : Map t t'} {g : Map t' t} (hf : f.Valid) (hg : g.Valid)
    (ht : t.Laws) (h : ∀ w, 0 ≤ w → f.T w ≫ₐ g.T w = aid _) (B w) :
    f.S B w ≫ₐ g.S B w = aid _ :=
  congrFun (congrFun ((hf.seq hg).unique (valid_id t) ht ht h) B) w

theorem Valid.isIso_of_symm {f : Map t t'} {g : Map t' t} (hf : f.Valid) (hg : g.Valid)
    (ht : t.Laws) (ht' : t'.Laws)
    (h : ∀ w, 0 ≤ w → f.T w ≫ₐ g.T w = aid _)
    (h' : ∀ w, 0 ≤ w → g.T w ≫ₐ f.T w = aid _) : f.IsIso :=
  ⟨fun w hw ↦ ⟨_, h w hw, h' w hw⟩, fun B w ↦
    ⟨_, hf.seq_S_eq_aid hg ht h B w, hg.seq_S_eq_aid hf ht' h' B w⟩⟩

end Map

namespace TArrow

/-- Generic slot identification on broad widths. -/
def Matches (f : TArrow t t') : Prop :=
  ∀ B, ∀ᶠ w in atTop,
    ((t.T w).map (t'.T w) (f w)).push (t.evG B w).range = (t'.evG B w).range

variable {f : TArrow t t'}

theorem Matches.carries (hm : f.Matches) (hr : f.Respects) : f.Carries :=
  ⟨hr, fun B ↦ (hm B).mono fun _ h ↦ h.le⟩

theorem exists_inverse (hi : f.IsIso) (hr : f.Respects) (hm : f.Matches) :
    ∃ g : TArrow t' t, g.Respects ∧ g.Matches ∧
      (∀ w, 0 ≤ w → f w ≫ₐ g w = aid _) ∧
      (∀ w, 0 ≤ w → g w ≫ₐ f w = aid _) := by
  let g : TArrow t' t := fun w ↦ if h : 0 ≤ w then (hi w h).iso.inv else 0
  have hf w (hw : 0 ≤ w) : f w ≫ₐ g w = aid _ := by
    rw [show g w = (hi w hw).iso.inv from dite_eq_left hw]
    exact (hi w hw).iso.hom_inv
  have hg w (hw : 0 ≤ w) : g w ≫ₐ f w = aid _ := by
    rw [show g w = (hi w hw).iso.inv from dite_eq_left hw]
    exact (hi w hw).iso.inv_hom
  refine ⟨g, ?_, ?_, hf, hg⟩
  · intro p u w hu huw
    apply (hi w (hu.trans huw)).cancel_left.mp
    rw [← Mor.seq_assoc, ← hr p hu huw, Mor.seq_assoc, hf u hu,
      ← Mor.seq_assoc, hf w (hu.trans huw)]
    simp
  · intro B
    filter_upwards [eventually_ge_atTop 0, hm B] with w hw he
    rw [← he, ← Mor.seq_push, Arith.Bundle.map_seq_map, hf w hw, Arith.Bundle.map_aid]
    simp

end TArrow

theorem Map.Valid.isIso [MapTheory] (hp : P.Valid)
    {f : Map t t'} (hf : f.Valid) (ht : t.Laws) (ht' : t'.Laws)
    (hi : f.T.IsIso) (hm : f.T.Matches) : f.IsIso := by
  obtain ⟨g, hr, hm', h, h'⟩ := TArrow.exists_inverse hi hf.radT hm
  exact hf.isIso_of_symm (MapTheory.extend_valid hp ht' ht (hm'.carries hr)) ht ht' h h'

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
