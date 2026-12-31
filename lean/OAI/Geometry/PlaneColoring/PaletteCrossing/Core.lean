module

public import OAI.Geometry.PlaneColoring.PaletteCrossing.Reading
public import OAI.Geometry.PlaneColoring.PaletteCrossing.Plans

/-! Applying the Kings tests. -/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.PaletteCrossing
open Pipes Fan Regal

def Pairing (H : Cover) (x : ℂ) (t : ℝ) : Prop :=
  palette 12 ⊆ H.M x ∧ H.Letter x (palette 3) ∧ ¬ H.Crown x ∧
  palette 12 ⊆ H.M (x + ray t) ∧ ¬ H.Crown (x + ray t)

def Other (H : Cover) (y : ℂ) : Prop :=
  ∃ q : Palette, H.Blocker y q ∧ Disjoint q (palette 12)

variable (verified : Verified)
variable {H : Cover} [H.Good] [H.HasParity]

def Head (s : Score H) (x : ℂ) (t : ℝ) : Prop :=
  H.Letter (x + ray t) (palette 48) ∧ start (read s x t t)

lemma model_pair (p : Plan) (s : Score H) :
    pair (model s p) p.home ↔ Pairing H p.base (p.α 0) := by
  have hx : p.point p.home X = p.base := MeshFacts.point_root _
  simp only [pair, model_has, model_G, model_crown, point_y, hx, Pairing]

lemma model_head (p : Plan) (s : Score H) :
    head (model s p) p.home ↔ Head s p.base (p.α 0) := by
  simp only [head, model_G, model_jump, point_y, Head]

variable {x : ℂ} {t : ℝ} {s : Score H} (hp : Pairing H x t)
include verified hp

lemma head_of (other : Other H (x + ray t)) (h : oriented (read s x t t)) : Head s x t := by
  let p := sweep x t
  have k : initialTest (model s p) p.home :=
    tested s p verified 0 (by decide) (.inl (by decide)) rfl rfl p.home
  simp only [initialTest, model_pair, model_G, point_y, model_jump, model_head] at k
  apply k hp _ h
  obtain ⟨q, b, d⟩ := other
  refine ⟨mask q, ?_⟩
  rw [two, Mask.disj_iff, palette_mask]
  exact ⟨⟨b.card, d⟩, b.letter⟩

lemma path_of (hd : Head s x t) : Path t (read s x t) := by
  apply path _ _ _ hd.2
  intro a ta ae
  let p := plan2 x ta ae
  have k : jumpTest (model s p) p.home :=
    tested s p verified 1 (by decide) (.inl (by decide)) rfl rfl p.home
  simp only [jumpTest, model_pair, model_head, model_jump] at k
  exact k hp hd

theorem impossible (other : Other H (x + ray t)) (h : oriented (read s x t t)) : False := by
  have hd := head_of verified hp other h
  have path := path_of verified hp hd
  obtain ⟨b, a, tb, ba, ae, hw⟩ := path.waves_exist
  obtain ⟨j, c⟩ : ∃ j, clash (read s x t t) (read s x t b) (read s x t a) j := by
    let p := plan3 x tb ba ae
    have k : wavesTest (model s p) p.home :=
      tested s p verified 2 (by decide) (.inl (by decide)) rfl rfl p.home
    simp only [wavesTest, model_pair, model_head, model_jump] at k
    exact k hp hd hw
  obtain ⟨⟨u, tu, ub, hu⟩, ⟨v, av, ve, hv⟩⟩ := path.changes tb ba ae hw c
  let p := plan5 x tu ub ba av ve
  have k : finalTest (model s p) p.home j := by
    cases j
    · exact tested s p verified 3 (by decide) (.inl (by decide)) rfl rfl p.home
    · exact tested s p verified 4 (by decide) (.inl (by decide)) rfl rfl p.home
  simp only [finalTest, model_pair, model_head, model_jump] at k
  exact k hp hd hw c hu hv

end OAI.Geometry.PlaneColoring.PaletteCrossing
