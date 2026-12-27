module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OddArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Single
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MotionMeet

/-!
# Swing of an archimedean slot

* `Pole.PaysArch`: fee condition for moving one endpoint.
* `Pole.CanSwing`: condition to `swing` one interval to another.
* `R.swing`: additive family of slot operations, by unary saturated action on a pane.

This file gives the pure scalar calculus. Behavior on archimedean sections
is a separate question.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2
open Log P3 P4 SharedCat

/-- Standard archimedean pane. -/
abbrev face (s t : ℝ) := Pane.band (.infinite ()) s t

namespace Pole

variable {d e : Pole} {s t u s' t' s'' t'' : ℝ}

/-- Moving an endpoint from s to s' pays for fee d at infinity. -/
def PaysArch (d : Pole) (s s' : ℝ) : Prop :=
  ∀ x : AbsPlace, x.IsArch → d (.inl x) ≤ s - s'

lemma PaysArch.mono (h : d.PaysArch s t) (le : e ≤ d) : e.PaysArch s t :=
  fun _ hx => (le _).trans (h _ hx)

lemma PaysArch.zero (h : t ≤ s) : PaysArch 0 s t :=
  fun _ _ => sub_nonneg.mpr h

lemma PaysArch.add (h : d.PaysArch s t) (g : e.PaysArch t u) :
    PaysArch (d+e) s u := by
  intro x hx
  rw [add_apply]
  linarith [h x hx, g x hx]


lemma PaysArch.sup (h : d.PaysArch s t) (g : e.PaysArch s t) :
    PaysArch (d ⊔ e) s t :=
  fun _ hx => sup_le (h _ hx) (g _ hx)

lemma PaysArch.arch {r : ℝ} (le : r ≤ s - s') : PaysArch (r • H) s s' := by
  intro x hx
  simpa [H, atBase_inl, show x.base = _ from hx] using le

lemma PaysArch.of_le (h : d.PaysArch s t) (le : s - t ≤ s' - t') :
    d.PaysArch s' t' :=
  fun _ hx => (h _ hx).trans le

/-- Both endpoints pay. -/
structure CanSwing (d : Pole) (s t s' t' : ℝ) : Prop where
  left : d.PaysArch s s'
  right : d.PaysArch t t'

namespace CanSwing

lemma mono (h : d.CanSwing s t s' t') (le : e ≤ d) : e.CanSwing s t s' t' :=
  ⟨h.left.mono le,h.right.mono le⟩

lemma zero (h : s' ≤ s) (k : t' ≤ t) : CanSwing 0 s t s' t' :=
  ⟨.zero h,.zero k⟩

lemma add (h : d.CanSwing s t s' t') (g : e.CanSwing s' t' s'' t'') :
    CanSwing (d+e) s t s'' t'' :=
  ⟨h.left.add g.left,h.right.add g.right⟩

lemma sup (h : d.CanSwing s t s' t') (g : e.CanSwing s t s' t') :
    CanSwing (d ⊔ e) s t s' t' :=
  ⟨h.left.sup g.left,h.right.sup g.right⟩

lemma arch {r : ℝ} (h : r ≤ s - s') (g : r ≤ t - t') :
    CanSwing (r • H) s t s' t' :=
  ⟨.arch h,.arch g⟩

lemma move (h : d.CanSwing s t s' t') :
    (face s t).CanMove d (face s' t') := by
  constructor
  · simp [face]
  · intro x _
    have : d x.lab ≤ _ := h.left x.1 x.2
    simp [face]; linarith
  · intro x _
    have : d x.lab ≤ _ := h.left x.1 x.2
    have : d x.lab ≤ _ := h.right x.1 x.2
    simp only [face, Pane.band_lo, smul_apply, x.atBase_lab, mul_one]
    rcases le_total t' s' with k|k
    · rw [max_eq_left k]; linarith [le_max_left s t]
    · rw [max_eq_right k]; linarith [le_max_right s t]

end CanSwing
end Pole
namespace Realization

variable (R : Realization) [R.World]
variable {d e : Pole}

/-- Swing from one amplified slot to another. -/
def swing (x : ℝ) (m : BSD.Shape) (s t s' t' : ℝ) :
    R.OSat (realAxis x) d →+ (R.archL x m s t ⟶ R.archL x m s' t') where
  toFun f := (Raw.copies m).map (f.onPane (face s t) (face s' t')).raw
  map_zero' := by rw [Sat.onPane_zero, Proj.Hom.raw_zero, Functor.map_zero]
  map_add' _ _ := by rw [Sat.onPane_add, Proj.Hom.raw_add, Functor.map_add]

variable {x : ℝ} {m n : BSD.Shape} {s t s' t' s'' t'' : ℝ}
  (f : R.OSat (realAxis x) d) (g : R.OSat (realAxis x) e)

lemma swing_apply :
    R.swing x m s t s' t' f =
      (Raw.copies m).map (f.onPane (face s t) (face s' t')).raw := rfl

lemma swing_over {S : Set ℝ} (h : x ∈ S) :
    (R.swing x m s t s' t' f).over (R.live S) :=
  Raw.sumMap_over fun _ i j => R.live_of_mem h
    ((f.onPane (face s t) (face s' t')).raw_over i j)

lemma swing_relax (le : d ≤ e) (he : e.CanSwing s t s' t') :
    R.swing x m s t s' t' (f.relax le) = R.swing x m s t s' t' f := by
  rw [swing_apply, swing_apply, Sat.onPane_relax (R.binary_sWire _) _ _ he.move]

lemma swing_eq (hf : d.CanSwing s t s' t') (hg : e.CanSwing s t s' t')
    (h : f.motion = g.motion) :
    R.swing x m s t s' t' f = R.swing x m s t s' t' g := by
  have := (R.binary_sWire (realAxis x)).monic
  have h' : f.relax le_sup_left = g.relax le_sup_right := Sat.motion_injective (by simpa)
  rw [← swing_relax _ _ le_sup_left (hf.sup hg), h',
    swing_relax _ _ _ (hf.sup hg)]

lemma swing_comp (hf : d.CanSwing s t s' t') (hg : e.CanSwing s' t' s'' t'') :
    R.swing x m s t s'' t'' (f.comp g) =
      R.swing x m s t s' t' f ≫ R.swing x m s' t' s'' t'' g := by
  rw [swing_apply, swing_apply, swing_apply]
  rw [Sat.onPane_comp (R.binary_sWire _) (R.binary_sWire _) _ _ hf.move hg.move,
    Proj.Hom.raw_comp, Functor.map_comp]

lemma swing_id (h : s' ≤ s) :
    R.swing x m s t s' t' (Sat.id _) = R.cropL x m s t s' t' := by
  rw [swing_apply, Sat.onPane_id, cropL, Pane.crop_move _ (R.binary_sWire _) h]

@[reassoc]
lemma swing_cropL (hf : d.CanSwing s t s' t') (h : s'' ≤ s') (k : t'' ≤ t') :
    R.swing x m s t s' t' f ≫ R.cropL x m s' t' s'' t'' =
      R.swing x m s t s'' t'' f := by
  rw [← swing_id _ h, ← swing_comp _ _ _ hf (.zero h k)]
  have hm := hf.add (.zero h k)
  exact R.swing_eq _ _ hm (by simpa using hm) (by simp)

@[reassoc]
lemma cropL_swing (h : s' ≤ s) (k : t' ≤ t) (hf : d.CanSwing s' t' s'' t'') :
    R.cropL x m s t s' t' ≫ R.swing x m s' t' s'' t'' f =
      R.swing x m s t s'' t'' f := by
  rw [← swing_id _ h, ← swing_comp _ _ _ (.zero h k) hf]
  have hm := (Pole.CanSwing.zero h k).add hf
  exact R.swing_eq _ _ hm (by simpa using hm) (by simp)

@[reassoc]
lemma swing_archInt (δ : Matrix n m ℤ) :
    R.swing x m s t s' t' f ≫ R.archInt x s' t' δ =
    R.archInt x s t δ ≫ R.swing x n s t s' t' f :=
  Raw.map_copiesInt _ δ

lemma swing_zero (h : d.PaysArch s t') (k : d.PaysArch s s') :
    R.swing x m s t s' t' f = 0 := by
  have : (face s' t').Blind ((face s t).τ + d) := by
    intro x _
    rw [Pole.add_apply, Pane.τ_lab]
    simp only [face, Pane.band_hi, Pane.band_lo, Pole.smul_apply, x.atBase_lab, mul_one]
    have : d x.lab ≤ _ := h x.1 x.2
    have : d x.lab ≤ _ := k x.1 x.2
    rcases le_total s' t' with j|j
    · rw [max_eq_right j]; linarith
    · rw [max_eq_left j]; linarith
  rw [swing_apply, Sat.onPane, Pane.read_zero (R.binary_sWire _) this,
    comp_zero, Proj.Hom.raw_zero, Functor.map_zero]

end Realization
namespace Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable (R : Realization) [R.World]

lemma good_swing {I : Type} {b : Budget I}
    {d : I → Pole} {m : I → BSD.Shape} {x s t s' t' : I → ℝ}
    {f : ∀ i, R.OSat (realAxis (x i)) (d i)}
    (hm : b.HasRoom m)
    (h : ScaledModerate b.v b.T (fun i => (t i - s i)⁺))
    (h' : ScaledModerate b.v b.T (fun i => (t' i - s' i)⁺))
    (hf : TidySat R.plot b f)
    (move : ∀ i, (d i).CanSwing (s i) (t i) (s' i) (t' i)) :
    R.plot.Good b (fun i => (R.swing (x i) (m i) (s i) (t i) (s' i) (t' i) (f i)).matrix) :=
  Plot.good_copies hm
    (fun i => ((f i).onPane (face (s i) (t i)) (face (s' i) (t' i))).raw)
    (hf.onPane (R.tidy_sWire _ _) (WidthOK.band_iff.mpr h) (WidthOK.band_iff.mpr h')
      (fun i => (move i).move))

end Realization
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
