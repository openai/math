module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Venue

/-!
# Evaluating local packets on geometric cochains
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function Finset

open Album Album.Library
open scoped ENNReal Classical

open GroupTheory.Langlands.GC (Row)

namespace Sys
variable {R : Type} [Ring R] {h : ℝ} (G : Germ R h)

lemma read_homogeneous {J i} {x y : G.extend.block J}
    (hx : (G.extend.block J).p i x = x) (hy : (G.extend.block J).p i y = y)
    (e : ∀ s, Live J s → (s.card : ℤ) = i → ∀ D : ShortFan h, s ⊆ D.val.face →
      G.read J D s x = G.read J D s y) :
    x = y := by
  apply read_ext
  intro s hs D sub
  by_cases c : i = s.card
  · exact e s hs c.symm D sub
  rw [← hx, ← hy, read_p, read_p, ite_eq_right c, ite_eq_right c]

lemma van_zero (J x) : (G.extend.block J).p 0 x = 0 := by
  apply G.read_homogeneous ((G.extend.block J).pp_self 0 x) (map_zero _)
  intro s hs size
  have := card_pos.mpr hs.1
  omega

end Sys

namespace Venue

variable {E : Point} {W : Nominal E.R} {B : Album W}
variable {S : Finset VPlace} {h : ℝ}
variable (V : Venue B) (c : Scene S h)
variable (A : Coat S)


include V in
lemma act_one (x : W.val A.M) : W.map (A.dye 1) x = x := by
  rw [show A.dye 1 = AddMonoidHom.id _ from AddMonoidHom.ext A.good.one, V.exact.id]

include V in
lemma act_mul (g k x) :
    W.map (A.dye (g*k)) x = W.map (A.dye g) (W.map (A.dye k) x) := by
  rw [← V.exact.comp, show A.dye (g*k) = (A.dye g).comp (A.dye k) from
     AddMonoidHom.ext (A.good.mul g k)]

variable {v : VPlace} {n : ℕ} {s : Finset ℕ}

/-- Wire value for a general cochain. -/
abbrev imageVal (f : Row (AbsGal ℚ) (n+1) → W.val A.M)
    (root : ℕ) (s : Finset ℕ) (g : Labels) :=
  W.map (A.dye (g root)) (f (faceRow (n+1) s (fun i => (g i)⁻¹)))

lemma over_imageVal {f : Row (AbsGal ℚ) (n+1) → W.val A.M} (lc : IsLocallyConstant f)
    {D : Fan} (sub : s ⊆ D.face) (size : s.card = n+1) :
    Over D.face (imageVal A f D.root s) where
  lc :=
    ((A.good.locallyConstant.comp_continuous (continuous_apply D.root)).prodMk
      (lc.comp_continuous ((continuous_faceRow _ s).comp continuous_inv))).comp
        (fun t => W.map t.1 t.2)
  depends g g' e := by
    unfold imageVal
    rw [e _ D.rooted, faceRow_congr size (g' := fun i => (g' i)⁻¹) (by
      intro i hi; exact congrArg Inv.inv (e _ (sub hi)))]

include V in
lemma imageVal_mul (f : Row (AbsGal ℚ) (n+1) → W.val A.M) (root s g k)
    (hf : ∀ x, f (Row.map (k⁻¹ * ·) x) = W.map (A.dye k⁻¹) (f x)) :
    imageVal A f root s (fun i => g i * k) = imageVal A f root s g := by
  simp only [imageVal, mul_inv_rev]
  rw [← faceRow_map (k⁻¹ * ·) _ _ (fun i => (g i)⁻¹), hf, ← V.act_mul]
  simp

include V in
lemma wire_overLoc (f : packet W A.dye v n) {D : Fan}
    (sub : s ⊆ D.face) (size : s.card = n+1) :
    OverLoc v D.face (wireValue f D.root s) :=
  ⟨over_imageVal A (packet.lc f) sub size, fun g σ =>
    V.imageVal_mul A f.val D.root s g _ (fun x => by simpa using packet.equiv f σ⁻¹ x)⟩

abbrev rawValue (B : Album W) (A : Coat S) (f : packet W A.dye v n)
    (D : Fan) (s : Finset ℕ) :=
  B.showAt D.test v (wireValue f D.root s)

include V in
lemma shows_rawValue (f : packet W A.dye v n) {D : Fan}
    (sub : s ⊆ D.face) (size : s.card = n+1) :
    B.Shows (wireValue f D.root s) (rawValue B A f D s) :=
  V.sky.loc _ _ _ (V.wire_overLoc A f sub size)

lemma rawValue_res (f : packet W A.dye v n)
    {D F : ShortFan h} (p : D ≤ F) (sub : s ⊆ F.val.face) (size : s.card = n+1) :
    (V.laurent h A v).res p (rawValue B A f F s) = rawValue B A f D s := by
  apply Shows.unique _ V.lib.toBasic (V.shows_rawValue A f (sub.trans p.1) size)
  intro g
  refine (V.lib.switch_at A.good.toAction (Fan.test_mono p) g v _).trans ?_
  refine (V.lib.at_map _ (V.lib.at_plain _ (V.shows_rawValue A f sub size g))).trans ?_
  rw [V.lib.plain_nomL, V.lib.map_nomL]
  change B.At g (B.nomL _ _ _ (W.map (A.dye (g D.val.root * (g F.val.root)⁻¹)) _)) _
  rw [wireValue, wireValue, ← V.act_mul, mul_assoc, inv_mul_cancel, mul_one]
  exact at_refl _

def renderFn (h : ℝ) (f : packet W A.dye v n) : (V.laurent h A v).extend.formal :=
  (V.laurent h A v).record Set.univ
    (fun D s => if s.card = n+1 then rawValue B A f D s else 0)
    (by
      intro D F p s _ sub
      split
      · exact V.rawValue_res A f p sub ‹_›
      · exact map_zero _)

lemma read_renderFn (f : packet W A.dye v n) {D : ShortFan h}
    (hs : Live Set.univ s) (sub : s ⊆ D.val.face) :
    (V.laurent h A v).read Set.univ D s (V.renderFn A h f) =
      if s.card = n+1 then rawValue B A f D s else 0 := by
  rw [renderFn, Sys.read_record _ D hs sub]

def render (h : ℝ) (v : VPlace) (n : ℕ) :
    packet W A.dye v n →ₗ[E.R] (V.laurent h A v).extend.formal where
  toFun := V.renderFn A h
  map_add' x y := by
    apply Sys.read_ext
    intro s hs D sub
    rw [map_add, V.read_renderFn A _ hs sub, V.read_renderFn A _ hs sub,
      V.read_renderFn A _ hs sub]
    split
    · rename_i size
      refine Shows.unique (V.shows_rawValue A _ sub size) V.lib.toBasic (fun g => ?_)
      refine ((V.shows_rawValue A x sub size g).add (V.shows_rawValue A y sub size g)).trans ?_
      rw [← map_add, wireValue, wireValue, ← map_add]
      exact at_refl _
    · rw [add_zero]
  map_smul' r x := by
    apply Sys.read_ext
    intro s hs D sub
    rw [map_smul, V.read_renderFn A _ hs sub, V.read_renderFn A _ hs sub]
    split
    · rename_i size
      refine Shows.unique (V.shows_rawValue A _ sub size) V.lib.toBasic (fun g => ?_)
      refine ((V.shows_rawValue A x sub size g).smul r).trans ?_
      rw [← map_smul, wireValue, ← map_smul]
      exact at_refl _
    · rw [smul_zero]

lemma render_p (h) (f : packet W A.dye v n) :
    (V.laurent h A v).extend.formal.p (n+1) (V.render A h v n f) = V.render A h v n f := by
  apply Sys.read_ext
  intro s hs D sub
  rw [Sys.read_p]
  split
  · rfl
  · change 0 = (V.laurent h A v).read _ _ _ (V.renderFn A h f)
    rw [V.read_renderFn A _ hs sub, ite_eq_right (by omega)]

lemma live_all {s : Finset ℕ} {n : ℕ} (size : s.card = n+1) :
    Live Set.univ s :=
  ⟨card_pos.mp (by omega),Set.subset_univ _⟩

lemma read_render (f : packet W A.dye v n) {D : ShortFan h}
    (sub : s ⊆ D.val.face) (size : s.card = n+1) :
    (V.laurent h A v).read Set.univ D s (V.render A h v n f) =
      rawValue B A f D s :=
  (V.read_renderFn A f (live_all size) sub).trans (ite_eq_left size)

lemma wire_d (f : packet W A.dye v n) (size : s.card = n+1+1) (root g) :
    wireValue (packet.d f) root s g =
      ∑ i ∈ s, Cell.sign s i • wireValue f root (s.erase i) g := by
  unfold wireValue
  rw [packet.d_val, faceRow_cob _ size, map_sum]
  exact sum_congr rfl (fun i _ => map_zsmul _ _ _)

lemma render_d (h) (f : packet W A.dye v n) :
    (V.laurent h A v).extend.formal.d (V.render A h v n f) =
      V.render A h v (n+1) (packet.d f) := by
  apply Sys.read_homogeneous _ _ (V.render_p A h (packet.d f))
  swap
  · rw [Nat.cast_add, Nat.cast_one, ← dp, render_p]
  intro s hs card D sub
  have size : s.card = n+1+1 := by omega
  rw [V.read_render A _ sub size, Sys.read_d _ D hs sub]

  apply Shows.unique _ V.lib.toBasic (V.shows_rawValue A _ sub size)
  intro g
  rw [wire_d A f size, map_sum, At, ← sum_sub_distrib]
  refine Submodule.sum_mem _ (fun i hi => ?_)
  have sub' := (erase_subset i s).trans sub
  have size' : (s.erase i).card = n+1 := by rw [card_erase_of_mem hi]; omega
  rw [map_zsmul, ← smul_sub, V.read_render A _ sub' size']
  exact zsmul_mem (V.shows_rawValue A _ sub' size' g) _

lemma redL_render {k} (le : h ≤ k) (f : packet W A.dye v n) :
    (V.redL A le v).f (V.render A k v n f) = V.render A h v n f := by
  apply Sys.read_homogeneous _ ((V.redL A le v).homog (V.render_p A k f)) (V.render_p A h f)
  intro s _ card D sub
  have size : s.card = n+1 := by omega
  rw [read_redL, V.read_render A f (D := Sys.widen le D) sub size, V.read_render A f sub size]

/-- A local ray on any block. -/
def ray (h v J) : V.lib.Ray h A.good.toAction v J where
  eval n :=
    ((V.laurent h A v).extend.project (.full J)).f ∘ₗ V.render A h v n
  p n f :=
    ((V.laurent h A v).extend.project (.full J)).homog (V.render_p A h f)
  d n f := by
    rw [LinearMap.comp_apply, Hom.d_f, render_d]
    rfl
  read n f D s hs sub size := by
    rw [LinearMap.comp_apply, Sys.read_project _ D hs sub, V.read_render A f sub size]
    exact V.shows_rawValue A f sub size

lemma ray_eval (h v J n f) :
    (V.ray A h v J).eval n f =
      ((V.laurent h A v).extend.project (.full J)).f (V.render A h v n f) := rfl

end Venue

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
