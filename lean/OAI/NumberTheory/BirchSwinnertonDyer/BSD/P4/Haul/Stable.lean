module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Track
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log Filter

variable {α β I : Type} {b : Budget α}

lemma align (b : Budget α) (r : β → α) : Lin (b.comp r).u (b.u ∘ r) := .refl _

namespace Track

variable {t : Track b I}

/-- Transfer cost from x to y. -/
def Tip (t : Track b I) (a c : Ctrl b.u ℝ) : Prop :=
  ∃ p₁ p₂ q₁ q₂ : Cut (Ctrl b.u Pole),
    FrameRule t.cut (unaryCut t.x p₁) (unaryCut t.y q₁) ∧
    FrameRule t.cut (unaryCut t.x p₂) (unaryCut t.y q₂) ∧
    a ≤ mass p₁.val ∧ a ≤ mass p₂.val ∧ apart q₁.val q₂.val ∧
    mass q₁.val + mass q₂.val ≤ c

lemma Tip.mono {a a' c c'} (h : t.Tip a c) (ha : a' ≤ a) (hc : c ≤ c') :
    t.Tip a' c' :=
  let ⟨_,_,_,_,r,s,p,q,g,e⟩ := h
  ⟨_,_,_,_,r,s,ha.trans p,ha.trans q,g,e.trans hc⟩


lemma exists_tip (t : Track b I) (a) : ∃ c, t.Tip a c := by
  obtain ⟨_,_,_,_,r,s,g,p,q⟩ := RefinesPole.pays_costPin_ctrl Pole t.e (.of_edge t.short)
    ⟨a ⊔ 0, le_sup_right⟩
  exact ⟨_,_,_,_,_,.costPin t.ne r,.costPin t.ne s,
    le_sup_left.trans p,le_sup_left.trans q,g,le_rfl⟩

variable {m m' a a' : I → Ctrl b.u ℝ} {D E : OTb b I}

structure Stable (t : Track b I) (m : I → Ctrl b.u ℝ) (D : OTb b I) : Prop where
  wide : D.WideWith m
  sub : (D - t.cut.val).WideWith m

lemma Stable.mono (h : t.Stable m D) (hm : m' ≤ m) : t.Stable m' D :=
  ⟨h.wide.mono hm,h.sub.mono hm⟩

lemma Stable.flip (h : t.Stable m D) : t.flip.Stable m D :=
  ⟨h.wide, by rw [cut_flip]; exact h.sub⟩

lemma Stable.add_unary (h : t.Stable m D) (v : I) {p : Ctrl b.u Pole} (hp : 0 ≤ p) :
    t.Stable m (D + Twist.unary v p) :=
  ⟨h.wide.add_unary v hp, by rw [add_sub_right_comm]; exact h.sub.add_unary v hp⟩

variable [Finite I]

lemma stable_high (t : Track b I) (m) : ∀ᶠ D in (Dial.ord b I).rays.high, t.Stable m D := by
  have h := (atlas _).wideWith_high (P := Ctrl b.u Pole) (S := Ctrl b.u Seam) m
  filter_upwards [h, ((Dial.ord b I).rays.high_shift (-t.cut.val)).eventually h]
    with D h e using ⟨h,by simpa [sub_eq_add_neg]⟩


/-- Required clearance, beyond margin. -/
structure Wage (t : Track b I) (D : OTb b I) (a : I → Ctrl b.u ℝ) : Prop where
  fits : D.seam.Fits Set.univ a
  fits_sub : (D - t.cut.val).seam.Fits Set.univ (a - t.cut.val.width)

lemma stable_iff : t.Stable m D ↔ t.Wage D (D.width - m) := by
  constructor
  · intro h
    refine ⟨h.wide,?_⟩
    rw [sub_right_comm,← Twist.width_sub]
    exact h.sub
  · intro h
    refine ⟨h.fits,?_⟩
    rw [Twist.WideWith, Twist.BigOn, Twist.width_sub, sub_right_comm D.width]
    exact h.fits_sub

omit [Finite I] in
lemma Wage.mono (h : t.Wage D a) (ha : a ≤ a') : t.Wage D a' :=
  ⟨h.fits.mono (fun v _ => ha v), h.fits_sub.mono (fun v _ => by simpa using ha v)⟩

omit [Finite I] in
lemma Wage.same (h : t.Wage D a) (e : E.seam = D.seam) : t.Wage E a :=
  ⟨by rw [e]; exact h.fits, by simpa [e] using h.fits_sub⟩

lemma Wage.stable (h : t.Wage D a) (ha : a ≤ D.width - m) : t.Stable m D :=
  stable_iff.mpr (h.mono ha)

lemma Stable.stretch (h : t.Stable m D) (e : E.seam = D.seam)
    (hw : D.width - m ≤ E.width - m') :
    t.Stable m' E :=
  ((stable_iff.mp h).same e).stable hw


lemma Stable.pull (h : t.Stable m D) (r : β → α) :
    (t.pull r).Stable (Ctrl.reindex r (align b r) ∘ m) (D.reindex r (align b r)) :=
  ⟨h.wide.reindex r _, by
    rw [cut_pull]
    have u := h.sub.reindex r (align b r)
    rw [Twist.reindex_sub] at u
    exact u⟩

lemma Wage.pull (h : t.Wage D a) (r : β → α) :
    (t.pull r).Wage (D.reindex r (align b r)) (Ctrl.reindex r (align b r) ∘ a) :=
  (stable_iff.mp ((h.stable (m := D.width - a) (by simp)).pull r)).mono (by
    intro v
    simp only [Pi.sub_apply, Function.comp_apply, Twist.width_reindex, map_sub, sub_sub_cancel,
      le_refl])

end Track
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul
