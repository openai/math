module
public import Mathlib.Algebra.Order.Monoid.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter

/-- Filter "both widths sufficiently large". -/
def wideRects : Filter (Pole × Pole) :=
  comap (fun D => min D.1.width D.2.width) atTop

lemma eventually_wideRects {p : Pole × Pole → Prop} :
    (∀ᶠ D in wideRects, p D) ↔
      ∃ c : ℝ, ∀ D : Pole × Pole, c ≤ D.1.width → c ≤ D.2.width → p D := by
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨c,hc⟩ := mem_atTop_sets.mp hs
    exact ⟨c, fun _ hx hy => h (hc _ (le_min hx hy))⟩
  · rintro ⟨c,h⟩
    refine ⟨Set.Ici c, mem_atTop c, ?_⟩
    rintro D (hD : c ≤ min _ _)
    obtain ⟨hx,hy⟩ := le_min_iff.mp hD
    exact h D hx hy

/-- Increase by anchors only. -/
structure AnchorRise (D E : Pole × Pole) : Prop where
  le : D ≤ E
  x : (E.1-D.1).IsAnchor
  y : (E.2-D.2).IsAnchor

namespace AnchorRise

variable {D E F : Pole × Pole}

lemma refl (D) : AnchorRise D D := ⟨le_rfl, by simp, by simp⟩

lemma swap (h : AnchorRise D E) : AnchorRise D.swap E.swap :=
  ⟨⟨h.le.2,h.le.1⟩,h.y,h.x⟩


lemma sub_right (h : AnchorRise D E) (F) : AnchorRise (D-F) (E-F) :=
  ⟨sub_le_sub_right h.le F, by simpa using h.x, by simpa using h.y⟩

lemma trans (h : AnchorRise D E) (k : AnchorRise E F) : AnchorRise D F :=
  ⟨h.le.trans k.le,
    (sub_add_sub_cancel F.1 E.1 D.1) ▸ k.x.add h.x,
    (sub_add_sub_cancel F.2 E.2 D.2) ▸ k.y.add h.y⟩

private lemma sub_aux {a b : Pole} (h : b.IsAnchor) (hn : 0 ≤ a) (hle : a ≤ b) :
    a.IsAnchor := fun x => le_antisymm ((hle (.inl x)).trans (h x).le) (hn (.inl x))

lemma left (h : AnchorRise D F) (hd : D ≤ E) (hf : E ≤ F) :
    AnchorRise D E :=
  ⟨hd, sub_aux h.x (sub_nonneg.mpr hd.1) (sub_le_sub_right hf.1 _),
    sub_aux h.y (sub_nonneg.mpr hd.2) (sub_le_sub_right hf.2 _)⟩

lemma right (h : AnchorRise D F) (hd : D ≤ E) (hf : E ≤ F) :
    AnchorRise E F :=
  ⟨hf, sub_aux h.x (sub_nonneg.mpr hf.1) (sub_le_sub_left hd.1 _),
    sub_aux h.y (sub_nonneg.mpr hf.2) (sub_le_sub_left hd.2 _)⟩

end AnchorRise


lemma eventually_widths_ge (a b : ℝ) :
    ∀ᶠ D in wideRects, a ≤ D.1.width ∧ b ≤ D.2.width :=
  eventually_wideRects.mpr ⟨max a b, fun _ hx hy =>
    ⟨(le_max_left ..).trans hx, (le_max_right ..).trans hy⟩⟩

lemma eventually_widths_gt (a b : ℝ) :
    ∀ᶠ D in wideRects, a < D.1.width ∧ b < D.2.width := by
  obtain ⟨x,hx⟩ := exists_gt a
  obtain ⟨y,hy⟩ := exists_gt b
  exact (eventually_widths_ge x y).mono fun _ h => ⟨hx.trans_le h.1,hy.trans_le h.2⟩

lemma tendsto_wideRects {α : Type*} {l : Filter α} {f : α → Pole × Pole} :
    Tendsto f l wideRects ↔
      Tendsto (fun i => (f i).1.width) l atTop ∧ Tendsto (fun i => (f i).2.width) l atTop := by
  rw [tendsto_atTop, tendsto_atTop]
  constructor
  · intro h
    exact ⟨fun a => (h.eventually (eventually_widths_ge a a)).mono fun _ k => k.1,
      fun a => (h.eventually (eventually_widths_ge a a)).mono fun _ k => k.2⟩
  · rintro ⟨hx,hy⟩ s hs
    change ∀ᶠ i in l, f i ∈ s
    obtain ⟨a,h⟩ := eventually_wideRects.mp (show ∀ᶠ D in wideRects, D ∈ s from hs)
    exact ((hx a).and (hy a)).mono fun i k => h (f i) k.1 k.2


lemma tendsto_width_x : Tendsto (fun D => D.1.width) wideRects atTop :=
  (tendsto_wideRects.mp tendsto_id).1

lemma tendsto_width_y : Tendsto (fun D => D.2.width) wideRects atTop :=
  (tendsto_wideRects.mp tendsto_id).2

lemma tendsto_swap_wideRects : Tendsto Prod.swap wideRects wideRects :=
  tendsto_wideRects.mpr ⟨tendsto_width_y,tendsto_width_x⟩

lemma tendsto_add_wideRects (D) : Tendsto (· + D) wideRects wideRects := by
  apply tendsto_wideRects.mpr
  simp only [Prod.fst_add, Prod.snd_add, Pole.width_add, tendsto_atTop]
  exact ⟨fun a => (eventually_widths_ge (a - D.1.width) 0).mono fun _ h =>
      sub_le_iff_le_add.mp h.1,
    fun a => (eventually_widths_ge 0 (a - D.2.width)).mono fun _ h =>
      sub_le_iff_le_add.mp h.2⟩

lemma tendsto_sub_wideRects (D) : Tendsto (· - D) wideRects wideRects := by
  simpa only [sub_eq_add_neg] using tendsto_add_wideRects (-D)

lemma Pole.exists_ge_width_anchor (p : Pole) (a : ℝ) :
    ∃ q ≥ p, (q-p).IsAnchor ∧ a ≤ q.width := by
  let c : TimeCell := ⟨Classical.ofNonempty,1,0,1,zero_lt_one⟩
  let s := (a-p.width)⁺ / c.mass
  refine ⟨p + s • c.pole, le_add_of_nonneg_right (smul_nonneg
    (div_nonneg (posPart_nonneg _) c.mass_pos.le) c.pole_nonneg), ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact c.isAnchor.smul _
  · simp [s, c.mass_pos.ne']
    exact sub_le_iff_le_add'.mp (le_posPart _)


lemma exists_anchorRise (D) {p : Pole × Pole → Prop} (hp : ∀ᶠ E in wideRects, p E) :
    ∃ E, AnchorRise D E ∧ p E := by
  obtain ⟨a,h⟩ := eventually_wideRects.mp hp
  obtain ⟨x,hx,hxa,hxw⟩ := D.1.exists_ge_width_anchor a
  obtain ⟨y,hy,hya,hyw⟩ := D.2.exists_ge_width_anchor a
  exact ⟨(x,y), ⟨⟨hx,hy⟩,hxa,hya⟩, h _ hxw hyw⟩

lemma atTop_le_wideRects : atTop ≤ wideRects := by
  intro s hs
  obtain ⟨a,h⟩ := eventually_wideRects.mp (show ∀ᶠ D in wideRects, D ∈ s from hs)
  obtain ⟨x,-,-,hw⟩ := Pole.exists_ge_width_anchor 0 a
  exact mem_atTop_sets.mpr ⟨(x,x), fun y hy =>
    h y (hw.trans (Pole.width_le_width hy.1)) (hw.trans (Pole.width_le_width hy.2))⟩

instance : wideRects.NeBot :=
  Filter.NeBot.mono inferInstance atTop_le_wideRects

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
