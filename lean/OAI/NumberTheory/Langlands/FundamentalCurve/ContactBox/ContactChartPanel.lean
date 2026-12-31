module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Engine.ContactChartIndex
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.TwoFlag.PairGrid

/-!
# The two-axis slit chart
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Street Set

lemma Site.Covers.down_y {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    {S : Site K} {F : Light K} {s t v} (h : S.Covers s t F) (le : v ≤ t) :
    S.Covers s v F := by
  obtain ⟨u,L,q,C,b,h⟩ := h
  refine ⟨u,L,q,C,b, fun z p => ⟨(h z p).1, le_trans ?_ (h z p).2⟩⟩
  exact add_le_add le_rfl (div_le_div_of_nonneg_right le
    (mul_pos b.eff (TimeGroup.scale_pos _)).le)

namespace Engine

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K] [T2Space K]
    {S : Site K} [HasRoll] (E : Engine S)
    {I ι : Type} [Fintype I] {U : UFrame ι} [U.CI] {V : ι → Tray K I}
    (c : Catalog U V)

def pole (i j : I) (F : Light K) (b : ℝ) :=
  E.shutter c i j (F.boost (b / S.toll F))

def panel (i j : I) (F : Light K) (b t : ℝ) :=
  E.pole c i j F b ⊓ (E.street U V).axis j t

variable {i j : I} (ne : i ≠ j) {F : Light K} {s t b : ℝ}

local notation "B" => E.street U V

include ne

lemma shutter_rank {w : Shape I} (fit : S.Covers (w i) (w j) F) :
    rk ((E.shutter c i j F).val w) = w.vol / w i * S.toll F := by
  rw [← S.cost_ne ne]
  exact (E.catalogLab c).test_rank ne _ fit

private lemma shutter_fence (w : Shape I) (hs : 0 < s) (fit : S.Covers s (w j) F) :
    (E.shutter c i j F).val w ≤ ((B).axis i s).val w := by
  rcases le_total (w i) s with h|h
  · rw [axis_val,Frame.axis_top _ _ h]; exact le_top
  let v := w.set i s hs
  let d : v.Slice w :=
    ⟨i,0,s,le_rfl,h,by simp [v],fun _ hi => w.set_other _ _ hi⟩
  let M := E.shutter c i j F
  have fit' : S.Covers (v i) (v j) F := by
    simpa [v,Shape.set_other _ _ _ ne.symm]
  change M.val w ≤ ((B).b w).axis d.i d.b
  rw [← ((B).fits d).top, ← inf_eq_right]
  apply eq_of_le_of_rk_ge inf_le_right
  have e : v.vol / v i = w.vol / w i := d.vol_div
  rw [← M.lift d rfl,(B).rk_lift d rfl,E.shutter_rank c ne fit',e,← S.cost_ne ne]
  exact (E.catalogLab c).test_upper (fun t => absurd t ne) w

/-- Slit rectangles fit into ordinary rectangles. Fence applies whenever
`S.Covers` (so eventually in $s$ for every fixed $b,t$). -/
theorem panel_le (hs : 0 < s) (ht : 0 < t) (fit : S.Covers s t (F.boost (b / S.toll F))) :
    E.panel c i j F b t ≤ (B).axis i s ⊓ (B).axis j t := by
  refine le_inf ?_ inf_le_right
  rw [panel,inf_comm]
  intro w
  exact Mark.clip ht w (E.shutter_fence c ne _ hs (by simpa))

variable (hp : 0 < S.toll F)

include hp

lemma pole_mono : Monotone (E.pole c i j F) :=
  fun _ _ h => shutter_mono c ne
    (S.on_of_le (F.boost_mono (div_le_div_of_nonneg_right h hp.le)))

lemma panel_contains_iff (h : E.ChartInput) (hs : 0 < s) (ht : 0 < t) (hb : 0 ≤ b) :
    (B).axis i s ⊓ (B).axis j t ≤ E.panel c i j F b t ↔
      E.index F hs ht ≤ b / S.toll F := by
  rw [panel,pole,le_inf_iff,E.contains_iff c ne _ hs ht,
    h.threshold hp (div_nonneg hb hp.le)]
  exact and_iff_left inf_le_right

lemma panel_rank (w : Shape I) (hb : 0 ≤ b) (ht : t ∈ Icc 0 (w j))
    (fit : S.Covers (w i) (w j) (F.boost (b / S.toll F))) :
    rk ((E.panel c i j F b t).val w) = w.vol / w i / w j * b * t := by
  rcases ht.1.eq_or_lt with rfl|ht0
  · simp [panel]
  let v := w.set j t ht0
  let d : v.Slice w :=
    ⟨j,0,t,le_rfl,ht.2,by simp [v],fun _ hj => w.set_other _ _ hj⟩
  have e : (E.panel c i j F b t).val w = (B).lift d ((E.pole c i j F b).val v) := by
    rw [panel,Mark.inf_val,inf_comm,(E.pole c i j F b).lift d rfl,((B).fits d).top]; rfl
  have vi : v i = w i := w.set_other _ _ ne
  have vj : v j = t := w.set_self ..
  have fit' : S.Covers (v i) (v j) (F.boost (b / S.toll F)) := by
    rw [vi,vj]; exact fit.down_y ht.2
  have vo : v.vol = w.vol / w j * t := by
    rw [← vj]; exact (div_eq_iff (v.pos j).ne').mp d.vol_div
  rw [e,(B).rk_lift d rfl,pole,E.shutter_rank c ne fit',
    S.toll_boost _ (div_nonneg hb hp.le),div_mul_cancel₀ _ hp.ne',vi,vo]
  ring

open TwoFlag

/-- Volume grid on any positive slit-age rectangle, housed on a full ordinary box,
optional full spectators. Coordinates run from 0 down to −width, so upper
events are downsets in the ages. -/
theorem panel_grid (w : Shape I) (hb : 0 ≤ b)
    (fit : S.Covers (w i) (w j) (F.boost (b / S.toll F))) :
    ∃ G : Grid (ℝ × ℝ) (Floor ((E.pole c i j F b).val w)),
      G.law = (w.vol / w i / w j).toNNReal • (bar b).prod (bar (w j)) ∧
      ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 (w j),
        (G.cut (Ici (-s) ×ˢ Ici (-t))).val = (E.panel c i j F s t).val w := by
  let f (s) := (E.pole c i j F s).val w
  let g (t) := (E.panel c i j F b t).val w
  have mf : Monotone f := fun _ _ le => E.pole_mono c ne hp le w
  have mg : Monotone g := fun _ _ le =>
    inf_le_inf le_rfl (((B).b w).mono j le)
  have e : g (w j) = f b := by simp [g,f,panel]
  have q (s) (hs : s ∈ Icc 0 b) (t) : f s ⊓ g t = (E.panel c i j F s t).val w := by
    change f s ⊓ (f b ⊓ _) = _
    rw [← inf_assoc, inf_eq_left.mpr (mf hs.2)]; rfl
  have vol : 0 ≤ w.vol / w i / w j :=
    div_nonneg (div_nonneg w.vol_pos.le (w.pos i).le) (w.pos j).le
  obtain ⟨G,l,r⟩ := TwoFlag.pair hb (w.pos j).le vol mf mg e (by
    intro s hs t ht
    rw [q s hs]
    exact E.panel_rank c ne hp w hs.1 ht
      (fit.smaller (F.boost_mono (div_le_div_of_nonneg_right hs.2 hp.le))))
  have up (s : ℝ) : UpperEvent (Ici s) :=
    ⟨measurableSet_Ici, fun _ _ le h => le_trans h le⟩
  refine ⟨G,l,fun s hs t ht => ?_⟩
  rw [r _ _ (up _) (up _), end_bar hs,end_bar ht,q s hs]

end Engine
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
