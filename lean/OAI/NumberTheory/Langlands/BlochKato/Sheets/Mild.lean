module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Cuts
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Artifact

/-!
# Measurability of conditions with variable depth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology Filter
open Transverse
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q : Part E}
  {F : Fam B.D} {R : Radar F} {M : F.Model}


private lemma both {x : F} {s t : ℝ} {u v : ℕ → ℝ}
    {j : Gap F} (f : Film j p x 1) (hs : 0 < s)
    (hu : Tendsto u atTop (𝓝 t)) (hv : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun n => j (F.triangle p s (u n) x) (F.triangle p s (v n) x)) atTop (𝓝 0) := by
  let c a := j x (F.triangle p s a x)
  have fin (a) : c a ≠ ⊤ := by simp [c, area_price _ f hs]
  have h : Continuous c := by
    simp only [c, area_price _ f hs, one_mul, area]
    exact ENNReal.continuous_ofReal.comp
      (((continuous_const.max continuous_id).pow 2).div_const _)
  have e := ENNReal.Tendsto.sub (h.continuousAt.tendsto.comp hv)
    (h.continuousAt.tendsto.comp hu) (.inl (fin t))
  rw [tsub_self] at e
  refine e.congr (fun n => Eq.symm ?_)
  change _ = c (v n) - c (u n)
  rcases le_total (u n) (v n) with l|l
  · exact ENNReal.eq_sub_of_add_eq (fin _) ((add_comm ..).trans
      (j.add (F.triangle_le ..) (F.triangle_anti _ _ l _)))
  · have k := F.triangle_anti p s l x
    exact (j.zero k).trans (tsub_eq_zero_of_le (j.anti_right k)).symm


namespace Soft

lemma triangle {x : F} (f : ∀ z, Film (R.j p z) p x 1) {s} (hs : 0 < s)
    {t : PhasePair G p → ℝ} (h : Light t) :
    Soft R (fun z => F.triangle p s (t z) x) := by
  obtain ⟨g,m,e⟩ := h.meas.aestronglyMeasurable
  refine ⟨fun n => (m.approx n).map (fun a => F.triangle p s a x),
    e.mono fun z hz => ?_⟩
  have k : Tendsto (fun n => m.approx n z) atTop (𝓝 (t z)) :=
    hz.symm ▸ m.tendsto_approx z
  exact ⟨both (f z) hs k tendsto_const_nhds,both (f z) hs tendsto_const_nhds k⟩

lemma poly {x : F} (f : ∀ z, Film (R.j p z) p x 1) {v : PhasePair G p → Curve m}
    (h : ∀ s : m.Index, Light (fun z => (v z).eval s.val)) :
    Soft R (fun z => polygon p (v z) x) :=
  (Soft.const x).inf (Soft.iInf (fun s => triangle f s.pos (h s)))

lemma bracket (g : Glass F E) {S : Stencil E} {x : PhasePair G p → S.I → F}
    (h : ∀ i, Soft R (fun z => x z i)) :
    Soft R (fun z => g.bracket S (x z)) := by
  simp only [Glass.bracket,row,Set.mem_univ,iSup_pos]
  exact Soft.iSup (fun i => (h i).inf (Soft.const _))

end Soft

lemma poly_rect {v : PhasePair G p → Curve m}
    (h : ∀ s : m.Index, Light (fun z => (v z).eval s.val)) :
    ∀ᶠ c in atTop, ∀ z (x : F), F.rect p c c x ≤ polygon p (v z) x := by
  have k : ∀ᶠ c : ℝ in atTop, ∀ s : m.Index, ∀ z,
      (v z).eval s.val ≤ c ∧ (v z).eval s.val ≤ s.val * c :=
    eventually_all.mpr fun s =>
      (((h s).above).and ((tendsto_id.const_mul_atTop s.pos).eventually
        (h s).above)).mono (fun _ u z => ⟨u.1 z,u.2 z⟩)
  filter_upwards [eventually_ge_atTop 0,k] with c hc u z x
  exact le_inf (F.rect_le _ hc hc _)
    (le_iInf (fun s => F.rect_le_triangle _ _ hc hc (u s z).1 (u s z).2 x))

namespace Tilt

lemma PanelFn.eval (v : PanelFn G p m) (s : ℝ) :
    Light (fun z => (v z).eval s) :=
  Light.simple (v.map (fun x => Curve.eval x s))

@[simp] lemma grow_apply (v : Panel G m p) (n : ℝ) (z) :
    grow v n z = n • v.shape z := rfl

lemma grow_nn (v : Panel G m p) {n : ℝ} (hn : 0 ≤ n) (z) :
    0 ≤ (grow v n z).curv := by
  rw [grow_apply, Curve.curv_smul]
  exact fun s => mul_nonneg hn (v.pos z s).le

lemma grow_bent (v : Panel G m p) {k : PhasePair G p → m.Index → ℝ}
    (h : ∀ s, Light (fun z => k z s)) :
    ∀ᶠ n in atTop, ∀ z, 0 ≤ (grow v n z + tune m (k z)).curv := by
  have := v.shape.finite_range.to_subtype
  have ev : ∀ᶠ n : ℝ in atTop, ∀ x : Set.range v.shape, ∀ s z,
      0 ≤ n * x.val.curv s + (tune m (k z)).curv s := by
    refine eventually_all.mpr ?_
    rintro ⟨_,y,rfl⟩
    refine eventually_all.mpr (fun s => ?_)
    obtain ⟨b,l⟩ := (Light.curv h s).lower
    filter_upwards [(tendsto_id.atTop_mul_const (v.pos y s)).eventually
      (eventually_ge_atTop (-b))] with n hn z
    exact (neg_add_cancel b).symm.trans_le (add_le_add hn (l z))
  filter_upwards [ev] with n hn z
  rw [grow_apply,Curve.curv_add,Curve.curv_smul]
  exact fun s => hn ⟨_,Set.mem_range_self z⟩ s z

end Tilt

lemma double_le {s t u : ℝ} {x y : F} (l : y ≤ F.triangle p s u x) :
    F.triangle p s t y ≤ F.triangle p s (t+u) x := by
  refine (F.triangle_le_iff ..).mpr (fun {_} ha {_} hb k =>
    ((F.monoCut ..).monotone l).trans
      (((F.rolls_triangle ..).step u ha hb).trans (F.triangle_anti _ _ ?_ _)))
  rw [add_comm t]
  exact add_le_add le_rfl k

namespace Tilt

variable {A : Set (PhasePair G p)}

lemma blank (w : Atlas R M p) : Exhibit R (none : Piece M p m A) := by
  filter_upwards [eventually_ge_atTop 0] with c nn
  exact ⟨anchor M p m, {
    soft _ _ := Soft.const _
    ok := .of_forall fun z _ s => ⟨fun t =>
      ⟨F.triangle_anti _ _ (le_add_of_nonneg_right nn) _,
       F.triangle_anti _ _ (sub_le_self _ nn) _⟩,
      F.rolls_triangle .., ((w.film z).intrinsic s.pos).cast rfl (neg_zero.symm)⟩
    holds := Eventually.of_forall fun _ _ _ => Haze.refl
  }⟩

lemma finance_blank (w : Atlas R M p) : Finance R (none : Piece M p m A) := by
  intro Y h v
  filter_upwards [eventually_ge_atTop 0] with n hn
  let b := grow v n
  filter_upwards [poly_rect (F := F) (fun s => b.eval s.val)] with c hc
  refine ⟨fun z => polygon p (b z) M.val, Soft.poly w.film (fun s => b.eval s.val),
    h.mono (fun z h hz => ⟨hc z _,polygon_le .., fun s => ?_,?_⟩)⟩
  · have l := (h hz s).2.shift ((b z).eval s.val)
    exact (Thin.le (fun _ => double_le (polygon_le_triangle ..))).trans s.pos l
  · change 2 * (R.j p z M.val (polygon p (b z) M.val)).toReal ≤ ‖b z‖^2 + 0
    have nn : 0 ≤ (b z).curv := grow_nn v hn z
    rw [(w.film z).polygon_area nn, ENNReal.toReal_ofReal (by positivity)]
    exact le_of_eq (by ring)

end Tilt

end OAI.NumberTheory.Langlands.BlochKato.Sheets
