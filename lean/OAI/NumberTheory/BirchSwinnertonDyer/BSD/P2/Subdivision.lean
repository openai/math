module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Run
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Close

/-!
# Geometry of subdividing rectangle tests

Shrinking cells and subdividing tests through an addition or a
maximum. In these subdivisions one of the summands may be arbitrary
if the other is continuous.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Set Filter Topology

namespace Tick

variable {x y : Tick}

def box (x y : Tick) : Set (TimeAxis × TimeAxis) :=
  closure x.cell.set ×ˢ closure y.cell.set

lemma isCompact_box (x y : Tick) : IsCompact (x.box y) :=
  x.cell.isCompact_closure_set.prod y.cell.isCompact_closure_set

lemma center_mem_box (x y : Tick) : (x.cell.center,y.cell.center) ∈ x.box y :=
  ⟨subset_closure x.center_mem, subset_closure y.center_mem⟩

/-- Subtick of equal depth. -/
structure Refines (x' x : Tick) : Prop where
  subset : x'.cell.set ⊆ x.cell.set
  depth : x'.depth = x.depth

variable {x' y' : Tick}

lemma Refines.le (h : x'.Refines x) : x'.pole ≤ x.pole :=
  pole_le_pole.mpr ⟨h.subset,h.depth.le⟩

lemma Refines.box_subset (h : x'.Refines x) (h' : y'.Refines y) :
    x'.box y' ⊆ x.box y :=
  Set.prod_mono (closure_mono h.subset) (closure_mono h'.subset)

def Fine (x : Tick) (F : Level) (δ : ℝ) : Prop :=
  F ≤ x.cell.F ∧ x.cell.dur ≤ δ

lemma Fine.mono {F F'} {δ ε} (h : x.Fine F δ) (hF : F' ≤ F) (he : δ ≤ ε) :
    x.Fine F' ε :=
  ⟨hF.trans h.1, h.2.trans he⟩

lemma Fine.close {F δ} (h : x.Fine F δ) {z} (hz : z ∈ closure x.cell.set) :
    CloseTime F δ x.cell.center z :=
  (CloseTime.cell (subset_closure x.center_mem) hz).mono h.1 h.2

/-- Property after subdivision finely enough. -/
def Subdivides (x y : Tick) (P : Tick → Tick → Prop) : Prop :=
  ∃ F δ, 0 < δ ∧ ∀ x' y' : Tick, x'.Refines x → y'.Refines y →
    x'.Fine F δ → y'.Fine F δ → P x' y'

variable {P Q : Tick → Tick → Prop}

lemma Subdivides.imp_refines (h : x.Subdivides y P)
    (hq : ∀ x' y' : Tick, x'.Refines x → y'.Refines y → P x' y' → Q x' y') :
    x.Subdivides y Q :=
  let ⟨F,δ,hd,h⟩ := h
  ⟨F,δ,hd,fun _ _ hx hy fx fy => hq _ _ hx hy (h _ _ hx hy fx fy)⟩

lemma Subdivides.imp (h : x.Subdivides y P) (hq : ∀ x' y', P x' y' → Q x' y') :
    x.Subdivides y Q :=
  h.imp_refines (fun _ _ _ _ => hq _ _)

lemma Subdivides.and (h : x.Subdivides y P) (h' : x.Subdivides y Q) :
    x.Subdivides y (fun a b => P a b ∧ Q a b) := by
  obtain ⟨F,δ,hd,h⟩ := h
  obtain ⟨E,ε,he,h'⟩ := h'
  refine ⟨F ⊔ E,min δ ε,lt_min hd he,fun a b ha hb fa fb => ?_⟩
  exact ⟨h a b ha hb (fa.mono le_sup_left (min_le_left ..))
    (fb.mono le_sup_left (min_le_left ..)),
    h' a b ha hb (fa.mono le_sup_right (min_le_right ..))
      (fb.mono le_sup_right (min_le_right ..))⟩

lemma Subdivides.of_nhds
    (h : ∀ z ∈ x.box y, ∃ U ∈ 𝓝 z, ∀ x' y' : Tick, x'.Refines x → y'.Refines y →
      x'.box y' ⊆ U → P x' y') :
    x.Subdivides y P := by
  choose U hu hh using (fun z : x.box y => h z z.property)
  obtain ⟨F,δ,hd,hF⟩ := CloseTime.compact_witness₂ (x.isCompact_box y)
    (P := fun i z => z ∈ U i) (fun z hz => ⟨⟨z,hz⟩,hu ⟨z,hz⟩⟩)
  refine ⟨F,δ,hd,fun a b ha hb fa fb => ?_⟩
  obtain ⟨i,hi⟩ := hF _ (ha.box_subset hb (a.center_mem_box b))
  exact hh i a b ha hb (fun z hz => hi z (fa.close hz.1) (fb.close hz.2))

end Tick

lemma TickRun.refines {x : Tick} {r : TickRun} (h : r.pole = x.pole) (i) :
    (r.tick i).Refines x :=
  ⟨r.subset h.le i,r.depth_eq h i⟩

lemma Tick.Subdivides.runs {x y : Tick} {P : Tick → Tick → Prop} (h : x.Subdivides y P) :
    ∃ r s : TickRun, r.pole = x.pole ∧ s.pole = y.pole ∧
      ∀ i j, P (r.tick i) (s.tick j) := by
  obtain ⟨F,_,hd,h⟩ := h
  obtain ⟨r,er,hr⟩ := x.isAnchor.fine_run x.nonneg F hd
  obtain ⟨s,es,hs⟩ := y.isAnchor.fine_run y.nonneg F hd
  exact ⟨r,s,er,es,fun i j => h _ _ (TickRun.refines er i) (TickRun.refines es j) (hr i) (hs j)⟩

namespace Profile

variable {p q : Profile} {x y : Tick}

lemma continuous_thick (hp : Continuous (p : TimeAxis → ℝ)) :
    Continuous (fun z : TimeAxis × TimeAxis => p.thick z.1 z.2) :=
  (TimeType.continuous_R.comp continuous_fst).mul
    (hp.comp (continuous_fst.div' continuous_snd))

lemma margin_iff {ε} (hp : Continuous (p : TimeAxis → ℝ)) :
    p.Margin x y ε ↔ ∀ u ∈ x.cell.set, ∀ v ∈ y.cell.set,
      u.R * x.depth + v.R * y.depth + ε ≤ p.thick u v := by
  refine ⟨fun h _ hu _ hv => h _ (subset_closure hu) _ (subset_closure hv), ?_⟩
  intro h u hu v hv
  have hc : IsClosed {z : TimeAxis × TimeAxis |
      z.1.R * x.depth + z.2.R * y.depth + ε ≤ p.thick z.1 z.2} :=
    isClosed_le (by fun_prop) (continuous_thick hp)
  have hz : (u,v) ∈ closure (x.cell.set ×ˢ y.cell.set) := by
    rw [closure_prod_eq]
    exact ⟨hu,hv⟩
  exact closure_minimal (fun z hz => h z.1 hz.1 z.2 hz.2) hc hz

lemma qual_iff (hp : Continuous (p : TimeAxis → ℝ)) :
    p.Qual x y ↔ ∀ u ∈ closure x.cell.set, ∀ v ∈ closure y.cell.set,
      u.R * x.depth + v.R * y.depth < p.thick u v := by
  refine ⟨fun h _ hu _ hv => h.bound hu hv, fun h => ?_⟩
  let f (z : TimeAxis × TimeAxis) := p.thick z.1 z.2 - (z.1.R * x.depth + z.2.R * y.depth)
  have hc : Continuous f := (continuous_thick hp).sub (by fun_prop)
  obtain ⟨z,hz,hm⟩ := (x.isCompact_box y).exists_isMinOn ⟨_,x.center_mem_box y⟩ hc.continuousOn
  exact ⟨f z, sub_pos.mpr (h _ hz.1 _ hz.2),
    fun _ hu _ hv => le_sub_iff_add_le'.mp (hm (show (_,_) ∈ x.box y from ⟨hu,hv⟩))⟩

lemma qual_raw_iff (hp : Continuous (p : TimeAxis → ℝ)) :
    p.Qual x y ↔ ∃ ε > 0, ∀ u ∈ x.cell.set, ∀ v ∈ y.cell.set,
      x.depth + (u/v).R⁻¹ * y.depth + ε ≤ p (u/v) := by
  have id (u v : TimeAxis) : u.R * ((u/v).R⁻¹ * y.depth) = v.R * y.depth := by
    rw [TimeType.div_R, inv_div, ← mul_assoc, mul_div_cancel₀ _ u.R_ne_zero]
  constructor
  · rintro ⟨ε,he,h⟩
    refine ⟨ε / Real.exp x.cell.b, by positivity, fun u hu v hv => ?_⟩
    apply le_of_mul_le_mul_left _ u.R_pos
    rw [mul_add,mul_add,id]
    refine le_trans (add_le_add le_rfl ?_) (h _ (subset_closure hu) _ (subset_closure hv))
    rw [← mul_div_assoc, div_le_iff₀ (Real.exp_pos _), mul_comm ε]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu.1.2.le) he.le
  · rintro ⟨ε,he,h⟩
    refine ⟨Real.exp x.cell.a * ε, by positivity, (margin_iff hp).mpr ?_⟩
    intro u hu v hv
    have h' := mul_le_mul_of_nonneg_left (h _ hu _ hv) u.R_pos.le
    rw [mul_add,mul_add,id] at h'
    exact le_trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu.1.1) he.le)) h'

lemma Covers.margin_zero (h : p.Covers x.pole y.pole)
    (hp : Continuous (p : TimeAxis → ℝ)) :
    p.Margin x y 0 := by
  rw [margin_iff hp]
  intro u hu v hv
  rw [add_zero, ← Tick.thick_eq (x := x) hu, ← Tick.thick_eq (x := y) hv]
  exact h.bound _ _ (Tick.thick_pos.mpr hu) (Tick.thick_pos.mpr hv)

lemma Covers.qual_scale (h : p.Covers x.pole y.pole)
    (hp : Continuous (p : TimeAxis → ℝ)) {a : ℝ} (hp' : 0 < a) (ha : a < 1) :
    p.Qual (x.scale a hp') (y.scale a hp') := by
  rw [qual_iff hp]
  intro u hu v hv
  have hx : (x.scale a hp').depth < x.depth := (mul_lt_of_lt_one_left x.pos ha)
  have hy : (y.scale a hp').depth < y.depth := (mul_lt_of_lt_one_left y.pos ha)
  refine lt_of_lt_of_le ?_ (h.margin_zero hp _ hu _ hv)
  rw [add_zero]
  exact add_lt_add (mul_lt_mul_of_pos_left hx u.R_pos) (mul_lt_mul_of_pos_left hy v.R_pos)

/-- Constant lower thickness d, with upper depth multipliers. -/
def Foot (p : Profile) (x y : Tick) (α β d : ℝ) : Prop :=
  ∀ u ∈ closure x.cell.set, ∀ v ∈ closure y.cell.set,
    u.R ≤ α ∧ v.R ≤ β ∧ d ≤ p.thick u v

variable {α β d : ℝ}

lemma Foot.pos (h : p.Foot x y α β d) : 0 < α ∧ 0 < β :=
  let hc := h _ (subset_closure x.center_mem) _ (subset_closure y.center_mem)
  ⟨(TimeType.R_pos _).trans_le hc.1, (TimeType.R_pos _).trans_le hc.2.1⟩

lemma Foot.sub {a b : Tick} (h : p.Foot x y α β d)
    (ha : a.cell.set ⊆ x.cell.set) (hb : b.cell.set ⊆ y.cell.set) : p.Foot a b α β d :=
  fun _ hu _ hv => h _ (closure_mono ha hu) _ (closure_mono hb hv)

lemma Foot.scale (h : p.Foot x y α β d) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    p.Foot (x.scale a ha) (y.scale b hb) α β d :=
  h

lemma Foot.qual (h : p.Foot x y α β d) (hcost : α*x.depth + β*y.depth < d) :
    p.Qual x y := by
  refine ⟨_, sub_pos.mpr hcost, ?_⟩
  intro u hu v hv
  obtain ⟨ha,hb,hd⟩ := h _ hu _ hv
  calc
    _ ≤ α*x.depth + β*y.depth + (d - (α*x.depth + β*y.depth)) :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right ha x.pos.le)
        (mul_le_mul_of_nonneg_right hb y.pos.le)) le_rfl
    _ ≤ _ := by rwa [add_sub_cancel]

lemma Foot.qual_pos (h : p.Foot x y α β d) (hcost : α*x.depth + β*y.depth < d⁺) :
    p.Qual x y :=
  h.qual ((lt_max_iff.mp hcost).resolve_right (not_lt.mpr
    (add_nonneg (mul_pos h.pos.1 x.pos).le (mul_pos h.pos.2 y.pos).le)))

/-- With room in a test, one can arrange constant lower thickness
and upper multipliers on each piece. Simultaneously we arrange small
oscillation of an auxiliary continuous function. -/
lemma Qual.subdivide_osc (h : p.Qual x y) {f : TimeAxis × TimeAxis → ℝ} (hf : Continuous f) :
    x.Subdivides y (fun a b => ∃ α β d s η : ℝ,
      p.Foot a b α β d ∧ α*a.depth + β*b.depth + η < d ∧
      0 < η ∧ ∀ z ∈ a.box b, f z ∈ Icc s (s+η)) := by
  obtain ⟨ε,he,hε⟩ := h
  let η := ε / 4
  have he' : ε = 4 * η := by dsimp [η]; ring
  have he0 : 0 < η := by unfold η; positivity
  apply Tick.Subdivides.of_nhds
  intro z _
  let g (z : TimeAxis × TimeAxis) := z.1.R * x.depth + z.2.R * y.depth
  have hg : Continuous g := by unfold g; fun_prop
  let α := z.1.R + η / (2*x.depth)
  let β := z.2.R + η / (2*y.depth)
  have ha : z.1.R < α := by
    unfold α; exact lt_add_of_pos_right _ (div_pos he0 (by have := x.pos; positivity))
  have hb : z.2.R < β := by
    unfold β; exact lt_add_of_pos_right _ (div_pos he0 (by have := y.pos; positivity))
  have eid : α*x.depth + β*y.depth = g z + η := by
    unfold α β g
    have hx := x.pos.ne'
    have hy := y.pos.ne'
    field_simp
    ring
  let s := f z - η/2
  have hs : s < f z := sub_lt_self _ (half_pos he0)
  have hs' : f z < s + η := by unfold s; linarith only [he0]
  let U := {w : TimeAxis × TimeAxis | w.1.R ≤ α ∧ w.2.R ≤ β ∧
    g z - η ≤ g w ∧ f w ∈ Icc s (s+η)}
  refine ⟨U,?_,?_⟩
  · filter_upwards [
      (TimeType.continuous_R.comp continuous_fst).continuousAt (x := z) (ge_mem_nhds ha),
      (TimeType.continuous_R.comp continuous_snd).continuousAt (x := z) (ge_mem_nhds hb),
      hg.continuousAt (x := z) (le_mem_nhds (sub_lt_self _ he0)),
      hf.continuousAt (x := z) (Icc_mem_nhds hs hs')] with w ha hb hg hf
    exact ⟨ha,hb,hg,hf⟩
  · intro a b ha hb hw
    refine ⟨α,β,g z - η + ε,s,η, ?_, ?_, he0,fun _ hz => (hw hz).2.2.2⟩
    · intro u hu v hv
      have hw' := hw (show (u,v) ∈ a.box b from ⟨hu,hv⟩)
      exact ⟨hw'.1,hw'.2.1,(add_le_add hw'.2.2.1 le_rfl).trans
        (hε _ (closure_mono ha.subset hu) _ (closure_mono hb.subset hv))⟩
    · rw [ha.depth,hb.depth,eid]
      linarith only [he',he0]

lemma Qual.subdivide_foot (h : p.Qual x y) :
    x.Subdivides y (fun a b => ∃ α β d, p.Foot a b α β d ∧ α*a.depth + β*b.depth < d) :=
  (h.subdivide_osc (f := fun _ => 0) continuous_const).imp fun _ _ ⟨α,β,d,_,_,hf,hd,he,_⟩ =>
    ⟨α,β,d,hf,(lt_add_of_pos_right _ he).trans hd⟩

/-- Local weighted thickness splitting. After cell subdivision, any
depths costing less than `s` qualify for p, and any costing less than
`t` qualify for q; see `Foot.qual` and `Foot.sub`. -/
lemma Qual.subdivide_add (h : (p+q).Qual x y)
    (hq : Continuous (q : TimeAxis → ℝ)) :
    x.Subdivides y (fun a b => ∃ α β s t,
      p.Foot a b α β s ∧ q.Foot a b α β t ∧
      α*a.depth + β*b.depth < s+t) := by
  apply (h.subdivide_osc (continuous_thick hq)).imp
  rintro a b ⟨α,β,d,t,η,hf,hd,_,ht⟩
  refine ⟨α,β,d-(t+η),t,?_,?_,by linarith only [hd]⟩
  · intro u hu v hv
    obtain ⟨ha,hb,hd⟩ := hf _ hu _ hv
    rw [thick_add] at hd
    exact ⟨ha,hb,sub_le_iff_le_add.mpr
      (hd.trans (add_le_add le_rfl (ht (u,v) ⟨hu,hv⟩).2))⟩
  · intro u hu v hv
    obtain ⟨ha,hb,_⟩ := hf _ hu _ hv
    exact ⟨ha,hb,(ht (u,v) ⟨hu,hv⟩).1⟩

lemma Qual.subdivide_sup (h : (p ⊔ q).Qual x y)
    (hq : Continuous (q : TimeAxis → ℝ)) :
    x.Subdivides y (fun a b => p.Qual a b ∨ q.Qual a b) := by
  apply (h.subdivide_osc (continuous_thick hq)).imp
  rintro a b ⟨α,β,d,t,η,hf,hd,he,ht⟩
  by_cases hc : α*a.depth + β*b.depth < t
  · right
    refine Foot.qual ?_ hc
    intro u hu v hv
    obtain ⟨ha,hb,_⟩ := hf _ hu _ hv
    exact ⟨ha,hb,(ht (u,v) ⟨hu,hv⟩).1⟩
  left
  refine Foot.qual ?_ ((lt_add_of_pos_right _ he).trans hd)
  intro u hu v hv
  obtain ⟨ha,hb,h⟩ := hf _ hu _ hv
  rw [thick_sup,le_max_iff] at h
  have hlt : q.thick u v < d :=
    ((ht (u,v) ⟨hu,hv⟩).2.trans (add_le_add (not_lt.mp hc) le_rfl)).trans_lt hd
  exact ⟨ha,hb,h.resolve_right hlt.not_ge⟩

/-- Robust depth subdivision test. In particular one can use
`s₁ = i/N, t₁ = (i+1)/N` etc. for N large enough. -/
def Stair (p q : Profile) (x y : Tick) : Prop :=
  ∃ δ > 0, ∀ s₁ s₂ t₁ t₂ : ℝ, (hs₁ : 0 < 1-s₁) → (hs₂ : 0 < 1-s₂) →
    (ht₁ : 0 < t₁) → (ht₂ : 0 < t₂) →
    t₁ - s₁ < δ → t₂ - s₂ < δ →
    p.Qual (x.scale t₁ ht₁) (y.scale t₂ ht₂) ∨
      q.Qual (x.scale (1-s₁) hs₁) (y.scale (1-s₂) hs₂)

lemma Qual.subdivide_stair (h : (p+q).Qual x y)
    (hq : Continuous (q : TimeAxis → ℝ)) :
    x.Subdivides y (p.Stair q) := by
  apply (h.subdivide_add hq).imp
  rintro a b ⟨α,β,s,t,hf,hg,he⟩
  let c := α*a.depth + β*b.depth
  have ha := mul_pos hf.pos.1 a.pos
  have hb := mul_pos hf.pos.2 b.pos
  have hc : 0 < c := add_pos ha hb
  let δ := (s+t-c)/c
  refine ⟨δ,div_pos (sub_pos.mpr he) hc, ?_⟩
  intro s₁ s₂ t₁ t₂ hs₁ hs₂ ht₁ ht₂ ha' hb'
  by_cases h₁ : α * (t₁*a.depth) + β * (t₂*b.depth) < s
  · exact .inl ((hf.scale _ _ ht₁ ht₂).qual h₁)
  refine .inr ((hg.scale _ _ hs₁ hs₂).qual ?_)
  simp only [Tick.scale_depth]
  have eid : δ * c = s + t - c := div_mul_cancel₀ _ hc.ne'
  dsimp only [c] at eid
  linarith only [h₁,eid,mul_lt_mul_of_pos_left ha' ha,
    mul_lt_mul_of_pos_left hb' hb]

/-- Sufficient slopes for encoding vanishing by a capped sum of two ramps. -/
def Ramp (p : Profile) (x y : Tick) : Prop :=
  ∀ a b : ℝ, (ha : 0 < a) → (hb : 0 < b) →
    ((a+b) • p).Qual (x.scale a ha) (y.scale b hb)

lemma Foot.smul (h : p.Foot x y α β d) {t : ℝ} (ht : 0 ≤ t) :
    (t • p).Foot x y α β (t*d) := by
  intro u hu v hv
  obtain ⟨ha,hb,hd⟩ := h _ hu _ hv
  rw [thick_smul]
  exact ⟨ha,hb,mul_le_mul_of_nonneg_left hd ht⟩

lemma Foot.ramp (h : p.Foot x y α β d) (ha : α*x.depth < d) (hb : β*y.depth < d) :
    p.Ramp x y := by
  intro a b ha' hb'
  apply ((h.smul (add_pos ha' hb').le).scale _ _ ha' hb').qual
  simp only [Tick.scale_depth]
  linarith only [mul_lt_mul_of_pos_left ha ha', mul_lt_mul_of_pos_left hb hb']

lemma Qual.subdivide_ramp {t : ℝ} (h : (t • p).Qual x y) (ht : 0 < t) :
    x.Subdivides y (fun a b =>
      ∃ X Y : Tick, p.Ramp X Y ∧ ∃ s v : ℝ, 0 < s ∧ 0 < v ∧ s+v = t ∧
        s • X.pole = a.pole ∧ v • Y.pole = b.pole) := by
  apply h.subdivide_foot.imp
  rintro a b ⟨α,β,d,hf,hd⟩
  let D := t⁻¹ * d
  have hf' : p.Foot a b α β D := by
    simpa only [inv_smul_smul₀ ht.ne'] using hf.smul (inv_pos.mpr ht).le
  have ha := mul_pos hf.pos.1 a.pos
  have hb := mul_pos hf.pos.2 b.pos
  have hD : 0 < D := mul_pos (inv_pos.mpr ht) ((add_pos ha hb).trans hd)
  have hlt : α*a.depth / D + β*b.depth / D < t := by
    rw [← add_div, div_lt_iff₀ hD]
    simpa [D,← mul_assoc, ht.ne'] using hd
  obtain ⟨s, hs', hs⟩ := exists_between (lt_sub_iff_add_lt.mpr hlt)
  let v := t-s
  have hv' : β*b.depth / D < v := by unfold v; linarith only [hs]
  have hs := (div_pos ha hD).trans hs'
  have hv := (div_pos hb hD).trans hv'
  refine ⟨a.scale _ (inv_pos.mpr hs), b.scale _ (inv_pos.mpr hv),
    (hf'.scale _ _ _ _).ramp ?_ ?_,s,v,hs,hv, add_sub_cancel _ _,?_,?_⟩
  · rw [Tick.scale_depth, mul_left_comm, inv_mul_lt_iff₀ hs, ← div_lt_iff₀ hD]
    exact hs'
  · rw [Tick.scale_depth, mul_left_comm, inv_mul_lt_iff₀ hv, ← div_lt_iff₀ hD]
    exact hv'
  · rw [Tick.scale_pole, smul_inv_smul₀ hs.ne']
  · rw [Tick.scale_pole, smul_inv_smul₀ hv.ne']

end Profile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
