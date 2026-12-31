module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Eval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Dirty notes; recovery for layer bills

Vacuum recovery and density price peeling through any stack of raw bills,
given a clean-or-expensive criterion per note.

See ADS breact, *Localization and successive passes*. A clean note has
ordinary vacuum recovery: the plateau misses its waste apertures, so
one can estimate the oscillatory error by divergence (through a price
threshold) there. Dirty alternative: e.g., a later note wins the right
to intrude into existing vacuum plateaus, because its seed and amplified
effects are negligible through the price threshold on which we rely.
So in recovery we can simply pay for the whole note. Note we need
reserve **above** the threshold in this alternative, to pay one-step
costs; this isn't the case in the clean alternative itself.

Except for the application to audits at the end,
we don't assume audits or larger context on the bills. Besides
recovery we include here the optical one-step cheapness lemma.
Contract: `Peel.DirtyTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Raw Score

namespace Score

variable [Zoom] {W : World} {p q : ℝ} {U : Set K4}

namespace Receipt

variable {i : Type}

/-- High cost of a note's introduction, including dependence of
the previous layer (faster clocks) on the note's own clock. -/
structure Costly (r : Receipt i) (W : World) (p : ℝ)
    (prev : Clock i → Layer) : Prop where
  firm : r.pilot.Firm W Set.univ
  seed : Price p r.seed
  lip (θ τ : Clock i) : Layer.Lip (prev θ) (prev τ) W.Λ Set.univ p W.gain

/-- Costly also for optics. -/
structure Premium (r : Receipt i) (W : World) (p : ℝ)
    (prev : Clock i → Layer) : Prop extends r.Costly W p prev where
  light (θ τ : Clock i) : Layer.Light (prev θ) (prev τ) Set.univ W.Ω Q p W.gain

variable {r : Receipt i} {prev : Clock i → Layer}

theorem Costly.mono (h : r.Costly W p prev) (hle : q ≤ p) : r.Costly W q prev :=
  ⟨h.firm, h.seed.mono hle, fun θ τ => (h.lip θ τ).weaken hle le_rfl⟩

theorem Premium.mono (h : r.Premium W p prev) (hle : q ≤ p) : r.Premium W q prev :=
  ⟨h.toCostly.mono hle, fun θ τ => (h.light θ τ).weaken hle le_rfl⟩

variable [Finite i]

def PureAt (r : Receipt i) (W : World) (U : Set K4) (q : ℝ)
    (prev : Clock i → Layer) : Prop :=
  (r.step W).RecInv U q W.w ∨
    q + 10^6 * W.w ≤ W.e ∧ r.Costly W (q + 10^6 * W.w) prev

theorem PureAt.mono (h : r.PureAt W U p prev) (hle : q ≤ p) : r.PureAt W U q prev := by
  rcases h with h | ⟨hp, hc⟩
  · exact .inl fun _ _ _ _ hv ht => h hv (ht.trans hle)
  · have hq : q + 10^6 * W.w ≤ p + 10^6 * W.w := by gcongr
    exact .inr ⟨hq.trans hp, hc.mono hq⟩

end Receipt

namespace Bill

/-- Clean-or-expensive at every branch. -/
def Purified (W : World) (U : Set K4) (q : ℝ) : Bill → Prop
  | .base => True
  | .push _ r b =>
    r.PureAt W U q (fun z => (b z).layer W) ∧ ∀ z, (b z).Purified W U q

theorem purified_base : base.Purified W U q := by rw [Purified]; trivial

theorem purified_push {n r b} :
    (push n r b).Purified W U q ↔
    r.PureAt W U q (fun z => (b z).layer W) ∧ ∀ z, (b z).Purified W U q := by rw [Purified]

theorem Purified.mono {b : Bill} (h : b.Purified W U p) (hle : q ≤ p) : b.Purified W U q := by
  induction b with
  | base => exact purified_base
  | push n r b ih =>
    rw [purified_push] at h ⊢
    exact ⟨h.1.mono hle, fun z => ih z (h.2 z)⟩

theorem Clean.purified {b : Bill} (h : b.Clean W U) : b.Purified W U W.e := by
  induction b with
  | base => exact purified_base
  | push n r b ih =>
    obtain ⟨h, h'⟩ := all_push.mp h
    exact purified_push.mpr ⟨.inl h, fun z => ih z (h' z)⟩

end Bill

namespace Receipts

variable {t : Tune}

abbrev previous (rs : Receipts t) (W : World) (a : t.Note) (θ : Clocks t.key) :
    Clock (t.key a) → Layer :=
  fun z => (rs.bill (Set.Iio a) (Function.update θ a z)).layer W

theorem purified (rs : Receipts t) {u} (hu : IsLowerSet u)
    (h : ∀ a ∈ u, ∀ θ, (rs a θ).PureAt W U q (rs.previous W a θ)) (θ) :
    (rs.bill u θ).Purified W U q := by
  induction u, hu using Clocks.cutInduction generalizing θ with
  | empty => rw [bill_empty]; exact Bill.purified_base
  | step a ih =>
    rw [bill_Iic, Bill.purified_push]
    exact ⟨h a Set.self_mem_Iic θ, fun _ => ih (fun x hx => h x (Set.Iio_subset_Iic_self hx)) _⟩

end Receipts

end Score

namespace Peel

class DirtyTheory : Prop where
  price_wave : ∀ [Zoom] {i : Type} [Finite i] {r : Receipt i} {W p prev g F H Y A J},
    r.Costly W p prev → W.OK → p ≤ W.e → Pass (r.step W) prev g F H Y A J →
    Price (p - W.w) Y ∧ Price (p - 10^5 * W.w) (Clock.osc A)
  price_opt : ∀ [Zoom] {i : Type} [Finite i] {r : Receipt i} {W p prev g F H Y A J},
    r.Premium W p prev → W.OK → p ≤ W.e → Pass (r.step W) prev g F H Y A J →
    Above W.Ω (p - 10^5 * W.w) (J - inert H) ∧
    Above W.Ω (p - 10^5 * W.w) (Clock.osc J)
  recovers : ∀ [Zoom] {b : Bill} {W U q}, b.Purified W U q → W.OK → q ≤ W.e →
    Layer.Rec (b.layer W) U q W.gain
  peel : ∀ [Zoom] {n r b W U q g F H Y A J p}, (Bill.push n r b).Purified W U q →
    W.OK → q ≤ W.e → Bill.Pass r b W g F H Y A J →
    p + W.w ≤ q → PriceOn U p F → Above U p A

end Peel

namespace Score

namespace Receipt.Costly
export Peel.DirtyTheory (price_wave)
end Receipt.Costly

namespace Receipt.Premium
export Peel.DirtyTheory (price_opt)
end Receipt.Premium

namespace Bill.Purified
export Peel.DirtyTheory (recovers peel)
end Bill.Purified

end Score

/-! ## Proofs -/

namespace Peel.DirtyTheory

variable [Zoom] {W : World} {p q : ℝ} {U : Set K4} {g F : MF} {H : OH}
  {i : Type} [Finite i] {r : Receipt i} {prev : Clock i → Layer}
  {Y A : MP i} {J : OP i}

/-- Use skipping at the premium threshold. -/
private theorem skip [RawTheory]
    (hc : r.Costly W p prev) (hw : W.OK) (he : p ≤ W.e) :
    (r.step W).LipSkip W.Λ Set.univ p W.gain W.w := by
  obtain ⟨_, _, hf⟩ := hc.firm
  refine Step.lipSkip_of_small hw.gain_pos hw.lt
    (fun _ _ => ⟨Set.subset_univ _, hw.lambda⟩) (r.small hw _) ?_
  refine Ops.invertsSkip_of_claim hf (priceOn_of_price hc.seed) ?_
  intro _ _ _ hv
  have h := Receipt.Vac.claim hv
  exact { h with price := h.price.mono he }

/-- Bootstrap comparing the step vs no step at the zero branch. -/
private theorem wave [RawTheory] [SkipTheory]
    (hc : r.Costly W p prev) (hw : W.OK) (he : p ≤ W.e)
    (P : Pass (r.step W) prev g F H Y A J) :
    Price (p - W.w) Y := by
  refine bootstrap (fun b => Price b Y) (sub_pos.mpr hw.lt) ⟨W.r, Receipt.Vac.price P.vac⟩ ?_
  intro b hb
  have h : PriceOn Set.univ b ((g + freeze Y 0) - g) := by
    rw [add_sub_cancel_left]
    exact (priceOn_of_price hb).freeze 0
  have h' := P.price_Y_skip (P.peel 0) (skip hc hw he) (fun t => hc.lip t 0) h.sub_symm
  rw [← add_sub_assoc, min_sub_sub_right]
  exact fun z => h' z trivial

omit [Finite i] in
private theorem branch (h : Price (p - W.w) Y) (g : MF) (t) :
    Price (p - W.w) ((g + freeze Y t) - g) := by
  rw [add_sub_cancel_left]
  exact fun _ => h _

private theorem patch [RawTheory] (hw : W.OK)
    (P : Pass (r.step W) prev g F H Y A J) (t) (x) :
    Patch W.w (g + freeze Y t) x := by
  obtain ⟨hg, hy⟩ := r.small hw Set.univ P.vac x trivial
  obtain ⟨hh, hs, hp⟩ := hy t
  exact patch_add hg hh hs hp (by linarith only [hw.pos, hw.lt])

private theorem cap (hw : W.OK) :
    p - 10^5 * W.w ≤ min p (p - W.w + W.gain) := by
  apply le_min <;> linarith only [hw.pos, hw.lt]

/-- The oscillatory density is just branch density minus effective density;
compare the two layers using skipping (and bare `E` Lipschitz). -/
private theorem density [RawTheory] [SkipTheory]
    (hc : r.Costly W p prev) (hw : W.OK) (he : p ≤ W.e)
    (P : Pass (r.step W) prev g F H Y A J) :
    Price (p - W.w) Y ∧ Price (p - 10^5 * W.w) (Clock.osc A) := by
  have hwave := wave hc hw he P
  refine ⟨hwave, ?_⟩
  rw [Clock.osc, P.mean]
  rintro ⟨t,x⟩
  have h := branch hwave g t
  have hE := E_sub (patch hw P t x) (Receipt.Vac.patch P.vac x) hw.lambda (priceOn_of_price h)
  have hF := lip_more_skip (skip hc hw he) (fun θ => hc.lip θ t)
    ⟨Y, A, J, P⟩ (P.peel t) (priceOn_of_price h).sub_symm
  rw [sub_sub_sub_comm] at hF
  -- hF : F-A - (Eg - Eg')
  have h' := Price.add ((hF.mono (cap hw)) x trivial)
    (hE.sub_symm.mono (by linarith only [hw.pos]))
  simp only [Pi.sub_apply, sub_add_cancel] at h'
  exact h'.sub_symm

private theorem background {w x} (h : Patch w g x) : Logic.Background w (g x) where
  symmetric := h.symm x (mem_disc_self ..)
  price := h.price x (mem_disc_self ..)
  negative := by simpa only [KC.neg_re, neg_pos] using h.pos
  lower := by simpa only [KC.neg_re, neg_neg] using h.low.neg

private theorem optics [RawTheory] [SkipTheory] [Avg.PassageTheory]
    (hc : r.Premium W p prev) (hw : W.OK) (he : p ≤ W.e)
    (P : Pass (r.step W) prev g F H Y A J) :
    Above W.Ω (p - 10^5 * W.w) (J - inert H) ∧
    Above W.Ω (p - 10^5 * W.w) (Clock.osc J) := by
  have hJ : Above W.Ω (p - 10^5 * W.w) (J - inert H) := by
    rintro ⟨t,z⟩ hz
    have h := branch (wave hc.toCostly hw he P) g t
    have hQ := Q_price_sub hw.pos.le (background (patch hw P t z.1))
      (background (Receipt.Vac.patch P.vac z.1)) (hw.momentum z hz) (h z.1)
    have hv : W.Views Set.univ := fun _ _ => trivial
    have hH := light_more_skip ((r.lightSkip hw hv).weaken he le_rfl)
      (fun θ => hc.light θ t) (skip hc.toCostly hw he) (fun θ => hc.lip θ t)
      ⟨Y, A, J, P⟩ (P.peel t) (priceOn_of_price h).sub_symm
    rw [sub_sub_sub_comm] at hH
    have h' := Price.add ((hH.mono (cap hw)) z hz)
      (hQ.sub_symm.mono (by linarith only [hw.pos]))
    simp only [Pi.sub_apply, sub_add_cancel] at h'
    exact h'.sub_symm
  refine ⟨hJ, hJ.sub_trans (PriceOn.inert (PriceOn.sub_symm ?_))⟩
  rw [← Clock.mean_inert (i := i) H, ← Clock.mean_sub]
  obtain ⟨_, hP⟩ := Receipt.Opt.claim P.opt
  intro z hz
  refine clockMean_price ?_ (fun t => hJ (t,z) hz)
  exact (hP.well.lifts.comp (.pair .id (.const z)) (fun _ _ => hz)).sub (.const (H z))

/-- For applying the recovery lemma, restrict the vacuum step to where
the recovery inversion holds. Every pass still qualifies: in the dirty
case, the oscillatory density is already paid. -/
private def restricted (r : Receipt i) (W : World) (U : Set K4) (q : ℝ) : Step i where
  vac g Y B := r.Vac W g Y B ∧
    ∀ t, t ≤ q → Above U t (divergence g B) → Above U (t - W.w) B
  opt := (r.step W).opt

variable [RawTheory]

private theorem inversion (r : Receipt i) (U q) (hw : W.OK) :
    (restricted r W U q).Rec U q W.gain W.w := by
  refine Step.rec_of_small (width := fun _ => W.w) hw.gain_pos hw.lt
    (fun _ _ _ h => r.small hw U h.1) ?_ (fun _ _ _ t h => h.2 t)
  intro _ _ _ h
  obtain ⟨p, hp⟩ := h.1.bound
  exact ⟨p, priceOn_of_price hp⟩

variable [SkipTheory]

private theorem restrict (h : r.PureAt W U q prev) (hw : W.OK)
    (P : Pass (r.step W) prev g F H Y A J) :
    Pass (restricted r W U q) prev g F H Y A J :=
  { P with
    vac := by
      refine ⟨P.vac, ?_⟩
      rcases h with h | ⟨hp, hc⟩
      · exact fun _ => h P.vac
      intro t ht _
      exact priceOn_of_price ((density hc hw hp P).2.mono (by linarith only [hw.pos, ht])) }

private theorem recovery {b : Bill} (h : b.Purified W U q) (hw : W.OK) (he : q ≤ W.e) :
    Layer.Rec (b.layer W) U q W.gain := by
  induction b with
  | base =>
    rw [Bill.layer_base]
    exact rec_bare.smaller (bare_le (Set.subset_univ _) Set.Subset.rfl he)
  | push n r b ih =>
    obtain ⟨hr, hb⟩ := Bill.purified_push.mp h
    rw [Bill.layer_push]
    apply (rec_more (inversion r U q hw) (fun z => ih z (hb z))).smaller
    rintro _ _ _ ⟨Y, A, J, P⟩
    exact ⟨Y, A, J, restrict hr hw P⟩

end Peel.DirtyTheory

namespace Peel

theorem makeDirtyTheory [RawTheory] [SkipTheory] [Avg.PassageTheory] : DirtyTheory where
  price_wave := DirtyTheory.density
  price_opt := DirtyTheory.optics
  recovers := DirtyTheory.recovery
  peel := by
    intro _ n r b W U q g F H Y A J p h hw he P hp hF
    obtain ⟨hr, hb⟩ := Bill.purified_push.mp h
    have hA := (DirtyTheory.restrict hr hw P).price_A (DirtyTheory.inversion r U q hw)
      (fun z => DirtyTheory.recovery (hb z) hw he) hF
    rwa [min_eq_left (le_sub_iff_add_le.mpr hp)] at hA

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Peel.makeDirtyTheory

end Peel

/-! ## A coarse estimate -/

namespace Score.Bill

/-- The direct vacuum counterpart to `bareQ`. -/
theorem bareE [Zoom] [RawTheory] {b : Bill} {W : World} {g F : MF} {H : OH}
    (h : b.layer W g F H) (hw : W.OK) :
    Price (min W.e (W.r - 10000 * W.w)) (F - E W.Λ g) := by
  induction b generalizing g F H with
  | base =>
    rw [layer_base] at h
    exact (priceOn_univ.mp h.1).mono (min_le_left ..)
  | push n r b ih =>
    rw [layer_push] at h
    obtain ⟨Y,A,J,P⟩ := h
    rw [← P.mean, ← Clock.mean_inert (i := Fin n) (E _ g), ← Clock.mean_sub]
    intro x
    obtain ⟨_, ha⟩ := P.regularA
    refine clockMean_price
      ((ha.lifts.comp (.pair .id (.const x)) (fun _ _ => trivial)).sub (.const (E W.Λ g x))) ?_
    intro t
    refine ((ih t (P.peel t)).apply x).sub_trans ?_
    have hv := Pass.vacuum P
    exact (E_sub (Peel.DirtyTheory.patch hw P t x) (hv.patch x) hw.lambda
      (by rw [add_sub_cancel_left]; exact (priceOn_of_price hv.price).freeze t)).mono
      (min_le_right ..)

end Score.Bill

end

/-!
## Recovery when peeling through dirty notes

At a solver audit, using purified bills, recover density smallness on
a vacuum plateau even as one peels back notes. Compare
`Score.Audit.recover` which needs a clean bill.
-/

open Raw Set ZoomCalc

namespace Peel

/-- Cut induction from a boundary. -/
theorem inductionFrom {α : Type} [LinearOrder α] [Finite α] {v : Set α}
    (hv : IsLowerSet v) {motive : (u : Set α) → IsLowerSet u → v ⊆ u → Prop}
    (u) (hu : IsLowerSet u) (sub : v ⊆ u)
    (base : motive v hv Subset.rfl)
    (step : ∀ (a : α) (ha : v ⊆ Iio a), motive (Iio a) (isLowerSet_Iio a) ha →
      motive (Iic a) (isLowerSet_Iic a) (ha.trans Iio_subset_Iic_self)) :
    motive u hu sub := by
  induction u, hu using Clocks.cutInduction with
  | empty =>
    obtain rfl := sub.antisymm (empty_subset _)
    exact base
  | step a ih =>
    by_cases ha : a ∈ v
    · obtain rfl := sub.antisymm (fun _ hb => hv hb ha)
      exact base
    have hv' : v ⊆ Iio a :=
      fun b hb => lt_of_le_of_ne (sub hb) fun e : b = a => ha (e ▸ hb)
    exact step a hv' (ih hv')

end Peel

namespace Score.Audit

variable [Zoom] [RawTheory] [Peel.DirtyTheory] {t : Tune} {σ : Type} [Finite σ]
  {s : Score t} {k : Ink t σ} {m : ℕ} {r : Receipts t} {W : World}
  {U : Set K4} {p q : ℝ} {θ : Clocks t.key}

theorem price_cut (h : s.Audit k m r W)
    {u v} (hu : IsLowerSet u) (hv : IsLowerSet v) (sub : v ⊆ u)
    (c : (r.bill u θ).Purified W U q) (hq : q ≤ W.e) (hp : p + W.w ≤ q)
    (f : PriceOn U p (s.eff k m u θ))
    {θ' : Clocks t.key} (he : ∀ a ∉ u, θ' a = θ a) :
    PriceOn U p (s.eff k m v θ') := by
  induction u, hu, sub using Peel.inductionFrom hv generalizing θ with
  | base => rwa [s.eff_eq _ _ he]
  | step a _ ih =>
    rw [Receipts.bill_Iic] at c
    have hA := c.peel h.ok hq (h.pass a θ) hp f
    refine ih ((Bill.purified_push.mp c).2 (θ' a)) (hA.freeze (θ' a)) ?_
    intro b hb
    rcases eq_or_ne b a with rfl | hne
    · rw [Function.update_self]
    rw [Function.update_of_ne hne]
    exact he b (fun hl => hb (lt_of_le_of_ne hl hne))

/-- In particular, recover density and bare density equation
at the empty cut, at arbitrary shifts. -/
theorem price_bare (h : s.Audit k m r W)
    (c : (r.bill univ θ).Purified W U q) (hq : q ≤ W.e) (hp : p + W.w ≤ q)
    (f : PriceOn U p (s.eff k m univ θ)) (θ') :
    PriceOn U p (s.eff k m ∅ θ') ∧ PriceOn U p (E W.Λ (s.metric k m ∅ θ')) := by
  have hF := h.price_cut isLowerSet_univ isLowerSet_empty (empty_subset _) c hq hp f
    (θ' := θ') (fun _ hn => (hn trivial).elim)
  have hle : p ≤ W.e := by linarith only [h.ok.pos, hq, hp]
  have hE := hF.sub (((h.bare θ').1.subset (subset_univ U)).mono hle)
  rw [sub_sub_cancel] at hE
  exact ⟨hF, hE⟩

end Score.Audit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
