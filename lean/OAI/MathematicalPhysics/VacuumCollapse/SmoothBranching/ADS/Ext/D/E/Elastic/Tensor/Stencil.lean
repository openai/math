module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.TensorTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Stencil.TensorDiff

/-!
# Matching the separated responses with a stencil

Transfer a price comparison to joint profiles (F.D6–8). This is how an
expansion derived on separated inputs can be used with a span or debt,
including missing equations. Sum expansions of modes from an exact sampler.
The stencil commutes through this sum: see `Diff` for the two ingredients,
through tables and through products.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Tensor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

noncomputable section

open ZoomCalc Place Function Filter

open Stencil

variable [Zoom] {d : Dim} {k : Kind} {P : Type} {l : Layout d k P} {p : P}

section Active

/-- A fitted profile is holomorphic in the active variables on discs at
the larger of the two exponents. -/
theorem Fit.hol_x {g : XT → KC} (hg : Fit l.X p g) (t : TV) (x : X3) :
    Hol (fun z => g (z,t)) (disc (max l.widths.x l.widths.b) x) := by
  intro z hz hm
  apply hg.arc
  refine ⟨fun i => ⟨hz.apply i, fun r hr => ?_⟩, l.passive.const _⟩
  have h0 := hm zero_mem_delta
  have he := mem_disc.mp (disc_eq h0 ▸ hm hr : z r ∈ disc _ (z 0))
  exact (he.apply i).mono (by fin_cases i <;> simp)

theorem Fit.hol_y {i} {f : YT → KC} (hf : Fit (l.Y i) p f) (t : TV) (y : Y2) :
    Hol (fun z => f (z,t)) (disc (max l.widths.x l.widths.b) y) := by
  intro z hz hm
  apply hf.arc
  refine ⟨fun j => ⟨hz.apply j, fun r hr => ?_⟩, l.passive.const _⟩
  have h0 := hm zero_mem_delta
  have he := mem_disc.mp (disc_eq h0 ▸ hm hr : z r ∈ disc _ (z 0))
  exact (he.apply j).mono (by fin_cases j <;> simp)

private theorem arc_prod {ι : Type} (u : Finset ι) {f : ι → K → KC} (h : ∀ i, Arc (f i)) :
    Arc (fun r => ∏ i ∈ u, f i r) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert i _ hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

end Active

/-- Normalize the second input of a debt comparison. -/
theorem Slot.normalize {A R : Type} [Reps A R] {q gain : ℝ}
    {s : Box P A} {a : (A → KC) → KC} (h : Slot s p a)
    (b : (A → KC) → KC)
    (hb : ∀ (c : KC) g, b (c • g) = c * b g)
    (cmp : ∀ g, Fit s p g → Price 0 g → Price gain (a g - b g))
    {g} (hg : Fit s p g) (pg : Price q g) :
    Price (q + gain) (a g - b g) := by
  let c : KC := mon (-q)
  have pc : ExactPrice (-q) c := (ExactPrice.mon _).ofK
  have pg' : Price 0 (c • g) := fun x => by
    simpa only [neg_add_cancel, Pi.smul_apply, smul_eq_mul] using pc.price.mul (pg.apply x)
  have v := cmp _ (hg.cmul c) pg'
  rw [h.mul hg, hb, ← mul_sub] at v
  simpa [pc.ne_zero] using pc.inv.price.mul v

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]

/-- Error payment. -/
private theorem charge
    {α J J₀ A R : Type} [Reps J J₀] [Tabular J]
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup R] [Module ℝ R] [Reps A R] [RepsCart A R]
    {q cost : ℝ} (hc : Price (-cost) (tabCard J)) {E : J → KC} (he : Lifts E)
    {b : (α → KC) → KC} (cap : Endcap b) (w : α → List A) (x : A)
    {F : A → KC} (H : J → A → KC)
    (hsum : ∀ y, F y = ∫ᶻ j, H j y ∂tabZ J) (r : ℝ)
    (lift : Lifts (uncurry H)) (hol : ∀ j, Hol (H j) (disc r x))
    (cmp : ∀ j, Price q (E j - b (fun i => dirs (H j) x (w i)))) :
    Price (q - cost)
      ((∫ᶻ j, E j ∂tabZ J) - b (fun i => dirs F x (w i))) := by
  let D (j : J) (i : α) := dirs (H j) x (w i)
  rw [funext hsum]
  simp only [dirs_tab hol lift]
  rw [cap.tab D, ← integralZ_sub, sub_eq_add_neg q, add_comm q]
  exact price_tabInt hc
    (he.sub (cap.lifts (fun _ => lifts_dirs hol lift (.const _) _))) cmp

variable [Theory] {P' : Type} [Reps P P'] {q fee gain : ℝ}

section W
variable {e : d.Edge k} {a : KernelW d} {w : (d.Part → YT) → KC}

theorem compare_span (h : SoundW l p e a) (hl : Setup l fee)
    (hw : Fit (l.W e) p w) (pw : Price q w)
    {b : ((d.Part → List (Fin 2)) → KC) → KC} (cap : Endcap b)
    (t : d.Part → TV) (y : d.Part → Y2)
    (cmp : ∀ f, Fits l p e f → Price 0 f →
      Price gain (a f - b (fun r => ∏ v, partsD (fun z => f v (z,t v)) (y v) (r v)))) :
    Price (q + gain - fee * d.order)
      (extW l p e a w - b (spanD (fun z => w (fun v => (z v, t v))) y)) := by
  obtain ⟨u, hu⟩ := hl.samplers
  have := hu.neBot
  obtain ⟨s, hc, hs⟩ := (hu.card.and (hu.fitW hw)).exists
  rw [h.formula hl hw hs]
  unfold spanD
  refine charge (s.card_parts hc) (h.lift_eval s hw) cap _ _
    (fun j z => w (s.nodes e p j) * ∏ v, s.modes e p j v (z v,t v))
    (fun z => hs _) (max l.widths.x l.widths.b) ?_ ?_ ?_
  · exact ((s.lift_nodes e (.const _) (.fst .id)).post hw.lift).mul
      (lifts_prod _ fun v => s.lift_modes e v (.const _) (.fst .id)
        (.pair (LiftsOn.id.snd.apply v) (.const _)))
  · intro j z hz hm
    refine Arc.mul (.const _) (arc_prod _ fun v => ?_)
    exact (s.fits e p j v).hol_y _ (y v) (hz.apply v)
      (fun _ hr => mem_disc.mpr ((mem_disc.mp (hm hr)).apply v))
  · intro j
    simp only [dirs_cmul, cap.cmul, ← mul_sub]
    refine (pw.apply _).mul ?_
    have v := cmp _ (s.fits e p j) (s.price_modes e p j)
    simp only [← spanD_sep] at v
    exact v

variable {v : Type} {k' : Kind} (t : Tail d k' v) (z : Stamp d k' v)
    (e' : d.Edge k') (o : d.Part → Fin 2)

theorem compare_payW (h : SoundW l p e a) (hl : Setup l fee)
    (hw : Fit (l.W e) p w) (pw : Price q w)
    (μ ν : Fin 4) (x : XT)
    (cmp : ∀ f, Fits l p e f → Price 0 f →
      Price gain (a f - t.payW z x.1 e' o μ ν (fun r =>
        ∏ j, partsD (fun y => f j (y,x.2)) (z.hit e' x.1 j) (r j)))) :
    Price (q + gain - fee * d.order) (extW l p e a w -
      t.paySpan z e' o (fun y => w (fun j => (y j,x.2))) μ ν x.1) :=
  compare_span h hl hw pw (t.payW_cap ..) (fun _ => x.2) _ cmp

theorem compare_mendW (h : SoundW l p e a) (hl : Setup l fee)
    (hw : Fit (l.W e) p w) (pw : Price q w)
    (i : d.Part) (b : Fin 2) (m : XT × YT)
    (cmp : ∀ f, Fits l p e f → Price 0 f →
      Price gain (a f - t.mendW z m.1.1 e' o i b (fun r =>
        ∏ j : {j // j ≠ i}, partsD (fun y => f j (y,m.1.2)) (z.hit e' m.1.1 j) (r j)) *
          f i m.2)) :
    Price (q + gain - fee * d.order) (extW l p e a w -
      t.mendSpan z e' o
        (fun y => w (fun j => (y j, if j = i then m.2.2 else m.1.2)))
        i b (m.1.1,m.2.1)) := by
  have cap := t.mendW_cap z m.1.1 e' o i b
  refine compare_span h hl hw pw (cap.along (skip i)) _ _ ?_
  intro f hf pf
  have h0 := cmp f hf pf
  rw [mul_comm _ (f i m.2), ← cap.cmul] at h0
  convert h0 using 3
  funext r
  dsimp only
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [partsD, skip, dirs]
  rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (by simp)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [j.2, skip]

end W

section K
variable {i : d.Leg k} {a : KernelK} {g : XT × YT → KC}

theorem compare_debt (h : SoundK l p i a) (hl : Setup l fee)
    (hg : Fit (l.M i) p g) (pg : Price q g)
    {b : ((List (Fin 3) × List (Fin 2)) → KC) → KC} (cap : Endcap b)
    (x : XT) (y : YT)
    (cmp : ∀ f u, Fit (l.Y i) p f → Fit l.X p u → Price 0 f → Price 0 u →
      Price gain (a f u - b (fun r =>
        partsD (fun z => u (z,x.2)) x.1 r.1 * partsD (fun z => f (z,y.2)) y.1 r.2))) :
    Price (q + gain - fee)
      (extK l p i a g - b (debtD (fun m => g ((m.1,x.2),(m.2,y.2))) (x.1,y.1))) := by
  obtain ⟨u, hu⟩ := hl.samplers
  have := hu.neBot
  obtain ⟨s, hc, hs⟩ := (hu.card.and (hu.fitK hg)).exists
  rw [h.formula hl hg hs]
  unfold debtD
  refine charge hc (h.lift_eval s hg) cap _ _
    (fun j z => s.mode i p j (z.2,y.2) * g ((z.1,x.2), s.node i p j))
    (fun z => hs _ _) (max l.widths.x l.widths.b) ?_ ?_ ?_
  · exact (s.lift_val i (.const _) (.fst .id) (.pair (.snd (.snd .id)) (.const y.2))).mul
      ((LiftsOn.pair (.pair (.fst (.snd .id)) (.const x.2))
        (s.lift_at i (.const _) (.fst .id))).post hg.lift)
  · intro j z hz hm
    exact ((s.fit i p j).hol_y _ y.1 hz.snd
      (fun _ hr => mem_disc.mpr (mem_disc.mp (hm hr)).snd)).mul
        ((hg.slice _).hol_x _ x.1 hz.fst (fun _ hr => mem_disc.mpr (mem_disc.mp (hm hr)).fst))
  · intro j
    simp only [← debtD.eq_def, debtD_sep
      (fun z => g ((z,x.2),s.node i p j)) (fun z => s.mode i p j (z,y.2))]
    refine (h.right (s.fit i p j)).normalize _ ?_
      (fun u hu => cmp _ u (s.fit _ _ _) hu (s.price _ _ _))
      (hg.slice _) (fun _ => pg.apply _)
    intro c u
    simp only [Pi.smul_apply, smul_eq_mul, partsD_cmul, mul_assoc, cap.cmul]

variable {v : Type} {k' : Kind} (t : Tail d k' v) (z : Stamp d k' v)
    (i' : d.Leg k') (α β : Fin 2)

theorem compare_payK (h : SoundK l p i a) (hl : Setup l fee)
    (hg : Fit (l.M i) p g) (pg : Price q g)
    (μ ν : Fin 4) (x : XT)
    (cmp : ∀ f u, Fit (l.Y i) p f → Fit l.X p u → Price 0 f → Price 0 u →
      Price gain (a f u - t.payK z x.1 i' α β μ ν (fun r =>
        partsD (fun s => u (s,x.2)) x.1 r.1 *
          partsD (fun y => f (y,x.2)) (z.intercept i' x.1) r.2))) :
    Price (q + gain - fee) (extK l p i a g -
      t.payDebt z i' α β (fun m => g ((m.1,x.2),(m.2,x.2))) μ ν x.1) :=
  compare_debt h hl hg pg (t.payK_cap ..) x (z.intercept i' x.1,x.2) cmp

theorem compare_mendK (h : SoundK l p i a) (hl : Setup l fee)
    (hg : Fit (l.M i) p g) (pg : Price q g)
    (c : Fin 2) (m : XT × YT)
    (cmp : ∀ f u, Fit (l.Y i) p f → Fit l.X p u → Price 0 f → Price 0 u →
      Price gain (a f u - t.mendK z m.1.1 i' α β c
        (partsD (fun s => u (s,m.1.2)) m.1.1) * f m.2)) :
    Price (q + gain - fee) (extK l p i a g -
      t.mendDebt z i' α β
        (fun s => g ((s.1,m.1.2),(s.2,m.2.2))) c (m.1.1,m.2.1)) := by
  have cap := t.mendK_cap z m.1.1 i' α β c
  refine compare_debt h hl hg pg (cap.along (·,[])) m.1 m.2 ?_
  intro f u hf hu pf pu
  have h0 := cmp f u hf hu pf pu
  rw [mul_comm _ (f m.2), ← cap.cmul] at h0
  convert h0 using 3
  funext r
  exact mul_comm ..

end K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Tensor
