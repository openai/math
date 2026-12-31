module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take

open scoped Names

open_stabilization_methods

/-!
# Budgeted evolution

Bookkeeping interface to the slab estimates, for takes in a given budget.
`Take.Affordable`: affordable drive.
`Take.Funded`: budgeted solution on a standard time interval.

See `Take.Priced.fund`, `Take.Priced.perform`, `.ivp` for evolution; these
use just the abstract seam, not the concrete semantics of plays.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf}

def Affordable (b : Budget) (τ : Hy (Take θ)) (T : Set ℝ) (j : ℝ) (d : Hy Drive) : Prop :=
  ∃ R : ℝ, 0 < R ∧ d ≲g[b, τ.vol j T R] 1

/-- A solution, with its estimates. Usually we apply
this with a valid level and on a nondegenerate slab. -/
structure Funded [Tracks] (b : Budget) (τ : Hy (Take θ)) (fb : Bool) (T : Set ℝ) (j : ℝ)
    (s : Hy (Song θ)) : Prop where
  starts : Ev (τ.StageOn fb T)
  flow : Ev (τ.FlowOn fb T s)
  cost : Affordable b τ T j s.drive
  body : s.body ≲g[b, Body.volume θ T] 1
  slice (t : Hy ℝ) (ht : Ev (t ∈ T)) : τ.slice t s ≲g[b, stGauge θ j] 1

variable {b : Budget} {τ : Hy (Take θ)} {T U : Set ℝ} {j k P : ℝ} {h : ℕ}
variable {fb : Bool}
variable {d d' : Hy Drive}

lemma vol_evValid {R : ℝ} : EvValid (τ.vol j T R) := Ev.of_forall vol_valid

lemma bigger_vol {R S : ℝ} {r : Hy ℝ}
    (h : d ≲g[b, τ.vol j T R] r) (hr : 0 < R) (hs : R ≤ S) :
    d ≲g[b, τ.vol j T S] r :=
  h.map (.of_forall fun _ e => volume_mono e hr hs le_rfl)

namespace Affordable

lemma zero : Affordable b τ T j 0 :=
  ⟨1, zero_lt_one, vol_evValid.zero⟩

lemma add (h : Affordable b τ T j d) (g : Affordable b τ T j d') :
    Affordable b τ T j (d + d') :=
  let ⟨R, r, h⟩ := h
  let ⟨S, s, g⟩ := g
  ⟨_, r.trans_le (le_max_left R S),
    vol_evValid.add (bigger_vol h r (le_max_left ..)) (bigger_vol g s (le_max_right ..))⟩

lemma neg (h : Affordable b τ T j d) : Affordable b τ T j (-d) :=
  let ⟨_, r, h⟩ := h; ⟨_, r, vol_evValid.neg h⟩

lemma sub (h : Affordable b τ T j d) (g : Affordable b τ T j d') :
    Affordable b τ T j (d - d') := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma smul (h : Affordable b τ T j d) {c : Hy ℝ} (hc : c ≲[b] 1) :
    Affordable b τ T j (c • d) :=
  let ⟨_, r, h⟩ := h
  ⟨_, r, by simpa only [one_mul] using vol_evValid.smul hc h⟩

lemma congr (h : Affordable b τ T j d) (e : Ev (d = d')) : Affordable b τ T j d' :=
  let ⟨_, r, h⟩ := h; ⟨_, r, h.congr e⟩

lemma down (h : Affordable b τ T j d) (le : k ≤ j) : Affordable b τ T k d :=
  let ⟨_, r, h⟩ := h
  ⟨_, r, h.map (.of_forall fun _ e => volume_down e le)⟩

lemma restrict (h : Affordable b τ T j d) (hu : U ⊆ T) : Affordable b τ U j d :=
  let ⟨_, r, h⟩ := h
  ⟨_, r, h.map (.of_forall fun _ e => volume_restrict e hu)⟩

lemma spool (h : Affordable b τ T j d) : Ev (τ.Spool d.tape) :=
  let ⟨_, r, h⟩ := h
  h.mem.mono fun ⟨_, h⟩ => .of_ball r h

lemma force (h : Affordable b τ T j d) : d.force ≲g[b, DrumForce θ j T] 1 :=
  let ⟨_, _, h⟩ := h; h.map (.of_forall fun _ e => e.1)

lemma accel {f : Hy (Ground (Ten ℝ))} (hf : f ≲g[b, DrumForce θ j T] 1) :
    Affordable b τ T j (Drive.accel f) :=
  ⟨_, zero_lt_one, hf.map (.of_forall fun _ => volume_accel)⟩

end Affordable

variable [Tracks] {s s' : Hy (Song θ)} {a z : ℝ} {x : Hy (State θ)}

namespace Priced

lemma estimate [StateAPI] {B : Hy ℝ → Hy ℝ → Prop} [GRel B b] (v : Priced b P τ h)
    (haz : a < z) (ha : Ev (τ.Start fb a)) (hj : θ.Level h j)
    (hs : Ev (τ.FlowOn fb (Icc a z) s)) {R : ℝ} (hr : 0 < R) {m : Hy ℝ}
    (hd : GBound B (τ.vol j (Icc a z) R) s.drive m)
    (hx : GBound B (stGauge θ j) (τ.slice a s) m) :
    GBound B (Body.volume θ (Icc a z)) s.body m ∧
    ∀ t : Hy ℝ, Ev (t ∈ Icc a z) → GBound B (stGauge θ j) (τ.slice t s) m := by
  obtain ⟨M, hm, desk⟩ := v.desk haz ha hj hr
  obtain ⟨c, hd, hc⟩ := hd
  obtain ⟨u, hx, hu⟩ := hx
  have big : B (M * (c + u)) m := by
    simpa only [one_mul] using GRel.mul_right hm (GRel.add hc hu)
  have both := (desk.and ((hs.and hd).and hx)).mono fun ⟨p, ⟨hs, hd⟩, hx⟩ =>
    p.bound hs (vol_valid.mono hd (le_add_of_nonneg_right (st_valid.nonneg hx)))
      (st_valid.mono hx (le_add_of_nonneg_left (vol_valid.nonneg hd)))
  exact ⟨⟨_, both.mono And.left, big⟩, fun _ ht =>
    ⟨_, (both.and ht).mono (fun ⟨h, t⟩ => h.2 _ t), big⟩⟩

variable [StateAPI] (v : Priced b P τ h)
include v

lemma fund (haz : a < z) (ha : Ev (τ.Start fb a)) (hj : θ.Level h j)
    (hs : Ev (τ.FlowOn fb (Icc a z) s))
    (hd : Affordable b τ (Icc a z) j s.drive)
    (hx : τ.slice a s ≲g[b, stGauge θ j] 1) :
    Funded b τ fb (Icc a z) j s := by
  obtain ⟨_, r, hd'⟩ := hd
  obtain ⟨f, g⟩ := v.estimate haz ha hj hs r hd' hx
  exact ⟨ha.mono (fun h => h.stage), hs, ⟨_, r, hd'⟩, f, g⟩

lemma perform (haz : a < z) (ha : Ev (τ.Start fb a)) (hj : θ.Level h j)
    (hd : Affordable b τ (Icc a z) j d)
    (hx : x ≲g[b, stGauge θ j] 1) :
    let s : Hy (Song θ) := τ.perform fb a z (x, d)
    Funded b τ fb (Icc a z) j s ∧ Ev (s.drive = d) ∧ Ev (τ.slice a s = x) := by
  intro s
  obtain ⟨_, r, hd⟩ := hd
  have done : Ev (τ.FlowOn fb (Icc a z) s ∧ s.drive = d ∧ τ.slice a s = x) := by
    filter_upwards [v.venue, ha, hd.mem, hx.mem] with i e h
    exact e.perform_spec haz h hj r
  obtain ⟨hs, hx'⟩ := ev_and.mp done
  obtain ⟨hd', hx'⟩ := ev_and.mp hx'
  exact ⟨v.fund haz ha hj hs ⟨_, r, hd.congr (hd'.mono Eq.symm)⟩
    (hx.congr (hx'.mono Eq.symm)), hd', hx'⟩

lemma ivp (haz : a < z) (ha : Ev (τ.Start fb a)) (hj : θ.Level h j)
    (hd : Affordable b τ (Icc a z) j d)
    (hx : x ≲g[b, stGauge θ j] 1) :
    ∃ s : Hy (Song θ), Funded b τ fb (Icc a z) j s ∧
      Ev (s.drive = d) ∧ Ev (τ.slice a s = x) :=
  ⟨_, v.perform haz ha hj hd hx⟩

lemma homog (haz : a < z) (ha : Ev (τ.Start fb a)) (hj : θ.Level h j)
    (hx : x ≲g[b, stGauge θ j] 1) :
    ∃ s : Hy (Song θ), Funded b τ fb (Icc a z) j s ∧
      Ev (s.drive = 0) ∧ Ev (τ.slice a s = x) :=
  v.ivp haz ha hj .zero hx

end Priced

namespace Funded

lemma slice_std (f : Funded b τ fb T j s) {t : ℝ} (ht : t ∈ T) :
    τ.slice t s ≲g[b, stGauge θ j] 1 :=
  f.slice _ (.of_forall ht)

lemma spool (f : Funded b τ fb T j s) : Ev (τ.Spool s.tape) := f.cost.spool

lemma restrict (f : Funded b τ fb T j s) (v : Ev (τ.Venue h))
    (hu : U ⊆ T) (start : Ev (τ.StageOn fb U)) : Funded b τ fb U j s where
  starts := start
  flow := by
    filter_upwards [f.flow, v, f.starts, start] with i hs v a b using v.restrict hs hu a b
  cost := f.cost.restrict hu
  body := f.body.map (.of_forall fun _ e => Body.volume_restrict e hu)
  slice t ht := f.slice t (ht.mono (fun e => hu e))

section
variable [StateAPI]

lemma down (f : Funded b τ fb T j s) (le : k ≤ j) : Funded b τ fb T k s :=
  ⟨f.starts, f.flow, f.cost.down le, f.body, fun t ht =>
    (f.slice t ht).map (.of_forall fun _ e => st_down e le)⟩

lemma add (f : Funded b τ fb T j s) (g : Funded b τ fb T j s') :
    Funded b τ fb T j (s + s') where
  starts := f.starts
  flow := by
    filter_upwards [f.flow, g.flow] with i a b using (τ.flowSpace fb T).add_mem a b
  cost := by simpa only [map_add] using f.cost.add g.cost
  body := by simpa only [map_add] using Body.volume_valid.evValid.add f.body g.body
  slice t ht := by simpa only [map_add] using st_valid.evValid.add (f.slice t ht) (g.slice t ht)

lemma smul (f : Funded b τ fb T j s) {c : Hy ℝ} (hc : c ≲[b] 1) :
    Funded b τ fb T j (c • s) where
  starts := f.starts
  flow := by
    filter_upwards [f.flow] with i a using (τ.flowSpace fb T).smul_mem c a
  cost := by simpa only [map_smul] using f.cost.smul hc
  body := by simpa only [map_smul, mul_one] using Body.volume_valid.evValid.smul hc f.body
  slice t ht := by simpa only [map_smul, mul_one] using st_valid.evValid.smul hc (f.slice t ht)

lemma sub (f : Funded b τ fb T j s) (g : Funded b τ fb T j s') :
    Funded b τ fb T j (s - s') := by
  simpa only [neg_one_smul, sub_eq_add_neg] using f.add (g.smul (.const (-1)))

end

lemma iso (f : Funded b τ fb T j s) :
    s.u ≲g[b, Ground.Iso (θ.S * 97 / 100) T] 1 :=
  f.body.map (.of_forall fun _ e => e.1)

lemma slots (f : Funded b τ fb T j s) :
    s.slots ≲g[b, Gauge.ofNorm.cube (θ.S * 96 / 100) T] 1 :=
  f.body.map (.of_forall fun _ e => e.2)

variable [Cusp.Engine] [LawAPI]

lemma tune (f : Funded b τ fb T j s) (ht : Ev τ.Basic) : Ev (τ.TuneOn fb T s) := by
  filter_upwards [f.flow, ht, f.starts] with i a h t using a.tune h t

lemma slice_pair (f : Funded b τ fb T j s) (ht : Ev τ.Basic) :
    Ev (∀ t ∈ T, (τ.slice t s).pair = (τ.drem s).pair t) := by
  filter_upwards [f.tune ht, ht, f.spool] with i a h z t using a.slice_pair h z

lemma wave [StateAPI] (f : Funded b τ fb T j s) (ht : Ev τ.Basic) (hw : Ground.Span T) :
    τ.drem s ≲g[b, Ground.Wave j T] 1 := by
  obtain ⟨c, m, _, hc⟩ := st_valid.evValid.uniform_const (· ∈ T)
    (fun t => τ.slice t s) 1 f.slice
  refine ⟨c, ?_, m⟩
  filter_upwards [f.tune ht, ht, f.spool, hc] with i a h z w
  exact ((a.slices_iff h z hw).mp w).1

end Funded

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take
