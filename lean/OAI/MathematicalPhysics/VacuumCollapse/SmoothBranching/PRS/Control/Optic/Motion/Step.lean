module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Portrait
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.LayerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.PrismEval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismVision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSafe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Play
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Processor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Motion.Action
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.LayersClean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.PRSControlTables

/-!
# Advancing the exterior histories

This is the assembly of the exterior contract `Optic.API`, using
`PortrayAPI` for the localized game play, `LayerAPI` for the
coefficients, `Rim.ProcessorAPI` for the gauge invariant, `Light.API`
for the leading amplitude, and some infrastructure (banking chamber
equations, aperture geometry, shift evaluations).

The step:

* a stage entrance, meeting the invariant (`Entry`);
* `Pay`: good increment at one log node. Shift size, border, and
  source action as in `Motion.Action`;
* if we pay at enough log nodes, the full increment by interpolation
  will have shift size, retain the border, and achieve new source accuracy
  (`Entry.advance`). Supply also the gauge invariant and we can advance
  to the next stage;
* `Entry.step`: Tickets at enough nodes suffice for all this;
* `plan`: strategy for one stage with degree request;
* `player`: plugging in the localized solver at each log value, we
  have a strategy achieving all the requirements of the laser game.

Initialization, grid law (also uses `Motion.Action`), rates.
Some lower-level working hypotheses `Eye`, `Launch`, `Lit` are
dispatched at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Motion

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK
open Games

variable {w : Theater} {r : Ask} {d : Hy Gain}
variable {Γ : Hy WaveFn} {bg : Hist Film} {u δ : Hist (Duo Film)} {n : ℕ}

/-! ## Low-level working hypotheses -/

/-- Linking to the ordinary pointwise calculations and evaluation. -/
structure Eye (w : Theater) : Prop where
  pan : Ev (Pan w.site)
  clear {r : Ask} {n : ℕ} {x : Hy (Duo Film)} :
    Row w r n x → Ev (∀ i, Clear w.site (x i))
  tone {r : Ask} {n : ℕ} {v : Hy (Duo WaveFn)} :
    Wave w r n v → Ev (∀ i, Tone w.site (v i))
  glass {r : Ask} {n : ℕ} {u : Hist (Duo Film)} :
    Shift w r n u → Ev (∀ b i, Clear w.site (u b i))
  eval {r : Ask} {n : ℕ} {u : Hist (Duo Film)} :
    Shift w r n u → ShiftFilm w r n (u w.scale.a)

lemma Eye.stock (hw : Eye w) (hu : Shift w r 1 u) (hg : Shift w .run 1 (twice bg)) :
    Ev (Stock w.site bg u) := by
  filter_upwards [depth hu, depth hg, hw.glass hu, hw.glass hg] with _ h g c b
  exact ⟨h, c, g.apply false, fun a => b a false⟩

lemma Eye.film (hw : Eye w) (hu : Form w r Γ bg u) :
    Ev (Stock w.site bg u) :=
  hw.stock hu.u_shift hu.back_shift

lemma pin_linear (hp : r.pin) : r.linear := by
  cases r
  · contradiction
  · rfl

lemma kind_pin : r.kind = .pin ↔ r.pin := by
  cases r <;> simp [Ask.kind, Ask.pin, Ask.cue]

variable {s : Stage}

structure Entry (w : Theater) (r : Ask) (d : Hy Gain) (n : ℕ) (s : Stage)
    (bg : Hist Film) (u : Hist (Duo Film)) : Prop where
  eye : Eye w
  proper : Proper w r d
  low : 2 ≤ n
  lin : r.linear → 4 ≤ n
  ready : Ready w r d n s bg u

def order (r : Ask) (n : ℕ) : ℕ := if r.pin then n-1 else n

lemma order_le (r : Ask) (n : ℕ) : order r n ≤ n := by
  unfold order
  split <;> omega

def height (n : ℕ) (s : Stage) := earlyEnd (s.nextRow n) s.next

lemma mean_next (n : ℕ) (s : Stage) : meanEnd (s.nextRow n) s.next = n+1 := by cases s <;> rfl

lemma height_le (hn : 2 ≤ n) (s : Stage) : height n s ≤ n+1 := by
  unfold height earlyEnd
  split
  · omega
  · cases s
    · exact n.le_succ
    · exact le_rfl
    · exact le_rfl

namespace Entry

variable (h : Entry w r d n s bg u)
include h

lemma pos : 1 ≤ n := le_trans (by decide) h.low

lemma facts [LayerAPI] : LayerFacts w r bg u :=
  LayerAPI.facts h.proper h.ready.form

lemma moves [Rim.ProcessorAPI] (hp : ¬r.pin) : Rim.Moves w r bg u :=
  Rim.ProcessorAPI.moves h.proper hp h.ready.form

lemma stock : Ev (Stock w.site bg u) := h.eye.film h.ready.form

lemma exact : Ev (Exact (head w r) (meanEnd n s) (earlyEnd n s) bg u) :=
  accuracy.mp h.ready.accuracy

lemma base : Ev (Exact (head w r) n n bg u) := by
  have hm : n ≤ meanEnd n s := by cases s <;> simp [meanEnd]
  have hw : n ≤ earlyEnd n s := by
    unfold earlyEnd
    split
    · omega
    · cases s <;> simp [waveEnd]
  exact h.exact.mono fun e => e.weaken hm hw

lemma add (hδ : Shift w r (order r n) δ) :
    Form w r (w.site.lantern d) bg (u+δ) := by
  have f := h.ready.form
  refine ⟨f.amplitude, ?_, f.absent, f.back, ?_⟩
  · intro hl
    have hle : 2 ≤ order r n := by rw [order, ite_eq_right (mt pin_linear hl)]; exact h.low
    refine ((f.start hl).add (hδ.weaken hle)).congr (Ev.of_forall ?_)
    intro
    exact sub_add_eq_add_sub u _ δ
  · intro hl
    apply (f.active hl).add
    apply hδ.weaken
    have := h.lin hl
    unfold order
    split <;> omega

end Entry

/-! ## Border -/

/-- What multiplier this increment is responsible for (when pinned).
At row 4, stage A, we introduce the border target; later increments
should preserve it. -/
def fee (n : ℕ) (s : Stage) (b : ℝ) : ℝ :=
  if meanEnd n s = 4 then b^4 else 0

/-- At early stages we need exact control in the pure border case. -/
structure Cash (L : Fabric →ₗ[ℝ] ℝ) (z e : ℂ) (active early : Prop)
    (c : ℝ) (x : Duo Film) : Prop where
  listen (i : Bool) : L (x i).g = c * (Replay.probe i * z).re
  inactive : ¬active → knob x = 0
  pure : early → knob x = c • e

namespace Cash

variable {L : Fabric →ₗ[ℝ] ℝ} {z e : ℂ} {active early : Prop} {c : ℝ} {x : Duo Film}

lemma blank (hx : ∀ i, (x i).g = 0) (hk : knob x = 0) : Cash L z e active early 0 x :=
  ⟨fun i => by rw [hx, map_zero, zero_mul], fun _ => hk, fun _ => by rw [hk, zero_smul]⟩

lemma pmix {k : ℕ} {x : Fin (k+1) → Duo Film} (hx : ∀ j, Cash L z e active early c (x j))
    (t : ℝ) : Cash L z e active early c (pmix x t) where
  listen i := by simp only [pmix_apply, map_pmix, (hx _).listen, pmix_const]
  inactive h := by simp only [map_pmix, (hx _).inactive h, pmix_const]
  pure h := by simp only [map_pmix, (hx _).pure h, pmix_const]

lemma wave (n : ℕ) (v : Duo WaveFn) (b : ℝ) :
    Cash L z e active early 0 (raise n (spin v) b) := by
  apply blank
  · intro i
    rw [raise, Pi.smul_apply, map_smul]
    exact smul_zero _
  · rw [raise, map_smul]
    exact smul_zero _

lemma pin (hm : ∀ i, L (x i).g = (Replay.probe i * (if n = 4 then z else 0)).re)
    (hi : ¬active → knob x = 0)
    (hp : early → n = 4 ∧ knob x = e)
    (v : Duo WaveFn) (b : ℝ) :
    Cash L z e active early (fee n .a b) (raise n x b + raise (n-1) (spin v) b) := by
  have wg (i : Bool) : (spin v i).g = 0 := rfl
  have wk : knob (spin v) = 0 := rfl
  constructor
  · intro i
    rw [raise, raise, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, map_add, map_smul, map_smul,
      wg, smul_zero, add_zero, map_smul, hm, fee, meanEnd]
    split
    · subst n; rfl
    · rw [mul_zero, Complex.zero_re, smul_zero, zero_mul]
  · intro ha
    rw [raise, raise, map_add, map_smul, map_smul, hi ha, wk, smul_zero, smul_zero, add_zero]
  · intro ha
    rw [raise, raise, map_add, map_smul, map_smul, wk, (hp ha).2, (hp ha).1, fee, meanEnd,
      ite_eq_left rfl, smul_zero, add_zero]

end Cash

def Badge (w : Theater) (r : Ask) (n : ℕ) (s : Stage) (δ : Hist (Duo Film)) : Prop :=
  ∀ j : Job, r = .reply j → j.pin →
    Ev (Cash (w.site.listen j.side j.band) j.goal j.defect j.band.active (n ≤ 5 ∧ j.Special)
      (fee n s w.scale.a) (δ w.scale.a))

namespace Badge

lemma congr {δ' : Hist (Duo Film)} (h : Badge w r n s δ) (e : Ev (δ = δ')) : Badge w r n s δ' := by
  intro j hj hp
  filter_upwards [h j hj hp, e] with _ h e using e ▸ h

lemma mix {k : ℕ} {x : Fin (k+1) → Hist (Duo Film)}
    (hx : ∀ i, Badge w r n s (x i)) : Badge w r n s (logmix fun i => x i) := by
  intro j hj hp
  filter_upwards [Filter.eventually_all.mpr fun i => hx i j hj hp] with _ h using Cash.pmix h _

lemma free (hp : ¬r.pin) : Badge w r n s δ := by
  rintro j rfl h
  exact (hp h).elim

end Badge

private lemma bill {j : Job} {v : Hy (Duo Film)}
    (he : Ev (Cash (w.site.listen j.side j.band) j.goal j.defect j.band.active j.Special
      (w.scale.a^4) v)) :
    Border w j v where
  listen := he.mono fun h => h.listen
  inactive := he.mono fun h => h.inactive
  special hs := by
    refine (Budget.Bound.of_le (Ev.of_forall (norm_nonneg _)) ?_).trans .zero
    filter_upwards [he] with _ h
    rw [h.pure hs, sub_self, norm_zero]

/-- After stage A of row 4 we maintain the border. After row 5 we can
forget pure cash and just use the size estimate in that slot. -/
lemma Entry.border (h : Entry w r d n s bg u) (hδ : Shift w r (order r n) δ)
    (hb : Badge w r n s δ) (j : Job) (hj : r = .reply j) (hp : j.pin) :
    Border w j (u w.scale.a + δ w.scale.a) := by
  subst r
  have hn := h.lin rfl
  have hd := hb j rfl hp
  by_cases he : meanEnd n s = 4
  · obtain ⟨rfl, rfl⟩ : n = 4 ∧ s = .a := by
      cases s <;> simp only [meanEnd] at he
      · exact ⟨he, rfl⟩
      · omega
      · omega
    apply bill
    filter_upwards [hd, h.ready.four rfl rfl rfl] with _ hc hu
    rw [hu, Pi.zero_apply, zero_add]
    simpa only [fee, ite_eq_left he, show 4 ≤ 5 by decide, true_and] using hc
  have hn' : 5 ≤ meanEnd n s := by cases s <;> simp only [meanEnd] at he ⊢ <;> omega
  have hu := h.ready.border j rfl hp hn'
  simp only [fee, ite_eq_right he] at hd
  constructor
  · filter_upwards [hu.listen, hd] with _ hu hd i
    rw [Pi.add_apply, map_add, map_add, hu, hd.listen, zero_mul, add_zero]
  · filter_upwards [hu.inactive, hd] with _ hu hd hi
    rw [map_add, hu hi, hd.inactive hi, add_zero]
  · intro hs
    have hk : ‖knob (δ w.scale.a)‖ ≲[w.scale.sub] w.scale.a^5 := by
      by_cases h5 : n ≤ 5
      · refine (Budget.Bound.of_le (Ev.of_forall (norm_nonneg _)) ?_).trans .zero
        filter_upwards [hd] with _ hc
        rw [hc.pure ⟨h5, hs⟩, zero_smul, norm_zero]
      exact (h.eye.eval hδ).slow.q.trans
        (Rim.pow_bound _ (by unfold evenUp order; split <;> omega))
    refine (Budget.Bound.of_le (Ev.of_forall (norm_nonneg _)) ?_).trans ((hu.special hs).add hk)
    apply Ev.of_forall
    intro
    rw [map_add, add_sub_right_comm]
    exact norm_add_le _ _

/-! ## Aggregation criterion -/

abbrev Nodes (k : ℕ) := Fin (k+1)

/-- Data to be checked for each log node. -/
structure Pay [Bank.API] (w : Theater) (r : Ask) (n : ℕ) (s : Stage)
    (bg : Hist Film) (S : Hy (Duo View)) (δ : Hist (Duo Film)) : Prop where
  shift : Shift w r (order r n) δ
  action : Ev (Action (head w r) bg n (height n s) S δ)
  badge : Badge w r n s δ

/-- Goal after aggregating. -/
def Unlock (w : Theater) (r : Ask) (d : Hy Gain) (n : ℕ) (s : Stage)
    (bg : Hist Film) (u δ : Hist (Duo Film)) : Prop :=
  Ready w r d (s.nextRow n) s.next bg (u + δ) ∧ Shift w r (order r n) δ

variable {S : Hy (Duo View)} {k : ℕ}

lemma Pay.congr [Bank.API] {δ' : Hist (Duo Film)}
    (h : Pay w r n s bg S δ) (e : Ev (δ = δ')) :
    Pay w r n s bg S δ' := by
  refine ⟨h.shift.congr e, ?_, h.badge.congr e⟩
  filter_upwards [h.action, e] with _ h e using e ▸ h

/-- Degree criterion: at this power recover both source and gauge
residuals as polynomials of log from the nodes. -/
structure Enough (w : Theater) (r : Ask) (n : ℕ) (bg : Hist Film) (u : Hist (Duo Film))
    (k : ℕ) : Prop where
  poly : Ev (P1 k (source w r n bg u))
  rim : ¬r.pin → Ev (Rim.degree w.site r.cue n bg u ≤ k)

lemma Entry.advance [Bank.API] (h : Entry w r d n s bg u)
    (hk : Enough w r n bg u k) {x : Nodes k → Hist (Duo Film)}
    (hx : ∀ j, Pay w r n s bg (source w r n bg u j.val) (x j))
    (e : Ev (δ = logmix fun j => x j))
    (hr : ¬r.pin → Rim.OK w r (n+1) (waveEnd (s.nextRow n) s.next) bg (u + δ)) :
    Unlock w r d n s bg u δ := by
  have e' := e.mono fun e => e.symm
  have hδ : Shift w r (order r n) δ :=
    (Shift.logmix (v := fun j => x j) (fun j => (hx j).shift)).congr e'
  have hb : Badge w r n s δ :=
    (Badge.mix (fun j => (hx j).badge)).congr e'
  have hf := h.add hδ
  refine ⟨⟨hf, ?_, ?_, ?_, by rwa [mean_next], fun j hj hp _ => h.border hδ hb j hj hp⟩, hδ⟩
  · intro he ha
    have : n+1 = 2 := by cases s <;> first | contradiction | exact he
    exact False.elim (by have := h.low; omega)
  · intro hl he ha
    have : n+1 = 4 := by cases s <;> first | contradiction | exact he
    exact False.elim (by have := h.lin hl; omega)
  · rw [accuracy, mean_next]
    filter_upwards [h.eye.pan, h.stock, h.eye.film hf, h.base, depth hδ, hk.poly,
      Filter.eventually_all.mpr fun j => (hx j).action, e]
      with _ hp hu hv ha hd hpoly hx e
    change Stock w.site bg (u + δ) at hv
    rw [e] at hv hd ⊢
    exact Motion.advance hp.toStudio h.pos (height_le h.low s) hu hv
      (fun hl => by rw [order, ite_eq_right (mt pin_linear hl)] at hd; exact hd) ha hpoly hx

/-! ## Paying -/

lemma focused {x : Hy (Duo Film)} (hn : Even n) (hx : FocusRow w r S x) :
    Row w r n x where
  toSlowRow := hx.slow
  v := Wave.zero.congr (by
    filter_upwards [hx.blank] with _ h using funext fun i => (h i).symm)
  odd ho := (Nat.not_odd_iff_even.mpr hn ho).elim
  two _ := hx.blank

lemma height_a (h2 : n ≠ 2) : height n .a = n :=
  ite_eq_right h2

namespace Entry

variable {ℓ : ℝ}

lemma free [Bank.API] (h : Entry w r d n .a bg u) (hn : Even n) (hp : ¬r.pin)
    {x : Hy (Duo Film)} (hx : OpenRow w r n bg u ℓ (source w r n bg u ℓ) x) :
    Pay w r n .a bg (source w r n bg u ℓ) (raise n x) := by
  have row := focused hn hx.toFocusRow
  refine ⟨row.raise.weaken (order_le r n), ?_, Badge.free hp⟩
  filter_upwards [h.eye.pan, h.stock, h.exact, h.eye.clear row, hx.blank, hx.phase,
    hx.slow.unpinned hp, hx.mean] with _ hs hu he hc hb hφ hq hm
  refine Action.free hs.toStudio hu.back hc hb hφ (fun hl => he.still ?_ ℓ)
    (Complex.ext (hq false) (hq true)) hm
  exact hl

lemma pin [Bank.API] (h : Entry w r d n .a bg u) (hn : Even n) (hp : r.pin)
    {x : Hy (Duo Film)} {v : Hy (Duo WaveFn)} (hx : PinRow w r d n S x v) :
    Pay w r n .a bg S (raise n x + raise (n-1) (spin v)) := by
  have hl := pin_linear hp
  have hn4 := h.lin hl
  have row := focused hn hx.toFocusRow
  have rwv := hx.wave.spin (by omega)
  refine ⟨(row.raise.weaken (order_le r n)).add ?_, ?_, ?_⟩
  · rw [order, ite_eq_left hp]
    exact rwv.raise
  · filter_upwards [h.eye.pan, h.stock, h.eye.clear row, hx.blank, hx.phase,
      h.eye.tone h.ready.form.amplitude, depth (h.ready.form.back hl),
      h.eye.tone hx.wave, hx.shift, hx.mean]
      with _ hs hu hc hb hφ ha hd hw he hm
    rw [height_a (by omega)]
    exact Action.pin (h := head w r) (a := x) (w := v) (Γ := w.site.lantern d)
      hs.toStudio hu.back hc hb hφ hl h.pos (ha false).ring (hd.apply false) hw he hm
  · intro j hj _
    have hq : Ev (n ≤ 5 ∧ j.Special → n = 4 ∧ knob x = j.defect) := by
      by_cases h5 : n ≤ 5 ∧ j.Special
      · have he : n = 4 := by obtain ⟨k, hk⟩ := hn; omega
        exact (hx.special j hj h5.2 he).mono fun e _ => ⟨he, e⟩
      · exact Ev.of_forall (by intros; contradiction)
    filter_upwards [hx.listen j hj, hx.inactive j hj, hq] with _ hm hi hq using
      Cash.pin hm hi hq v _

/-- Even for a single log node, the pressure part of a pinned ticket
can itself use log interpolation. But all samples are supposed to work,
so the interpolant will too, even as we vary log. -/
lemma pin_mix [Bank.API] (h : Entry w r d n .a bg u) (hn : Even n) (hp : r.pin)
    {x : Hy (Duo Film)} {v : Nodes k → Hy (Duo WaveFn)} (hv : ∀ j, PinRow w r d n S x (v j)) :
    Pay w r n .a bg S (raise n x + sweep (n-1) (fun j => spin (v j))) := by
  have pay j := h.pin hn hp (hv j)
  have e : Ev ((logmix fun j => raise n x + raise (n-1) (spin (v j))) =
      raise n x + sweep (n-1) (fun j => spin (v j))) := by
    apply Ev.of_forall
    intro
    funext b
    simp only [sweep, Pi.add_apply, logmix, pmix_add, pmix_const]
  refine ⟨(Shift.logmix (fun j => (pay j).shift)).congr e, ?_,
    (Badge.mix (fun j => (pay j).badge)).congr e⟩
  have he : height n .a = n := height_a (by have := h.lin (pin_linear hp); omega)
  filter_upwards [Filter.eventually_all.mpr fun j => (pay j).action] with _ ha
  rw [he] at ha ⊢
  exact Action.sweep ha

lemma wave_badge (h : Entry w r d n s bg u) (he : meanEnd n s = n+1)
    (v : Hy (Duo WaveFn)) : Badge w r n s (raise n (spin v)) := by
  rintro j rfl _
  have hn := h.lin rfl
  simp only [fee, ite_eq_right (show meanEnd n s ≠ 4 by omega)]
  exact Ev.of_forall (by intro; exact Cash.wave ..)

lemma drive [Bank.API] (h : Entry w r d n .b bg u) (hn : n ≠ 2)
    {v : Hy (Duo WaveFn)} (hv : DriveRow w r n bg u ℓ (source w r n bg u ℓ) v) :
    Pay w r n .b bg (source w r n bg u ℓ) (raise n (spin v)) := by
  refine ⟨(hv.wave.spin hn).raise.weaken (order_le r n), ?_, h.wave_badge rfl v⟩
  filter_upwards [h.eye.pan, h.stock, h.exact, h.eye.tone hv.wave, hv.solve]
    with _ hs hu he hw hy using
      Action.drive hs.toStudio hu.back (he.dim (Nat.lt_succ_self _) ℓ) hw hy

lemma serve [Bank.API] (h : Entry w r d n .c bg u) (hn : n ≠ 2)
    {v : Hy (Duo WaveFn)} (hv : ServeRow w r n v) (ℓ : ℝ) :
    Pay w r n .c bg (source w r n bg u ℓ) (raise n (spin v)) := by
  refine ⟨(hv.wave.spin hn).raise.weaken (order_le r n), ?_, h.wave_badge rfl v⟩
  filter_upwards [h.eye.pan, h.stock, h.exact, h.eye.tone hv.wave, hv.solve]
    with _ hs hu he hw hy
  exact Action.serve hs.toStudio hu.back (he.dim (Nat.lt_succ_self _) ℓ)
    (he.still (by simp [earlyEnd, hn, waveEnd]) ℓ) hw hy

lemma zero_badge (he : meanEnd n s ≠ 4) : Badge w r n s 0 := by
  intro j _ _
  apply Ev.of_forall
  intro
  rw [fee, ite_eq_right he]
  exact Cash.blank (fun _ => Film.g.map_zero) knob.map_zero

lemma odd [Bank.API] [LayerAPI] (h : Entry w r d n .a bg u) (hn : Odd n) (ℓ : ℝ) :
    Pay w r n .a bg (source w r n bg u ℓ) 0 := by
  have h2 : n ≠ 2 := by rintro rfl; contradiction
  have h4 : n ≠ 4 := by rintro rfl; contradiction
  refine ⟨.zero, ?_, zero_badge h4⟩
  filter_upwards [h.facts.odd hn] with _ he
  rw [height_a h2]
  exact Action.idle ⟨fun i x _ => congrFun (he ℓ i).1 x, fun i x _ => congrFun (he ℓ i).2 x⟩
    fun hl => (lt_irrefl _ hl).elim

lemma two [Bank.API] (h : Entry w r d 2 s bg u) (hm : meanEnd 2 s = 3) (ℓ : ℝ) :
    Pay w r 2 s bg (source w r 2 bg u ℓ) 0 := by
  refine ⟨.zero, ?_, zero_badge (by omega)⟩
  filter_upwards [h.exact] with _ he using
    Action.idle (he.dim (by omega) ℓ) fun _ => he.still (by simp [earlyEnd]) ℓ

end Entry

/-! ## Tickets suffice -/

def Step (w : Theater) (r : Ask) (d : Hy Gain) (n : ℕ) (s : Stage)
    (bg : Hist Film) (u : Hist (Duo Film)) (mode : Games.Mode) : Prop :=
  ∀ ⦃k : ℕ⦄, Enough w r n bg u k →
    ∀ x : Nodes k → Hist (Duo Film),
    (∀ j : Nodes k, Ticket w r d n bg u j.val (source w r n bg u j.val) mode (x j)) →
    ∀ δ : Hist (Duo Film), Ev (δ = logmix fun j => x j) → Unlock w r d n s bg u δ

lemma change_mix {x y : Nodes k → Hist (Duo Film)}
    (e : Ev (δ = logmix fun j => x j)) (h : ∀ j, Ev (x j = y j)) :
    Ev (δ = logmix fun j => y j) := by
  filter_upwards [e, Filter.eventually_all.mpr h] with _ e h
  exact e.trans (congrArg _ (funext h))

lemma rim_add {m : ℕ} {v : Hist (Duo Film)}
    (hr : Rim.OK w r n m bg (u + v)) (e : Ev (δ = v)) :
    Rim.OK w r n m bg (u + δ) :=
  hr.congr (Ev.of_forall rfl) (e.mono fun h => congrArg _ h.symm)

section
variable [Bank.API]

namespace Entry

lemma pin_step (h : Entry w r d n .a bg u) (hn : Even n) (hp : r.pin) :
    Step w r d n .a bg u .pin := by
  intro k hk x hx δ e
  refine h.advance hk (fun j => ?_) e (fun hn => (hn hp).elim)
  obtain ⟨a, m, v, hv, e⟩ := hx j
  exact (h.pin_mix hn hp hv).congr (e.mono fun he => he.symm)

lemma idle_step (h : Entry w r d n s bg u)
    (hp : ∀ ℓ : ℝ, Pay w r n s bg (source w r n bg u ℓ) 0)
    (hr : ¬r.pin → Rim.OK w r (n+1) (waveEnd (s.nextRow n) s.next) bg u) :
    Step w r d n s bg u .idle := by
  intro k hk x hx δ e
  have he := change_mix (y := fun _ => 0) e hx
  refine h.advance hk (fun _ => hp _) he fun hnp =>
    (hr hnp).congr (Ev.of_forall rfl) (he.mono fun e => ?_)
  have e0 : δ = 0 := e.trans (funext fun _ => pmix_const _ _)
  rw [e0, add_zero]

variable [Rim.ProcessorAPI]

lemma free_step (h : Entry w r d n .a bg u) (hn : Even n) (hp : ¬r.pin) :
    Step w r d n .a bg u .free := by
  intro k hk x hx δ e
  choose a ha he using hx
  have e' := change_mix e he
  exact h.advance hk (fun j => h.free hn hp (ha j)) e' fun _ =>
    rim_add ((h.moves hp).stepA h.low hn (h.ready.rim hp) (hk.rim hp)
      a (fun j => focused hn (ha j).toFocusRow) (fun j => (ha j).blank) (fun j => (ha j).rim)) e'

lemma drive_step (h : Entry w r d n .b bg u) (hn : n ≠ 2) :
    Step w r d n .b bg u .drive := by
  intro k hk x hx δ e
  have h3 : 3 ≤ n := by have := h.low; omega
  choose v hv he using hx
  have e' := change_mix e he
  exact h.advance hk (fun j => h.drive hn (hv j)) e' fun hp =>
    rim_add ((h.moves hp).stepB h3 (h.ready.rim hp) (hk.rim hp)
      v (fun j => (hv j).wave) (fun j => (hv j).rim hp)) e'

lemma serve_step (h : Entry w r d n .c bg u) (hn : n ≠ 2) :
    Step w r d n .c bg u .serve := by
  intro k hk x hx δ e
  have h3 : 3 ≤ n := by have := h.low; omega
  choose v hv he using hx
  have e' := change_mix e he
  exact h.advance hk (fun j => h.serve hn (hv j) _) e' fun hp =>
    rim_add ((h.moves hp).stepC h3 (h.ready.rim hp)
      v (fun j => (hv j).wave) (fun j => (hv j).brim)) e'

theorem step [LayerAPI] (h : Entry w r d n s bg u) :
    Step w r d n s bg u (Games.mode r.kind n s) := by
  cases s with
  | a =>
    rw [Games.mode]
    split
    · rename_i hn
      split
      · exact h.pin_step hn (kind_pin.mp ‹_›)
      · exact h.free_step hn (mt kind_pin.mpr ‹_›)
    · have hn := Nat.not_even_iff_odd.mp ‹_›
      exact h.idle_step (h.odd hn) fun hp => (h.moves hp).odd h.low hn (h.ready.rim hp)
  | b =>
    rw [Games.mode]
    split
    · subst n
      exact h.idle_step (h.two rfl) fun hp => (h.moves hp).two (h.ready.rim hp)
    · exact h.drive_step ‹_›
  | c =>
    rw [Games.mode]
    split
    · subst n
      exact h.idle_step (h.two rfl) h.ready.rim
    · exact h.serve_step ‹_›

end Entry

end

/-! ## Deterministic player and degree bound -/

/-- Allowable degrees of a step. -/
def choices (h : Head) (c : Cue) (n : ℕ) (bg : ℝ → Film) (u : ℝ → Duo Film) : Set ℕ :=
  {k | P1 k (h.source n bg u) ∧ (¬c.pin → Rim.degree h.site c n bg u ≤ k)}

/-- Our algorithm: use the solver with these sources and request
interpolation through at least the minimum degree. -/
def plan (act : Actor) (w : Settle) (h : Head) (c : Cue) (z : ℂ)
    (T : ℝ) (n : ℕ) (s : Stage) (bg : ℝ → Film) (u : ℝ → Duo Film) : EPlan UnitID Film where
  deg := sInf (choices h c n bg u)
  run t := act w c z T n s bg u t (h.source n bg u t)

private lemma bounded_nat {x : Hy ℕ} (hx : Ev (x ≤ k)) : ∃ j : ℕ, Ev (x = j) := by
  induction k with
  | zero => exact ⟨0, hx.mono fun h => Nat.eq_zero_of_le_zero h⟩
  | succ k ih =>
    by_cases he : Ev (x = k+1)
    · exact ⟨k+1, he⟩
    · apply ih
      filter_upwards [hx, ev_not.mpr he] with _ h hne
      exact Nat.lt_succ_iff.mp (lt_of_le_of_ne h hne)

lemma Entry.degree [LayerAPI] [Rim.ProcessorAPI] (h : Entry w r d n s bg u) :
    ∃ k : ℕ, Ev (sInf (choices (head w r) r.cue n bg u) = k) ∧
      ∀ j, k ≤ j → Enough w r n bg u j := by
  let c : Hy (Set ℕ) := choices (head w r) r.cue n bg u
  have : ∃ m : ℕ, Ev (m ∈ c) := by
    obtain ⟨m, hm⟩ := h.facts.poly n
    by_cases hp : r.pin
    · exact ⟨m, hm.mono fun ha => ⟨ha, fun hnp => (hnp hp).elim⟩⟩
    · obtain ⟨k, hk⟩ := (h.moves hp).degree_std n
      refine ⟨max m k, ?_⟩
      filter_upwards [hm, hk] with _ ha he
      exact ⟨ha.mono (le_max_left ..), fun _ => he.le.trans (le_max_right ..)⟩
  obtain ⟨m, hm⟩ := this
  obtain ⟨k, hk⟩ := bounded_nat (x := sInf c) (hm.mono fun ha => Nat.sInf_le ha)
  have he : Ev (k ∈ c) := by
    filter_upwards [hm, hk] with _ ha he
    rw [← he]
    exact Nat.sInf_mem ⟨m, ha⟩
  exact ⟨k, hk, fun _ hj =>
    ⟨he.mono fun ha => ha.1.mono hj, fun hp => he.mono fun ha => (ha.2 hp).trans hj⟩⟩

/-- This lets the solver pay the pure border condition above: with zero
input it can arrange a special output. At the step in question, both
history and force are still zero in the linearization. -/
lemma Entry.pure [Bank.API] (h : Entry w r d n s bg u)
    (hx : special r n) (ha : s = .a) :
    Ev (source w r n bg u = 0) := by
  cases r with
  | run => exact False.elim hx
  | reply j =>
    obtain ⟨⟨_, he⟩, hn⟩ := hx
    filter_upwards [h.eye.pan, h.stock, h.ready.four rfl hn ha, he] with _ hs hu hx hj
    change (head w (.reply j)).source n bg u = 0
    rw [hx] at hu ⊢
    exact unforced rfl hs.toStudio hu hj.1 n

/-- Play against the interior using this plan. -/
def PlaysFor (act : Actor) : Prop :=
  ∀ ⦃w : Theater⦄ ⦃r : Ask⦄ ⦃d : Hy Gain⦄ ⦃T : ℝ⦄ ⦃n : ℕ⦄ ⦃s : Stage⦄
    ⦃bg : Hist Film⦄ ⦃u : Hist (Duo Film)⦄, Entry w r d n s bg u → Games.Range Way.L T →
    ∀ unlock : Hist (Duo Film) → Prop,
    (∀ δ : Hist (Duo Film), Unlock w r d n s bg u δ → unlock δ) →
    EPlays (venue w r) w.site.eView T r.kind n s (force w r) (w.site.seed d)
      (special r n) (exchange w r n) bg u
      (plan act w.settle (head w r) r.cue r.z T n s bg u) unlock

private lemma seen_slot {H : Polar.Reef.Harbor} {T : ℝ}
    (view : Hy (Film →ₗ[ℝ] View)) (i : Bool)
    {x : Nodes k → Hist (Duo Film)} {g : Nodes k → Hist View}
    (e : Ev (δ = logmix fun j => x j))
    (h : ∀ j, Games.Seen H T (fun b => view (x j b i)) (g j)) :
    Games.Seen H T (fun b => view (δ b i)) (logmix fun j => g j) :=
  Games.Seen.trans
    (Games.Seen.of_ev (e.mono fun he b => congrArg (fun f => view (f b i)) he))
    (Games.Seen.map_logmix (r := x) (view.comp (LinearMap.proj i)) h)

theorem player [Bank.API] [Rim.ProcessorAPI] [PortrayAPI] [LayerAPI] : ∃ act, PlaysFor act := by
  obtain ⟨act, ha⟩ := PortrayAPI.play
  refine ⟨act, ?_⟩
  intro w r d T n s bg u h hr unlock hok
  obtain ⟨k, hdeg, hk⟩ := h.degree
  refine ⟨⟨k, hdeg⟩, fun t => win w r d n bg u t (source w r n bg u t) T s, ?_, ?_⟩
  · intro t
    exact ha w r d T n s bg u t (source w r n bg u t) (screen w r T n bg u t)
      h.proper hr h.low h.lin h.ready (h.facts.style n t)
      (h.facts.legible (accuracy.mpr h.base) hr t)
      (fun hx hs => (h.pure hx hs).mono fun e => congrFun e t)
  · intro D hD x g hx δ e
    have hle : k ≤ D := by
      obtain ⟨_, h1, h2⟩ := (hdeg.and hD).exists_point
      exact h1.ge.trans h2
    refine ⟨hok δ (h.step (hk D hle) x (fun j => (hx j).1) δ e), ?_⟩
    intro q hq
    exact seen_slot (w.site.eView q.idx) q.bit e fun j => (hx j).2 q hq

/-! ## The linearization -/

lemma initial [Bank.API] [Rim.ProcessorAPI] (hw : w.Online) (he : Eye w) (j : Job)
    (h : Form w .run (w.site.lantern d) 0 (twice bg)) :
    Ready w (.reply j) d 4 .a bg 0 := by
  have hf : Form w (.reply j) (w.site.lantern d) bg 0 :=
    ⟨h.amplitude, fun hn => (hn rfl).elim, fun hn => (hn rfl).elim,
      fun _ => h.start (by decide), fun _ => .zero⟩
  refine ⟨hf, by simp, fun _ _ _ => Ev.of_forall rfl, ?_,
    fun _ => Rim.ProcessorAPI.zero hw _ _ _ _, by simp [meanEnd]⟩
  rw [accuracy]
  filter_upwards [he.pan, he.film hf] with _ hs hu using exact_linear rfl hs.toStudio hu

theorem PlaysFor.respond [Bank.API] [Rim.ProcessorAPI]
    {act : Actor} (ha : PlaysFor act) (he : Eye w)
    {j : Job} (hw : Proper w (.reply j) d) :
    ∃ e : Hy (Games.EResponder UnitID Film),
      Games.EResponds (venue w (.reply j)) w.site.eView (slate w) d (trial w d j)
        (Ask.reply j).kind (force w (.reply j)) (w.site.seed d) j.Special
        (fun n => Payload.exchange w j (j.Special ∧ n = 4)) e := by
  refine ⟨fun _ => plan act w.settle (head w (.reply j)) (Ask.reply j).cue j.z, ?_, ?_⟩
  · intro _ _ bg _ _ hx
    exact initial hw.online he j hx.form
  · intro _ _ _ n s bg x hr hn _ _ hx _
    exact ha ⟨he, hw, by omega, fun _ => hn, hx⟩ hr.small _ fun _ h => h.1

/-! ## Nonlinear kickoff -/

open scoped Matrix

/-- The remaining input from the leading amplitude, besides linearity. -/
structure Launch (w : Theater) (d : Hy Gain) : Prop where
  amplitude : Wave w .run 1 (fun _ => w.site.lantern d)
  burst : Ev (Burst w.site (w.site.lantern d))
  gauge : Ev (∀ x ∈ Ask.run.cue.brim, ∀ θ,
    EAlg.lorenz (w.site.mint.g x) (Render.rj1 w.site.carrier x).2 *ᵥ
      w.site.lantern d (x, θ) = 0)
  edge {T : ℝ} : Games.Range Way.L T → Ev (∀ i, w.site.has i →
    Set.EqOn (w.site.way.liftV i (w.site.lantern d)) (w.site.seed d i)
      (Prod.fst ⁻¹' (w.site.inlet i).overlap T))

structure Lit (w : Theater) : Prop extends Eye w where
  online : w.Online
  launch {d : Hy Gain} : Limited d → Launch w d

def seed (s : Site) (d : Gain) (b : ℝ) := b • Film.wave (s.lantern d)

lemma copy (hu : Ready w .run d n s 0 u) (i : Bool) :
    Ready w .run d n s 0 (fun b _ => u b i) where
  form := hu.form.copy i
  two hn hs := (hu.two hn hs).mono fun e => by rw [e]; rfl
  four hl := by contradiction
  accuracy := accuracy.mpr ((accuracy.mp hu.accuracy).mono fun h =>
    h.copy (i := i) Bool.false_ne_true (fun _ _ => rfl))
  rim hp := (hu.rim hp).copy i
  border _ hj := by contradiction

lemma regular (ha : Wave w .run 1 (fun _ => Γ)) (hx : Shift w .run 2 (u - kick Γ)) :
    Form w .run Γ 0 u :=
  ⟨ha, fun _ => hx, fun _ => Ev.of_forall rfl,
    fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim⟩

lemma seed_face (s : Site) (d : Gain) (i : UnitID) (T : ℝ)
    (he : Set.EqOn (s.way.liftV i (s.lantern d)) (s.seed d i)
      (Prod.fst ⁻¹' (s.inlet i).overlap T)) (b : ℝ) :
    Games.Face (s.inlet i) T (s.eView i (seed s d b)) (waveMove 1 (s.seed d i) b) := by
  rw [waveMove, seed, pow_one, map_smul, Site.eView_apply]
  constructor
  · intro x _
    change b • (s.way.link i x *ᵥ 0) = 0
    rw [Matrix.mulVec_zero, smul_zero]
  · exact fun _ _ => mul_zero b
  · exact fun _ hx => congrArg (b • ·) (he hx)

lemma Launch.seen (h : Launch w d) {T : ℝ} (hr : Games.Range Way.L T) (i : Hy UnitID)
    (hi : w.venue.Used i) :
    Games.Seen (w.venue.harbor i) T (fun b => w.site.eView i (seed w.site d b))
      (waveMove 1 (w.site.seed d i)) := by
  filter_upwards [h.edge hr, hi] with _ he hi b _ using seed_face w.site d i T (he i hi.1) b

namespace Lit

variable [Bank.API] [Rim.ProcessorAPI] (hw : Lit w)
include hw

theorem start (hd : Limited d) :
    Ready w .run d 2 .a 0 (kick (w.site.lantern d)) ∧
      Shift w .run 1 (kick (w.site.lantern d)) := by
  have h := hw.launch hd
  refine ⟨⟨regular h.amplitude ?_, fun _ _ => Ev.of_forall rfl, ?_, ?_,
    fun _ => Rim.ProcessorAPI.start hw.online _ h.amplitude h.gauge,
    fun _ hj => by contradiction⟩, Shift.kick h.amplitude⟩
  · exact Shift.zero.congr (Ev.of_forall (sub_self _).symm)
  · intro hl; contradiction
  · rw [accuracy]
    filter_upwards [hw.pan, h.burst] with _ hs hb using exact_kick Bool.false_ne_true hs hb

omit hw [Bank.API] [Rim.ProcessorAPI] in
lemma seed_zero (s : Site) : kick (s.lantern 0) = 0 := by
  rw [map_zero]
  exact funext fun b => funext fun _ => smul_zero (A := Film) b

lemma origin (n : ℕ) : Ready w .run 0 n .a 0 0 := by
  refine ⟨regular (hw.launch (limited_const 0)).amplitude ?_,
    fun _ _ => Ev.of_forall (seed_zero _).symm, fun hl => by contradiction, accuracy.mpr ?_,
    fun _ => Rim.ProcessorAPI.zero hw.online _ _ _ _, fun _ hj => by contradiction⟩
  · refine Shift.zero.congr (Ev.of_forall ?_)
    intro; rw [seed_zero, sub_zero]
  · exact hw.pan.mono fun hs => exact_origin Bool.false_ne_true hs _ _

end Lit

def builder (act : Actor) (s : Settle) : Games.EBuilder UnitID Film where
  kick _ := seed s.site
  plan _ U n st _ x := plan act s (Head.run s.site) Ask.run.cue 1 U n st 0 (twice x)

theorem PlaysFor.build [Bank.API] [Rim.ProcessorAPI]
    {act : Actor} (ha : PlaysFor act) (hw : Lit w) (law : (slate w).Law Way.L) :
    EBuilds w.venue w.site.eView (slate w) (fun d : Hy Gain => w.site.seed d)
      (builder act w.settle) where
  law := law
  kick hr hd := ⟨(hw.start hd).1, (hw.start hd).2, (hw.launch hd).seen hr⟩
  plays := by
    intro _ _ n s d x hr hn hd hx
    have h : Entry w .run d n s 0 (twice x) :=
      ⟨hw.toEye, ⟨hw.online, hd, fun _ hj => by contradiction⟩, hn, fun hl => by contradiction, hx⟩
    exact ⟨exchange w .run n,
      ha h hr.small _ fun _ hδ => ⟨copy hδ.1 false, hδ.2.copy false⟩⟩

/-! ## Grid law

For variation in the two gains, interpolate whole histories on a grid.
From one row (an entire such family) to the next, refine the grid.
If next-row accuracy and shift size hold at each node of the new grid
they hold throughout interpolation. The first step uses explicit
linearity of the launch amplitude.
-/

lemma run_congr {v : Hist (Duo Film)}
    (hu : Ready w .run d n s 0 u) (e : Ev (u = v)) :
    Ready w .run d n s 0 v where
  form := by
    refine regular hu.form.amplitude ((hu.form.start Bool.false_ne_true).congr ?_)
    exact e.mono fun he => congrArg (· - _) he
  two hn hs := by filter_upwards [e, hu.two hn hs] with _ e he using e.symm.trans he
  four hl := by contradiction
  accuracy := by
    rw [accuracy]
    filter_upwards [e, accuracy.mp hu.accuracy] with _ e h using e ▸ h
  rim hp := (hu.rim hp).congr (Ev.of_forall rfl) e
  border _ hj := by contradiction

variable {g G : Grid Gain}

lemma twice_reps {y : Gain → ℝ → Film} (hy : G.Reps y) :
    G.Reps (fun p => twice (y p)) :=
  .pi fun b => .pi fun _ => hy.apply b

lemma seed_reps (G : Grid Gain) (s : Site) :
    G.Reps (fun p => kick (s.lantern (frame p))) := by
  let L : WaveFn →ₗ[ℝ] Film :=
    { toFun := Film.wave
      map_add' := by intros; apply Film.ext <;> simp [Film.wave]
      map_smul' := by intros; apply Film.ext <;> simp [Film.wave] }
  exact .pi fun b => .pi fun _ =>
    ((Grid.Reps.id.map frame.toContinuousLinearMap.toLinearMap).map s.lantern).map (b • L)

variable {x y : HistFam Gain Film} {p : Hy Gain}

lemma Lit.one_mix [Bank.API] [Rim.ProcessorAPI] (hw : Lit w) (hp : Limited p)
    (hx : Ev (x = 0)) (hy : Ev (G.Reps y))
    (he : ∀ j, Ready w .run (frame (G.node j)) 2 .a 0 (twice (y (G.node j)))) :
    Ready w .run (frame p) 2 .a 0 (twice (y p)) ∧
      Shift w .run 1 (twice (y p - x p)) := by
  have e : Ev (kick (w.site.lantern (frame p)) = twice (y p)) := by
    filter_upwards [Filter.eventually_all.mpr (fun j => (he j).two rfl rfl), hy] with _ he hy
    exact (seed_reps G w.site p).symm.trans
      ((congrArg (fun f => G.mix f p) (funext he).symm).trans (twice_reps hy p))
  have hs := hw.start (limited_frame hp)
  refine ⟨run_congr hs.1 e, hs.2.congr ?_⟩
  filter_upwards [e, hx] with _ e hx
  rw [hx, Pi.zero_apply, sub_zero, e]

lemma Lit.higher_mix [Bank.API] [Rim.ProcessorAPI] (hw : Lit w) (hp : Limited p)
    (hn : 2 ≤ n) (hg : g.Next (n+1) G)
    (hx : Ev (g.Reps x))
    (hr : ∀ p : Hy Gain, Limited p → Ready w .run (frame p) n .a 0 (twice (x p)))
    (hy : Ev (G.Reps y))
    (he : ∀ j, Ready w .run (frame (G.node j)) (n+1) .a 0 (twice (y (G.node j))))
    (hs : ∀ j, Shift w .run n (twice (y (G.node j) - x (G.node j))))
    (hd : Shift w .run n (twice (y p - x p))) :
    Ready w .run (frame p) (n+1) .a 0 (twice (y p)) := by
  have hlo : 1 ≤ n := by omega
  have hf : Form w .run (w.site.lantern (frame p)) 0 (twice (y p)) := by
    have hf := (hr p hp).form
    refine regular hf.amplitude
      (((hd.weaken hn).add (hf.start Bool.false_ne_true)).congr (Ev.of_forall ?_))
    intro
    exact sub_add_sub_cancel (twice (y p)) (twice (x p)) _
  refine ⟨hf, fun heq => by omega, fun hl => by contradiction, ?_, ?_,
    fun _ hj => by contradiction⟩
  · have hgt : g.Next n G :=
      (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hg
    have hm : earlyEnd (n+1) .a = n+1 := ite_eq_right (show n+1 ≠ 2 by omega)
    rw [accuracy]
    filter_upwards [hx, hy, hw.pan,
      Filter.eventually_all.mpr (fun i => hw.film (hr _ (limited_const (g.node i))).form),
      Filter.eventually_all.mpr (fun j => depth (hs j)),
      Filter.eventually_all.mpr (fun j => hw.film (he j).form),
      Filter.eventually_all.mpr (fun j => accuracy.mp (he j).accuracy), hw.film hf]
      with _ hx hy hp hu hd hv he ht
    rw [hm] at he ⊢
    exact exact_mix Bool.false_ne_true hp.toStudio hgt hlo (twice_reps hx) (twice_reps hy)
      (fun i => (hu i).depth) hd hv he p ht
  · exact fun hp' => Rim.ProcessorAPI.mix hw.online hlo hg hx (fun h1 => by omega)
      (fun _ q hq => ⟨_, (hr q hq).form⟩)
      hy (fun j => ⟨_, (he j).form⟩) (fun j => (he j).rim hp') hs p hp _ hf

lemma shift_mix (hp : Limited p)
    (hg : g.Next (n+1) G) (hx : Ev (g.Reps x)) (hy : Ev (G.Reps y))
    (hs : ∀ j, Shift w .run n (twice (y (G.node j) - x (G.node j)))) :
    Shift w .run n (twice (y p - x p)) := by
  have hb (j : G.Idx) : G.wt j p ≲[w.scale.sub] 1 := by
    obtain ⟨C, hC⟩ := bound_one_iff.mp hp
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Gain) C).exists_bound_of_continuousOn
      (G.wt_smooth j).continuous.continuousOn
    refine w.scale.sub.of_bound (bound_one_iff.mpr ⟨B, ?_⟩)
    filter_upwards [hC] with _ hm
    exact hB p (mem_closedBall_zero_iff.mpr ((le_abs_self _).trans hm))
  refine (Shift.sum (s := Finset.univ)
    (u := fun j => G.wt j p • twice (y (G.node j) - x (G.node j)))
    (fun j _ => (hs j).smul (hb j))).congr ?_
  filter_upwards [hx, hy] with _ hx hy using twice_reps (hy.sub (hx.mono hg.deg_le)) p

theorem Lit.law [Bank.API] [Rim.ProcessorAPI] (hw : Lit w) : (slate w).Law Way.L where
  origin _ _ := hw.origin _
  restrict _ _ _ h := h
  zero _ _ := Shift.zero
  add _ _ hx hy := Shift.add hx hy
  shrink _ _ h := h
  mix := by
    intro _ n g G x y _ hn hg hx hz hr hy he hs p hp
    rcases hn.eq_or_lt with rfl | hn
    · exact hw.one_mix hp (hz rfl) hy he
    · have hd := shift_mix hp hg hx hy hs
      exact ⟨hw.higher_mix hp hn hg hx (hr hn) hy he hs hd, hd⟩

/-! ## Evaluation -/

lemma Eye.open_exterior (hw : Eye w) : Ev (IsOpen w.site.exterior) :=
  hw.pan.mono fun h => h.open_exterior

lemma Entry.rate [LayerAPI] [EvalAPI] [Rim.ProcessorAPI]
    (h : Entry w r d n .a bg u) (hr : r.linear → 5 ≤ n) (hk : k ≤ n) :
    Rate w r d k (bg w.scale.a) (u w.scale.a) where
  level := h.ready.form.level h.eye.open_exterior
  accuracy := h.facts.rate (accuracy.mpr (h.base.mono fun h => h.weaken hk hk))
  rim hp := (h.moves hp).rate ((h.ready.rim hp).mono hk hk)
  border j hj hp := h.ready.border j hj hp (hr (hj ▸ rfl))

attribute [mk_iff rate_iff] Rate
attribute [mk_iff delRate_iff] DelRate
attribute [mk_iff border_iff] Border

variable (w r d n)

lemma plateau_border (j : Job) : Plateau (Border w j) := by
  apply Plateau.via (border_iff w j)
  apply Plateau.and
  · exact Plateau.ev fun u : Duo Film => ∀ i, w.site.listen j.side j.band (u i).g =
      w.scale.a^4 * (Replay.probe i * j.goal).re
  apply Plateau.and
  · exact Plateau.ev fun u : Duo Film => ¬j.band.active → knob u = 0
  · exact Plateau.countable fun _ =>
      Plateau.sub_bound w.scale (fun u => ‖knob u - w.scale.a^4 • j.defect‖)
        (fun _ => w.scale.a^5)

local notation "Pair" => Film × Duo Film

lemma plateau_delRate :
    Plateau (fun z : Hy Pair => DelRate w r n z.1 z.2) := by
  simp only [delRate_iff]
  apply Plateau.and <;> apply Plateau.countable <;> intro c <;> apply Plateau.countable <;>
    intro i <;> apply Plateau.all
  · apply Plateau.all
    exact Plateau.ev_imp (fun z : ((Pair × V 4) × ℝ) => z.1.2 ∈ w.site.way.exterior c)
      (Plateau.jet w.scale
        (fun z : ((Pair × V 4) × ℝ) => w.scale.a^n * w.site.weight r.z (putAt c z.1.2))
        (fun z => (head w r).wave c w.scale.a z.1.1.1 z.1.1.2 i)
        (fun z => (z.1.2, z.2)))
  · exact Plateau.ev_imp (fun z : Pair × V 4 => z.2 ∈ Way.field ∧ putAt c z.2 ∈ w.site.aperture)
      (Plateau.jet w.scale
        (fun z : Pair × V 4 => w.scale.a^n * w.site.weight r.z (putAt c z.2))
        (fun z => (head w r).phase c w.scale.a z.1.1 z.1.2 i)
        (fun z => z.2))

lemma plateau [EvalAPI] [Rim.ProcessorAPI] :
    Plateau (fun z : Hy Pair => Rate w r d n z.1 z.2) := by
  simp only [rate_iff]
  apply Plateau.and
  · exact (plateau_level w r).pull fun z : Pair => (w.site.lantern d, z.2)
  refine Plateau.and (plateau_delRate ..)
    (Plateau.and (Plateau.countable fun _ => Rim.ProcessorAPI.plateau ..) ?_)
  cases r with
  | run => simp; exact Plateau.const _
  | reply j =>
    have h : Plateau (fun z : Hy Pair => j.pin → Border w j z.2) :=
      Plateau.countable fun _ => (plateau_border w j).pull Prod.snd
    refine h.congr fun _ => ⟨?_, fun hh => hh j rfl⟩
    intro h j' e
    cases e
    exact h

variable {w r d n}

/-! ## Splicing -/

lemma Eye.changed (he : Eye w) (hu : Form w r Γ bg u) (hn : 1 ≤ n)
    {v : Hist (Duo Film)} (hd : Shift w r n (v - u)) :
    Ev (Stock w.site bg v) :=
  he.stock (((hd.weaken hn).add hu.u_shift).congr (Ev.of_forall (sub_add_cancel ..)))
    hu.back_shift

lemma exterior_ne {s : Site} {x : V 4} (hx : x ∈ s.exterior) : x ≠ 0 := by
  obtain ⟨c, y, _, rfl⟩ := hx
  exact putAt_ne _ _

lemma splice [Bank.API] (eye : ∀ {w : Theater}, w.Online → Eye w) :
    Splice where
  stable := by
    intro w _ _ _ _ _ hw hx hd hk
    have he := eye hw
    filter_upwards [he.pan, he.film hx, he.changed hx (by omega) hd, depth hd] with _ hs hx hy hd
    exact source_stable (head w .run) hs.toStudio hk hx hy hd
  phase := by
    intro w _ _ _ _ _ p hw hx hd hn hq hp hf e
    have he := eye hw
    filter_upwards [he.pan, he.film hx, he.changed hx hn hd, depth hd, hq,
      Filter.eventually_all.mpr fun j => (hp j).sm, Filter.eventually_all.mpr hf, e]
      with _ hs hx hy hd hq hp hf e
    exact advance_phase (h := head w .run) (fun j => p j) hs.toStudio hn hx hy hd hq
      (fun j i x hx => hp j x hx (exterior_ne hx) i) hf e

/-! ## Exterior contract -/

theorem fulfill [Bank.API] [PortrayAPI] [LayerAPI] [Rim.ProcessorAPI] [EvalAPI]
    (lit : ∀ {w : Theater}, w.Online → Lit w) :
    Optic.API where
  build := by
    obtain ⟨act, ha⟩ := player
    exact ⟨builder act, fun _ hw => ha.build (lit hw) (lit hw).law⟩
  kick hw := (lit hw).start
  respond hw hd hj := by
    obtain ⟨act, ha⟩ := player
    exact ha.respond (lit hw).toEye ⟨hw, hd, by rintro _ e; cases e; exact hj⟩
  rate hw hn hl hu := Entry.rate
    ⟨(lit hw.online).toEye, hw, hn, fun h => (Nat.le_succ _).trans (hl h), hu⟩ hl
  plateau w r d n := plateau w r d n

/-! ## When is the theater lit? -/

lemma tone (hop : Ev (IsOpen w.site.exterior)) {v : Hy (Duo WaveFn)}
    (h : Wave w r n v) : Ev (∀ i, Tone w.site (v i)) := by
  obtain ⟨m, hm⟩ := h.music
  filter_upwards [hop, h.sm, hm] with _ hop hs hm i
  exact ⟨fun x hx => hs x hx (exterior_ne hx) i,
    fun x hx => Filter.eventually_of_mem (hop.mem_nhds hx)
      fun y hy => (hm y hy i).trig.periodic⟩

lemma span {s : Site} (hs : s.Sighted) (hd : s.mint.Domain) : Pan s where
  target x hx :=
    ⟨hs.carrier_cd hx, chart_put (exterior_ne hx),
      hd, (chart_radius (exterior_ne hx)).trans (by norm_num)⟩
  field _ hx := chart_field (exterior_ne hx)
  open_exterior := hs.open_exterior
  young := hs.young_aperture
  null x hx :=
    hs.null (chart_field (exterior_ne hx.1))
      (by rw [aim, chart_put (exterior_ne hx.1)]; exact hs.aperture_surround hx)

lemma pan [SightAPI] [Bank.SafeAPI] (hw : w.Online) : Ev (Pan w.site) := by
  filter_upwards [hw.sighted, hw.cert.toRawOK.safe.domain] with _ hs hd using span hs hd

lemma eye [SightAPI] [Bank.SafeAPI] [EvalAPI] (hw : w.Online) : Eye w := by
  have hp := pan hw
  have hop := hp.mono fun h => h.open_exterior
  have hx : Ev (w.site.exterior ⊆ Cyl.X) := Ev.of_forall (fun hx => exterior_ne hx)
  exact
    { pan := hp
      clear h := h.clean hx
      glass h := h.clean hx
      tone := tone hop
      eval h := h.eval hop }

public theorem makeSplice [Bank.API] [SightAPI] [Bank.SafeAPI] [EvalAPI] :
    Splice :=
  splice eye

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Optic.Motion.makeSplice

section

variable {s : Site} {v : WaveFn} {x : V 4}

lemma disk (hp : Pan s) (hc : Light.Circular s v) (hx : x ∈ s.exterior) :
    ∃ A : EAlg.Ten ℂ,
      (∀ θ, v (x, θ) = carrier 1 A θ) ∧
      circular (raw s x) (ξ s x) (cmul (s.mint.T (chart x) (aim x)) A) := by
  have he := (hp.target x hx).put
  have h := hc.2 (chart x) (aim x) (hp.field x hx) (by rwa [he])
  rw [Light.tone, he] at h
  exact ⟨_, hc.1 x hx, h⟩

lemma lor [Bank.API] (hp : Pan s) (hc : Light.Circular s v) (hx : x ∈ s.exterior) (θ : ℝ) :
    EAlg.lorenz (s.mint.g x) (Render.rj1 s.carrier x).2 *ᵥ v (x, θ) = 0 := by
  obtain ⟨A, he, ha⟩ := disk hp hc hx
  have ht := hp.target x hx
  have e := ht.here.laws.lorenz_cart (φ := s.carrier) (by rw [ht.put]; exact ht.carrier) (v (x, θ))
  rw [ht.put] at e
  have f : v (x, θ) = (2 : ℝ) • reVec (oscK 1 θ • A) := he θ
  rw [e, f, Matrix.mulVec_smul, Matrix.mulVec_smul, ← reVec_cmul, map_smul]
  exact smul_eq_zero_of_right _ (lorOK_parts_iff.mp (ha.1.smul _)).1

end

/-- Circularity is what we needed to start row 2, including wave
accuracy through power 2 and the gauge at the brim. -/
lemma lit [Bank.API] [Light.API] [SightAPI] [Bank.SafeAPI] [EvalAPI]
    (hw : w.Online) : Lit w := by
  have he := eye hw
  refine ⟨he, hw, ?_⟩
  intro d hd
  have h := Light.API.leading hw hd
  refine ⟨h.wave, ?_, ?_, h.edge⟩
  · filter_upwards [he.tone h.wave, h.solve, he.pan, h.circular] with _ ht hs hp hc
    exact ⟨ht false, fun _ hx _ => hs _ hx, fun _ hx => disk hp hc hx.1⟩
  · filter_upwards [hw.sighted, he.pan, h.circular] with _ hs hp hc x hx using
      lor hp hc (hs.brim_exterior _ hx)

public theorem makeOptic [Bank.API] [Bank.SafeAPI] [SightAPI] [Light.API]
    [PortrayAPI] [LayerAPI] [Rim.ProcessorAPI] [EvalAPI] : Optic.API :=
  fulfill lit

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Optic.Motion.makeOptic

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Motion
