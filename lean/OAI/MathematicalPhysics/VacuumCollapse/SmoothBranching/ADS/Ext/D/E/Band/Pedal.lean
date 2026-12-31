module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Furnace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# The soft pedal in axial acquisition

ADS `dann`, F.D9–10. The edit changes a metric background and solved
oscillation at once. The defining relation has a gauge input (`x.1`),
a seed input (`x.2`), and uses the change in *effective* density.

Here we work at the fuel level with a general soft-response operator
`A`. For an old fuel `k` we seek the new fuel
`k' = k + x + (v, 0)` where

    v = A v (effective-density-change).

The response will use double radial integration. All we need for
solving is gain on pairs `(v,e)` where `e` agrees with the linearized
density of `v` at leading order. By the furnace rebate estimate
we can just run a second Picard iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Engine Raw

variable [Zoom]

abbrev Bass := Air → MF
abbrev Pedal := Bass → Bass → Bass

variable {i : Type} [Finite i]

namespace Pedal

variable (h : Hearth i) (f : Furnace i) (A : Pedal)

/-- Soft increments we need for solving. -/
structure Ripe (d : Bass) : Prop where
  met : h.Met d
  symm (a x) : (d a x).IsSymm
  bound : ∃ q, Price q d

abbrev fee (f : Furnace i) := 10^5 * f.oracle.w

def linear (f : Furnace i) (d : Bass) : Bass :=
  fun a => L f.oracle.Λ (f.oracle.venue a) (d a)

structure Springs (gain : ℝ) : Prop where
  pos : 0 < gain
  reheats {d e} : Ripe h d → Ripe h e → Ripe h (A d e)
  sub {d e d' e'} : Ripe h d → Ripe h e → Ripe h d' → Ripe h e' →
    A (d - d') (e - e') = A d e - A d' e'
  price {d e p} : Ripe h d → Ripe h e →
    Price p d → Price p e → Price (p - fee f) (A d e)
  symbol {d e p} : Ripe h d → Ripe h e →
    Price p d → Price p (e - linear f d) → Price (p + gain) (A d e)
  arc {d e : K → Bass} {p : ℝ} : Arc d → Arc e →
    (∀ t ∈ delta, Ripe h (d t) ∧ Ripe h (e t) ∧ Price p (d t) ∧ Price p (e t)) →
    Arc (fun t => A (d t) (e t))

def trial (k x : Fuel i) (v : Bass) : Fuel i :=
  k + x + (v, 0)

def changeEff (l l' : Load) (k x : Fuel i) (v : Bass) : Bass :=
  (f.solve l' (trial k x v)).eff - (f.solve l k).eff

def step (l l' : Load) (k x : Fuel i) (v : Bass) : Bass :=
  A v (changeEff f l l' k x v)

-- Defined via the orbit, not referring to admissibility.

@[no_expose] def drift (l l' : Load) (k x : Fuel i) : Bass :=
  Classical.epsilon (Convs fun n => (step f A l l' k x)^[n] 0)

def drive (l l' : Load) (k x : Fuel i) : Fuel i :=
  trial k x (drift f A l l' k x)

def ball : Set Bass := {v | Ripe h v ∧ Price f.oracle.base v}

/-- Setup at one drive. Start is the zero trial; we ask for a
price estimate on the corresponding change in effective density.
Thus one can both edit fuel and toggle the load.
-/
structure Primed (gain : ℝ) (l l' : Load) (k x : Fuel i) : Prop where
  springs : Springs h f A gain
  first : h.Lit f l
  last : h.Lit f l'
  fromFuel : h.Paid f l k
  toFuel : h.Paid f l' (k + x)
  start : Price (f.oracle.base + fee f) (changeEff f l l' k x 0)

variable {h f A} {l l' : Load} {k x : Fuel i} {gain p : ℝ}

/-! ## Soft ball -/

section Soft

variable (lit : h.Lit f l) {d e : Bass}
include lit

private def entry {i : Type} (d : Bass) (m n : Fin 4) : Unit → Site i → KC :=
  fun _ z => d z.1 z.2.2 m n

private theorem met_sub (hd : h.Met d) (he : h.Met e) : h.Met (d - e) :=
  fun m n => lit.full.stable.sub (f := entry d m n) (g := entry e m n) (hd m n) (he m n)

private theorem met_add (hd : h.Met d) (he : h.Met e) : h.Met (d + e) :=
  fun m n => lit.full.stable.add (f := entry d m n) (g := entry e m n) (hd m n) (he m n)

theorem Ripe.sub (hd : Ripe h d) (he : Ripe h e) : Ripe h (d - e) where
  met := met_sub lit hd.met he.met
  symm a x := (hd.symm a x).sub (he.symm a x)
  bound :=
    let ⟨_, h₁⟩ := hd.bound
    let ⟨_, h₂⟩ := he.bound
    ⟨_, (h₁.mono (min_le_left ..)).sub (h₂.mono (min_le_right ..))⟩

theorem Ripe.zero : Ripe h 0 :=
  ⟨fun _ _ => lit.full.stable.zero, fun _ _ => rfl, ⟨0, .zero⟩⟩

theorem zero_ball : 0 ∈ ball h f := ⟨.zero lit, .zero⟩

private theorem complete_ball : CompleteZ (ball h f) := by
  refine CompleteZ.of_closed ?_
  intro s d hm hl
  have hp := hl.price (Filter.Eventually.of_forall fun j => (hm j).2)
  refine ⟨⟨?_, ?_, ⟨_, hp⟩⟩, hp⟩
  · intro m n
    exact lit.full.stable.lim (f := entry d m n) (F := fun j => entry (s j) m n)
      (fun _ p _ => (hl p).mono fun _ hπ z _ => hπ z.1 z.2.2 m n)
      (fun j => (hm j).1.met m n)
  · intro a x
    refine Matrix.IsSymm.ext fun m n => eq_of_price fun p => ?_
    obtain ⟨j,hj⟩ := (hl p).exists
    refine Price.sub_trans ((hj a x n m).sub_symm) ?_
    change Price p (s j a x n m - _)
    rw [((hm j).1.symm a x).apply]
    exact hj a x m n

theorem Ripe.width (hd : Ripe h d) (a : Air) : UniformZ f.oracle.w (d a) := by
  refine UniformZ.matrix fun m n => ?_
  refine (lit.full.width (hd.met m n)).comp
    ((UniformZ.const a).pair ((UniformZ.const (0 : Clock i)).pair .id))
    (fun _ _ hy => ?_)
  exact High.pair (a := a - a) (by rw [sub_self]; exact .zero)
    (High.pair (a := (0 : Clock i) - 0) (by rw [sub_self]; exact .zero) hy)

end Soft

namespace Primed
variable (r : Primed h f A gain l l' k x)
include r

theorem paid {v} (hv : v ∈ ball h f) : h.Paid f l' (trial k x v) := by
  have hs : (trial k x v).2 = (k+x).2 := add_zero _
  refine ⟨⟨met_add r.last r.toFuel.metric.1 hv.1.met, fun a => ?_⟩,
    hs.symm ▸ r.toFuel.wave, hs.symm ▸ r.toFuel.price⟩
  have hb := r.toFuel.metric.2 a
  refine ⟨fun z => (hb.symm z).add (hv.1.symm a z), hb.width.add' (hv.1.width r.last _), ?_⟩
  change Price _ ((k+x).1 a + v a - _)
  rw [add_sub_right_comm]
  exact hb.price.add ((hv.2 a).mono (r.last.valid.floor_le _))

variable [BoilerTheory] {v w : Bass}

omit r in
private theorem solve_eff_symm (lit : h.Lit f l) (hk : h.Paid f l k) (a z) :
    ((f.solve l k).eff a z).IsSymm := by
  let L : KM →ₗ[K] KM := Matrix.transposeLinearEquiv _ _ _ _ |>.toLinearMap
  let F := (f.solve l k).F a
  have eq : (fun z => L (F z)) = F := by
    dsimp only [F]
    rw [f.solve_F]
    exact funext fun z => lit.valid.symm ((lit.ticket hk).ready a z.1) z.2
  change L (Clock.mean F z) = Clock.mean F z
  rw [← Clock.mean_map (fun _ => L) F, eq]

omit [BoilerTheory] [Finite i] r in
theorem price_trial (hp : Price p (v - w)) : Price p (trial k x v - trial k x w) := by
  unfold trial
  rw [add_sub_add_left_eq_sub]
  exact ⟨hp, show Price _ ((0 : Air → MP i) - 0) by simp⟩

private theorem change_price (hv : v ∈ ball h f) :
    Price (f.oracle.base - fee f) (changeEff f l l' k x v) := by
  have hp : Price f.oracle.base (v - 0) := by simpa only [sub_zero] using! hv.2
  exact (r.last.stability (r.paid hv) (r.paid (zero_ball r.last)) (price_trial hp)).eff.sub_trans
    (r.start.mono (by dsimp only [fee]; linarith only [r.last.valid.pos]))

theorem ripe (hv : v ∈ ball h f) :
    Ripe h (changeEff f l l' k x v) where
  met := met_sub r.last (r.last.ticket (r.paid hv)).graded.eff
    (r.first.ticket r.fromFuel).graded.eff
  symm a z := (solve_eff_symm r.last (r.paid hv) a z).sub
    (solve_eff_symm r.first r.fromFuel a z)
  bound := ⟨_, r.change_price hv⟩

omit r in
/-- Principal approximation for a difference of effective densities. -/
theorem solve_eff_symbol [RawTheory] {k'} (lit : h.Lit f l) (h₁ : h.Paid f l k)
    (h₂ : h.Paid f l k') (hp : Price p (k - k')) :
    Price (p + f.oracle.floor l - fee f)
      (((f.solve l k).eff - (f.solve l k').eff) - linear f (k.1 - k'.1)) := by
  intro a z
  have hq := (lit.rebate h₁ h₂ hp) a z
  dsimp only [Pi.sub_apply,Output.rebate] at hq
  rw [sub_sub_sub_comm] at hq
  apply hq.sub_trans
  have hg := lit.valid.patch a z
  have hr := lit.valid.floor_large l
  have hk := h₁.metric.2 a
  have hl := h₂.metric.2 a
  have hy := (hk.width.hol z).sub hg.hol
  have e := E_sub_sub (Y := k.1 a - _) (Y' := k'.1 a - _) (p := p)
    hg hg lit.valid.lambda hy ((hl.width.hol z).sub hg.hol)
    (priceOn_of_price hk.price) (priceOn_of_price hl.price)
    (by linarith only [hr, lit.valid.pos])
    (by rw [sub_self]; exact .zero)
    (by rw [sub_sub_sub_cancel_right]; exact priceOn_of_price (hp.1 a))
  rw [add_sub_cancel, add_sub_cancel, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at e
  exact e.mono (by linarith only [lit.valid.pos])

variable [RawTheory]

private theorem lip : PriceLip gain (step f A l l' k x) (ball h f) := by
  intro v hv w hw p hp
  rw [step, step, ← r.springs.sub hv.1 (r.ripe hv) hw.1 (r.ripe hw)]
  apply r.springs.symbol (hv.1.sub r.last hw.1) ((r.ripe hv).sub r.last (r.ripe hw)) hp
  have h := solve_eff_symbol r.last (r.paid hv) (r.paid hw) (price_trial hp)
  rw [changeEff, changeEff, sub_sub_sub_cancel_right]
  rw [show (trial k x v).1 - (trial k x w).1 = v - w from add_sub_add_left_eq_sub _ _ _] at h
  exact h.mono (by dsimp only [fee]; linarith only [r.last.valid.pos, r.last.valid.floor_large l'])

theorem step_mem (hv : v ∈ ball h f) : step f A l l' k x v ∈ ball h f := by
  refine ⟨r.springs.reheats hv.1 (r.ripe hv), ?_⟩
  have h₀ := zero_ball r.last
  have h := r.lip.price hv h₀ (p := f.oracle.base) (by rw [sub_zero]; exact hv.2)
  rw [← sub_add_cancel (step f A l l' k x v) (step f A l l' k x 0)]
  apply (h.mono (le_add_of_nonneg_right r.springs.pos.le)).add
  exact (r.springs.price h₀.1 (r.ripe h₀) .zero r.start).mono (by linarith only)

private theorem basin : BasinZ (step f A l l' k x) (ball h f) where
  nonempty := ⟨0, zero_ball r.last⟩
  complete := complete_ball r.last
  finite _ hv _ hw := ⟨_, hv.2.sub hw.2⟩
  mapsTo := fun _ => r.step_mem
  contraction := ⟨_, r.springs.pos, r.lip⟩

theorem convs_drift :
    Convs (fun n => (step f A l l' k x)^[n] 0) (drift f A l l' k x) := by
  rw [drift]
  exact Classical.epsilon_spec ⟨_, r.basin.convs (zero_ball r.last)⟩

private theorem drift_eq :
    drift f A l l' k x = fixedZ (step f A l l' k x) (ball h f) :=
  r.convs_drift.uniq (r.basin.convs (zero_ball r.last))

theorem drift_mem : drift f A l l' k x ∈ ball h f :=
  r.drift_eq ▸ r.basin.mem

theorem step_drift : step f A l l' k x (drift f A l l' k x) = drift f A l l' k x := by
  rw [r.drift_eq, r.basin.fixed]

theorem unique (hv : v ∈ ball h f) (e : step f A l l' k x v = v) :
    drift f A l l' k x = v :=
  r.drift_eq.trans (r.basin.eq hv e)

theorem drive_paid : h.Paid f l' (drive f A l l' k x) :=
  r.paid r.drift_mem

theorem price_drift
    (hp : Price p (changeEff f l l' k x 0)) :
    Price (p - fee f) (drift f A l l' k x) := by
  rw [r.drift_eq, ← sub_zero (fixedZ _ _), r.basin.price_fixed_iff (zero_ball r.last), sub_zero]
  exact r.springs.price (Ripe.zero r.last) (r.ripe (zero_ball r.last)) .zero hp

theorem stability_drift {k' x'} (r' : Primed h f A gain l l' k' x')
    (hk : Price p (k - k')) (hx : Price p (x - x')) :
    Price (p - fee f - fee f) (drift f A l l' k x - drift f A l l' k' x') := by
  rw [r.drift_eq, r.basin.price_fixed_iff r'.drift_mem]
  generalize hv : drift f A l l' k' x' = v
  have hm := hv ▸ r'.drift_mem
  have e := hv ▸ r'.step_drift
  nth_rw 2 [← e]
  rw [step, step, ← r.springs.sub hm.1 (r.ripe hm) hm.1 (r'.ripe hm), sub_self]
  apply r.springs.price (Ripe.zero r.last) ((r.ripe hm).sub r.last (r'.ripe hm)) .zero
  have he : Price p (trial k x v - trial k' x' v) := by
    rw [trial, trial, add_sub_add_right_eq_sub, add_sub_add_comm]
    exact hk.add hx
  rw [changeEff, changeEff, sub_sub_sub_comm]
  exact (r.last.stability (r.paid hm) (r'.paid hm) he).eff.sub
    (r.first.stability r.fromFuel r'.fromFuel hk).eff

theorem stability {k' x'} (r' : Primed h f A gain l l' k' x')
    (hk : Price p (k - k')) (hx : Price p (x - x')) :
    Price (p - fee f - fee f) (drive f A l l' k x - drive f A l l' k' x') := by
  have he := (hk.add hx).mono (show p - fee f - fee f ≤ p by
    dsimp only [fee]; linarith only [r.last.valid.pos])
  rw [drive, drive, trial, trial, add_sub_add_comm, add_sub_add_comm k x]
  exact he.add ⟨r.stability_drift r' hk hx, by change Price _ (0 - _); simp⟩

omit r in
theorem arc_drift [ArcTheory] {kk xx : K → Fuel i}
    (ready : ∀ t ∈ delta, Primed h f A gain l l' (kk t) (xx t))
    (arc_eff : ∀ v : K → Bass, Arc v → (∀ t ∈ delta, v t ∈ ball h f) →
      Arc (fun t => changeEff f l l' (kk t) (xx t) (v t))) :
    Arc (fun t => drift f A l l' (kk t) (xx t)) := by
  have r := ready _ zero_mem_delta
  have a := arc_fixedZ (fun t ht => (ready t ht).basin) ⟨_, .const 0, fun _ _ => zero_ball r.last⟩
    (fun v hv hm => r.springs.arc hv (arc_eff v hv hm)
      (fun t ht =>
        let r := ready _ ht
        ⟨(hm t ht).1, r.ripe (hm t ht), (hm t ht).2.mono (by
          dsimp only [fee]; linarith only [r.last.valid.pos]), r.change_price (hm t ht)⟩))
  exact a.congr fun t ht => (ready _ ht).drift_eq.symm

theorem reverse
    (s : Primed h f A gain l' l (drive f A l l' k x) (-x)) :
    drive f A l' l (drive f A l l' k x) (-x) = k := by
  let v := drift f A l l' k x
  let K' := trial k x v
  have hm : v ∈ ball h f := r.drift_mem
  have hn : 0-v ∈ ball h f := ⟨(Ripe.zero r.last).sub r.last hm.1, Price.zero.sub hm.2⟩
  have e : trial K' (-x) (0-v) = k := by
    unfold K' trial
    rw [show ((0 - v, 0) : Fuel i) = 0 - (v, 0) from Prod.ext rfl (sub_self 0).symm]
    abel
  suffices fixed : step f A l' l K' (-x) (0-v) = 0-v by
    rw [drive, s.unique hn fixed]; exact e
  have d : changeEff f l' l K' (-x) (0-v) = 0 - changeEff f l l' k x v := by
    rw [changeEff, e, changeEff, zero_sub, neg_sub]
  have z := Ripe.zero r.last
  have z' := r.springs.sub z z z z
  rw [sub_self, sub_self] at z'
  rw [step, d, r.springs.sub z z hm.1 (r.ripe hm), z']
  exact congrArg _ r.step_drift

end Primed
end Pedal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
