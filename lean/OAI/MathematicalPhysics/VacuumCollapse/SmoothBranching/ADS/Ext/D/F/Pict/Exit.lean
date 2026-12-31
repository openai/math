module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Ledger

/-!
# Claiming earnings

Using the renewal ledger in ADS demit, we claim the earnings as a
`Wind` at the exit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

variable [Zoom] {τ : Type} [Finite τ]

/-! ## Restrict parameters -/

/-- Relabeling variables, preserving any joint width. -/
structure Wiring {A B R S : Type} [Sub A] [Sub B] [Arcs A] [Arcs B]
    [Prices A] [Prices B] [Reps A R] [Reps B S] (j : A → B) : Prop where
  lifts : Lifts j
  arc {a} : Arc a → Arc (fun t => j (a t))
  high {p x y} : High p (x-y) → High p (j x - j y)

namespace Wiring

variable {A B C R S T : Type} [Sub A] [Sub B] [Arcs A] [Arcs B] [Arcs C]
    [Prices A] [Prices B] [Reps A R] [Reps B S] [Reps C T]

theorem uniform {j : A → B} (h : Wiring j) {w} {f : B → C} (hf : UniformZ w f) :
    UniformZ w (fun x => f (j x)) where
  lifts := h.lifts.post hf.lifts
  hol x _ ha hd := hf.hol (j x) (h.arc ha) fun _ ht => h.high (hd ht)

theorem embed : Wiring (fun z : Key τ × K4 => (sky z.1, z.2)) where
  lifts :=
    (show Lifts (fun z : Key τ × K4 => sky z.1) from
      LiftsOn.pi (fun i => LiftsOn.id.fst.apply (Sum.inl i))).pair LiftsOn.id.snd
  arc {a} h := (show Arc (fun t => sky (a t).1) from fun i => h.fst.apply (Sum.inl i)).pair h.snd
  high h := by
    obtain ⟨h1,h2⟩ := high_prod_iff.mp h
    exact high_prod_iff.mpr ⟨high_pi_iff.mpr fun i => high_pi_iff.mp h1 (Sum.inl i), h2⟩

theorem extend (i : τ) : Wiring (fun z : Key τ × K4 => (pass z.1 i, sky z.1, z.2)) where
  lifts := by
    have l : Lifts (fun z : Key τ × K4 => pass z.1 i) := LiftsOn.id.fst.apply (Sum.inr i)
    exact l.pair embed.lifts
  arc h := (h.fst.apply (Sum.inr i)).pair (embed.arc h)
  high h := by
    obtain ⟨h1,_⟩ := high_prod_iff.mp h
    exact high_prod_iff.mpr ⟨high_pi_iff.mp h1 (Sum.inr i), embed.high h⟩

end Wiring

theorem pin {C R : Type} [Arcs C] [Reps C R] {w : ℝ}
    {g : Key τ → K4 → C} (h : UniformZ w (Function.uncurry g)) (r) :
    UniformZ w (fun z : Sky × K4 => g (key r z.1) z.2) where
  lifts := by
    have : Lifts (fun z : Sky × K4 => key r z.1) := by
      apply LiftsOn.pi
      rintro (i|i)
      · exact LiftsOn.id.fst.apply i
      · exact LiftsOn.const _
    exact (this.pair LiftsOn.id.snd).post h.lifts
  hol z a ha hd := by
    have e : Arc (fun t => key r (a t).1) := by
      rintro (i|i)
      · exact ha.fst.apply i
      · exact Arc.const _
    refine h.hol (key r z.1, z.2) (e.pair ha.snd) (fun t ht => ?_)
    obtain ⟨a1,a2⟩ := high_prod_iff.mp (hd ht)
    refine high_prod_iff.mpr ⟨high_pi_iff.mpr ?_, a2⟩
    rintro (i|i)
    · exact high_pi_iff.mp a1 i
    · change High _ (r i - r i)
      rw [sub_self]
      exact High.zero

omit [Finite τ] in
private theorem sky_join (a : Sky) : still a + Sky.rest (a 2) = a := by
  funext i
  rw [Pi.add_apply, still, Sky.rest]
  split
  · subst i; exact zero_add _
  · exact add_zero _

namespace House

variable [Request] [Design] [Forecast] {b : House}
  {a : Act} {g : Line τ} {f : Wire b.active τ}

section
omit [Finite τ]

/-- Wind metric on fixing passive parameters. -/
theorem Bed.metric (bed : b.Bed a g) (f) (r) (i : Sky) :
    (wind b.active g f r).metric i = g (key r i) := by
  have e := bed.sync.turn r i (.rest (i 2))
  rw [sky_join] at e
  exact e.symm

/-- Wind program on fixing passive parameters. -/
theorem Voice.program (v : b.Voice f) (g) (r) (i : Sky) :
    (wind b.active g f r).program i = f (key r i) := by
  funext j x
  have e := v.turn r i (.rest (i 2)) j x
  rw [sky_join] at e
  exact e.symm

theorem Voice.zero : b.Voice (τ := τ) 0 where
  pair _ _ _ := map_zero _
  price _ _ := Price.zero
  width _ := ⟨LiftsOn.const 0, fun _ _ _ _ => Arc.const 0⟩
  tent _ _ _ h := (h rfl).elim
  fresh _ _ _ h := (h rfl).elim
  turn _ _ _ _ _ := rfl
  beat _ _ _ := rfl

theorem Lawful.width (v : b.Lawful) : b.c.F75 = b.width 75 := by
  unfold Purse.width
  rw [v.fee]

end

omit [Finite τ] in
theorem Lawful.studio_venue (v : b.Lawful) (a) :
    Pict.venue (τ := τ) (b.studio a) = Pict.venue b.active := by
  cases a
  · rfl
  · funext k
    exact congrFun v.valid.venue (sky k)

/-- The venue itself will qualify as a bed. -/
theorem Lawful.venue_bed (v : b.Lawful) (a) : b.Bed a (Pict.venue (τ := τ) b.active) where
  symm k X := (v.valid.active.venue_background (sky k) X).symmetric
  real k X := v.valid.active.venue_real (sky k) X
  width := Wiring.embed.uniform v.venue_width
  sync := {
    turn := fun _ i j => (v.rotates i j).venue
    beat := fun h _ j => (v.repeats h j).venue.trans (Rotate.Iso.pull_ident _) }
  price := by rw [sub_self]; exact Price.zero

theorem Bed.ready (bed : b.Bed a g) (v : b.Lawful) (vc : b.Voice f)
    (fan : a = .fan → f = 0) (r) :
    b.Ready (if a = .fan then 30 else 17) (b.frame a).cadence
      (wind b.active g f r) := by
  have e : (b.frame a).cadence.project = id := by cases a <;> rfl
  constructor
  · split <;> norm_num
  · split <;> norm_num
  · intro i hi j
    simp only [bed.metric, vc.program, e, id_eq]
    refine ⟨bed.sync.beat hi _ _, ?_⟩
    cases a
    · rw [fan rfl]; rfl
    · exact vc.beat hi _ _
  · intro i x
    rw [bed.metric]
    exact bed.symm ..
  · intro i x p q
    rw [bed.metric]
    exact bed.real ..
  · intro i
    rw [vc.program]
    exact vc.pair _
  · simp only [e, id_eq, bed.metric, ← v.width]
    exact pin bed.width r
  · intro i
    simp only [e, id_eq, vc.program, ← v.width]
    exact pin (g := fun k => f k i) (vc.width i) r
  · intro i
    rw [bed.metric]
    exact bed.price (key r _)
  · intro i j
    rw [vc.program]
    split
    · next h =>
      rw [fan h]
      exact Price.zero
    · exact vc.price _ _
  · intro i j x
    rw [vc.program]
    exact vc.tent (key r _) j x

/-- Claim earnings under a price hypothesis on the residual. -/
theorem Cash.storm {l l' R} (cash : b.Cash a l l' g f R)
    (v : b.Lawful) (bed : b.Bed a g) (vc : b.Voice f)
    (fan : a = .fan → f = 0) (hl : l ≤ l') {r}
    (price : ∀ i X, X ∈ b.roi → Price (b.tier l X) (R (key r i) X)) :
    b.Storm b.goal l (if a = .fan then 30 else 17) (b.frame a).cadence
      (wind b.active g f r) where
  toReady := bed.ready v vc fan _
  pays i X hx := by
    rw [Wind.take, bed.metric, vc.program]
    let j := (b.frame a).cadence.project i
    have e := (price j X hx).sub ((cash.gap (key r j) X hx).mono (b.tier_mono hl X))
    rw [sub_sub_cancel] at e
    exact e

/-! ## Taking in the prior earnings -/

omit [Finite τ] in
private theorem entry_of_storm (v : b.Lawful) (a : Act) (w : (τ → K) → Wind b.active)
    (storm : ∀ r, b.Storm (b.front a) (b.entry a) 30 .entered (w r))
    (zero : ∀ r, (w r).f = 0)
    (width : Width (b.width 75) (fun k => (w (pass k)).metric (sky k))) :
    b.Entry a (fun k => (w (pass k)).metric (sky k)) where
  symm k := (storm _).g_symm _
  real k := (storm _).g_real _
  width := v.width.symm ▸ width
  price k := (storm _).g_price _
  sync := {
    turn := fun r a i => (w r).metric_turn a i
    beat := by
      intro i hi r j
      have e : Beat .entered b.y.time b.h.mz i := by
        cases a
        · exact hi
        · exact v.valid.refine.back hi
      exact ((storm r).beats i e j).1 }
  pays k X hx := by
    have e : (w (pass k)).program (sky k) = 0 := by
      unfold Wind.program
      rw [zero]
      rfl
    have h := (storm (pass k)).pays (sky k) X hx
    rw [Wind.take, Cadence.project, id_eq, e] at h
    exact h

theorem entry_emit (v : b.Lawful) {w : Wind b.active}
    (storm : b.Storm b.goal 0.58 30 .entered w) (zero : w.f = 0) :
    b.Entry .emit (fun k : Key τ => w.metric (sky k)) := by
  apply entry_of_storm v .emit (fun _ => w) (fun _ => storm) (fun _ => zero)
  exact Wiring.embed.uniform storm.g_joint

theorem entry_fan (v : b.Lawful) {w : K → Wind b.active} (i : τ)
    (storm : ∀ t, b.Storm (b.front .fan) 0.65 30 .entered (w t))
    (zero : ∀ t, (w t).f = 0)
    (width : UniformZ (b.width 75)
      (fun z : K × Sky × K4 => (w z.1).metric z.2.1 z.2.2)) :
    b.Entry .fan (fun k => (w (pass k i)).metric (sky k)) := by
  apply entry_of_storm v .fan (fun r => w (r i)) (fun _ => storm _) (fun _ => zero _)
  exact (Wiring.extend i).uniform width

/-! ## Recovery principle -/

omit [Finite τ] in
theorem Gain.recover {U R q p₀ target} (gain : b.Gain a U q (τ := τ) R)
    (le : target ≤ q) (init : ∀ k, Raw.PriceOn U p₀ (R k))
    (step : ∀ p < target, p₀ ≤ p →
      (∀ k, Raw.PriceOn U p (R k)) →
      (∀ k, Raw.PriceOn U (p + 100 * b.tax)
        (Raw.div ((b.studio a).venue (sky k)) (R k))) →
      ∃ p' > p, ∀ k, Raw.PriceOn U p' (R k)) :
    ∀ k, Raw.PriceOn U target (R k) := by
  let S : Set ℝ := {p | ∀ k, Raw.PriceOn U p (R k)}
  by_contra fail
  have upper : ∀ p ∈ S, p < target := fun p hp =>
    lt_of_not_ge fun h => fail fun k => (hp k).mono h
  have bounded : BddAbove S := ⟨target, fun p hp => (upper p hp).le⟩
  have mem : sSup S ∈ S := by
    intro k
    refine Raw.PriceOn.close fun p hp => ?_
    obtain ⟨_, hm, lt⟩ := exists_lt_of_lt_csSup (s := S) ⟨p₀,init⟩ hp
    exact (hm k).mono lt.le
  have lt := upper _ mem
  obtain ⟨_, gt, hm⟩ := step _ lt (le_csSup bounded init) mem
    (fun k => gain k (lt.le.trans le) (mem k))
  exact gt.not_ge (le_csSup bounded hm)

end House

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict
