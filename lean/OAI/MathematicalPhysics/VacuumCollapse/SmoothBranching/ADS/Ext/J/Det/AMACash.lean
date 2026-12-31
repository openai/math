module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMAMoney

/-!
# Actual bonds

We compare the imposed coupling with the model, working at
the first pitch. We get pole data for

* active swaps (two fresh leaves);
* train attachments (where one need not have fresh inputs).

The precision for fresh inputs is important: as the pole
price increases, the comparison improves, so we retain an
absolute error estimate for `m`.

Then we give the response with normalized test (Response at bonds).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Bank
open ZoomCalc Actor
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]
variable {s : Stage} {t E p : ℝ} {G : Rest}

/-- Context including an actual keyboard. -/
structure Market (s : Stage) (t E : ℝ) (G : Rest) : Prop extends Table s t E where
  timber : s.Timber G
  dye {y} : Place s y → Dyer s y (s.keys G)
  law {y} : Place s y → LocalLaw s (s.keys G) y

theorem Table.market [ModeTheory] [DyeTheory] [WF.HardTheory] [RelayTheory]
    (h : Table s t E) (g : s.Timber G) :
    Market s t E G :=
  ⟨h, g, Dyer.keys h.valid g, RelayTheory.atSite h.valid g⟩

variable {n : Note}

/-- Imposed resonance accuracy. -/
structure Plays (s : Stage) (p : ℝ) (n : Note) : Prop extends s.Tuned n where
  exactness : Price p (s.Λ n)

theorem Plays.loose (h : s.Tuned n) : Plays s s.pinR n := ⟨h, h.near⟩

namespace Market
variable (h : Market s t E G)
include h

theorem board : Mode.Board s (s.keys G) := h.ensemble.keys h.timber

theorem play (a : s.Tuned n) : Mode.Playing s (s.keys G) n := h.board.playing a

theorem opp (a : Plays s p n) : Plays s p n.opp :=
  ⟨(h.play a.toTuned).opp, by rw [Plane.Λ_opp]; exact a.exactness.neg⟩

theorem valid_rest : (s.keys G).G.Valid := (h.dye Price.zero).valid

theorem profile (a : s.Tuned n) : Profile n.lab ((s.keys G).X n) :=
  (h.play a).clean.profile

theorem wear (a : s.Tuned n) : Wear n.lab ((s.keys G).X n) :=
  ⟨(h.profile a).reg, (h.profile a).flo, (h.play a).clean.light.sym⟩

variable [ProfileTheory] {u : Hand}

theorem c_opp (a : u.Sound s) : u.opp.c (s.keys G) = conj (u.c (s.keys G)) := by
  have b := h.wear a.a
  have c := h.wear a.b
  change (s.keys G).G.trio ((s.keys G).X u.a.opp) ((s.keys G).X u.b.opp)
    ((s.keys G).X u.d.opp.opp) = _
  rw [(h.play a.a).X_opp, (h.play a.b).X_opp, (h.play (h.play a.d).opp).X_opp, Rest.trio,
    h.valid_rest.field.D2_bar b.reg c.reg, Hand.c, Rest.trio, couple, couple, ← pave_conj]
  congr 1
  funext X
  simp [EE.pair, bar]

theorem c_turn [CombatTheory] (a : u.Sound s) :
    u.c (s.keys G) =
      (s.keys G).G.trio ((s.keys G).X u.a) ((s.keys G).X u.d.opp) ((s.keys G).X u.b) := by
  rw [Hand.c, Rest.trio, h.valid_rest.field.D2_comm]
  exact CombatTheory.trio h.valid_rest (h.wear a.b) (h.wear a.a)
    (h.wear (h.play a.d).opp)
    (by rw [add_comm u.b.lab, a.key, show u.d.opp.lab = -u.d.lab from rfl, add_neg_cancel]
        exact ⟨rfl, .zero⟩) (.inl (h.profile a.b).short)

theorem site_valid (y) : (bed s (s.keys G) y).Valid :=
  h.valid_rest.field.site (geometry h.valid) y

theorem c_site (a : u.Sound s) (y) :
    u.c (s.keys G) = (bed s (s.keys G) y).trio
      (s.siteF y ((s.keys G).X u.a)) (s.siteF y ((s.keys G).X u.b))
      (s.siteF y ((s.keys G).X u.d.opp)) := by
  have b := h.wear a.a
  have c := h.wear a.b
  have f := h.valid_rest.field
  have d : Profile (u.a.lab+u.b.lab)
      ((s.keys G).G.D2 ((s.keys G).X u.a) ((s.keys G).X u.b)) :=
    ⟨f.reg_D2 b.reg c.reg, f.short_D2 b.reg (h.profile a.a).short _,
      f.flo_D2 b.reg c.reg b.flo c.flo⟩

  have v := (h.profile (h.play a.d).opp).eePair d
  rw [a.key, show u.d.opp.lab = -u.d.lab from rfl, neg_add_cancel] at v
  have l := siteLaw h.valid
  rw [Hand.c, Rest.trio, bed, Rest.trio, f.D2_site (geometry h.valid) y b.reg c.reg b.sym c.sym,
    couple, couple, ← l.pave_centered v y]
  congr 1; funext X; rw [l.pair_site]; rfl

end Market

variable {y : K} {l : Label}

/-- Metadata for a wave at the site. -/
structure Stamp (s : Stage) (p : ℝ) (y : K) (n : Note) (r : Reed) : Prop
    extends Plays s p n where
  site : Price 0 (n.pitch - y)
  here : Lift.Here s r
  reed : localReed y (s.frame.reed n) = r

/-- Resonance window. -/
structure Fine (s : Stage) (E p : ℝ) : Prop where
  lower : s.pinR ≤ p
  upper : p ≤ E

theorem Table.loose (h : Table s t E) : Fine s E s.pinR := ⟨le_rfl, Bond.gap_slot h.range⟩
theorem Table.fresh (h : Table s t E) : Fine s E E := ⟨Bond.gap_slot h.range, le_rfl⟩

theorem Table.limit (h : Table s t E) (f : Fine s E p) : p ≤ s.fy 0.05 :=
  (f.upper.trans h.range.2).trans (by eprice [s.weight_pos])

theorem Fine.cash (f : Fine s E p) : tip s ≤ p - fare s :=
  le_sub_iff_add_le.mpr (le_trans (by eprice [s.weight_pos]) f.lower)

theorem Fine.nonneg (f : Fine s E p) : 0 ≤ p-fare s :=
  le_trans (by eprice [s.weight_pos]) f.cash

theorem retune (a : Place s y) (t : Ticket s y l) : Ticket s 0 (s.retune y l) where
  toAudible := Frequency.audible_retune a t.toAudible
  near := by rw [sub_zero, s.pitch_retune _ t.low.ne_zero]; exact t.near

theorem Stamp.ticket {r} (h : Stamp s p y n r) : Ticket s y n.lab := ⟨h.audible, h.site⟩

theorem hard_tag [ProfileTheory] [ElemTheory] (h : s.Valid)
    {u} (t : Ticket s 0 l) (r : Reg u) (b : s.hard l u) :
    Tag s u := by
  obtain ⟨a, c⟩ := nearby h t b
  refine ⟨?_, r, fun X => (c X).mono (disc_anti (by linarith only [cents s]))⟩
  intro X e
  have v := a X e
  rw [one_mul] at v
  have g := v.sqrt
  rw [K.sqrt_sq_eq_abs] at g
  simpa using (g.mono (by linarith only [cents s]))

theorem stamp [PlaneTheory] (h : s.Valid) (a : Plays s p n) {r}
    (here : Lift.Here s r) (e : localReed y (s.frame.reed n) = r) :
    Stamp s p y n r := by
  subst r
  refine ⟨a, ?_, here, rfl⟩
  have k := here.pitch
  rw [Frequency.local_pitch (r := s.frame.reed n) a.audible.low.ne_zero] at k
  change Price 0 (_ / n.q - y) at k
  simpa using ((a.toTuned.pitch_reed h).mono (by eprice [s.weight_pos])).add k

theorem Market.tab_at [ProfileTheory] [ElemTheory] (h : Market s t E G)
    (f : Fine s E p) (a : Place s y) {r} (u : Stamp s p y n r) :
    Tab s (p-fare s) (s.siteF y ((s.keys G).X n)) (wave0 s r) := by
  have dy := h.dye a
  have k := dy.read u.ticket (dy.dyed_X u.toTuned u.site)
  have reg := ((siteLaw h.valid).profile_siteF (h.profile u.toTuned) y).reg
  have v := h.bounds.wave u.here
  refine Tab.from_right (hard_tag h.valid (retune a u.ticket) reg
    (hard_site h.valid u.audible k _)) (.sized v) f.nonneg v.price ?_
  rw [← u.reed]
  exact (h.law a).wave u.toTuned (h.limit f) u.exactness

/-! ## Bonds in an actual keyboard -/

def parts (u : Hand) : Three → Note := ![u.a, u.b, u.d.opp]

/-- Realization of a valid bond. -/
structure Quote (s : Stage) (t E : ℝ) (G : Rest) (z : Bond) (p : ℝ)
    (n₁ n₂ : Note) : Prop extends Market s t E G where
  v : z.Valid s t E
  reed : (s.frame.reed n₁, s.frame.reed n₂) = z
  fine : Fine s E p
  a : Plays s p n₁
  b : Plays s p n₂
  d : Plays s p (Hand.of n₁ n₂).d

variable {z : Bond} {n₁ n₂ : Note}

namespace Quote
variable (h : Quote s t E G z p n₁ n₂)
include h

theorem paper : Card s t E z := h.toTable.card h.v

theorem swap : (Hand.of n₁ n₂).Sound s :=
  Hand.sound_of (h.opp h.a).toTuned h.b.toTuned h.d.toTuned

theorem sound (o : Face) : (o.hand n₁ n₂).Sound s := by
  cases o
  · exact h.swap
  · refine ⟨(h.opp (h.opp h.a)).toTuned, (h.opp h.b).toTuned, (h.opp h.d).toTuned, ?_⟩
    exact (neg_add _ _).symm.trans (congrArg Neg.neg h.swap.key)
  · refine ⟨h.a.toTuned, h.d.toTuned, h.b.toTuned, ?_⟩
    exact add_sub_cancel n₁.lab n₂.lab

omit h [Request] [Design] [Forecast] in
theorem rev (n₁ n₂ : Note) :
    (Hand.of n₁ n₂).opp = (n₁, n₂.opp, (Hand.of n₁ n₂).d.opp) :=
  Prod.ext (Note.opp_opp _) rfl

omit h [Request] [Design] [Forecast] in
theorem parts_rev (n₁ n₂ : Note) :
    parts (Face.rev.hand n₁ n₂) = ![n₁, n₂.opp, (Hand.of n₁ n₂).d] := by
  simp only [Face.hand, rev, parts, Hand.a, Hand.b, Hand.d, Note.opp_opp]

theorem slots_plays (o : Face) : ∀ i, Plays s p (parts (o.hand n₁ n₂) i) := by
  cases o
  · exact Face.three (h.opp h.a) h.b (h.opp h.d)
  · rw [parts_rev]; exact Face.three h.a (h.opp h.b) h.d
  · exact Face.three h.a h.d (h.opp h.b)

omit h [Request] [Design] [Forecast] in
theorem local_diff (z : Bond) (y) : localReed y z.diff = (z.there y).diff := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change z.2.B-z.1.B-y*(z.2.q-z.1.q) = (z.2.B-y*z.2.q)-(z.1.B-y*z.1.q)
  rw [mul_sub, sub_sub_sub_comm]

theorem slots (y) (o : Face) (i) :
    localReed y (s.frame.reed (parts (o.hand n₁ n₂) i)) = o.slots (z.there y) i := by
  have opp (n : Note) : localReed y (s.frame.reed n.opp) = (localReed y (s.frame.reed n)).opp := by
    rw [Frame.reed_opp, Frequency.local_opp]
  have d : localReed y (s.frame.reed (Hand.of n₁ n₂).d) =
      (Bond.there (s.frame.reed n₁, s.frame.reed n₂) y).diff := by
    rw [Bond.reed_diff, local_diff]
  rw [← h.reed]
  cases o
  · fin_cases i
    · exact opp n₁
    · rfl
    · exact (opp _).trans (congrArg Reed.opp d)
  · rw [parts_rev]
    fin_cases i
    · rfl
    · exact opp n₂
    · exact d
  · fin_cases i
    · rfl
    · exact d
    · exact opp n₂

variable [PlaneTheory]

theorem stamp_at (a : (z.there y).Here) (o : Face) (i) :
    Stamp s p y (parts (o.hand n₁ n₂) i) (o.slots (z.there y) i) :=
  stamp h.valid (h.slots_plays o i) ((h.paper.there y).slots a o i) (h.slots y o i)

omit [PlaneTheory] in
theorem place : Place s (origin z) := by
  rw [← h.reed]
  exact (h.play h.a.toTuned).reed.audible.pitch

variable [ProfileTheory]

omit [PlaneTheory] in
theorem realization [CombatTheory] (o : Face) :
    (o.hand n₁ n₂).c (s.keys G) = o.bar ((Hand.of n₁ n₂).c (s.keys G)) := by
  cases o
  · rfl
  · exact h.c_opp h.swap
  · rw [h.c_turn (h.sound .join), Face.bar, ← h.c_opp h.swap, rev, Hand.c, Hand.d, Note.opp_opp]
    rfl

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem at_site (a : Place s y) (b : (z.there y).Here) (o : Face) :
    Silk (p-fare s) (64*penny s) ((o.hand n₁ n₂).c (s.keys G))
      (cube s (o.slots (z.there y))) := by
  rw [h.c_site (h.sound o) y]
  have q := (h.limit h.fine).trans (show _ ≤ s.fy 0.2 by eprice [s.weight_pos])
  have v := Bases.local_bed h.valid h.timber a (h.site_valid y)
    ((sub_le_self p (show 0 ≤ fare s by eprice [s.weight_pos])).trans q)
  have t i := h.tab_at h.fine a (h.stamp_at b o i)
  exact v.trio (t 0) (t 1) (t 2)

variable [CombatTheory]

theorem c (o : Face) :
    Silk (p-fare s) (64*penny s) ((o.hand n₁ n₂).c (s.keys G)) (o.bar (z.c₀ s)) := by
  rw [h.realization, h.paper.denom]
  apply o.silk
  have a := h.paper.here
  refine (h.at_site h.place a .swap).trans ?_
  have b := h.paper.snap.mono (sub_le_sub h.fine.upper
    (show penny s ≤ fare s by eprice [s.weight_pos]))
  exact h.cube_silk ((h.paper.there _).slots a _) h.paper.snapped (Face.swap.price b)

theorem low (o : Face) : Low (debit s) ((o.hand n₁ n₂).c (s.keys G)) := by
  have k : debit s < tip s - 64*penny s := by eprice [s.weight_pos]
  simpa using (o.low h.paper.low).sub (((h.c o).lower h.fine.cash).symm.diff.high k)

theorem price (o : Face) :
    Price (-reserve s) ((o.hand n₁ n₂).c (s.keys G)) ∧
      Low (reserve s) ((o.hand n₁ n₂).c (s.keys G)) :=
  ⟨(h.c o).left.mono (by linarith only [cents s]), (h.low o).mono (by linarith only [cents s])⟩

end Quote

theorem Market.join (h : Market s t E G) (v : z.Valid s t E)
    (e : (s.frame.reed n₁, s.frame.reed n₂) = z)
    (a : s.Tuned n₁) (b : s.Tuned n₂) (d : s.Tuned (Hand.of n₁ n₂).d) :
    Quote s t E G z s.pinR n₁ n₂ :=
  ⟨h, v, e, h.loose, .loose a, .loose b, .loose d⟩

/-! ## Pole swap comparison -/

/-- Realization at full precision, including the actual pole
denominator comparison (one more power of the gap). -/
structure Swap (s : Stage) (t E : ℝ) (G : Rest) (z : Bond) (n₁ n₂ : Note) : Prop
    extends Quote s t E G z E n₁ n₂ where
  gap : ExactPrice E (s.Λ (Hand.of n₁ n₂).d)
  pole : Price ((E-fare s)+E) ((s.keys G).d (Hand.of n₁ n₂).d * s.τ - z.Gap s)

namespace Market
variable [PlaneTheory] (h : Market s t E G)
include h

theorem bias (a : s.Tuned n) : Price (s.fy 0.2) ((s.keys G).bias n * s.τ - s.Λ n) := by
  have p := (Frequency.resonance_error h.valid a).mono
    (show s.fy 0.2 ≤ _ by eprice [s.weight_pos])
  have q := (h.board.calibration (h.play a).reed).root.mono
    (show s.fy 0.2 ≤ _ by eprice [s.weight_pos])
  rw [Keyboard.bias, show (s.keys G).τ = s.τ from rfl, div_mul_cancel₀ _ h.τ_low.ne_zero]
  change Price _ ((s.keys G).root _ - (Frequency.model s n).key) at q
  have k := p.sub q
  rw [sub_right_comm, sub_sub_sub_cancel_right] at k
  exact k

theorem pole (a : s.Tuned n) (pos : 0 < n.q) {x} (k : Price E x)
    (u : Price (s.fy 0.2) (s.Λ n - x)) :
    Price ((E-fare s)+E) ((s.keys G).d n * s.τ - x) := by
  have b := (h.bias a).add u
  rw [sub_add_sub_cancel] at b
  have c := ((b.mono (le_trans h.range.2 (by eprice [s.weight_pos]))).add k).div h.τ_low
  rw [sub_add_cancel, mul_div_cancel_right₀ _ h.τ_low.ne_zero] at c
  have d := (h.play a).taylor c
  rw [abs_of_pos pos, div_self pos.ne', one_mul] at d
  have e : 3*penny s + s.pinLoss ≤ fare s := by eprice [s.weight_pos]
  have f : s.fy 0.01 - fare s + s.fy 0.01 ≤ s.fy 0.2 := by eprice [s.weight_pos]
  have v := ((d.mul h.τ).mono (show (E-fare s)+E ≤ _ by linarith only [e])).add
    (b.mono (by linarith only [f, h.range.2]))
  rwa [sub_mul, sub_add_sub_cancel] at v

theorem swap (v : z.Valid s t E) (e : (s.frame.reed n₁, s.frame.reed n₂) = z)
    (a : Fresh s n₁) (b : Fresh s n₂) :
    Swap s t E G z n₁ n₂ := by
  have f := Bond.Family.realize v h.valid h.range a.toTuned b.toTuned e
  have d := (f.detuning.mono (show s.fy 0.2 ≤ _ by eprice [s.weight_pos])).add
    (b.resonance.sub a.resonance)
  rw [← sub_sub, sub_add_cancel] at d
  have r : E < s.fy 0.2 := lt_of_le_of_lt h.range.2 (by eprice [s.weight_pos])
  have g : ExactPrice E (s.Λ (Hand.of n₁ n₂).d) := by
    simpa only [add_sub_cancel] using v.gap.add (d.high r)
  have p : 0 < (Hand.of n₁ n₂).d.q := by subst z; exact v.δ_pos
  exact ⟨⟨h, v, e, h.fresh, ⟨a.toTuned, a.resonance.mono r.le⟩, ⟨b.toTuned, b.resonance.mono r.le⟩,
      f.tuned, g.price⟩, g, h.pole f.tuned p v.gap.price d⟩

end Market

namespace Swap
variable (h : Swap s t E G z n₁ n₂)
include h

theorem exactPrice : ExactPrice E ((s.keys G).d (Hand.of n₁ n₂).d * s.τ) := by
  have l : 0 < tip s := by eprice [s.weight_pos]
  have v := h.v.gap.add (h.pole.high (by linarith only [l, h.fine.cash]))
  simpa only [add_sub_cancel] using v

variable [PlaneTheory] [ProfileTheory] [ElemTheory] [ArcTheory] [IntegrationTheory]
   [GenericTheory] [CombatTheory]

theorem ne : (Hand.of n₁ n₂).m (s.keys G) ≠ 0 := by
  refine div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (h.low .swap).ne_zero
    (h.low .rev).ne_zero)) ?_
  simpa using (mul_ne_zero_iff.mp h.exactPrice.low.ne_zero).1

theorem compare : Price (-(s.ny (s.v 230.453)))
    ((Hand.of n₁ n₂).m (s.keys G) - z.m₀ s) := by
  let c := ((Hand.of n₁ n₂).c (s.keys G)).normSq
  let d := (s.keys G).d (Hand.of n₁ n₂).d
  have m : (Hand.of n₁ n₂).m (s.keys G) = ((-c*s.τ*(d*s.τ)⁻¹ : K) : KC) := by
    rw [← div_eq_mul_inv, mul_div_mul_right _ _ h.τ_low.ne_zero]
    rw [Hand.m, h.c_opp h.swap, KC.mul_conj]
    simp [c, d]
  have v := (((h.c .swap).normSq.neg.mul (Silk.same h.τ)).mul
    (Silk.inv_exact h.exactPrice h.v.gap h.pole)).diff
  rw [m, Bond.m₀, div_eq_mul_inv, ← KC.ofK_sub]
  have e : fare s + 129*penny s ≤ s.ny (s.v 230.453) := by eprice [s.weight_pos]
  exact v.ofK.mono (by linarith only [e])

end Swap

theorem table [ModeTheory] [LiftTheory] (h : s.Valid)
    (a : Bond.TrueScale s t) (r : Bond.Range s E) : Table s t E :=
  ⟨office h, a, r⟩

theorem Table.coupons [ModeTheory] [DyeTheory] [WF.HardTheory] [RelayTheory]
    [PlaneTheory] [ProfileTheory] [ElemTheory] [ArcTheory] [IntegrationTheory]
    [GenericTheory] [CombatTheory] [TransferTheory] [FilterTheory]
    (h : Table s t E) : Coupons s t E where
  m₀_price _ v := (h.card v).price
  m₀_lifts := h.lifts
  m₀_lip _ _ _ a b := (h.card a).lip (h.card b)
  active _ _ _ g a b v :=
    have f := (h.market g).swap v rfl a b
    ⟨f.d.toTuned, f.gap, f.exactPrice, f.compare⟩
  attachment _ _ _ g a b v d :=
    ((h.market g).join v rfl a b d).price .join

end Bank
end

section
open ZoomCalc

theorem assembledBond [ModeTheory] [DyeTheory] [WF.HardTheory] [RelayTheory]
    [PlaneTheory] [ProfileTheory] [ElemTheory] [ArcTheory] [IntegrationTheory]
    [GenericTheory] [CombatTheory] [TransferTheory] [FilterTheory]
    [LiftTheory] [BondScaleTheory] : BondTheory where
  scale := BondScaleTheory.scale
  coupons h _ _ a r := (Bank.table h a r).coupons

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Det.assembledBond

/-!
# Response at bonds

At a site, we compare the adjusted marked cubic with the
model fee, in a pose. This gives the response of the swap
(up to scaling), and the response of the attachment
(up to scaling and unary phase adjustments). E.g., at a
bond used in two experiments relative to two distinct
sites, the fees are the same provided the local bond and
normalized residual test are the same; they are also
quantitatively stable.

* We apply the minority/adjusted gauge computations to
  cubics. These give just leaf-only series, in original
  and adjusted versions.
* We carry out the local cost comparison in the adjusted
  version. (Recall we allow unsnapped input in the model
  numerator.)

This completes the bond response API.
-/

section
namespace Bank
open ZoomCalc Actor

/-! ## Three-leg combat -/

def single (I : Code Three) : Prop := I.size ≤ 1

variable {I : Code Three}

theorem minority : Minority single where
  leaf i := by simp [single, leg]
  down a b := le_trans (MI.size_mono a) b
  split h := by
    have e := congrArg MI.size (tsub_add_cancel_of_le h.le)
    rw [MI.size_add, Code.size_war, show Nat.card Three = 3 by simp [Three]] at e
    unfold single; omega

theorem exists_leg (a : Active I) (k : single I) : ∃ i, I = leg i :=
  Code.eq_leg a.le (le_antisymm k (MI.size_pos.mpr a.1))

variable [Zoom]

theorem cut {B : Battle Three} {g : Duel Three} {h H : MF} {l : Three → Slip}
    (head : g 0 = h) (test : g mark = H)
    (leaf : ∀ i, g (leg i) = (l i).1)
    (marked : ∀ i, g (leg i+mark) = (l i).2)
    (keeps : ∀ I, I ≠ 0 → I ≠ mark → g I ≠ 0 →
      B.kept single I ∨ ∃ J, B.kept single J ∧ I = J + mark) :
    g = flush h H l := by
  apply Series.ext
  intro I
  by_cases p : I = 0
  · rw [p, head, flush_zero]
  by_cases q : I = mark
  · rw [q, test, flush_mark]
  by_cases a : ∃ i, I = leg i
  · obtain ⟨i, rfl⟩ := a; rw [leaf, flush_leg]
  by_cases b : ∃ i, I = leg i + mark
  · obtain ⟨i, rfl⟩ := b; rw [marked, flush_marked]
  push Not at a b
  rw [flush_other _ _ _ p q a b]
  by_contra hn
  rcases keeps I p q hn with k|⟨J, k, rfl⟩
  · obtain ⟨i, e⟩ := exists_leg k.1 k.2.2
    exact a i e
  · obtain ⟨i, rfl⟩ := exists_leg k.1 k.2.2
    exact b i rfl

theorem no_free {B : Battle Three} (still : B.Still) (a : Active I) (f : B.free I) : False :=
  let v := minority.split a
  (not_lt_of_ge (show I.size ≤ 1 from v.mpr
    fun k => not_lt_of_ge k (f.2 still))) f.1

variable [Request] [Design] [Forecast]

/-- Data for response comparisons at the till (the site).
Test H posed with T, Z, χ, A, L. M is the model fiscal test
used in the fees. -/
structure Till (s : Stage) (G : Rest) where
  y : K
  H : MF
  T : MF
  Z : Wind
  χ : KC
  A : K
  L : MF
  M : MF

variable {s : Stage} {t E p : ℝ} {G : Rest}

namespace Till
variable (q : Till s G)

abbrev psi := φ s 0 q.y q.Z

/-- The portfolio in the site's adjusted gauge. -/
def actual (u : Hand) : Portfolio :=
  ⟨bed s (s.keys G) q.y, q.χ * (s.keys G).G.lam,
   gauged s (s.keys G) 0 q.y q.H q.Z q.χ,
   fun i => (s.siteF q.y ((s.keys G).X (parts u i)),
    gaugedVar s (s.keys G) 0 q.y q.H q.Z q.χ (parts u i))⟩

/-- Scaling and unary adjustment. -/
def offset (u : Hand) : KC := -q.χ/2 + u.phase (s.keys G) q.psi

theorem plus (u : Hand) : q.offset u + q.offset u.opp = -q.χ := by
  simp only [offset, Hand.phase, Hand.opp, Hand.a, Hand.b, Hand.d, Frame.reed_opp, psi, φ_opp]
  ring

end Till

structure Clerk (t E : ℝ) (q : Till s G) : Prop extends Market s t E G where
  place : Place s q.y
  lawn : Lawn s 0 q.H q.T
  pose : Pose s (tag s 0).ell (s.siteF q.y q.T) q.Z q.χ q.A q.L
  fiscal : Fiscal s q.M
  balm : Balm (tip s) (q.L-q.M)

variable {q : Till s G}

theorem Clerk.posed (h : Clerk t E q) :
    Posed s (s.keys G) 0 q.y q.H q.Z q.χ q.A q.L :=
  (h.law h.place).posed (Office.ok _) h.lawn h.pose

structure Auction (t E : ℝ) (q : Till s G) (u : Hand) (d : Slots) (p : ℝ) : Prop
    extends Clerk t E q where
  sound : u.Sound s
  fine : Fine s E p
  stamp (i) : Stamp s p q.y (parts u i) (d i)

variable {u : Hand} {d : Slots}

namespace Auction
variable (h : Auction t E q u d p)
include h

/-- Combat. -/
abbrev battle (s : Stage) (G : Rest) (u : Hand) :=
  Battle.full (s.keys G) (parts u)

local notation "B" => battle s G u

omit h [Zoom] [Request] [Design] [Forecast] in
theorem letters : MI.letters Three = Finset.univ :=
  Finset.ext fun _ => by simp

theorem top : (B).topLabel = 0 := by
  rw [Battle.topLabel, letters, Fin.sum_univ_three]
  change u.a.lab+u.b.lab+-u.d.lab = 0
  rw [h.sound.key, add_neg_cancel]

theorem still : (B).Still := by
  rw [Battle.Still, h.top]; exact ⟨rfl, .zero⟩

theorem fits : (B).Matches s 0 :=
  ⟨by rw [tag_zero, add_zero]; exact h.still, iff_of_true h.still rfl⟩

theorem ticket (a : Active I) : Ticket s q.y ((B).label I) := by
  by_cases k : single (war-I)
  · have v := congrArg (B).label (tsub_add_cancel_of_le a.le)
    obtain ⟨i, e⟩ := exists_leg a.co k
    rw [e, Battle.label_add, Battle.label_leg, Battle.label_war, h.top] at v
    rw [eq_neg_of_add_eq_zero_right v]
    exact (h.stamp i).ticket.neg
  obtain ⟨i, rfl⟩ := exists_leg a ((minority.split a).mpr k)
  rw [Battle.label_leg]; exact (h.stamp i).ticket

theorem ready : (B).Ready s where
  toDuty := Battle.duty_full _ _ (by simp [Three])
  valid := h.valid
  keys := ⟨G, h.timber, rfl⟩
  tuned i := (h.stamp i).toTuned
  audible _ a _ := (h.ticket a).toAudible
  gap _ a _ f := (no_free h.still a f).elim

theorem near : (B).Near q.y := fun _ a _ => (h.ticket a).near

theorem tint : Tint s q.y (-(B).topLabel) q.H := by
  rw [h.top, neg_zero, ← tag_zero s]
  exact (h.law h.place).tint (Office.ok _) h.lawn.toScion

variable [MajorityTheory] [LedgerTheory]

omit h [Request] [Design] [Forecast] [MajorityTheory] [LedgerTheory] in
/-- Wrapper avoiding expensive unfolding of Lagrangian coefficients
when aligning cubic notation and three-letter battles. -/
@[irreducible] def bid {σ : Type} [Finite σ] (G : Rest) (r : Series σ KC)
    (g : Series σ MF) (I : MI σ) :=
  pave (G.paper r g I)

omit h [Request] [Design] [Forecast] [MajorityTheory] [LedgerTheory] in
theorem bid_paper {σ : Type} [Finite σ] (G : Rest) (r : Series σ KC) (g : Series σ MF) (I : MI σ) :
    pave (G.paper r g I) = bid G r g I := by rw [bid]

omit h [Request] [Design] [Forecast] [MajorityTheory] [LedgerTheory] in
theorem bid_wrap {σ : Type} [Finite σ] (G : Rest) (g : Series σ MF) (I : MI σ) :
    pave (G.bill g I) = bid G G.rate g I := by rw [bid]

theorem readout {g : Duel Three} (c : HardCombat s B g) :
    (B).signal g = u.c (s.keys G) ∧ (B).test g q.H = u.cVar (s.keys G) q.H := by
  obtain ⟨z, k⟩ := (MajorityTheory.rules h.ready).cut c minority h.near h.tint
    (fun _ => 1) (fun _ => 0) (fun _ => rfl)

  let x := shoot (s.keys G) q.H
  let w : Three → Slip := ![x u.a, x u.b, x u.d.opp]
  have w_eq (i) : w i = x ((B).n i) := by fin_cases i <;> rfl
  have e : z = flush (B).t.G.gc q.H w := by
    refine cut k.head k.test ?_ ?_ k.keeps
    · intro i; rw [k.leaf, one_smul, w_eq]; rfl
    · intro i
      rw [k.leaf_mark, one_smul, zero_smul, add_zero, w_eq, Battle.response, ite_eq_left h.still]; rfl
  subst z
  constructor
  · have v := k.value h.still
    simp only [Finset.prod_const_one, one_mul] at v
    refine v.symm.trans ?_
    have f := (Third.flush_trio (u := x u.a) (v := x u.b) (w := x u.d.opp)
      h.valid_rest q.H (h.wear h.sound.a) (h.wear h.sound.b)
      (h.wear (h.play h.sound.d).opp) (.inl (h.profile h.sound.a).short)
      (by rw [h.sound.key, show u.d.opp.lab = -u.d.lab from rfl, add_neg_cancel]
          exact ⟨rfl, .zero⟩)).1
    simp only [bid_wrap] at f ⊢
    exact f
  · have v := k.value_mark
    simp only [Finset.prod_const_one, one_mul, Finset.sum_const_zero, zero_mul, add_zero] at v
    refine v.symm.trans ?_
    simp only [Hand.cVar, trioVar, bid_wrap]
    rfl

omit h [MajorityTheory] [LedgerTheory] in
theorem offset_eq (q : Till s G) (u : Hand) :
    (battle s G u).adjustment q.χ q.psi = q.offset u := by
  rw [Battle.adjustment, letters, Fin.sum_univ_three, Till.offset, Hand.phase,
    show Nat.card Three = 3 by simp [Three]]
  have k : q.psi ((s.keys G).reed u.d.opp) = -q.psi ((s.keys G).reed u.d) := by
    rw [Frame.reed_opp]; exact φ_opp ..
  change _ + (q.psi ((s.keys G).reed u.a) + q.psi ((s.keys G).reed u.b)
    + q.psi ((s.keys G).reed u.d.opp)) = _
  rw [k]; push_cast; ring

/-- Marked readout as adjusted cubic, with its camp certificate. -/
theorem verification :
    Camp s q.y B single (q.actual u).change (q.actual u).duel ∧
      (q.actual u).value =
        u.cVar (s.keys G) q.H - q.offset u * u.c (s.keys G) := by
  obtain ⟨g, c⟩ := (MajorityTheory.rules h.ready).combat h.near
  obtain ⟨δ, z, k, r⟩ := h.posed.result rfl h.ready h.fits h.near c minority (fun _ => 1) 1
  have e : z = (q.actual u).duel := by
    refine cut k.head ?_ ?_ ?_ k.keeps
    · rw [r.test, one_smul]; rfl
    · intro i; rw [r.leaf, one_smul]; rfl
    · intro i; rw [r.leaf_mark, one_mul, one_smul]; rfl
  have sh : δ = (q.actual u).change := by rw [r.shift, one_mul]; rfl
  subst z δ

  refine ⟨k, ?_⟩
  have v := r.value_mark
  obtain ⟨a, b⟩ := h.readout c
  simp only [Portfolio.value, Portfolio.note, bid_paper]
  have m : φ s 0 q.y q.Z = q.psi := rfl
  simp only [bid_paper, m, Finset.prod_const_one, one_mul, a, b, offset_eq] at v
  exact v

theorem reg : Reg (q.actual u).test := by
  have r := (h.verification.1.wears mark).reg
  rwa [Portfolio.duel, flush_mark] at r

theorem marked [ProfileTheory] [ElemTheory] (i) : Tag s ((q.actual u).leg i).2 := by
  let I : Code Three := leg i + mark
  have k := h.verification.1
  have l : (B).label I = (parts u i).lab := by
    unfold I
    rw [Battle.label_add, Battle.label_leg, Battle.label_mark, h.top,
        neg_zero, add_zero]
    rfl
  have t : Ticket s q.y ((B).label I) := l.symm ▸ (h.stamp i).ticket
  have r := hard_site h.valid t.toAudible (k.hard I (by simp [I, leg]) (by simp [I, leg])) q.y
  have g := siteLaw h.valid
  rw [← g.add_siteF, neg_add_cancel, g.zero_siteF] at r
  have v := hard_tag h.valid (retune h.place t) (k.wears I).reg r
  change Tag s ((q.actual u).duel (leg i + mark)) at v
  rwa [Portfolio.duel, flush_marked] at v

end Auction

/-! ## Comparison of adjusted cubics -/

namespace Clerk
variable (h : Clerk t E q)
include h

theorem amp : Price 0 (q.A : KC) := h.pose.size.price.ofK

theorem test (u : Hand) :
    Worth s (tip s) (q.actual u).test ((q.A : KC) • q.M) where
  left X x := (h.posed.hol _ x.shop.x).mono (disc_anti (Office.leaf s))
  right X _ := (Hol.const (q.A : KC)).smul' (Office.hol h.fiscal _)
  silk X x := by
    have b := (Silk.free h.amp).smul (Office.test_silk h.pose.bud h.fiscal h.balm x)
    refine Silk.mono (Silk.trans ?_ b) (by linarith only [cents s])
    have v := h.posed.test X x.shop.x x.Y x.U x.circ
    rw [Shift.k_smul] at v
    exact .of_right (by eprice [s.weight_pos]) b.left (v.mono (by eprice [s.weight_pos]))

theorem mark {n : Note} {r : Reed} (f : Fine s E p) (a : Stamp s p q.y n r)
    (tag : Tag s (gaugedVar s (s.keys G) 0 q.y q.H q.Z q.χ n)) :
    Tab s (tip s) (gaugedVar s (s.keys G) 0 q.y q.H q.Z q.χ n)
      ((q.A : KC) • var0 s 0 q.M r) := by
  have b := (h.tab_var h.pose.bud h.fiscal h.balm a.here a.here (by simp)).smul h.amp
  refine Tab.trans (Tab.lower (Tab.from_right tag b.left f.nonneg ?_ ?_) f.cash) b
  · simpa using h.amp.smul (h.sized h.pose.bud a.here).price
  · rw [← Shift.k_smul, ← a.reed]
    exact h.posed.wave a.toTuned (h.limit f) a.exactness

theorem change [ProfileTheory] (u : Hand) :
    Silk (tip s) (penny s) (q.actual u).change 0 := by
  refine .of_right (by eprice [s.weight_pos]) .zero ?_
  rw [sub_zero]
  exact (h.pose.scale.mul (Backdrop.keys h.valid h.timber).lam.ofK).mono (by eprice [s.weight_pos])

end Clerk

variable [PlaneTheory] [ProfileTheory] [ElemTheory] [MajorityTheory] [LedgerTheory]

theorem Auction.linked (h : Auction t E q u d p) :
    Linked s (tip s) (q.actual u) ((purse s q.M d).scale q.A) where
  bases := Bases.local_bed h.valid h.timber h.place (h.site_valid _) (by eprice [s.weight_pos])
  change := by
    change Silk _ _ _ (_*0)
    rw [mul_zero]
    exact h.change _
  test := h.test _
  leaf i := (h.tab_at h.fine h.place (h.stamp i)).lower h.fine.cash
  marked i := h.mark h.fine (h.stamp i) (h.marked i)

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
         [Cal.ZoomTheory]

theorem Auction.value (h : Auction t E q u d p) :
    Silk (tip s) (160*penny s)
      (u.cVar (s.keys G) q.H - q.offset u * u.c (s.keys G))
      (q.A * (purse s q.M d).value) := by
  have m := h.fair h.fiscal (d := d) (fun i => (h.stamp i).here)
  rw [← h.verification.2, ← m.value_scale]
  exact h.linked.value h.reg (m.scale _).reg

/-! ## Fee readouts -/

variable [CombatTheory] {z : Bond} {n₁ n₂ : Note}

namespace Clerk
variable (h : Clerk t E q)
include h

theorem face (v : Quote s t E G z p n₁ n₂) (a : (z.there q.y).Here) (o : Face) :
    Price (net s) ((o.hand n₁ n₂).change (s.keys G) q.H -
      (q.offset (o.hand n₁ n₂) + q.A * o.fee s q.M (z.there q.y))) := by
  have g : Auction t E q (o.hand n₁ n₂) (o.slots (z.there q.y)) p :=
    ⟨h, v.sound o, v.fine, v.stamp_at a o⟩
  have d := (v.c o).lower v.fine.cash
  have b := (fee_ratio g.value (d.mono (by linarith only [cents s]))
    (v.low o) (o.low v.paper.low)).2
  rw [sub_div, mul_div_cancel_right₀ _ (v.low o).ne_zero, sub_sub, mul_div_assoc] at b
  rw [Face.fee, v.v.c₀]
  exact b

theorem both (v : Swap s t E G z n₁ n₂) (a : (z.there q.y).Here) :
    Price (net s) ((Hand.of n₁ n₂).kappa (s.keys G) q.H -
      (-q.χ + q.A * swapFee s q.M (z.there q.y))) := by
  rw [Hand.kappa_eq _ _ _ v.ne, swapFee, mul_add, ← q.plus (Hand.of n₁ n₂),
      add_add_add_comm (q.offset _), add_sub_add_comm]
  exact (h.face v.toQuote a .swap).add (h.face v.toQuote a .rev)

theorem rates (v : z.Valid s t E) (a : (z.there q.y).Here) :
    Bond.Rates s (s.keys G) (swapFee s q.M (z.there q.y))
      (Face.join.fee s q.M (z.there q.y)) q.H q.psi q.χ q.A z where
  swap e b c := h.both (h.swap v e b c) a
  join e b := h.face (h.join v e b.a b.d b.b) a .join

end Clerk

theorem Table.tariff [RelayTheory] [DyeTheory] [ModeTheory] [WF.HardTheory]
    (h : Table s t E) {M} (f : Fiscal s M) :
    Bond.Tariff s t E M (swapFee s M) (Face.join.fee s M) where
  swap := h.swap_fee f
  join := h.fee f _
  rates {G y H T Z χ A L} g a l p b _ v here :=
    have k : Clerk t E (⟨y, H, T, Z, χ, A, L, M⟩ : Till s G) :=
      ⟨h.market g, a, l, p, f, b⟩
    k.rates v here

end Bank
end

section
open ZoomCalc

theorem assembledBondResponse [RelayTheory] [DyeTheory] [ModeTheory] [WF.HardTheory]
    [PlaneTheory] [ProfileTheory] [ElemTheory] [MajorityTheory] [LedgerTheory]
    [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
    [Cal.ZoomTheory] [CombatTheory] [LiftTheory] : BondResponseTheory where
  tariff h a r f := ⟨_, _, (Bank.table h a r).tariff f⟩
  twin h a r v w :=
    let k := Bank.table h a r
    (k.card v).twin (k.card w)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Det.assembledBondResponse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
