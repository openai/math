module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build.Piano

/-!
# Raw isolated columns

The slot response on one reed before normalization. First principles
are the modulation, reality and reversibility laws, and comparison
after removing any change of carrier. Holomorphy applies after this
removal. We estimate agreement between varying geometries and reels
of frequencies as well, for later comparison including at roots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped KArith
open ZoomCalc
open scoped Matrix ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

-- Use a common list of background assumptions for these proofs.

set_option linter.unusedSectionVars false

variable [Zoom] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
variable [ProfileTheory] [PlaneTheory] [LightTheory]
variable [EnergyTheory]

variable [Request] [Design] [Forecast] {s : Stage}

variable {w : ℝ} {t t' : Piano s} {r v : Reed} {z z' : K}

/-! ## The raw quantities -/

namespace Piano

variable (t : Piano s)

/-- Raw slot. -/
def Y (r : Reed) (z : K) := t.keys.rawPin (t.tap r z)

/-- Raw column. -/
def C (r : Reed) (z : K) := (t.G.answer (t.Y r z) 0 1).1

/-- Raw impedance. -/
def D (r : Reed) (z : K) := t.keys.rawD (t.tap r z)

/-- Column with carrier shift undone. -/
def U (r : Reed) (z : K) := carry (-t.shift r z) (t.C r z)

/-- Density entering action variations before normalization. -/
def B (r : Reed) (z : K) := t.G.D2 (t.C r z) (bar (t.C r z))

theorem Y_eq (r z) : t.Y r z = carry (t.shift r z) (s.dual (s.baseNote r)) :=
  t.tap_rawPin ..

theorem carry_U (r z) : carry (t.shift r z) (t.U r z) = t.C r z :=
  recarry ..

theorem B_eq (r z) : t.B r z = duo t.G (t.shift r z) (t.U r z) := by
  rw [B,duo,carry_U]

theorem B_any (r z ξ) :
    t.B r z = duo t.G ξ (carry (-ξ) (t.C r z)) := by
  rw [B,duo,recarry]

theorem B_zero (r z) : t.B r z = duo t.G 0 (t.C r z) := by
  rw [B,duo,zero_carry]

theorem shift_opp (r z) : t.shift r.opp (-z) = -t.shift r z := by
  rw [shift,key,baseKey_opp,mul_neg,← neg_add,mul_neg]
  refine Prod.ext (Prod.ext rfl (neg_zero.symm)) rfl

theorem arc_shift (r) {x : K → K} (hx : Arc x) :
    Arc (fun z => t.shift r (x z)) :=
  let τ := (Arc.const s.τ).mul hx
  (((Arc.const t.skew).mul ((Arc.const (s.baseKey r)).add τ)).pair (.const 0)).pair τ

end Piano

/-- One test reed on this keyboard. -/
structure Stand (t : Piano s) (w : ℝ) (r : Reed) : Prop extends Setup t w where
  test : s.TestReed r

/-- A tap in range. -/
structure Hit (t : Piano s) (w : ℝ) (r : Reed) (z : K) : Prop extends Stand t w r where
  price : Price (range s) z

theorem Setup.stand (h : Setup t w) (hr : s.TestReed r) : Stand t w r :=
  ⟨h,hr⟩

theorem Setup.note {n} (h : Setup t w) (hn : s.Tuned n) :
    Hit t w (t.keys.reed n) (t.off n) :=
  ⟨h.stand (h.reed (probe hn)), h.off_range hn⟩

theorem price_K_sub {p} {x y : K} (h : Price p ((x:KC)-y)) :
    Price p (x-y) := by
  rw [← KC.ofK_sub] at h
  simpa only [KC.ofK_re] using h.re

namespace Stand

variable (h : Stand t w r)
include h

theorem hit (p : Price (range s) z) : Hit t w r z := ⟨h,p⟩

theorem zero : Hit t w r 0 := h.hit .zero

theorem plain : Stand (ideal s) w r := h.idealSetup.stand h.test

theorem opp : Stand t w r.opp := h.stand (test_opp h.test)

theorem tone : ClearTone s.toPlane w s.bandR s.bandR (s.baseNote r) :=
  (probe h.test).tone h.toScene

theorem low_q : Low 0 r.q := h.tone.low

theorem top_q : Price (-s.bandN) r.q := (probe h.test).top

theorem model : Price (-s.bandR) (2*r.q*s.τ) ∧ Low s.bandR (2*r.q*s.τ) :=
  h.slope_model h.top_q h.low_q

theorem start :
    Plays s.rest s.bandR s.bandR (s.baseNote r).lab (s.dual (s.baseNote r)) 0 1
      (s.wave (s.baseNote r)) 0 := by
  have p := h.tone.plays
  rw [base_zero,mul_zero,KC.ofK_zero] at p
  exact p

theorem rev_Y (z) : revF (t.Y r z) = bar (t.Y r z) := by
  rw [t.Y_eq,carry_rev,carry_bar,h.tone.analysis.rev_dual]

theorem Y_opp (z) : t.Y r.opp (-z) = bar (t.Y r z) := by
  rw [t.Y_eq,t.Y_eq,t.shift_opp,baseNote_opp,carry_bar,h.tone.analysis.opp_dual]

theorem Y_add (z δ) :
    t.Y r (z+δ) = carry (t.keys.lab (δ,0)) (t.Y r z) := by
  rw [t.Y_eq,t.Y_eq,h.shift_add,carry_carry]

end Stand

namespace Hit

variable (h : Hit t w r z)
include h

theorem plus {δ} (p : Price (range s) δ) : Hit t w r (z+δ) :=
  h.hit (h.price.add p)

theorem opp : Hit t w r.opp (-z) :=
  h.toStand.opp.hit h.price.neg

theorem plain : Hit (ideal s) w r z :=
  h.toStand.plain.hit h.price

theorem probeTap : Probe s (t.tap r z) := h.probe_tap h.test h.price

theorem tapTone : ClearTone s.toPlane w s.bandR s.bandR (t.tap r z) :=
  h.probeTap.tone h.toScene

theorem slide :
    Slide s.toPlane w s.bandR (s.baseNote r).lab s.rest t.G (s.dual (s.baseNote r))
      (fee s) (range s) (t.shift r z) (t.tap r z).lab :=
  h.raw_slide h.test h.price

theorem route : Route t.G s.bandR s.bandR (t.tap r z).lab (t.Y r z) (fee s) :=
  h.raw_route h.test h.price

theorem Y_ne : t.Y r z ≠ 0 := h.raw_pin_ne h.test h.price

theorem plays :
    Plays t.G s.bandR s.bandR (t.tap r z).lab (t.Y r z) 0 1 (t.C r z) (t.D r z : KC) :=
  h.route.col h.Y_ne

theorem answer :
    t.G.answer (t.Y r z) 0 1 = (t.C r z, (t.D r z : KC)) :=
  h.route.identify h.plays .zero

theorem clean :
    t.G.Clean (t.tap r z).lab (t.Y r z) 0 1 (t.C r z) (t.D r z : KC) := by
  have c := h.route.colClean h.Y_ne
  rw [h.answer] at c
  exact c

theorem Y_wide : Wide s.bandR (t.tap r z).lab (t.Y r z) := h.route.slot

theorem C_wide : Wide s.bandR (t.tap r z).lab (t.C r z) := h.plays.w

theorem U_wide : Wide s.bandR (s.baseNote r).lab (t.U r z) :=
  h.slide.link.symm.wide h.C_wide

theorem Y_small : Small s (t.Y r z) := (h.raw_small h.test h.price).1

theorem C_small : Small s (t.C r z) := (h.raw_small h.test h.price).2

theorem U_small : Small s (t.U r z) := h.C_small.carry _

theorem B_small : Small s (t.B r z) := by
  rw [t.B_zero]
  exact h.C_small.duo h.C_wide.reg _ _

theorem B_profile : Profile 0 (t.B r z) := by
  have p := h.C_wide.toProfile
  have f := h.valid.field
  have k := f.flo_D2 p.reg p.bar.reg p.flo p.bar.flo
  rw [add_neg_cancel] at k
  exact ⟨f.reg_D2 p.reg p.bar.reg,h.B_small.short,k⟩

private theorem conj_answer :
    (t.C r.opp (-z), (t.D r.opp (-z) : KC)) = (bar (t.C r z), (t.D r z : KC)) := by
  have f := h.valid.field
  have c := f.clean_bar h.clean
  rw [bar_zero,map_one,KC.conj_ofK] at c
  rw [← h.opp.answer,h.Y_opp]
  exact f.answer_of_clean c

theorem C_opp : t.C r.opp (-z) = bar (t.C r z) :=
  congrArg Prod.fst h.conj_answer

theorem D_opp : t.D r.opp (-z) = t.D r z :=
  (KC.ofK_inj ..).mp (congrArg Prod.snd h.conj_answer)

theorem B_opp : t.B r.opp (-z) = t.B r z := by
  rw [Piano.B,Piano.B,h.C_opp,bar_bar,h.valid.field.D2_comm]

theorem B_real : bar (t.B r z) = t.B r z := by
  have p := h.C_wide.reg
  have f := h.valid.field
  rw [Piano.B,← f.D2_bar p p.bar,bar_bar,f.D2_comm]

theorem rev_C (g : t.G.Reversible) : revF (t.C r z) = bar (t.C r z) := by
  have f := h.valid.field
  have c := f.clean_rev g h.clean
  rw [h.rev_Y,revF_zero,← h.Y_opp] at c
  have e := f.answer_of_clean c
  rw [h.opp.answer,h.C_opp] at e
  exact congrArg Prod.fst e.symm

theorem rev_B (g : t.G.Reversible) : revF (t.B r z) = t.B r z := by
  have p := h.C_wide.reg
  have m := h.plays.tile.sym
  have f := h.valid.field
  rw [Piano.B, ← f.D2_rev g p p.bar m m.bar, ← bar_revF,h.rev_C g,bar_bar,f.D2_comm]

theorem shifted :
    Plays t.G s.bandR s.bandR (t.tap r z).lab
      (carry (t.shift r z) (s.dual (s.baseNote r))) 0 1
      (carry (t.shift r z) (t.U r z)) (t.D r z : KC) := by
  rw [← t.Y_eq,t.carry_U]
  exact h.plays

/-- Return the column to a plane solve with operator-difference source. -/
theorem played_base :
    Plays s.rest s.bandR s.bandR (s.baseNote r).lab (s.dual (s.baseNote r))
      (feed s.rest t.G (t.shift r z) (t.U r z)) 1 (t.U r z) (t.D r z : KC) := by
  have p := h.shifted
  rw [← carry_zero (t.shift r z)] at p
  have q := Plays.uncarried s.rest p.toSolution h.U_wide
  rw [zero_add] at q
  exact q

end Hit

/-! ## Holomorphy -/

def scopeK (s : Stage) : Set K := {z | Price (range s) z}

namespace Stand

variable (h : Stand t w r)
include h

theorem arc {x : K → K} (hx : Arc x) (d : Set.MapsTo x delta (scopeK s)) :
    Arc (fun z => t.U r (x z)) ∧ Arc (fun z => t.D r (x z)) :=
  have a := Slide.arc_col (fun _ hz => (h.hit (d hz)).slide)
    (t.arc_shift r hx) h.tone.ne (fun _ hz => (h.hit (d hz)).shifted)
  ⟨a.1,a.2.re.congr (fun _ _ => KC.ofK_re _)⟩

theorem U_hol : Hol (t.U r) (scopeK s) := fun _ hx d => (h.arc hx d).1

theorem D_hol : Hol (t.D r) (scopeK s) := fun _ hx d => (h.arc hx d).2

theorem B_hol : Hol (t.B r) (scopeK s) := fun _ hx d =>
  (arc_duo (h.U_hol hx d) (fun _ hz => (h.hit (d hz)).U_wide.reg)
    (t.arc_shift r hx) t.G).congr (fun _ _ => (t.B_eq ..).symm)

end Stand

/-! ## Comparing columns -/

namespace Hit
open scoped XPay

variable (h : Hit t w r z)
include h

theorem Y_price : Price (-s.bandR) (t.Y r z) :=
  h.raw_pin_price h.test h.price

theorem Y_close {e} (pe : Price e z) (cap : e ≤ s.fy 0.49) :
    Price (e-4*s.bandR) (t.Y r z - s.dual (t.tap r z)) :=
  h.raw_pin_close h.test h.price pe cap

/-- Comparison to the wave at the plane zero. -/
theorem base {e} (pe : Price e z) (cap : e ≤ s.fy 0.49) :
    Price (e-2*fee s) (t.U r z - s.wave (s.baseNote r)) ∧
      Price (e-2*fee s) (t.D r z) := by
  have p := h.slide.route.follow (h.close.mono cap) h.tone.toSpan h.slide.link
    (h.shift_price h.test h.price pe cap) h.start .zero (fun k => (h.tone.ne k).elim)
    h.tone.price_wave
  rw [← t.Y_eq,carry_zero,h.answer] at p
  have c := p.mono (show e-2*fee s ≤ _ by eprice [s.weight_pos])
  constructor
  · rw [Piano.U,← uncarry (t.shift r z) (s.wave _),← carry_sub]
    exact price_carry _ c.fst
  · simpa only [Prod.snd_sub,sub_zero,KC.ofK_re] using c.snd.re

theorem U_price : Price (-5*s.bandR) (t.U r z) := by
  rw [← sub_add_cancel (t.U r z) (s.wave (s.baseNote r))]
  exact ((h.base h.price (by xpay s.weight_pos [])).1.mono
    (by xpay s.weight_pos [])).add h.tone.price_wave

theorem C_price : Price (-5*s.bandR) (t.C r z) := by
  rw [← t.carry_U]; exact price_carry _ h.U_price

theorem D_price : Price 0 (t.D r z) :=
  (h.base h.price (by xpay s.weight_pos [])).2.mono (by xpay s.weight_pos [])

theorem B_price : Price (-252*s.bandR) (t.B r z) := by
  rw [t.B_zero]
  exact (h.close.right.price_duo h.tapTone.toSpan h.C_wide h.C_price .zero).mono (by karith)

/-- Compare at different backgrounds, carriers and slots. -/
theorem compare {e} {G : Rest} {ξ l : Label} {Y u : MF} {a : K}
    (pair : Match s.bandR e G t.G) (span : Span s.toPlane w s.bandR s.bandR l)
    (link : Link s.bandR ξ l (t.tap r z).lab)
    (shift : Price (e-s.bandR) ξ)
    (left : Route G s.bandR s.bandR l Y (fee s)) (ne : Y ≠ 0)
    (sol : Plays G s.bandR s.bandR l Y 0 1 u (a : KC))
    (slot : Price (e-4*s.bandR) (Y - carry (-ξ) (t.Y r z))) :
    Price (e-2*fee s) (u - carry (-ξ) (t.C r z)) ∧ Price (e-2*fee s) (a-t.D r z) := by
  have right : t.G.Solution (t.tap r z).lab (carry ξ (carry (-ξ) (t.Y r z)))
      (carry ξ 0) 1 (carry ξ (carry (-ξ) (t.C r z))) (t.D r z : KC) := by
    rw [recarry,carry_zero,recarry]; exact h.plays.toSolution
  have pair' := pair.mono (show e-4*s.bandR ≤ e by karith [h.nonneg])
  have p := (pair'.compare span link (shift.mono (by karith [h.nonneg])) left
    (fun k => (ne k).elim) (light_carry _ h.route.slot_light)
    (link.symm.wide h.Y_wide) slot.sub_symm .zero (fun k => (ne k).elim)
    right (link.symm.wide h.C_wide) ((price_carry _ h.C_price).pair
      (h.D_price.ofK.mono (by karith [h.nonneg])))).sub_symm
  rw [left.identify sol .zero] at p
  have q := p.mono (show e-2*fee s ≤ _ by eprice [s.weight_pos])
  exact ⟨q.fst,price_K_sub q.snd⟩

theorem C_close {e} (pe : Price e z) (cap : e ≤ s.fy 0.49) :
    Price (e-2*fee s) (t.C r z - s.wave (t.tap r z)) := by
  have c := h.tapTone
  have q := h.compare (h.close.mono cap) c.toSpan .refl .zero
    (h.probeTap.route h.toScene) c.ne c.plays
  rw [neg_zero,zero_carry,zero_carry] at q
  exact (q (h.Y_close pe cap).sub_symm).1.sub_symm

end Hit

/-! ## Two keyboards

The two-reed accounting here permits comparing at the *same*
label even though the skew changes.
-/

/-- Keyboards at relative agreement price e. -/
structure Duet (t t' : Piano s) (w e : ℝ) : Prop where
  left : Setup t w
  right : Setup t' w
  pair : Match s.bandR e t.G t'.G
  skew : Price e (t.skew-t'.skew)

/-- Two test reeds. -/
structure Couple (t t' : Piano s) (w e : ℝ) (r v : Reed) : Prop extends Duet t t' w e where
  twin : Twin s r v e
  first : s.TestReed r
  last : s.TestReed v

/-- Comparing two taps. -/
structure Chord (t t' : Piano s) (w e : ℝ) (r v : Reed) (z z' : K) : Prop
    extends Couple t t' w e r v where
  price : Price (range s) z
  price' : Price (range s) z'
  diff : Price e (z-z')

variable {e d : ℝ}

theorem Setup.duet (h : Setup t w) : Duet t (ideal s) w (s.fy 0.49) :=
  ⟨h,h.idealSetup,h.close.symm,by rw [ideal_skew,sub_zero]; exact h.skew⟩

theorem Twin.mono (a : Twin s r v e) (le : d ≤ e) : Twin s r v d :=
  {a with diff := a.diff.mono le}

theorem Duet.mono (m : Duet t t' w e) (le : d ≤ e) : Duet t t' w d :=
  ⟨m.left,m.right,m.pair.mono le,m.skew.mono le⟩

theorem Duet.same (m : Duet t t' w e) (hr : s.TestReed r) : Couple t t' w e r r :=
  ⟨m,.refl,hr,hr⟩

theorem Stand.compare (h : Stand t w r) :
    Couple t (ideal s) w (s.fy 0.49) r r :=
  h.duet.same h.test

namespace Couple

variable (m : Couple t t' w e r v)
include m

theorem mono (le : d ≤ e) : Couple t t' w d r v :=
  ⟨m.toDuet.mono le, m.twin.mono le,m.first,m.last⟩

theorem fst : Stand t w r := m.left.stand m.first

theorem snd : Stand t' w v := m.right.stand m.last

theorem nonneg : 0 ≤ s.bandR := m.left.nonneg

theorem unison (p : Price (range s) z) : Chord t t' w e r v z z :=
  ⟨m,p,p,by rw [sub_self]; exact .zero⟩

theorem base : Price (e-s.bandR) (s.baseKey r-s.baseKey v) :=
  (m.twin.base m.left.toScene m.first m.last).sub_symm.mono (by karith)

end Couple

namespace Chord

variable (m : Chord t t' w e r v z z')
include m

theorem plus {δ} (p : Price (range s) δ) :
    Chord t t' w e r v (z+δ) (z'+δ) :=
  ⟨m.toCouple,m.price.add p,m.price'.add p,by rw [add_sub_add_right_eq_sub]; exact m.diff⟩

theorem one : Hit t w r z := m.fst.hit m.price

theorem two : Hit t' w v z' := m.snd.hit m.price'

theorem key_motion : Price (e-s.bandR) (s.τ*z-s.τ*z') := by
  rw [← mul_sub]
  exact (m.left.time.1.mul m.diff).mono (by eprice [s.weight_pos])

theorem key_diff : Price (e-s.bandR) (key s r z - key s v z') := by
  rw [key,key,add_sub_add_comm]
  exact m.base.add m.key_motion

theorem transverse : Price (e-s.bandR) ((t.tap r z).b - (t'.tap v z').b) := by
  change Price _ (r.B + t.skew*key s r z - (v.B + t'.skew*key s v z'))
  rw [add_sub_add_comm]
  refine (m.twin.diff.sub_symm.mono (by karith [m.nonneg])).add
    (Price.sub_trans (b:=t'.skew*key s r z) ?_ ?_)
  · rw [← sub_mul]
    exact (m.skew.mul (m.left.key_z m.first m.price)).mono (by karith)
  · rw [← mul_sub]
    exact (m.right.skew.mul m.key_diff).mono (by eprice [s.weight_pos])

local notation "ξ" => (Note.lab (Piano.tap t' v z') - Note.lab (Piano.tap t r z))

theorem shift : Price (e-s.bandR) ξ :=
  ⟨⟨m.transverse.sub_symm,show Price _ (v.q-r.q) by
    rw [m.twin.charge,sub_self]; exact .zero⟩,m.key_diff.sub_symm⟩

theorem link : Link s.bandR ξ (t.tap r z).lab (t'.tap v z').lab :=
  ⟨sub_eq_zero.mpr m.twin.charge,
   (m.two.probeTap.lab_price m.right.toScene).sub (m.one.probeTap.lab_price m.left.toScene),
   sub_add_cancel ..⟩

theorem slot :
    Price (e-4*s.bandR) (t.Y r z - carry (-ξ) (t'.Y v z')) := by
  let η := (s.baseNote v).lab - (s.baseNote r).lab
  have label : t.shift r z = -ξ+t'.shift v z'+η := by
    rw [← t.shift_lab,← t'.shift_lab]
    unfold η
    abel
  rw [t.Y_eq,t'.Y_eq,label,carry_carry, ← carry_carry _ η, ← carry_sub]
  exact price_carry _ (m.twin.align m.left.toScene m.first m.last).dual.sub_symm

theorem raw :
    Price (e-2*fee s) (t.C r z - carry (-ξ) (t'.C v z')) ∧
      Price (e-2*fee s) (t.D r z - t'.D v z') :=
  m.two.compare m.pair m.one.tapTone.toSpan m.link m.shift m.one.route m.one.Y_ne
    m.one.plays m.slot

theorem B_diff : Price (e-3*fee s) (t.B r z - t'.B v z') := by
  have slack : e-2*fee s ≤ e := by eprice [s.weight_pos]
  rw [t.B_zero,t'.B_any v z' ξ]
  apply Price.mono ((m.pair.mono slack).duo_pair m.one.tapTone.toSpan m.one.C_wide
    (m.link.symm.wide m.two.C_wide) ⟨m.one.C_price,price_carry _ m.two.C_price,
      m.raw.1.mono (by karith [m.nonneg])⟩
      ⟨Price.zero,m.link.price,by
        rw [zero_sub]; exact m.shift.neg.mono (by karith [slack])⟩).diff
  eprice [s.weight_pos]

end Chord

namespace Duet

variable (m : Duet t t' w e) {n : Note} (hn : s.Tuned n)
include m hn

theorem twin_note : Twin s (t.keys.reed n) (t'.keys.reed n) (e-s.bandR) :=
  ⟨rfl,rfl,rfl,by
    change Price _ ((n.b-t'.skew*n.key)-(n.b-t.skew*n.key))
    rw [sub_sub_sub_cancel_left, ← sub_mul]
    exact m.skew.mul ((probe hn).key m.left.toValid) |>.mono (by karith)⟩

theorem reed_note :
    Couple t t' w (e-s.bandR) (t.keys.reed n) (t'.keys.reed n) :=
  ⟨m.mono (by karith [m.left.nonneg]),m.twin_note hn,m.left.reed (probe hn),
    m.right.reed (probe hn)⟩

theorem note :
    Chord t t' w (e-3*s.bandR) (t.keys.reed n) (t'.keys.reed n)
      (t.off n) (t'.off n) := by
  have c := m.reed_note hn
  refine ⟨c.mono (by karith [m.left.nonneg]),m.left.off_range hn,m.right.off_range hn,?_⟩
  rw [Piano.off,Piano.off, ← sub_div,sub_sub_sub_cancel_left]
  exact (c.base.sub_symm.div m.left.time.2).mono (by eprice [s.weight_pos])

end Duet

/-! ## Plane variation

We need *exact* slope and column derivative at the plane zero.
The moving key has a simple effect on the analytic plane wave:
a phase multiplier in the clock variable alone. Thus we can
also see exactly how the raw slot reads against that wave. We
use the reality (reversibility) of this reading, making the
normalization defect second order as well.
-/

section Spin

variable {p : Plane} {l : Label} {σ : K} {u v : K4 → KC} {f : K → KC}

private theorem rotateD (hu : Reg u) (e : ∀ X, v X = f (X 3) * u X) (X) :
    Cal.D 2 v X = f (X 3) * Cal.D 2 u X := by
  let r : K4 := Pi.single 2 1
  have path : (fun t : K => v (X+t • r)) = (fun t => f (X 3) * u (X+t • r)) := by
    funext t; rw [e]; congr 2; simp [r]
  change difZ v X r = _
  rw [← difZ_line,path, ((HasDifZ.const (f (X 3))).mul
    (hasDifZ_line_iff.mpr ((hu.holAt X).hasDifZ r))).difZ, zero_mul,zero_add]
  rfl

private theorem rotateCirc (p : Plane) (l σ) (hu : Reg u)
    (e : ∀ X, v X = f (X 3) * u X) (X) :
    p.circD l σ v X = f (X 3) * p.circD l σ u X := by
  rw [Plane.circD,Plane.circD,rotateD hu e,e,mul_sub (f _),mul_smul_comm]

private theorem extend_rotate (hu : Reg u) (reg : Reg (p.extend l σ u))
    (e : ∀ X, v X = f (X 3) * u X) (X) :
    p.extend l σ v X = f (X 3) • p.extend l σ u X := by
  let d := mixed p l σ
  have c : Reg (d u) := by
    unfold d
    rw [funext (read_mixed p l σ u)]
    exact (Reg.const 2).mul (reg.entry 2 3)
  have e' (Z) : d v Z = f (Z 3) * d u Z := by
    unfold d mixed
    rw [rotateCirc p l σ hu e]; karith
  let e3 := ![(0:KC),0,0,1]
  let a := p.A (X 3)
  let b := difZ p.A (X 3) 1 / a
  let top w := KC.I * (p.circD l σ (d w) X + b • w X) / l.q
  have e'' : top v = f (X 3) * top u := by
    unfold top
    rw [rotateCirc p l σ c e',e, ← mul_smul_comm]
    karith
  have ext w : p.extend l σ w X =
      w X • Plane.circ σ a + (d w X / 2) • EE.sym (Plane.pol σ a) e3 +
      (top w / 4) • EE.sym e3 e3 := rfl
  rw [ext,ext,e'',e',e,smul_add,smul_add]
  simp only [mul_div_assoc,mul_smul]

/-- Change just the key. -/
def turn (n : Note) (δ : K) : Note :=
  (n.1,n.spin,n.level,n.key+δ)

private theorem phase_turn (p : Plane) (n : Note) (δ X) :
    p.phase (turn n δ).lab n.spin X = δ*p.θ (X 3) + p.phase n.lab n.spin X := by
  have t : p.tune (turn n δ).lab n.spin = δ + p.tune n.lab n.spin := by
    unfold Plane.tune
    rw [← add_assoc,← add_assoc,add_comm δ]
    rfl
  simp only [Plane.phase,t,add_mul]
  rw [add_left_comm]
  rfl

private theorem wave_turn {n : Note} (b : Reg (p.basis n)) (c : Reg (p.wave n)) (δ X) :
    p.wave (turn n δ) X = KC.phase (δ*p.θ (X 3)) • p.wave n X := by
  refine extend_rotate b c (v:=p.basis (turn n δ)) (f:=fun y => KC.phase (δ*p.θ y))
    (fun Z => ?_) X
  have g : p.phase (turn n δ).lab (turn n δ).spin Z =
      δ*p.θ (Z 3) + p.phase n.lab n.spin Z :=
    phase_turn ..
  simp only [Plane.basis,g,KC.phase_add,mul_smul_comm]
  rfl

end Spin

theorem integral_mul_KC {A : Type} (μ : MeasureZ A) (c : KC) (f : A → KC) :
    (∫ᶻ x, c * f x ∂μ) = c * integralZ μ f :=
  (map_integralZ μ f (LinearMap.mulLeft K c)).symm

theorem conj_int {A : Type} (μ : MeasureZ A) (f : A → KC) :
    conj (integralZ μ f) = ∫ᶻ x, conj (f x) ∂μ :=
  map_integralZ μ f {
    toFun := conj
    map_add' := map_add _
    map_smul' := fun a b => by rw [KC.smul_def,map_mul, KC.conj_ofK,KC.smul_def]; rfl
  }

theorem pair_scale (c : KC) (a b : KM) : EE.pair a (c • b) = c * EE.pair a b := by
  simp only [EE.pair,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

section Pure

local notation "wav" => Piano.tap (ideal s) r

theorem pure_tap (s : Stage) (r z) :
    (ideal s).tap r z = turn (s.baseNote r) (s.τ*z) := by
  change ((r.B+(ideal s).skew*_,_),_,_,_) = _
  rw [ideal_skew,zero_mul,add_zero]
  rfl

theorem pure_gap : s.Λ (wav z) = s.τ*z := by
  rw [pure_tap]; exact add_sub_cancel_left ..

def whisper (s : Stage) (z y : K) := KC.phase (s.τ*z*(s.θ y-y))

/-- Key-shifted ideal wave, shift carrier removed. -/
def chime (s : Stage) (r : Reed) (z) :=
  carry (-(ideal s).shift r z) (s.wave ((ideal s).tap r z))

namespace Stand

variable (h : Stand (ideal s) w r)
include h

theorem pure_wave (z X) :
    s.wave (wav z) X = KC.phase (s.τ*z*s.θ (X 3)) • s.wave (s.baseNote r) X := by
  rw [pure_tap]
  exact wave_turn h.tone.basis.reg h.tone.wave.reg _ _

theorem chime_wave (z X) :
    chime s r z X = whisper s z (X 3) • s.wave (s.baseNote r) X := by
  rw [chime,carry,h.pure_wave,Piano.shift,ideal_skew,zero_mul,← mul_smul]
  change (KC.phase (-0*X 0 + -0*X 1 + -(s.τ*z)*X 3) * _) • _ = _
  rw [← KC.phase_add,whisper]
  congr 2; karith

theorem obs_formula (z) :
    listen (s.dual (s.baseNote r)) (chime s r z) =
      ∫ᶻ t, whisper s z (2*K.pi*t) * s.clockRate (2*K.pi*t) ∂unitZ := by
  refine integralZ_congr fun t _ => ?_
  rw [← h.tone.analysis.meter,← integral_mul_KC]
  exact integralZ_congr fun _ _ => by dsimp only; rw [h.chime_wave,pair_scale]; rfl

theorem obs_flip (z) :
    conj (listen (s.dual (s.baseNote r)) (chime s r z)) =
      listen (s.dual (s.baseNote r)) (chime s r (-z)) := by
  rw [h.obs_formula,h.obs_formula,conj_int]
  exact integralZ_congr fun _ _ => by
    rw [map_mul,KC.conj_ofK,whisper,whisper,KC.conj_phase,mul_neg,neg_mul]

private theorem phase_bound (p : Price e z) (y) :
    Price (e-s.bandR) (whisper s z y - 1) := by
  rw [whisper,← KC.phase_zero]
  have f := phase_lip (show Price (-s.bandN+e+0) (s.τ*z*(s.θ y-y)-0) by
    rw [sub_zero]; exact (h.time.1.mul p).mul (h.plane.bounds.θ y).price)
  exact f.diff.mono (by eprice [s.weight_pos])

theorem curvature (p : Price e z) :
    Price (2*e-7*s.bandR) ((chime s r z-s.wave (s.baseNote r)) +
      (chime s r (-z)-s.wave (s.baseNote r))) := by
  intro X
  simp only [Pi.add_apply,Pi.sub_apply,h.chime_wave]
  let c := whisper s z (X 3)
  let b := whisper s (-z) (X 3)
  have cb : c*b = 1 := by
    unfold c b whisper
    rw [← KC.phase_add,mul_neg,neg_mul,add_neg_cancel,KC.phase_zero]
  have id' (u : KM) : c • u - u + (b • u - u) = (-((c-1)*(b-1))) • u := by
    rw [show -((c-1)*(b-1)) = c-1+(b-1) by karith [cb],
      add_smul,sub_smul,sub_smul,one_smul]
  rw [id']
  exact (((h.phase_bound p _).mul (h.phase_bound p.neg _)).neg.smul
    (h.tone.price_wave.apply X)).mono (by karith)

end Stand

theorem obs :
    listen (s.dual (s.baseNote r)) (chime s r z) =
      listen ((ideal s).Y r z) (s.wave (wav z)) := by
  rw [Piano.Y_eq,chime,← listen_carry ((ideal s).shift r z),recarry]

namespace Hit

variable (h : Hit (ideal s) w r z)
include h

theorem chime_wide : Wide s.bandR (s.baseNote r).lab (chime s r z) :=
  h.slide.link.symm.wide h.tapTone.wave

theorem obs_even :
    listen (s.dual (s.baseNote r)) (chime s r (-z)) =
      listen ((ideal s).Y r z) (s.wave (wav z)) := by
  rw [← h.obs_flip,obs, ← listen_bar_bar, ← h.rev_Y, ← h.tapTone.analysis.rev_wave]
  exact listen_revF h.Y_wide.toProfile h.tapTone.wave.toProfile

theorem obs_defect (p : Price e z) :
    Price (2*e-9*s.bandR) (listen ((ideal s).Y r z) (s.wave (wav z)) - 1) := by
  have f := h.tone
  have g := f.wave.reg
  have pp := (price_pairings f.dual.reg ((h.chime_wide.reg.sub g).add
    ((h.hit h.price.neg).chime_wide.reg.sub g)) (f.support f.dual.within)
    f.price_dual (h.curvature p)).1
  rw [listen_add_right,listen_sub_right,listen_sub_right,f.analysis.obs,h.obs_even,
    obs,← two_mul] at pp
  have half : Price 0 (2:KC)⁻¹ := by zprice []
  have q := half.mul pp
  rw [inv_mul_cancel_left₀ (by norm_num)] at q
  exact q.mono (by karith)

theorem pure_slot (p : Price e z) :
    Price (e-4*s.bandR) (s.dual (wav z) - (ideal s).Y r z) := by
  have al : Align s.toPlane w s.bandR e (s.baseNote r) (wav z) :=
    ⟨h.tone,h.tapTone,rfl,rfl,rfl,by
      rw [(ideal s).shift_lab,Piano.shift,ideal_skew,zero_mul]
      exact ⟨⟨.zero,.zero⟩,(h.time.1.mul p).mono (by eprice [s.weight_pos])⟩⟩
  rw [Piano.Y_eq, ← (ideal s).shift_lab]
  exact al.dual

/-- Exact linear approximation at the pure zero, with wave given
by phase rotation. -/
theorem pure_linear (p : Price e z) :
    Price (2*e-2*fee s) ((ideal s).C r z - s.wave (wav z)) ∧
      Price (2*e-2*fee s) ((ideal s).D r z - 2*r.q*s.τ*z) := by
  let A : KC := (2*r.q*s.τ*z : K)
  have g := h.tapTone
  have sol := g.plays.switch h.route.slot_light g.analysis.dual_light
    (fun a => (h.Y_ne a).elim)
  rw [pure_gap,← mul_assoc,listen_sub_left,g.analysis.obs,sub_sub_cancel] at sol
  -- Subtract the two solutions; source now second order
  have dsol := h.plays.sub sol h.valid
  rw [sub_sub_cancel] at dsol
  have f : Tile s.bandR s.bandR (wav z).lab (A • (s.dual (wav z)-(ideal s).Y r z)) :=
    Tile.smul (Tile.sub ⟨g.dual,g.analysis.dual_light.sym⟩
      ⟨h.Y_wide,h.route.slot_light.sym⟩) _
  have cheap : Price (-s.bandR+e) A := (h.model.1.mul p).ofK
  have res := (h.route.quote dsol f (p:=2*e-9*s.bandR)
    ((cheap.smul (h.pure_slot p)).mono (by karith [h.nonneg])) (h.obs_defect p).sub_symm).mono
    (show 2*e-2*fee s ≤ _ by eprice [s.weight_pos])
  exact ⟨res.fst,price_K_sub res.snd⟩

end Hit

theorem of_second {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    [PriceGroup A] [PriceSMul K A] {r₀ fee : ℝ} {f g : K → A}
    (h : ∀ ⦃z⦄, Price r₀ z → ∀ ⦃e⦄, Price e z → Price (2*e-fee) (f z-g z))
    {a} (hg : HasDifZ g 0 1 a) :
    f 0 = g 0 ∧ HasDifZ f 0 1 a := by
  have hz : f 0 = g 0 := eq_of_price fun p =>
    (h .zero (e:=(p+fee)/2) .zero).mono (by karith)
  have u : HasDifZ (fun z => f z - g z) 0 1 0 := by
    intro p
    refine ⟨max r₀ (p+fee),fun z pz nz => ?_⟩
    dsimp only
    rw [hz,sub_self,sub_zero,sub_zero,smul_eq_mul,mul_one,zero_add]
    obtain ⟨e,pe⟩ := exists_exact nz
    have m := max_le_iff.mp (pe.price_iff.mp pz)
    exact (pe.low.inv.smul (h (pz.mono (le_max_left ..)) pe.price)).mono (by karith [m.2])
  refine ⟨hz,?_⟩
  simpa only [sub_add_cancel,zero_add] using u.add hg

private theorem phase_linear (τ a : K) (x : KM) :
    HasDifZ (fun z => KC.phase (τ*z*a) • x) 0 1 (((τ*a) • KC.I) • x) := by
  have p : HasDifZ (fun z => KC.phase (τ*z*a)) 0 1 ((τ*a) • KC.I) := by
    have t := (((HasDifZ.const τ).mul HasDifZ.id).mul (HasDifZ.const a)).phase (x:=0) (u:=1)
    rw [KC.smul_def,mul_comm]
    simpa only [zero_mul,zero_add,mul_one,mul_zero,add_zero,KC.phase_zero,one_mul] using t
  exact p.linear {
    toFun := (· • x)
    map_add' := fun _ _ => add_smul ..
    map_smul' := fun _ _ => smul_assoc ..
  }

namespace Stand

variable (h : Stand (ideal s) w r)
include h

theorem pure_D : (ideal s).D r 0 = 0 ∧ HasDifZ ((ideal s).D r) 0 1 (2*r.q*s.τ) := by
  simpa only [mul_zero,mul_one,zero_mul,zero_add] using
    of_second (fun _ pz _ p => ((h.hit pz).pure_linear p).2)
      ((HasDifZ.const (2*r.q*s.τ)).mul HasDifZ.id)

theorem pure_C (X) :
    (ideal s).C r 0 X = s.wave (s.baseNote r) X ∧
    HasDifZ (fun z => (ideal s).C r z X) 0 1
      (((s.τ*s.θ (X 3)) • KC.I) • s.wave (s.baseNote r) X) := by
  have p {z} (pz : Price (range s) z) {e} (q : Price e z) :
      Price (2*e-2*fee s) ((ideal s).C r z X -
        KC.phase (s.τ*z*s.θ (X 3)) • s.wave (s.baseNote r) X) := by
    rw [← h.pure_wave]
    exact ((h.hit pz).pure_linear q).1.apply X
  simpa only [mul_zero,zero_mul,KC.phase_zero,one_smul] using
    of_second (f:=fun z => (ideal s).C r z X) @p (phase_linear _ _ _)

theorem pure_U (X) :
    HasDifZ (fun z => (ideal s).U r z X) 0 1
      (((s.τ*(s.θ (X 3)-X 3)) • KC.I) • s.wave (s.baseNote r) X) := by
  refine (of_second (r₀:=range s) (fee:=2*fee s) (fun z pz e p => ?_) (phase_linear _ _ _)).2
  change Price _ (_ - whisper s z _ • _)
  rw [← h.chime_wave]
  have q := price_carry (-(ideal s).shift r z) ((h.hit pz).pure_linear p).1
  rw [carry_sub] at q
  exact q.apply X

end Stand

theorem pure_Y : (ideal s).Y r 0 = s.dual (s.baseNote r) := by
  rw [Piano.Y_eq,Piano.ideal_shift_zero,zero_carry]

end Pure

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build
