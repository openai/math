module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysPrimMaster
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage.FieldKeyCap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FabCatalog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysSeats
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Book.SysBookProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.StampCalc

/-!
# Seating and assembly

ADS janchor, jfabric. We combine catalogs and seating rules, and keep an
assembly invariant. For the junction broker.

* `Union`: restoration weights giving Solo interpolation in both bands.
* `Stamped`: manufactured geometry and issue status at the current pilot.
* `Counter`: venue with the available background and frequency
  rules; we derive all the stock estimates here, including
  cancellation on low tests via polynomial approximation.
* Broker completed.

For the estimates with the prescribed-amplitude solver and
digit decoders, see Bank and its users.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Stamp

section

open Anchor (Step)
open ZoomCalc Soft Det
open scoped ZoomCalc.Tablet

variable [Zoom] [Request] [Design] [Forecast]

variable {s : Stage} {G : Rest} {t : Step} {u : Team} {X : ℝ}
variable {a b : Album}

structure Union (a : Album) (s : Stage) where
  west : Reed → a.Wave → K
  east : Reed → a.Wave → K
  r : a.Restores s .soloR west
  t : a.Restores s .soloT east

namespace Union

def crew (o : ℤˣ) : Team := if o = 1 then .soloT else .soloR

def F (w : Union a s) (o : ℤˣ) := if o = 1 then w.east else w.west

theorem restores (w : Union a s) (o : ℤˣ) : a.Restores s (crew o) (w.F o) := by
  unfold crew F
  split
  · exact w.t
  · exact w.r

def pay (w : Union a s) (i j : a.Wave) : K :=
  if (a.team i).single then 0
  else w.F (a.side i) (a.reed s i) j

variable {e : InAlbum a b}

open Classical in
def extend (e : InAlbum a b) (f : Reed → a.Wave → K) (r : Reed) (i : b.Wave) :=
  ∫ᶻ j, if e.wave j = i then f r j else 0 ∂tabZ a.Wave

omit [Request] [Design] [Forecast] in
theorem extend_zero {f : Reed → a.Wave → K} {r i} (hi : i ∉ Set.range e.wave) :
    extend e f r i = 0 :=
  tabInt_zero fun j => ite_eq_right (fun h => hi ⟨j,h⟩)

theorem lifts_eval (ha : a.Atlas s) (P : MvPolynomial (Fin 4) KC) :
    Lifts (fun i => P.eval (fun j => ((a.reed s i).args j : KC))) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp only [MvPolynomial.eval_C]; exact .const _
  | add _ _ x y => simp only [map_add]; exact x.add y
  | mul_X _ j x =>
    simp only [map_mul, MvPolynomial.eval_X]
    apply x.mul
    apply LiftsOn.ofK
    fin_cases j
    · exact ha.lifts_reed.fst.snd
    · exact ha.lifts_reed.fst.snd.inv (fun i _ => (ha.low_q i).ne_zero)
    · exact ha.lifts_reed.fst.fst
    · exact ha.lifts_reed.snd.snd

variable [GenericTheory]

omit [Request] [Design] [Forecast] in
theorem extend_eq (e : InAlbum a b) (f : Reed → a.Wave → K) (r i) :
    extend e f r (e.wave i) = f r i := by
  rw [extend, tabInt_single i (fun _ h => ite_eq_right (fun v => h (e.wave.injective v))), ite_eq_left rfl]

theorem extend_restores (he : e.Respects) (ha : a.Atlas s)
    {f} (h : a.Restores s u f) : b.Restores s u (extend e f) where
  lifts := by
    classical
    unfold extend
    exact .tabIntOn (((LiftsOn.id.snd.post he.lifts_wave).eq LiftsOn.id.fst.snd).if_then_else
      (h.lifts.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ hx => hx.1)) (.const _))
  support r i hr hn := by
    obtain ⟨j,rfl⟩ : i ∈ Set.range e.wave := by
      by_contra v; exact hn (extend_zero v)
    rw [extend_eq] at hn
    rw [he.team, he.reed]
    exact h.support r j hr hn
  price r i hr := by
    by_cases hi : i ∈ Set.range e.wave
    · obtain ⟨j,rfl⟩ := hi
      rw [extend_eq]
      exact h.price r j hr
    · rw [extend_zero hi]
      exact .zero
  reproduce P r hd hr := by
    rw [h.reproduce P r hd hr]
    refine tabInt_inj he.lifts_wave e.wave.injective ?_ ?_ ?_
    · exact (h.lifts.comp (.pair (.const r) .id) (fun _ _ => hr)).ofK.mul (lifts_eval ha P)
    · intro i; rw [extend_eq, he.reed]
    · intro i hi; rw [extend_zero hi, KC.ofK_zero, zero_mul]

def post (w : Union a s) (he : e.Respects) (ha : a.Atlas s) : Union b s :=
  ⟨_, _, extend_restores he ha w.r, extend_restores he ha w.t⟩

theorem post_pay (w : Union a s) (he : e.Respects) (ha : a.Atlas s) (i j) :
    (w.post he ha).pay (e.wave i) (e.wave j) = w.pay i j := by
  simp only [pay, he.team, he.side, he.reed, post, F]
  split
  · rfl
  · split <;> exact extend_eq ..

end Union

/-- Pilot tuning invariant. Solo tuning is coarser, as we will slide
these waves after assembly. -/
structure Prepared (a : Album) (s : Stage) (G : Rest) : Prop where
  coarse (i) : (a.team i).single → Price (s.fy (s.v 110)) ((s.keys G).bias (a.note s i))
  tune (i) : ¬(a.team i).single →
    Price (s.reward (a.side i))
      ((s.keys G).bias (a.note s i) + (a.coupon s i).m₀ s * a.power (a.bond i))

theorem Prepared.append (h : Prepared a s G) (g : Prepared b s G) :
    Prepared (a.append b) s G where
  coarse
    | .inl i => h.coarse i
    | .inr i => g.coarse i
  tune := by
    rintro (i | i)
    · have he : (a.append b).coupon s (.inl i) = a.coupon s i :=
        (InAlbum.Respects.inl a b).coupon s i
      rw [he]; exact h.tune i
    · have he : (a.append b).coupon s (.inr i) = b.coupon s i :=
        (InAlbum.Respects.inr a b).coupon s i
      rw [he]; exact g.tune i

variable [Stencil] [Chime]

/-- Assembly invariant (at the current pilot). -/
structure Stamped (S : Seats) (s : Stage) (G : Rest) (t : Step) : Prop where
  pos : 0 < S.ratio
  scale : Bond.TrueScale s S.ratio
  master : S.Master s S.ratio
  restore : ∃ w : Union S.toAlbum s, S.fill = w.pay
  prepared : Prepared S.toAlbum s G

  res (i) : S.team i = .reserve → t ≠ .solo
  tan (i) : S.team i = .tanner → t = .tanner
  reserved : t ≠ .solo → S.Reserved s S.ratio
  tanned : t = .tanner → S.Tanned s S.ratio

def Kit (S : Seats) (s : Stage) (k : S.Net) : Prop :=
  ∃ r, TannerLayout S.toAlbum s k r

@[instance_reducible] def office : Casting where
  ready := Stamped
  chair := Kit

omit [Stencil] [Chime] in
theorem power_bond (ha : a.Valid s) (i) :
    Price (2 * (s.amplitude (a.weight i) - s.ny 10)) (a.power (a.bond i)) := by
  rw [Album.power, ← ha.weight_bond i]
  have amp (j) : Price (s.amplitude (a.weight j) - s.ny 10) (a.amp j) := by
    by_cases h : a.weight j = .tanPort
    · rw [h]; exact ha.port_price j h
    · exact (ha.amp_price j h).price.mono (sub_le_self _ (by stamp_price s.weight_pos))
  simpa only [Nat.cast_ofNat] using (amp (a.bond i)).pow 2

omit [Stencil] [Chime] in
theorem prepared [BondTheory] (hs : s.Valid) (hx : Bond.TrueScale s X) (h : a.Issue s X G u) :
    Prepared a s G where
  tune i hi := (h.bias i).mono (by
    unfold Book.side Params.reward
    unfold Book.team at hi
    generalize a.weight i = w at *
    cases w <;>
      simp [Params.amplitude, Weight.side, Weight.team, Team.side, Team.single] at hi ⊢ <;>
      stamp_price s.weight_pos)
  coarse i _ := by
    have m := ((BondTheory.coupons hs hx (range_pole s _)).m₀_price _ (h.master.pairs i)).1
    rw [← add_sub_cancel_right ((s.keys G).bias (a.note s i))
      ((a.coupon s i).m₀ s * a.power (a.bond i))]
    refine ((h.bias i).mono ?_).sub ((m.mul (power_bond h.master.valid i)).mono ?_)
    · cases a.weight i <;> simp [Params.amplitude] <;> stamp_price s.weight_pos
    · cases a.weight i <;> simp [Params.amplitude, Params.pole] <;> stamp_price s.weight_pos

variable [GenericTheory] [BookTheory] [BondTheory] [CatalogMaker]

theorem seed (hs : s.Valid) (hg : Calm s G) : ∃ S, Stamped S s G .solo := by
  obtain ⟨x,hp,hx⟩ := BondTheory.scale s hs
  obtain ⟨l,L,f,F⟩ := CatalogMaker.solo hs hp hx hg.timber (.inl rfl)
  obtain ⟨r,R,g,H⟩ := CatalogMaker.solo hs hp hx hg.timber (.inr rfl)
  have hd : l.Apart r.toBook := fun i j => by rw [L.only, R.only]; decide
  have hl := L.master.valid
  have hr := R.master.valid
  let w : Union (l.append r) s :=
    ⟨_, _, Union.extend_restores (.inl l r) (hl.atlas hs) F,
      Union.extend_restores (.inr l r) (hr.atlas hs) H⟩
  have teams (i) : (l.append r).team i = .soloR ∨ (l.append r).team i = .soloT :=
    match i with
    | .inl i => .inl (L.only i)
    | .inr i => .inr (R.only i)
  exact ⟨⟨l.append r, x, w.pay⟩, hp, hx, L.master.append R.master hd (hl.appendAlbum hr hd hs),
    ⟨w,rfl⟩, (prepared hs hx L).append (prepared hs hx R),
    fun i hi => by have h := teams i; rw [hi] at h; cases h <;> contradiction,
    fun i hi => by have h := teams i; rw [hi] at h; cases h <;> contradiction,
    fun h => (h rfl).elim, nofun⟩

theorem advance {S : Seats} {t'}
    (h : Stamped S s G t) (hs : s.Valid) (hg : Calm s G) (next : t.Next t') :
    ∃ (a : Album) (u : S.Update a),
      a.Valid s ∧ a.Only t'.arrival ∧ S.Agrees a u ∧ Stamped (S.extend a u) s G t' := by
  obtain ⟨a,f,fr,ft⟩ : ∃ a : Album, a.Issue s S.ratio G t'.arrival ∧
      (t' = .reserve → a.Reserved s S.ratio) ∧ (t' = .tanner → a.Tanned s S.ratio) := by
    cases next
    · obtain ⟨a,w,z⟩ := CatalogMaker.reserve hs h.pos h.scale hg.timber
      exact ⟨a,w,fun _ => z,nofun⟩
    · obtain ⟨a,w,z⟩ := CatalogMaker.tanner hs h.pos h.scale hg.timber
      exact ⟨a,w,nofun,fun _ => z⟩
  have vacancy (i) : S.team i ≠ t'.arrival := by
    cases next
    · exact fun hi => h.res i hi rfl
    · exact fun hi => by cases h.tan i hi
  have hd : S.Apart a.toBook := fun i j => by rw [f.only]; exact vacancy i
  have vl := h.master.valid
  have vr := f.master.valid
  have el := InAlbum.Respects.inl S.toAlbum a
  have er := InAlbum.Respects.inr S.toAlbum a
  have full := BookTheory.full_inr (b := a.toBook) vl.toStructural vacancy
  obtain ⟨w,hw⟩ := h.restore
  let w' := w.post el (vl.atlas hs)
  refine ⟨a, w'.pay, vr, f.only, ?_, h.pos, h.scale,
    h.master.append f.master hd (vl.appendAlbum vr hd hs), ⟨w',rfl⟩,

    h.prepared.append (prepared hs h.scale f), ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hw]
    exact w.post_pay el (vl.atlas hs) i j
  · cases next <;> intro i _ <;> decide
  · cases next
    · rintro (i | i) hi
      · cases h.tan i hi
      · cases (f.only i).symm.trans hi
    · exact fun _ _ => rfl
  · cases next
    · intro _ b e m h1 h2
      exact fr rfl _ m (er.trans h1) (full.trans h2 h1.toRespects)
    · intro _ b e m h1 h2
      apply h.reserved (by decide) _ m (el.trans h1)
      exact (BookTheory.full_inl vr.toStructural
        (fun i => by rw [f.only]; decide)).trans h2 h1.toRespects
  · intro htan
    cases next
    · cases htan
    · intro b e m h1 h2
      exact ft rfl _ m (er.trans h1) (full.trans h2 h1.toRespects)

namespace Stamped

omit [GenericTheory] [BookTheory] [BondTheory] [CatalogMaker]

variable {S : Seats} (h : Stamped S s G t)
include h

theorem layout (ht : t ≠ .solo) :
    ∃ r, ReserveLayout S.toBook s S.ratio r :=
  h.reserved ht _ h.master (.refl _) (.refl _)

theorem final (ht : t = .tanner) :
    S.Quarters ∧ ∃ k : S.Net, Kit S s k ∧ k.Valid s := by
  obtain ⟨q,k,r,hv,hk⟩ := h.tanned ht _ h.master (.refl _) (.refl _)
  exact ⟨q,k,⟨r,hk⟩,hv⟩

theorem floor (i) (hi : ¬(S.team i).single) :
    s.reward (S.side i) ≤ t.floor s.toParams - s.fy 1 - s.fy 10 := by
  change s.reward (S.team i).side ≤ _
  generalize he : S.team i = u at hi ⊢
  cases u
  · exact (hi rfl).elim
  · have r := h.res i he
    cases t
    · exact (r rfl).elim
    all_goals
      simp [Params.reward, Team.side, Step.floor]
      stamp_price s.weight_pos
  · exact (hi rfl).elim
  · rw [h.tan i he]
    simp [Params.reward, Team.side, Step.floor]
    stamp_price s.weight_pos

theorem move [ModeTheory] (hs : s.Valid) (hg : Calm s G) {G' δ} (hg' : Calm s G')
    (d : t.floor s.toParams - s.fy 1 ≤ δ) (g : G.Close G' δ) :
    Stamped S s G' t ∧ Price (δ - s.fy 10) (S.carrier s G' - S.carrier s G) := by
  have comp := (ModeTheory.ensemble hs).lipschitz hg.timber hg'.timber
    g.lam (fun x _ => g.g x)
  have diff (i) := comp.bias (h.master.fresh i).toTuned
  refine ⟨{ h with prepared := ⟨?_,?_⟩ }, ?_⟩
  · intro i hi
    rw [← sub_sub_cancel ((s.keys G).bias (S.note s i)) ((s.keys G').bias _)]
    refine (h.prepared.coarse i hi).sub ((diff i).mono (le_trans ?_ (sub_le_sub d le_rfl)))
    cases t <;> dsimp only [Step.floor] <;> stamp_price s.weight_pos
  · intro i hi
    rw [← sub_sub_cancel ((s.keys G).bias (S.note s i)) ((s.keys G').bias _), sub_add_eq_add_sub]
    exact (h.prepared.tune i hi).sub ((diff i).mono ((h.floor i hi).trans (by linarith only [d])))
  · intro i
    simp only [Pi.sub_apply, Book.carrier]
    split
    · rw [neg_sub_neg]; exact diff i
    · rw [sub_zero]; exact .zero

end Stamped
end

section

open Anchor (Step)
open ZoomCalc Soft Det
open scoped ZoomCalc.Tablet

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {G : Rest} {b : Book}

/-! ## Micro shifts and carriers -/

theorem carrier_ann (h : b.Structural s) :
    Pod.Annihilates b (b.carrier s G) := by
  intro m hm
  apply hm.dot_zero
  · intro i
    refine (Word.dot_congr _ ?_).trans (Word.dot_zero _)
    intro k hk
    unfold Book.carrier
    rw [h.lock_support _ _ hk]
    rcases h.lock_team i with hi|hi <;> rw [hi] <;> rfl
  · intro p
    refine (Word.dot_congr _ ?_).trans (Word.dot_zero _)
    intro k hk
    unfold Book.carrier Book.team
    rw [h.probe_support _ _ hk]; rfl

section

variable [BookTheory] (h : b.Structural s)
include h

theorem len_pos (p) : 0 < (b.probe p).len :=
  Nat.zero_le _ |>.trans_lt (h.decoding.probe_len_bounds p).1

theorem lifts_micro [GenericTheory] : Lifts (b.micro s) := by
  refine .tabInt (.mul
    (((LiftsOn.id.snd.post h.lifts_probe).word_apply (.fst .id)).standard _)
    (.div (.neg (s.lifts_sound (.pair (.const 0) (LiftsOn.id.snd.post h.lifts_tone).snd)))
      ((LiftsOn.id.snd.post h.lifts_probe).word_len.standard _) ?_))
  exact fun x _ => Nat.cast_ne_zero.mpr (len_pos h x.2).ne'

omit [BookTheory] h in
theorem micro_off (i) (hn : ∀ p, i ∉ (b.probe p).support) :
    b.micro s i = 0 := by
  refine tabInt_zero (fun p => ?_)
  simp [Word.vec,Finsupp.notMem_support_iff.mp (hn p)]

omit [BookTheory] in
theorem micro_zero (i) (hn : b.team i ≠ .tanner) : b.micro s i = 0 :=
  micro_off i fun p hi => hn (congrArg Weight.team (h.probe_support p i hi))

omit [BookTheory] in
theorem micro_eq [GenericTheory] {p i} (hi : i ∈ (b.probe p).support) :
    b.micro s i = (b.probe p).vec i * (-s.sound (0,(b.tone p).2) / (b.probe p).len) := by
  refine tabInt_single p fun q hq => ?_
  have := Finsupp.notMem_support_iff.mp fun hj => hq (h.probe_uniq q p i hj hi)
  simp [Word.vec,this]

variable [GenericTheory]

theorem price_micro (hs : s.Valid) :
    Price (s.fy (s.v 234.7)) (b.micro s) := by
  intro i
  by_cases hi : ∃ p, i ∈ (b.probe p).support
  · obtain ⟨p,hi⟩ := hi
    have low : Low 0 ((b.probe p).len : K) := by
      simpa only [map_natCast] using
        (ExactPrice.real (c := ((b.probe p).len : ℝ)) (by exact_mod_cast (len_pos h p).ne')).low
    have beat := hs.price_sound_slow (i := (0,(b.tone p).2)) rfl
      ⟨.zero, (h.need p).broad.2.2⟩
    rw [micro_eq h hi]
    exact ((Price.intCast _).mul (beat.neg.div low)).mono (by stamp_price s.weight_pos)
  · rw [micro_off _ (not_exists.mp hi)]; exact .zero

theorem dot_micro (p) :
    (b.probe p).dot (b.micro s) = -(b.tone p).2.val * s.slow := by
  let c := -s.sound (0,(b.tone p).2) / (b.probe p).len
  calc
    _ = ↑(b.probe p).len * c := by
      rw [Word.len_eq, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      beta_reduce
      rw [micro_eq h hi]
      have ht := h.probe_simple p i
      change b.probe p i • ((↑(b.probe p i) : K) * c) = _
      obtain ⟨hl,hu⟩ := abs_le.mp ht
      interval_cases b.probe p i <;> simp
    _ = _ := by
      rw [mul_div_cancel₀ _ (by exact_mod_cast (len_pos h p).ne')]
      simp [Stage.sound, Clk.tone]

end

/-! ## The current seat venue: working context -/

variable [Stencil] [Chime]

structure Counter (S : Seats) (s : Stage) (G : Rest) (t : Step) : Prop
    extends Stamped S s G t where
  stage : s.Valid
  calm : Calm s G
  atlas : S.Atlas s
  rules : S.Rules s
  core : CoreRules s (s.keys G) G.Reversible
  micro_lifts : Lifts (S.micro s)
  micro_price : Price (s.fy (s.v 234.7)) (S.micro s)

namespace Counter

variable {S : Seats} {t : Step} (h : Counter S s G t)
include h

theorem book : S.toBook.Valid s := h.master.valid.toValid
theorem album : S.toAlbum.Valid s := h.master.valid
theorem board : Mode.Board s (s.keys G) := h.rules.board h.calm

omit h in
theorem make [GenericTheory] [BookTheory] [ModeTheory] [Test] [CoreTheory]
    (h : Stamped S s G t) (hs : s.Valid) (hg : Calm s G) :
    Counter S s G t :=
  ⟨h, hs, hg, h.master.valid.atlas hs, Book.rules hs h.master.valid.toValid,
    CoreTheory.rules hs hg.timber, lifts_micro h.master.valid.toStructural,
    price_micro h.master.valid.toStructural hs⟩

theorem carrier_price : Price (s.fy (s.v 110)) (S.carrier s G) := by
  intro i
  unfold Book.carrier
  split
  · exact (h.prepared.coarse i ‹_›).neg
  · exact .zero

theorem reed_test (i) : s.TestReed (S.reed s i) :=
  (h.board.playing (h.book.tuned i)).reed

theorem belt [PlaneTheory] (i) : s.OnBelt (S.reed s i) := by
  have f := h.book.tuned i
  refine ⟨h.atlas.price_q i, h.atlas.low_q i, f.level, ?_, f.valid.spin⟩
  rw [← sub_sub_cancel (S.note s i).b (S.reed s i).B]
  exact ((h.atlas.price_b i).mono (by stamp_price s.weight_pos)).sub
    ((f.b_reed h.stage).mono (by stamp_price s.weight_pos))

theorem tau : s.τ ≠ 0 := h.stage.frame.drift.τ_pos.ne'

theorem fresh_shift [PlaneTheory] (i) {d : K} (pd : Price (s.fy (s.v 110)) d) :
    Fresh s (s.frame.slide d (S.note s i)) := by
  have p := pd.mono (show s.fy 0.2 ≤ _ by stamp_price s.weight_pos)
  have note : S.letterNote s (1,i) = S.note s i := by
    simp [Book.letterNote,Book.letterFreq,Book.letterVoice, Book.note, Book.lab]
  refine ⟨note ▸ (h.atlas.tuned_shift (1,i) p).1, ?_⟩
  have q := Book.Formatting.lambda_linear h.stage (h.book.tuned i).audible p
  rw [← sub_add_cancel (s.Λ _) (s.Λ (S.note s i)),
      ← sub_add_cancel (_ - s.Λ (S.note s i)) (s.frame.τ * d)]
  exact ((q.mono (by stamp_price s.weight_pos)).add
    ((h.stage.frame.drift.τ_price.mul pd).mono (by stamp_price s.weight_pos))).add
      (h.master.fresh i).resonance

theorem fresh [PlaneTheory] (i) : Fresh s (S.heard s G i) :=
  h.fresh_shift i ((h.carrier_price i).add ((h.micro_price i).mono
    (by stamp_price s.weight_pos)))

theorem reed (i) : s.frame.reed (S.heard s G i) = S.reed s i :=
  s.frame.reed_slide _ h.tau _

theorem bias (i) : S.bias s G i =
    (s.keys G).bias (S.note s i) + (S.carrier s G i + S.micro s i) :=
  (s.keys G).bias_slide _ h.tau _

theorem solo (i) (hi : (S.team i).single) :
    S.bias s G i = 0 ∧ (s.keys G).d (S.heard s G i) = 0 := by
  have z : S.bias s G i = 0 := by
    have t : S.team i ≠ .tanner := fun e => by rw [e] at hi; contradiction
    rw [h.bias, micro_zero h.book.toStructural i t,
      add_zero, Book.carrier, ite_eq_left hi, add_neg_cancel]
  have w := (s.keys G).slide_center (S.heard s G i) h.tau
  change (s.keys G).slide (S.bias s G i)
      ((s.keys G).center (s.frame.reed (S.heard s G i))) = _ at w
  rw [z, h.reed, Frame.slide_zero] at w
  exact ⟨z,w ▸ (h.board.calibration (h.reed_test i)).d⟩

theorem lifts_reed_bias : Lifts (fun i => (s.keys G).bias (S.note s i)) :=
  (h.atlas.lifts_note.snd.snd.snd.sub
    (h.board.liftable.root.comp h.atlas.lifts_reed (fun i _ => h.reed_test i))).div
      (.const s.τ) (fun _ _ => h.tau)

theorem lifts_carrier : Lifts (S.carrier s G) :=
  (h.book.lifts_team.standard (fun x => x.single = true)).if_then_else
    h.lifts_reed_bias.neg (.const _)

theorem lifts_bias : Lifts (S.bias s G) :=
  (h.lifts_reed_bias.add (h.lifts_carrier.add h.micro_lifts)).congr
    (fun i _ => (h.bias i).symm)

theorem lifts_heard : Lifts (S.heard s G) :=
  let n := h.atlas.lifts_note
  let d := h.lifts_carrier.add h.micro_lifts
  ((n.fst.fst.add ((LiftsOn.const _).mul d)).pair n.fst.snd).pair
    (n.snd.fst.pair (n.snd.snd.fst.pair (n.snd.snd.snd.add ((LiftsOn.const _).mul d))))

/-! ## Swap coefficients: validity, prices and sign -/

variable [PlaneTheory] [BondTheory]

theorem active (i) : S.SwapReady s G (S.heard s G) i :=
  h.master.pairs.active h.stage h.scale h.calm.timber h.fresh h.reed i

theorem rates : Prim.Rates S.toBook s G (S.heard s G) S.ratio :=
  ⟨h.rules, h.calm, h.fresh, h.reed, h.lifts_heard, h.master.pairs, h.active, h.core⟩

theorem negative (i) : S.swapRate s G i < 0 := by
  have n : (S.coupon s i).m₀ s ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (KC.normSq_nonneg _))
        h.stage.frame.drift.τ_pos.le) (h.master.gap_pos i).le
  by_contra! v
  have l : |S.swapRate s G i - (S.coupon s i).m₀ s| < |S.swapRate s G i| :=
    ((h.active i).approx.high (by unfold Params.pole; split <;> stamp_price s.weight_pos)).abs_lt
      (h.active i).low
  rw [abs_of_nonneg v] at l
  exact (abs_lt.mp l).2.not_ge (by simpa using sub_le_sub_left n (S.swapRate s G i))

theorem mass : S.Mass s (S.swapRate s G) where
  lifts := h.rates.lifts_swap
  symm := h.rates.swap_bond
  price i := (h.active i).price.mono (by stamp_price s.weight_pos)
  low i := (h.active i).low.mono (by stamp_price s.weight_pos)
  sign _ _ _ _ := mul_pos_of_neg_of_neg (h.negative _) (h.negative _)

/-! ## Resultant detuning -/

theorem tune (i) (hi : ¬ (S.team i).single) :
    Price (s.reward (S.side i) - s.ny (s.v 230.47))
      (S.bias s G i + S.swapRate s G i * S.power (S.bond i)) := by
  have f := h.prepared.tune i hi
  have m := (h.active i).approx.mul (power_bond h.album i)
  rw [h.bias, Book.carrier, ite_eq_right hi, zero_add, add_right_comm]
  rw [show S.swapRate s G i =
      (S.coupon s i).m₀ s + (S.swapRate s G i - (S.coupon s i).m₀ s) from
        (add_sub_cancel ..).symm,
    add_mul, ← add_assoc]
  refine ((f.mono (by stamp_price s.weight_pos)).add (m.mono ?_)).add
    ((h.micro_price i).mono (by unfold Params.reward; split <;> stamp_price s.weight_pos))
  unfold Book.side
  cases S.weight i <;>
    simp [Params.amplitude, Params.reward, Weight.side, Weight.team, Team.side] <;>
    stamp_price s.weight_pos

theorem price_bias (i) :
    Price (s.reward (S.side i) - s.pole .tanPort - s.ny (s.v 230.47)) (S.bias s G i) := by
  by_cases hi : (S.team i).single
  · rw [(h.solo i hi).1]; exact .zero
  rw [← add_sub_cancel_right (S.bias s G i) (S.swapRate s G i * S.power (S.bond i))]
  refine ((h.tune i hi).mono (by simp [Params.pole]; stamp_price s.weight_pos)).sub
    (((h.active i).price.mul (power_bond h.album i)).mono ?_)
  unfold Book.side
  cases S.weight i <;>
    simp [Params.amplitude, Params.reward, Params.pole, Weight.side, Weight.team, Team.side] <;>
    stamp_price s.weight_pos

end Counter
end

section
namespace Counter
open Anchor (Step)
open ZoomCalc Soft Det
open scoped ZoomCalc.Tablet

/-! ## Solo cancellation of frequency responses -/

variable [Zoom] [Request] [Design] [Forecast] [Stencil] [Chime]
variable {s : Stage} {G : Rest} {t : Step} {S : Seats} (h : Counter S s G t)
include h

variable {v : Ribbon}

theorem stationary (hv : Eligible s 0 v) : Profile 0 (test s G 0 v) :=
  h.rules.stationary h.calm (Prim.testIn hv)

theorem lifts_response (hv : Eligible s 0 v) : Lifts (S.response s G v) :=
  let L := h.board.liftable.root.comp h.atlas.lifts_reed (fun i _ => h.reed_test i)
  let r := h.atlas.lifts_reed
  let p := h.stationary hv
  (h.board.liftable.direct p.reg p.flo.still).comp
    (show Lifts (fun i => (s.keys G).center (S.reed s i)) from
      .pair ((r.fst.fst.add ((LiftsOn.const _).mul L)).pair r.fst.snd)
        (r.snd.fst.pair (r.snd.snd.pair L)))
    (fun i _ => (h.board.calibration (h.reed_test i)).center)

theorem radial (hv : Eligible s 0 v) (pv : Price 0 v) :
    Mode.RadialData s (0 - s.fy 100) (test s G 0 v) := by
  obtain ⟨f,hf,k,p,e⟩ := (h.rules.testRules h.calm).broad (Prim.testIn hv) hv.pad
  refine ⟨onSlice f, hf.profile.reg.sec, fun x y px => (e ?_).symm,
    fun y => (k 0 y).comp (Hol.id.pair (.const y))
      (fun x hx => ⟨hx,by simp⟩),
    fun _ _ _ => p 0 pv _⟩
  change Price (-s.bandR) x
  exact px.mono (by stamp_price s.weight_pos)

variable [PlaneTheory]

theorem lifts_fill : Lifts (Function.uncurry S.fill) := by
  obtain ⟨w,e⟩ := h.restore
  rw [e]
  unfold Function.uncurry Union.pay Union.F
  simp only [ite_apply]
  exact ((LiftsOn.id.fst.post h.book.lifts_team).standard
    (fun x => x.single = true)).if_then_else (.const _)
      (((LiftsOn.id.fst.post h.book.lifts_side).eq (.const _)).if_then_else
        (w.t.lifts.comp ((LiftsOn.id.fst.post h.atlas.lifts_reed).pair LiftsOn.id.snd)
          (fun z _ => h.belt z.1))
        (w.r.lifts.comp ((LiftsOn.id.fst.post h.atlas.lifts_reed).pair LiftsOn.id.snd)
          (fun z _ => h.belt z.1)))

theorem support {i j} (hn : S.fill i j ≠ 0) :
    ¬(S.team i).single ∧ (S.team j).single ∧ S.side j = S.side i ∧
      (S.reed s j).spin = (S.reed s i).spin := by
  obtain ⟨w,e⟩ := h.restore
  rw [e, Union.pay] at hn
  split at hn
  · exact (hn rfl).elim
  next hi =>
    obtain ⟨t,s'⟩ := (w.restores _).support _ _ (h.belt i) hn
    refine ⟨hi, ?_, ?_, s'⟩
    · rw [t, Union.crew]; split <;> rfl
    · change (S.team j).side = _
      rw [t]
      rcases Int.units_eq_one_or (S.side i) with u|u <;> rw [u] <;> rfl

theorem price_fill : Price (-s.ny (s.v 230.29)) S.fill := by
  obtain ⟨w,e⟩ := h.restore
  rw [e]
  intro i j
  unfold Union.pay; split
  · exact .zero
  · exact ((w.restores _).price _ _ (h.belt i)).mono (by stamp_price s.weight_pos)

theorem cancel [GenericTheory] (hv : Eligible s 0 v) (pv : Price 0 v)
    (i) (hi : ¬(S.team i).single) :
    Price (s.fy (s.v 230.07)) (S.response s G v i -
      ∫ᶻ j, S.fill i j • S.response s G v j ∂tabZ S.Wave) := by
  obtain ⟨P,d,ok⟩ := h.board.polynomial.response
    (h.stationary hv).reg (h.stationary hv).flo.still (h.radial hv pv) (S.reed s i).spin
  let r (j) := P.eval (fun k => ((S.reed s j).args k : KC))
  have pay : r i = ∫ᶻ j, S.fill i j • r j ∂tabZ S.Wave := by
    obtain ⟨w,e⟩ := h.restore
    simp_rw [e, Union.pay, ite_eq_right hi, KC.smul_def]
    exact (w.restores _).reproduce P _ d (h.belt i)
  have err (j) (hj : (S.reed s j).spin = (S.reed s i).spin) :
      Price (_ + _) (S.response s G v j - r j) :=
    ok _ (h.reed_test j) hj (h.book.q_pos j)
  rw [← sub_sub_sub_cancel_right _ _ (r i)]
  refine ((err i rfl).mono (by stamp_price s.weight_pos)).sub ?_
  rw [pay, ← integralZ_sub]
  simp_rw [← smul_sub]

  refine (price_tabInt (q := -s.ny (s.v 230.29) + (0 - s.fy 100 + s.fy (s.v 230.071)))
    h.book.wave_card (((LiftsOn.pair (.const i) .id).post h.lifts_fill).smul
      ((h.lifts_response hv).sub (Union.lifts_eval h.atlas P))) ?_).mono
        (by stamp_price s.weight_pos)
  intro j
  change Price _ (S.fill i j • _)
  by_cases e : S.fill i j = 0
  · rw [e, zero_smul]; exact .zero
  · exact (h.price_fill i j).smul (err j (h.support e).2.2.2)

theorem stock [GenericTheory] [BondTheory] : S.Stock s G t where
  valid := h.album
  reserve := h.res
  tanner := h.tan
  reserveWF := h.master.reserveWF
  tannerWF := h.master.tannerWF
  pairs := h.master.pairs
  lifts_carrier := h.lifts_carrier
  lifts_micro := h.micro_lifts
  ann := carrier_ann h.book.toStructural
  price_carrier := h.carrier_price
  price_micro := h.micro_price
  micro_zero := micro_zero h.book.toStructural
  mass := h.mass
  fresh := h.fresh
  lifts_bias := h.lifts_bias
  solo := h.solo
  tune := h.tune
  price_bias := h.price_bias
  lifts_fill := h.lifts_fill
  support _ _ e := ⟨(h.support e).1, (h.support e).2.1, (h.support e).2.2.1⟩
  price_fill := h.price_fill
  lifts_response _ := h.lifts_response
  cancel _ i hv pv := h.cancel hv pv i
  wheel := h.master.wheel
  quarters ht := (h.final ht).1

end Counter
end

section
open ZoomCalc Det Soft

attribute [local instance] office
theorem broker [Request] [Design] [Forecast] [Stencil] [Chime]
    [GenericTheory] [PlaneTheory] [BookTheory] [ModeTheory] [Test]
    [CoreTheory] [BondTheory] [CatalogMaker] :
    @BrokerTheory _ _ _ office where
  seed hs hg := seed hs hg
  advance h hs hg := Office.advance h hs hg
  move h hs hg := Stamped.move h hs hg
  stock h hs hg := (Counter.make h hs hg).stock
  net h _ _ := (Stamped.final h rfl).2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Office.office SmoothBranching.ADS.Ext.J.Office.broker

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office
