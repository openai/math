module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Reserve.Actors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWFBrackets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Showroom

/-!
# Reserve wiring

Turn a script into a seed for the arithmetic engine.

There's just one demand per station here (a reserve lock).
Tuners are chosen among the low letters with private mates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Reserve
open ZoomCalc Plane Det

open scoped ZoomCalc.Tablet

/-! ## A few elementary word lemmas -/

section
variable {A B : Type}

theorem len_subsum {f : A → B} (i : Function.Injective f)
    {v : Word A} {w : Word B} (h : ∀ x, w (f x) = v x) :
    v.len ≤ w.len := by
  classical
  rw [Word.len_eq, Word.len_eq]
  simp_rw [← h]
  rw [← Finset.sum_image (f := fun x => (w x).natAbs) i.injOn]
  refine Finset.sum_le_sum_of_subset ?_
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  simpa [h] using ha

theorem len_bound (w : Word A) (x : A) : (w x).natAbs ≤ w.len := by
  by_cases h : w x = 0
  · simp [h]
  rw [Word.len_eq]
  exact Finset.single_le_sum (f := fun a => (w a).natAbs) (fun _ _ => Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr h)

end

namespace Script
variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {N : ℕ} {j : Jig N}
    (r : Script s j)

/-! ## The shop -/

local instance tabExtra : Tabular j.Extra := .finite

abbrev Wave := r.Station × j.Actor

def role (x : r.Station) (i : Quire N) : r.Wave := (x, .inl i)

def part (x : r.Station) (i) := (orientation i, r.role x i)

def line (x : r.Station) : Ink r.Wave := Finset.univ.val.map (r.part x)

def row (x : r.Station) := (r.line x).word

def pinIdx (j : Jig N) (k : Fin (N - 3 + 1)) : Fin N :=
  if h : k.val < N then ⟨k.val, h⟩ else j.a

def reed (w : r.Wave) := (r.payload w.1).global (r.d w.1) w.2

def rig : Rig r.Wave where
  Bay := .of r.Station
  demand := r.row
  early _ := true
  M := N - 3
  tuner x k := r.role x (.inr (pinIdx j k))

def shop : Shop where
  Wave := .of r.Wave
  Lock := .of r.Station
  Probe := Tablet.empty
  freq _ := 0
  voice w := ((r.reed w).spin, (r.reed w).level, 0)
  weight w := rank (j.name w.2)
  bond w := (w.1, j.mate w.2)
  lock := r.row
  probe := isEmptyElim
  lockTeam _ := .reserve
  layer := isEmptyElim
  tone := isEmptyElim
  amp w := mon (s.amplitude (rank (j.name w.2)))
  rig := r.rig
  target _ := 0
  crew := .reserve
  first w := j.leadActor w.2
  bucket w := r.ticket w.1

def begin : r.shop.Chart := fun w => (r.reed w).1

local instance : IsEmpty r.shop.Probe := inferInstanceAs (IsEmpty Tablet.empty)

/-! ## Rows -/

theorem role_inj (x) : Function.Injective (r.role x) :=
  fun _ _ e => Sum.inl.inj (congrArg Prod.snd e)

theorem row_eq (x) :
    r.row x = ∑ i, Finsupp.single (r.role x i) (orientation i : ℤ) := by
  simp only [row, line, Ink.word, Multiset.map_map]
  rfl

theorem row_role (x i) : r.row x (r.role x i) = orientation i := by
  classical
  simp [-Fintype.sum_sum_type, row_eq, Finsupp.single_apply, (r.role_inj x).eq_iff]

theorem row_out (x) {w} (n : w ∉ Set.range (r.role x)) : r.row x w = 0 := by
  classical
  rw [row_eq, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Finsupp.single_apply, ite_eq_right (fun e => n ⟨i, e⟩)]

theorem row_extra (x y u) : r.row x (y, .inr u) = 0 :=
  r.row_out x (by rintro ⟨i, e⟩; cases congrArg Prod.snd e)

theorem row_here (x a) : r.row x (x, a) = lineWeight j a := by
  rcases a with i|u
  · exact r.row_role x i
  · exact r.row_extra ..

theorem row_away {x y} (n : x ≠ y) (a) : r.row x (y, a) = 0 :=
  r.row_out x (by rintro ⟨i, e⟩; exact n (congrArg Prod.fst e))

theorem row_support {x w} :
    w ∈ (r.row x).support ↔ w ∈ Set.range (r.role x) := by
  rw [Finsupp.mem_support_iff]
  refine ⟨fun k => by_contra fun n => k (r.row_out _ n), ?_⟩
  rintro ⟨i, rfl⟩
  rw [r.row_role]
  exact Units.ne_zero _

theorem row_lives {x w} (k : w ∈ (r.row x).support) : x = w.1 := by
  obtain ⟨i, rfl⟩ := r.row_support.mp k
  rfl

omit [Zoom] [Request] [Design] [Forecast] in
private theorem unit (e : ℤˣ) : (e : ℤ).natAbs = 1 := by
  rcases Int.units_eq_one_or e with rfl|rfl <;> rfl

theorem row_unit {x w} (k : w ∈ (r.row x).support) :
    (r.row x w).natAbs = 1 := by
  obtain ⟨i, rfl⟩ := r.row_support.mp k
  rw [r.row_role, unit]

theorem row_simple (x w) : (r.row x w).natAbs ≤ 1 := by
  by_cases e : r.row x w = 0
  · simp [e]
  exact (r.row_unit (Finsupp.mem_support_iff.mpr e)).le

theorem row_ink (x) : (r.row x).ink = r.line x := by
  apply Ink.ink_word_eq_iff.mpr
  classical
  have supp : (r.row x).support = Finset.univ.image (r.role x) := by
    ext y
    rw [r.row_support]; simp
  change (r.row x).len = _
  rw [Word.len_eq, supp, Finset.sum_image (r.role_inj x).injOn]
  simp_rw [r.row_role, unit]
  simp [-Fintype.sum_sum_type, line]

theorem row_lifts : Lifts r.row := by
  rw [show r.row = _ from funext r.row_eq]
  exact .sum (fun _ _ => .word_single (.pair .id (.const _)) (.const _))

theorem readout {A : Type} [AddCommGroup A] (f : r.Wave → A) (x : r.Station) :
    r.shop.rig.readout f x = ∑ i, (orientation i : ℤ) • f (r.role x i) := by
  change Word.eval f (r.row x)=_
  rw [r.row_eq, map_sum]
  simp only [Word.eval_apply, Word.single_dot]

theorem counts (x : r.Station) (w : Weight) :
    r.shop.count (r.shop.lock x) w =
      (if .resHi = w then 5 else 0) + (if .resLo = w then N else 0) := by
  rw [Book.count]
  change (r.row x).ink.countP _ = _
  erw [r.row_ink, line, Multiset.countP_map]
  have e : _ = ∑ i : Quire N, if rank i = w then 1 else (0 : ℕ) :=
    ((Finset.sum_boole _ _).trans (Nat.cast_id _)).symm
  refine e.trans ?_
  rw [Fintype.sum_sum_type]
  change (∑ _ : Fin 5, if .resHi = w then (1 : ℕ) else 0) +
    (∑ _ : Fin N, if .resLo = w then 1 else 0) = _
  split <;> split <;> simp

theorem internal {t : ℝ} (g : j.Good t) (x : r.Station) {w} (k : w ∈ (r.row x).support) :
    r.shop.bond w ∈ (r.row x).support ↔
    w = r.role x j.A ∨ w = r.shop.bond (r.role x j.A) := by
  rw [show r.shop.bond (r.role x j.A) = r.role x j.B from Prod.ext rfl j.mate_A]
  obtain ⟨i, rfl⟩ := r.row_support.mp k
  change (x, j.mate (.inl i)) ∈ _ ↔ _
  rw [(r.role_inj x).eq_iff, (r.role_inj x).eq_iff]
  rcases j.cases i with rfl|rfl|h
  · rw [j.mate_A, r.row_support]
    exact iff_of_true ⟨_, rfl⟩ (.inl rfl)
  · rw [g.mate_B, r.row_support]
    exact iff_of_true ⟨_, rfl⟩ (.inr rfl)
  · simp [j.mate_free h, r.row_extra, h.1, h.2]

/-- Generation automatically gives the required short clearance. -/
theorem clear (a : Ink r.Wave) (k : r.shop.rig.Generated a.word) :
    r.shop.Clear a := by
  obtain ⟨c, e⟩ := k
  change Word r.Station at c
  change a.word = c.dot r.row at e
  refine ⟨c.push Sum.inl, ?_, ?_⟩
  · erw [Book.read, Word.push_dot]; exact e
  let d (x : r.Station) := r.role x j.A
  classical
  have le : c.len ≤ a.word.len := by
    refine len_subsum (f := d) (fun _ _ eq => congrArg Prod.fst eq) fun x => ?_
    rw [e, Word.dot_apply]
    have one (y) : r.row y (d x) = if y = x then 1 else 0 := by
      split
      · subst y; exact r.row_role x j.A
      · exact r.row_away ‹_› _
    simp_rw [one]
    rw [Word.dot_single]
    simp
  exact (Word.len_push_le _ _).trans ((le.trans a.len_word_le).trans
    ((Nat.le_mul_of_pos_left _ (by decide)).trans (Nat.le_self_pow (by decide) _)))

theorem only : r.shop.Only .reserve := fun _ => rank_team _

theorem byActor {B S : Type} [Reps B S] (f : j.Actor → B) :
    Lifts (fun w : r.Wave => f w.2) :=
  switch (g := fun a _ => f a) (.snd .id) (fun _ => .const _)

theorem priced : r.shop.Priced s where
  lifts_amp := r.byActor (fun a => mon (s.amplitude (rank (j.name a))))
  amp_pos _ := mon_pos _
  amp_price _ _ := .mon _
  port_price w e := by have := r.only w; rw [Book.team, e] at this; cases this
  port_low w e := by have := r.only w; rw [Book.team, e] at this; cases this
  probe_price := isEmptyElim

omit [Request] [Design] [Forecast] in
theorem actor_card (j : Jig N) : Price 0 (tabCard j.Actor) := by
  rw [tabCard_fintype]
  exact .natCast _

theorem enough (s : Stage) :
    2 * strings s .reserve + 10 ≤ s.L := by
  change 2 * s.m.v 230.04 + 10 ≤ _
  eprice [s.weight_pos]

variable [Stencil] [Chime]

structure Fit (t : ℝ) : Prop extends r.Valid (t / 2) where
  num : N = s.L - 1
  jig : j.Good (t / 2)

namespace Fit
variable {r} {t : ℝ} (h : r.Fit t)
include h

theorem size : 6 ≤ N := by have := enough s; have := h.num; omega

theorem index (k) : (pinIdx j k).val = k.val := by
  have := h.size
  rw [pinIdx, dite_eq_left (by omega)]

theorem index_inj : Function.Injective (pinIdx j) := by
  intro k k' e
  apply Fin.ext
  rw [← h.index, ← h.index k', e]

theorem index_free (k) : j.Free (.inr (pinIdx j k)) := by
  have := h.size
  let i : Fin N := ⟨N - 1, by omega⟩
  let m : Fin N := ⟨N - 2, by omega⟩
  have : i.val = N - 1 := rfl
  have : m.val = N - 2 := rfl
  have := h.jig.blast i
  have := h.jig.alast m (by omega)
  have := h.index k
  constructor <;> intro e <;> have := Sum.inr.inj e <;> omega

theorem card : Price (-s.volume) (tabCard r.shop.Wave) := by
  change Price _ (tabCard (r.Station × j.Actor))
  rw [tabCard_prod]
  exact (h.count.mul (actor_card _)).mono (by eprice [s.weight_pos])

theorem structural : r.shop.Structural s where
  lifts_weight := r.byActor (rank ∘ j.name)
  lifts_bond := (show Lifts (fun w : r.Wave => (w.1, j.mate w.2)) from
    .pair (.fst .id) (r.byActor j.mate))
  lifts_lock := r.row_lifts
  lifts_lockTeam := .const _
  lifts_probe := Solo.Plan.lifts_void
  lifts_layer := Solo.Plan.lifts_void
  lifts_tone := Solo.Plan.lifts_void
  wave_card := h.card
  lock_card := h.count.mono (by eprice [s.weight_pos])
  probe_card := Solo.Plan.card_void s
  weight_bond _ := h.jig.rank _
  bond_bond _ := Prod.ext rfl (h.jig.involutive _)
  bond_ne _ e := h.jig.mate_ne _ (congrArg Prod.snd e)
  need := isEmptyElim
  lock_team _ := .inl rfl
  lock_support _ _ _ := r.only _
  lock_simple x i := by
    change |r.row x i| ≤ _
    simpa using (Int.ofNat_le.mpr (r.row_simple x i))
  probe_support := isEmptyElim
  probe_simple := isEmptyElim
  res_uniq _ _ _ _ a b := (r.row_lives a).trans (r.row_lives b).symm
  res_bond _ _ _ _ a b := (r.row_lives a).trans (r.row_lives b).symm
  probe_uniq := isEmptyElim
  res_count _ _ := by erw [r.counts, r.counts]; simp [h.num]
  res_pair x _ :=
    ⟨r.role x j.A, r.row_support.mpr ⟨_, rfl⟩, rfl, fun _ => r.internal h.jig x⟩
  tan_count _ e := by cases e
  probe_len := isEmptyElim
  expansion z _ g := by
    have e : z = 0 := by
      ext i
      by_contra ne
      cases g i (Finsupp.mem_support_iff.mpr ne)
    rw [e, Book.locks, Word.zero_dot]
    simp [Book.count]

theorem rigValid : r.rig.Valid (depth s) where
  demand_lifts := r.row_lifts
  early_lifts := .const _
  tuner_lifts := by
    let f k : j.Actor := .inl (.inr (pinIdx j k))
    change Lifts (fun w : r.Station × Fin (N - 3 + 1) => (w.1, f w.2))
    exact .pair (.fst .id) (LiftsOn.id.snd.standard f)
  bound x a := (r.row_simple x a).trans (by eprice [s.weight_pos])
  injective := by
    rintro ⟨x, k⟩ ⟨y, l⟩ e
    have u := congrArg Prod.fst e
    exact Prod.ext u
      (h.index_inj (Sum.inr.inj (Sum.inl.inj (congrArg Prod.snd e))))
  own x k := r.row_role x (.inr (pinIdx j k))
  away _ _ _ n _ := r.row_away n _

theorem wired : r.shop.Wired s where
  rig := h.rigValid
  first_lifts := r.byActor j.leadActor
  second _ := h.jig.second _
  spares := by change 3 ≤ N - 3; have := h.size; omega
  tuner_first _ k := (j.leadActor_eq _).mpr ⟨_, rfl, (h.index_free k).2⟩
  idle x y k := by
    change r.row x (y, j.mate (.inl (.inr (pinIdx j k)))) = 0
    rw [j.mate_free (h.index_free k)]
    exact r.row_extra ..
  only := r.only
  knobs := by
    change 2 * strings s .reserve ≤ N - 3 + 1
    have := enough s
    have := h.num
    omega
  tuner_weight _ _ _ := rfl
  target_lifts := .const _

  mesh _ := by
    change IntK (0/_) ∧ IntK (0/_)
    simp only [zero_div]
    exact ⟨.zero, .zero⟩
  locks _ m x := congrFun m x
  probes _ _ := isEmptyElim
  clear a _ := r.clear a
  bucket_lifts := (show Lifts (fun w : r.Wave => r.ticket w.1) from follow h.ticket (.fst .id))
  stamped := by
    refine ⟨Tablet.of j.Actor, Prod.snd, actor_card _, ?_, ?_⟩
    · exact (show Lifts (fun w : r.Wave => w.2) from .snd .id)
    · intro _ _ e
      have u := congrArg Prod.snd e
      exact Prod.ext (h.ticket_inj (congrArg Prod.fst e)) u

/-! ## Seed -/

theorem reed_lifts : Lifts r.reed :=
  h.stream.global (fun x => (h.cleared x).toReady) h.position

theorem paid : r.shop.Paid s r.begin where
  coord x := by
    erw [r.readout, show s.frame.lab (r.shop.target x) = 0 from map_zero (labHom s.frame)]
    exact (h.cleared x).right (r.d x)
  twist x := by
    erw [r.readout, show s.frame.lab (r.shop.target x) = 0 from map_zero (labHom s.frame),
      show Label.ell 0 = 0 from rfl, sub_zero]
    exact (h.cleared x).twist (r.d x)

theorem pair (w : r.Wave) (l : r.shop.first w = true) :
    (r.shop.pair r.begin w).Valid s (t / 2) (s.pole (r.shop.weight w)) ∧
      r.shop.poleGap s r.begin w = r.shop.setpoint s w := by
  erw [Shop.setpoint, show r.shop.weight w = rank _ from rfl, rank_pole]
  exact (h.cleared w.1).bond (r.d w.1) w.2 l

theorem pitch (w : r.Wave) :
    Price 0 ((r.begin w).pitch - r.d w.1) :=
  (h.cleared _).place_pitch _ _

theorem tuner (x k) :
    (r.begin (r.shop.rig.tuner x k)).pitch - r.d x =
      (r.payload x).c.target (pinIdx j k) := by
  let a : j.Actor := .inl (.inr (pinIdx j k))
  change (((r.payload x).point a).site (-(r.d x))).pitch - _ = _
  rw [global_pitch ((h.cleared x).pos a).ne', (r.payload x).actor_low,
    (h.cleared x).ok.sat_pitch]

theorem spaced : r.shop.Spaced r.begin := by
  intro x k l ne
  rw [← sub_sub_sub_cancel_right _ _ (r.d x), h.tuner, h.tuner]
  exact ((h.cleared x).ok.target_sep (h.index_inj.ne ne)).exactPrice

/-- Any two pitch readings over stations. -/
theorem same {x y} {u v : K}
    (a : Price 0 (u - r.d x)) (b : Price 0 (v - r.d y))
    (k : Price 0 (u - v)) : x = y :=
  h.identify (((a.sub_symm.sub_trans k).sub_trans b).mono (by eprice [s.weight_pos]))

theorem close {w w' : r.Wave} (e : w.1 = w'.1) :
    Price 0 ((r.begin w).pitch - (r.begin w').pitch) :=
  (h.pitch w).sub_trans (by rw [e]; exact (h.pitch w').sub_symm)

theorem rings (a : Ink r.Wave) (n : a.card ≤ s.storeCap)
    (locality : r.shop.Cluster r.begin a) (bad : ¬r.shop.Clear a) :
    r.shop.Rings s r.begin a := by
  obtain ⟨x, all⟩ : ∃ x, ∀ i ∈ a, i.2.1 = x := by
    by_cases k : ∃ i, i ∈ a
    · obtain ⟨i, hi⟩ := k
      exact ⟨i.2.1, fun j hj => h.same (h.pitch _) (h.pitch _) (locality j hj i hi)⟩
    exact ⟨h.station.some, fun i hi => (k ⟨i, hi⟩).elim⟩
  have live {w} (hw : w ∈ a.word.support) : w.1 = x := by
    obtain ⟨u, hu⟩ := Word.mem_support_iff.mp hw
    exact all (u, w) (Multiset.mem_of_le a.ink_word_le hu)
  let m (u : j.Actor) := a.word (x, u)
  have bound (u) : (m u).natAbs ≤ s.storeCap :=
    (len_bound a.word _).trans (a.len_word_le.trans n)
  rcases (h.cleared x).ring (r.d x) m bound with ⟨z, g⟩|⟨q, p⟩
  · exfalso
    refine bad (r.clear a ⟨Finsupp.single x z, ?_⟩)
    erw [Word.single_dot]
    apply Finsupp.ext
    rintro ⟨y, u⟩
    change _ = z • r.row x (y, u)
    by_cases e : x = y
    · subst y
      rw [r.row_here]
      exact g u
    rw [r.row_away e, smul_zero]
    exact by_contra fun ne => e (live (Finsupp.mem_support_iff.mpr ne)).symm
  · have dot : a.word.dot r.begin = ∑ u, m u • (r.payload x).place (r.d x) u := by
      let f : j.Actor ↪ r.Wave := ⟨Prod.mk x, fun _ _ e => (Prod.mk.inj e).2⟩
      have sub : a.word.support ⊆ Finset.univ.map f := by
        rintro ⟨y, u⟩ k
        exact Finset.mem_map.mpr ⟨u, Finset.mem_univ _, Prod.ext (live k).symm rfl⟩
      erw [Word.dot_def, Finset.sum_subset sub, Finset.sum_map]
      · rfl
      · intro w _ k
        rw [Finsupp.notMem_support_iff.mp k, zero_smul]
    rw [← dot] at q p
    refine ⟨q, (fun e => by cases e), fun i hi => p.sub_trans ?_⟩
    rw [← all i hi]
    exact (h.pitch _).sub_symm

theorem seed : r.shop.Seed s t r.begin where
  toStatic := ⟨h.wired, h.structural, r.priced⟩
  lifts := h.reed_lifts.fst
  voice := h.reed_lifts.snd.fst.pair (h.reed_lifts.snd.snd.pair (.const 0))
  paid := h.paid
  fixed w e := (h.pair w e).2
  spaced := h.spaced
  q_price w := (h.cleared w.1).charge w.2
  pair w e := (h.pair w e).1
  location w := by
    rw [mon_neg, div_inv_eq_mul, mul_comm]
    exact (h.location (h.pitch w)).le.trans (by norm_num)
  lock x := by
    have k {i} (hi : i ∈ (r.row x).ink) : x = i.2.1 :=
      r.row_lives (Word.mem_support_iff.mpr ⟨_, hi⟩)
    exact fun _ hi _ hj => h.close ((k hi).symm.trans (k hj))
  probe := isEmptyElim

  spacing w w' _ e := by
    have low : -s.ny 10 ≤ 0 := by eprice [s.weight_pos]
    apply h.close
    exact h.identify ((((h.pitch w).sub_symm.mono low).sub_trans
      (e.sub_trans ((h.pitch w').mono low))).mono (by eprice [s.weight_pos]))
  bucket w w' e := by
    rw [show r.shop.bucket w = r.shop.bucket w' from
      congrArg r.ticket (h.same (h.pitch w) (h.pitch w') e), sub_self]
    exact .zero
  rings := h.rings

end Fit
end Script
end Reserve
end

/-!
# After tuning: reading reserve layouts

By design all the geometric conditions persisted under small
perturbations of the placement. Here we implement this for the
detector layouts. We allow enlarging the tuning output by
other teams.
-/

section
namespace Reserve
open ZoomCalc Plane Det
variable [Zoom] [Request] [Design] [Forecast] {s : Stage}

/-- Allow noise of price n⁻² on all scores of all tuples of
a campaign. -/
theorem campaign_move [Stencil] [Chime] {P Q}
    (h : Campaign s P)
    (move : ∀ n a, P n a → ∃ b, Q n b ∧ (∀ l, (b l).Playable s) ∧
      ∀ l, Price (s.ny 2) (b l - a l)) :
    Campaign s Q := by
  refine Panels.mono h ?_
  rintro _ _ _ _ _ _ ⟨a, c, i, j, all⟩
  refine ⟨a, c, i, j, fun v hv low => ?_⟩
  obtain ⟨b, p, _, cost⟩ := all v hv low
  obtain ⟨d, q, u, w⟩ := move _ b p
  exact ⟨d, q, u, fun l => (w l).sub_trans (cost l)⟩

namespace Script
variable {N : ℕ} {j : Jig N} (r : Script s j) (f : r.shop.Tuning)

abbrev book := (r.shop.album f).toBook

def cast (x : r.Station) : Cast (r.book f) N := r.part x

def lab (x : r.Station) (a : j.Actor) := r.shop.chart s f (x, a)
def pts (x : r.Station) (a : j.Actor) := r.shop.reeds s f (x, a)

theorem cast_rep (x) :
    (r.cast f x).Represents ((r.book f).lock x) := (r.row_ink x).symm

variable {r f} {b : Book} (e : InBook (r.book f) b)

def run (x : r.Station) : Run b N where
  d := r.d x
  h := e.lock x
  σ := (r.cast f x).push e
  tr := j.train

section
variable {e} (ok : e.Respects)
include ok

theorem run_lock (x) : b.lockTeam (run e x).h = .reserve :=
  ok.lockTeam x

theorem run_cast (x) : (run e x).σ.Represents (b.lock (run e x).h) := by
  change (run e x).σ.Represents (b.lock (e.lock x))
  erw [ok.lock]
  exact (r.cast_rep f x).push e

theorem ext_reed (w) : b.reed s (e.wave w) = (r.book f).reed s w := by
  simp only [Book.reed, Book.note, Book.lab, ok.freq, ok.voice]

theorem run_initial (x) :
    (run e x).initial s = (r.payload x).actual (r.pts f x) := by
  funext i
  change pick (orientation i) (b.reed s (e.wave (r.role x i))) = _
  erw [ext_reed ok]
  rfl

theorem run_centered (x) :
    (run e x).σ.score s (run e x).d = (r.payload x).localScore (r.d x) (r.pts f x) :=
  congrArg (fun g => localReed (r.d x) ∘ g) (run_initial ok x)

/-- Reserve count including after extension. -/
theorem ext_count [GenericTheory] (full : e.Full .reserve) :
    rCount b = tabCard r.Station := by
  symm
  rw [← tabInt_one, rCount]
  refine tabInt_inj (e := fun x : r.Station => e.lock x) ok.lifts_lock
    e.lock.injective (.const _) (fun i => (ite_eq_left (ok.lockTeam i)).symm)
    (fun i n => ite_eq_right fun t => n (full.lock i t))

end

variable [Stencil] [Chime]

structure Tuned (r : Script s j) (t : ℝ) (f : r.shop.Tuning) : Prop extends r.Fit t where
  stage : s.Valid
  near : r.shop.Nearby s (r.shop.chart s f) r.begin
  reeds : r.shop.Nearby s (r.shop.reeds s f) r.begin

namespace Tuned
variable {e} {t : ℝ} (h : r.Tuned t f)
include h

theorem hears (x) : (r.payload x).Hearing (r.d x) (r.pts f x) :=
  (r.payload x).hearing (h.cost _) (fun _ => h.reeds _)

theorem ears (x) : (r.payload x).Hearing (r.d x) (r.lab f x) :=
  (r.payload x).hearing (h.cost _) (fun _ => h.near _)

variable (ok : e.Respects)
include ok

theorem socket (x i) :
    Price (tiny s) ((run e x).socket s i - (r.payload x).socket i) := by
  rw [Run.socket, run_centered ok]
  exact (h.hears x).socket i

theorem terminal (x) :
    Price (s.ny 2) ((run e x).score s - (r.payload x).top) := by
  rw [Run.score, run_centered ok]
  exact (h.hears x).terminal

theorem valid_run (x) : (run e x).Valid s t where
  sits := h.sits x
  reserve := run_lock ok x
  cast := run_cast ok x
  seat i := by
    rw [run_initial ok]
    exact (h.cleared x).seat (h.hears x) i
  train := by
    rw [run_initial ok]
    exact ((h.cleared x).performance (h.hears x)).train h.stage (by linarith only [h.jig.pos])
  sounded := by
    refine h.good.sounded x.2.2 _ ?_ (h.terminal ok x)
    rw [Run.score, run_centered ok]
    exact (h.cleared x).terminal_valid (h.hears x)

theorem laced (x : Line → r.Station) (g : Lace (r.payload ∘ x)) :
    Laced s (run e ∘ x) := by
  obtain ⟨v, w⟩ := g
  simp only [Function.comp_apply] at w
  refine ⟨v, fun i => (h.socket ok _ _).sub_trans ?_⟩
  rw [w i]
  exact (h.socket ok _ _).sub_symm

/-- Reserve detector layout, also on extending a book. -/
theorem layout [GenericTheory] (full : e.Full .reserve) :
    ∃ p, ReserveLayout b s t p := by
  have := h.num
  subst N
  let bucket (x : r.Station) := x.1
  let door (x : r.Station) := e.lock x
  let p : Roster b.Lock :=
    ⟨r.bin, Function.extend door bucket (fun _ => h.copies.some)⟩
  refine ⟨p, ⟨?_, h.many⟩, ?_, ?_, ?_⟩
  · exact lifts_extend (show Lifts door from ok.lifts_lock) e.lock.injective
      (show Lifts bucket from .fst .id) (.const _)
  · rw [ext_count ok full]
    exact h.count
  · intro i g
    obtain ⟨x, rfl⟩ := full.lock i g
    exact ⟨run e x, rfl, h.valid_run ok x⟩
  · intro i
    refine ⟨r.pin, h.roomy, fun k => campaign_move h.good.campaign ?_⟩

    intro n a g
    cases n with
    | succ => exact False.elim g
    | zero =>
      obtain ⟨tape, lace, score⟩ := g
      let x (l : Line) : r.Station := (i, k, tape l)
      refine ⟨fun l => (run e (x l)).score s,
        ⟨_, h.laced ok x lace, fun l => ⟨h.valid_run ok _, h.toValid.near (x l), ?_, rfl⟩⟩,
        fun l => (h.valid_run ok _).sounded.playable, ?_⟩
      · have inj : Function.Injective door := e.lock.injective
        exact inj.extend_apply bucket (fun _ => h.copies.some) (x l)
      intro l
      rw [← score l]
      exact h.terminal ok (x l)

end Tuned
end Script
end Reserve
end

/-!
# Wavefront condition

Still after tuning, check the pairwise hypothesis used to
suppress large angular levels. Waves over the same principal
leg are close in all three indices; between different principal
legs there is radial momentum separation on the whole overlap.
The latter uses the real-model geometry at the shadow of the
output of the train.
-/

section
namespace Reserve
open ZoomCalc Plane Det WF
variable [Zoom] [Request] [Design] [Forecast] {s : Stage}

/-- A trio in a chart with shadow leg. -/
structure View (s : Stage) (d : K) (v : Trio) (a : Leg ℝ) : Prop where
  charge : Shadows (v.q / s.n) |a.q|
  pitch : Shadows (v.y - d) a.y
  action : Shadows ((2 * v.h + 1) / v.q) (2 * a.I)

private theorem shear (hs : s.Valid) (t) :
    ∃ r, Shadows (s.toPlane.d t) (s.model.d r) := by
  have p : s.toPlane.Valid _ := hs.frame.plane
  have wraps : Wraps s.toPlane.d := by
    intro y i k
    rw [Plane.d, Plane.d, p.ξ_reg.periodic _ _ k, p.ρ_reg.periodic _ _ k]
  refine wraps.ind_limited (P := fun z => ∃ r, Shadows z (s.model.d r)) ?_ t
  rintro y ⟨r, h⟩
  exact ⟨r, (p.models.ξ.value h).div (p.models.ρ.value h) (p.model_jcond.ρ_pos r).ne'⟩

namespace View

variable {d : K} {v w : Trio} {a b : Leg ℝ} (h : View s d v a) (g : View s d w b)
include h

private theorem limited {x} (e : 0 ≤ v.energy x ∨ High 0 (v.energy x)) :
    Limited x := by
  have z : Limited (x ^ 2) := by
    rcases e with e|e
    · exact h.action.limited.of_le (sq_nonneg _) (sub_nonneg.mp e)
    · simpa [Trio.energy, Radial.energy] using h.action.limited.sub e.shadows.limited
  refine (z.add .one).of_abs_le ?_
  refine le_trans ?_ (le_abs_self _)
  rw [abs_le]
  constructor
  · nlinarith only [sq_nonneg (x + 1 / 2)]
  · nlinarith only [sq_nonneg (x - 1 / 2)]

private theorem shadow {r X : ℝ} {x} (sh : Shadows x (X - s.model.d r * a.y)) :
    Shadows (v.energy x) (s.model.dome.rad a X r) :=
  h.action.sub (sh.pow 2)

private theorem square : Shadows ((v.q / s.n) ^ 2) (a.q ^ 2) := by
  simpa only [sq_abs] using h.charge.pow 2

include g

private theorem diff : Shadows (v.y - w.y) (a.y - b.y) := by
  simpa using h.pitch.sub g.pitch

/-- Lift a momentum half-separation to a Nest. -/
theorem nest (hs : s.Valid) (q : |a.q| ≠ |b.q|) (y : a.y ≠ b.y)
    (z : ∀ X r, 0 ≤ s.model.dome.rad a X r →
      a.q ^ 2 * s.model.dome.rad a X r < b.q ^ 2 * s.model.dome.rad b X r) :
    Trio.Nest s.toPlane s.bandN v w where
  pitch := (h.diff g).low (sub_ne_zero.mpr y)
  charge := by
    refine (scale_exact ⟨_, ?_, sub_ne_zero.mpr q⟩).low
    rw [sub_div]
    exact h.charge.sub g.charge
  separate t x allow := by
    intro x' gap
    obtain ⟨r, d⟩ := shear hs t
    obtain ⟨u, c⟩ := h.limited allow
    let X := u + s.model.d r * a.y
    have l := h.shadow (x := x) (X := X) (r := r) (by simpa [X])
    have k : Shadows x' (X - s.model.d r * b.y) := by
      rw [show X - _ = u + (a.y - b.y) * s.model.d r by unfold X; ring]
      unfold x'
      rw [mul_div_assoc]
      exact c.add ((h.diff g).mul d)
    have n : 0 ≤ s.model.dome.rad a X r := by
      rcases allow with e|e
      · exact l.nonneg e
      · exact (l.uniq e.shadows).ge
    have p : Plus 0 (gap / s.n ^ 2) := by
      refine Plus.of_shadow ?_ (sub_pos.mpr (z _ _ n))
      rw [show gap / _ = (w.q / s.n) ^ 2 * w.energy x' - (v.q / s.n) ^ 2 * v.energy x by
        unfold gap; ring]
      exact (g.square.mul (g.shadow k)).sub (h.square.mul l)
    have g' : Plus (-(2 : ℝ) * s.bandN) gap := by
      have a := p.mul (Plus.sq (n_plus s).toExactPrice)
      rwa [zero_add, div_mul_cancel₀ _ (pow_ne_zero _ (n_plus s).ne),
        show -s.bandN + -s.bandN = -2 * s.bandN by ring] at a
    exact ⟨g'.pos, g'.low⟩

end View

variable [Stencil]

theorem Elite.different {w : Shape ℝ 0} (h : Elite s w) {i j : Principal} (e : i ≠ j) :
    |(w (.inl i)).q| ≠ |(w (.inl j)).q| := by
  intro bad
  let u : Quire 0 := .inl i
  let v : Quire 0 := .inl j
  have n : u ≠ v := fun k => e (Sum.inl.inj k)
  have z : (w u).q = (w v).q := by
    rcases abs_eq_abs.mp bad with k|k
    · exact k
    exact (h.pair e (by rw [k]; ring)).elim
  let f (k) : ℤ := (if k = u then 1 else 0) - if k = v then 1 else 0
  have c (k) : (f k).natAbs ≤ gauge s := by
    unfold f gauge; split <;> split <;> omega
  have b : ∑ k, f k * (w k).q = 0 := by
    simp [-Fintype.sum_sum_type, f, sub_mul, Finset.sum_sub_distrib, z]
  obtain ⟨_, g⟩ := h.distinct f c b
  have := (g u).trans (g v).symm
  simp [f, n, n.symm] at this

variable {N : ℕ} {j : Jig N}

namespace Payload

/-- Tracking a mission with one of its high waves. -/
structure Tracks (p : Payload s j) (d : K) (v : Trio) (i : Principal) : Prop where
  charge : Price 0 (v.q - |(p.c.X i).q|)
  pitch : Price s.bandN (v.y - d - (p.c.X i).pitch)
  level : v.h = p.level i

variable {p : Payload s j} {d : K} {v w : Trio} {i k : Principal} {t : ℝ}

namespace Tracks
variable (h : p.Tracks d v i)
include h

omit [Stencil] in
theorem twin (g : p.Tracks d w i) : Trio.Close s.bandN v w :=
  ⟨h.charge.sub_trans g.charge.sub_symm,
    by simpa using h.pitch.sub_trans g.pitch.sub_symm,
    by rw [h.level, g.level, sub_self]; exact .zero⟩

omit [Stencil] in
theorem view {a : Leg ℝ} (sh : Shadows (p.top.shape s (.inl i)) a)
    (n : a.q ≠ 0) : View s d v a := by
  let q := |(p.c.X i).q|
  have c : Shadows (q / s.n) |a.q| := by
    have r : Shadows ((p.c.X i).q / s.n) a.q := sh.fst.fst
    simpa [q, abs_div, abs_of_pos (n_plus s).pos] using r.abs
  have z := abs_ne_zero.mpr n
  have f : Shadows (v.q / s.n) |a.q| := shadow_near c (scale_diff h.charge s)
  refine ⟨f, shadow_near sh.fst.snd.fst (h.pitch.high (by eprice [s.weight_pos])), ?_⟩
  have m : Shadows (q / v.q) 1 := by
    have x := c.div f z
    rwa [div_div_div_cancel_right₀ (n_plus s).ne, div_self z] at x
  have y : Shadows ((p.level i + 1 / 2) / q) a.I := sh.snd
  have nq : q ≠ 0 := fun e => (c.ne_zero z) (by rw [e, zero_div])
  have r := (Shadows.ofNat 2).mul (y.mul m)
  rw [← mul_div_assoc, div_mul_cancel₀ _ nq, mul_one, ← mul_div_assoc] at r
  rw [h.level, show 2 * p.level i + 1 = 2 * (p.level i + 1 / 2) by ring]
  exact r

theorem nested (g : p.Tracks d w k) (lt : i<k) (hs : s.Valid) (r : p.Ready t) :
    Trio.Nest s.toPlane s.bandN v w := by
  obtain ⟨a, b, c⟩ := r.prime
  exact (h.view (c.apply _) (b.charge _)).nest (g.view (c.apply _) (b.charge _)) hs
    (b.different lt.ne) (fun e => lt.ne (Sum.inl.inj (b.pitch e)))
    (b.nest_momentum lt k.isLt)

end Tracks

omit [Request] [Design] [Forecast] [Stencil] in
private theorem orient {e : ℤˣ} {x : Coord} (h : 0 < sign e * x.q) :
    let y := (e : ℤ) • x
    y.q = |x.q| ∧ y.pitch = x.pitch := by
  rcases Int.units_eq_one_or e with rfl|rfl <;>
    simp only [sign_one, sign_neg, one_mul, neg_one_mul, neg_pos] at h
  · simp [abs_of_pos h]
  · simp [abs_of_neg h, Coord.q, Coord.pitch_neg]

theorem Ready.tracks (r : p.Ready t) {y} (g : p.Hearing d y) {a}
    (e : j.name a = .inl i) :
    p.Tracks d ⟨(y a).q, (y a).pitch, (p.actor a).level⟩ i := by
  let x := (highSign i : ℤ) • p.c.X i
  have n : 0 < sign (highSign i) * (p.c.X i).q :=
    (div_pos_iff_of_pos_right (n_plus s).pos).mp (by
      rw [mul_div_assoc]; exact r.prime.signed i)
  obtain ⟨c, k⟩ : x.q = _ ∧ x.pitch = _ := orient n

  have z : Large s x :=
    ⟨by rw [c]; exact (r.ok.charge i).abs, by rw [k]; exact r.ok.pitch i⟩
  have m : Price 0 ((y a).site d - x) :=
    ((g.near a).mono (by eprice [s.weight_pos])).sub_trans (r.high_close e)
  constructor
  · rw [← c]; exact m.snd
  · change Price _ ((y a).pitch - d - _)
    rw [← Coord.site_pitch (show (y a).q ≠ 0 from (z.near m).ne), ← k]
    exact z.shift m
  · change (p.actor a).level = _
    rw [p.actor_level, e]
    rfl

end Payload

namespace Script
variable {r : Script s j} {f : r.shop.Tuning}

omit [Stencil] in
theorem named {w : r.Wave} (b : (r.book f).weight w = .resHi) :
    ∃ i, j.name w.2 = .inl i := by
  change rank (j.name w.2) = _ at b
  generalize j.name w.2 = a at *
  cases a with
  | inl => exact ⟨_, rfl⟩
  | inr => cases b

namespace Tuned
variable [Chime] {t : ℝ} (h : r.Tuned t f)
include h

theorem within (w : r.Wave) :
    Price 0 ((r.book f).pitch s w - r.d w.1) :=
  (h.cleared _).nearby_pitch (h.ears _) _

theorem tracks (w : r.Wave) (b : (r.book f).weight w = .resHi) :
    ∃ i, (r.payload w.1).Tracks (r.d w.1) ((r.book f).trio s w) i := by
  obtain ⟨i, n⟩ := named b
  exact ⟨i, (h.cleared _).tracks (h.ears _) n⟩

theorem wf : (r.book f).ReserveWF s where
  small w c _ := by
    change rank (j.name w.2) ≠ _ at c
    change Price 0 ((r.payload w.1).actor w.2).level
    rw [Payload.actor_level]
    generalize j.name w.2 = i at *
    rcases i with i|i
    · exact (c rfl).elim
    · exact Price.zero (A := K)
  high w b := by
    rcases b with b|b
    · obtain ⟨i, k⟩ := h.tracks w b
      change ExactPrice _ ((r.book f).trio s w).h
      rw [k.level, show -s.bandN = s.ny (-1) by unfold Params.bandN Params.ny Params.fy; ring]
      exact ((h.cleared w.1).prime.tall (.inl i)).level_price
    · cases (r.only w).symm.trans b
  pair := by
    rintro ⟨x, a⟩ ⟨y, b⟩ t u near
    obtain rfl : x = y := h.same (h.within (x, a)) (h.within (y, b)) near
    obtain ⟨i, p⟩ := h.tracks _ t
    obtain ⟨k, q⟩ := h.tracks _ u
    rcases lt_trichotomy i k with lt|rfl|lt
    · exact .inr (.inl (p.nested q lt h.stage (h.cleared _).toReady))
    · exact .inl (p.twin q)
    · exact .inr (.inr (q.nested p lt h.stage (h.cleared _).toReady))

end Tuned
end Script

/-- Reserve output with its two detector guarantees.
This includes continuation of the layout to larger catalogs. -/
theorem issue [Chime] [StencilLaw] [PlaneTheory] [GenericTheory]
    [EngineTheory] [DrumTheory] [ChoirTheory] {t : ℝ} {G : Rest}
    (hs : s.Valid) (ht : 0<t) (ts : Bond.TrueScale s t) (hg : s.Timber G) :
    ∃ a, Stock a s t G .reserve ∧ a.ReserveWF s ∧
    ∀ {b : Book} (e : InBook a.toBook b), e.Respects → e.Full .reserve →
      ∃ p, ReserveLayout b s t p := by
  have := Script.enough s
  obtain ⟨j, g⟩ := Jig.exists_good (N := s.L - 1) (by omega) (half_pos ht)
  obtain ⟨r, v⟩ := Script.exists_valid hs hs.frame.plane.bounds g
  have h : r.Fit t := ⟨v, rfl, g⟩
  obtain ⟨f, w⟩ := EngineTheory.win hs ht ts hg h.seed
  have u : r.Tuned t f := ⟨h, hs, w.near, w.reeds⟩
  exact ⟨_, w.stock, u.wf, fun _ ok full => u.layout ok full⟩

end Reserve
end

/-!
# Solo: output through the same engine
-/

section
namespace Solo
open ZoomCalc Plane Det

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {t : ℝ}

namespace Plan
variable {p : Plan s}

theorem Good.seed (h : p.Good (t / 2)) : p.shop.Seed s t p.x where
  toStatic := ⟨p.wired, p.structural, h.priced⟩
  lifts := p.lifts_x
  voice := p.voice_lifts
  paid := p.paid
  fixed := h.fixed
  spaced := h.bench.spaced
  q_price i := by
    rw [toll, show p.shop.weight i = p.weight from rfl, h.notHigh]
    exact (h.charge i).2
  pair := h.valid
  location i := by
    rw [mon_neg, div_inv_eq_mul, mul_comm]
    exact (h.location i).le.trans (by norm_num)
  lock := (show ∀ k : Tablet.empty, _ from isEmptyElim)
  probe := (show ∀ k : Tablet.empty, _ from isEmptyElim)
  spacing _ _ _ e := h.close (h.identify e)
  bucket _ _ _ := by change Price 0 ((0 : K) - 0); rw [sub_self]; exact .zero
  rings a _ c bad :=
    let q := h.balance (fun e => bad (p.clear e)) c
    ⟨.inr q.1, fun e => (h.notTan e).elim, q.2⟩

theorem Good.wf (h : p.Good t) (f : p.shop.Tuning) :
    (p.shop.album f).ReserveWF s := by
  have n : p.weight ≠ .resHi := by rcases h.team with e|e <;> simp [e]
  exact ⟨fun i _ _ => Price.natCast (p.level i.1),
    fun _ e => (h.notTan (e.resolve_left n)).elim,
    fun _ _ e => (n e).elim⟩

theorem counts [GenericTheory] (f : p.shop.Tuning) :
    Charts.Counts (p.shop.album f).toBook := by
  let : Fintype (p.shop.album f).Wave := inferInstanceAs (Fintype (Slot s))
  intro g w k
  rw [tabInt_fintype]
  exact (Finset.sum_subset (Finset.subset_univ w) (fun x _ => k x)).symm

end Plan

theorem issue [EngineTheory] [PlaneTheory] [GenericTheory] {G : Rest}
    (hs : s.Valid) (ht : 0<t) (ts : Bond.TrueScale s t) (hg : s.Timber G)
    {u : Team} (side : u=.soloR ∨ u=.soloT) :
    ∃ a, Stock a s t G u ∧ a.ReserveWF s ∧ ∃ F, a.Restores s u F := by
  obtain ⟨p, k, rfl⟩ := Plan.exists_good _ hs.frame.plane.bounds (half_pos ht) side
  obtain ⟨f, w⟩ := EngineTheory.win hs ht ts hg (k.seed (t := t))
  exact ⟨_, w.stock, k.wf f, k.restores f w.reeds (Plan.counts _)⟩

end Solo
end

section

open ZoomCalc Plane Det

variable [Request] [Design] [Forecast]
  [EngineTheory] [PlaneTheory] [GenericTheory]

theorem soloProof : SoloTheory where
  issue := Solo.issue

theorem reserveProof [Stencil] [Chime] [StencilLaw] [DrumTheory] [ChoirTheory] :
    ReserveTheory where
  issue hs ht ts hg := by
    obtain ⟨a, h, w, e⟩ := Reserve.issue hs ht ts hg
    exact ⟨a, h, w, fun i _ k => e i.toInBook k.toRespects⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.J.Fab.soloProof SmoothBranching.ADS.Ext.J.Fab.reserveProof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab
