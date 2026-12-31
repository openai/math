module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Blueprint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.CodeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount

/-!
# Lock projection and restricted inverse

The final theorem here is the provider of `CodeTheory`. Given the
built hardware, we construct a service in every compatible book.
First we handle the projection and significant probe coefficients;
then we construct the restricted inverse.

## Dual lock coordinates

Projection constructions for Tanner wiring; see ADS on fabrication.
First we construct the two anchor roots and lock basis, and
supply biorthogonal duals:

* For a Tanner index prescribe values on locks by impulse.
* Solve for the ports using the manifest (binary checks).
* Extend to all letters using rig pivots.
* Reserve locks, disjoint and private, have immediate duals.

The mod-4 probe operation has a similar construction (even simpler,
since summing vertices of a block yields a multiple of 4).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped DPrice
section
namespace Code
open Det ZoomCalc

/-! ## Helpers -/

section
variable {A R B S C T X Y : Type} [Reps A R] [Reps B S] [Reps C T] [Reps X Y]

/-- Joint lookup. -/
theorem call {h : A → B → C} (hh : Lifts (Function.uncurry h))
    {f : X → A} {g : X → B} {U} (hf : LiftsOn f U) (hg : LiftsOn g U) :
    LiftsOn (fun x => h (f x) (g x)) U :=
  feed hh (hf.pair hg)

variable [DiscreteZ A]

theorem dot_lifts [AddCommGroup B] [AddCommGroup S] [RepsGroup B S]
    {w : X → Word A} {f : X → A → B}
    (hw : Lifts w) (hf : Lifts (Function.uncurry f)) :
    Lifts (fun x => (w x).dot (f x)) :=
  hw.word_dot (hf.mono (Set.subset_univ _))

theorem pushes [DiscreteZ B] {f : A → B} (hf : Lifts f) :
    Lifts (Word.push f) :=
  LiftsOn.word_push (f := fun (_ : Word A) => f) .id (feed hf (.snd .id))

variable [Zoom]

theorem entry {w : X → Word A} {i : X → A} (hw : Lifts w) (hi : Lifts i) :
    Lifts (fun x => (w x).vec (i x)) :=
  (hw.word_apply hi).standard (fun a => (a : K))
end

variable [Zoom]

section
variable {A : Type}

open Classical in
def hit (i j : A) : K := if i = j then 1 else 0

theorem hit_self (i : A) : hit i i = 1 := ite_eq_left rfl
theorem hit_ne {i j : A} (h : i ≠ j) : hit i j = 0 := ite_eq_right h
open Classical in
theorem hit_congr {B : Type} {i j : A} {x y : B} (e : i = j ↔ x = y) : hit i j = hit x y :=
  if_congr e rfl rfl

theorem hit_price (i j : A) : Price 0 (hit i j) := by
  unfold hit; split
  · exact .one
  · exact .zero

theorem hit_dot (w : Word A) (i : A) : w.dot (hit i) = w.vec i := by
  classical
  rw [show hit i = (fun j => if j = i then (1 : K) else 0) from funext (fun _ =>
    if_congr eq_comm rfl rfl), Word.dot_single, zsmul_eq_mul, mul_one]
  rfl

open Classical in
theorem hit_lifts {X Y R : Type} [Reps X Y] [Reps A R] [DiscreteZ A]
    {f g : X → A} (hf : Lifts f) (hg : Lifts g) :
    Lifts (fun x => hit (f x) (g x)) :=
  (hf.eq hg).if_then_else (.const _) (.const _)

theorem times_price {p} {x : K} (hx : Price p x) (a : ℤ) : Price p (a • x) := by
  rw [zsmul_eq_mul]
  simpa only [zero_add] using (Price.intCast (A := K) a).mul hx

theorem dot_price (w : Word A) {p} {f : A → K} (hf : ∀ i, Price p (f i)) :
    Price p (w.dot f) := by
  rw [Word.dot_def]
  exact .sum fun i _ => times_price (hf i) _

/-- Normalized self dual for a simple word. -/
def selfDual (w : Word A) (i : A) : K :=
  w.vec i * (w.len : K)⁻¹

theorem selfDual_lifts {R : Type} [Reps A R] [DiscreteZ A] :
    Lifts (fun p : Word A × A => selfDual p.1 p.2) :=
  (entry (.fst .id) (.snd .id)).mul
    ((LiftsOn.fst .id).word_len.standard (fun n => (n : K)⁻¹))

theorem selfDual_price (w : Word A) (i) : Price 0 (selfDual w i) := by
  have : Price 0 (w.len : K)⁻¹ := by
    simpa only [map_inv₀, map_natCast] using Price.real (w.len : ℝ)⁻¹
  unfold selfDual
  apply (zero_add (0 : ℝ)) ▸ (Price.intCast (w i)).mul this

theorem selfDual_out (w : Word A) {i} (hi : i ∉ w.support) : selfDual w i = 0 := by
  rw [selfDual, Word.vec_apply, Finsupp.notMem_support_iff.mp hi, Int.cast_zero, zero_mul]

theorem self_dual (w : Word A) (hw : w ≠ 0) (hs : ∀ i, |w i| ≤ 1) :
    w.dot (selfDual w) = 1 := by
  rw [Word.dot_def]
  simp only [zsmul_eq_mul, selfDual, ← mul_assoc, ← Finset.sum_mul, Word.vec_apply]
  rw [mul_inv_eq_one₀]
  · rw [Word.len_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hs i
    rw [abs_le] at this
    have e : w i = 0 ∨ w i = 1 ∨ w i = -1 := by omega
    rcases e with h|h|h <;> rw [h] <;> norm_num
  · exact Nat.cast_ne_zero.mpr (Word.len_eq_zero.not.mpr hw)

omit [Zoom] in
theorem misses (w : Word A) {B : Type} [AddCommGroup B] {f : A → B}
    (h : ∀ i ∈ w.support, f i = 0) : w.dot f = 0 :=
  (w.dot_congr (g := 0) h).trans w.dot_zero

end

variable [Request] [Design] [Forecast]
variable {s : Stage} {h : Header s} {t : Ticket h}

namespace Gear

variable {r : Rack t} (g : Gear r)

/-! ## Joint payments -/

section
variable {A : Type} [AddCommGroup A]

def pay (y : r.Port → A) (v : r.Lock → A) := g.rig.post (g.order y v)

theorem paid {y : r.Port → A} {v} (h : g.Compatible y v) :
    (∀ u, (r.port u).dot (g.pay y v) = y u) ∧
    (∀ l, (g.lock l).dot (g.pay y v) = v l) :=
  (g.readout_iff _ h).mp (g.rig_valid.readout_post _)

theorem pay_lifts {R X T : Type} [Reps A R] [AddCommGroup R] [RepsGroup A R] [Reps X T]
    {y : X → r.Port → A} {v : X → r.Lock → A}
    (hy : Lifts (Function.uncurry y)) (hv : Lifts (Function.uncurry v)) :
    Lifts (fun p : X × r.Wave => g.pay (y p.1) (v p.1) p.2) := by
  have test : Lifts (fun p : X × g.Switch => g.test (v p.1) p.2) :=
    LiftsOn.sum (s := Finset.univ (α := g.V))
      (f := fun z (p : X × g.Switch) => g.b.cut p.2.2 z • v p.1 (p.2.1,z))
      (fun z _ => times ((LiftsOn.snd (.snd .id)).standard (fun k => g.b.cut k z))
        (call hv (.fst .id) (.pair (.fst (.snd .id)) (.const z))))
  have order : Lifts (fun p : X × g.Bay => g.order (y p.1) (v p.1) p.2) :=
    switch₂ hy (test.sub (dot_lifts (f := fun p => y p.1) (feed (g.bill_lifts _) (.snd .id))
      (call hy (.fst (.fst .id)) (.snd .id))))
  exact .extension (g := fun p => g.order (y p.1) (v p.1)) (h := fun _ => 0)
    g.rig_valid.pivot_lifts g.rig_valid.pivot_injective
    (feed order (.pair (.fst (.fst .id)) (.snd .id))) (.const 0) (.snd .id)
end

theorem pay_price {y : r.Port → K} {v} {p}
    (hy : ∀ u, Price p (y u)) (hv : ∀ l, Price p (v l)) (i) :
    Price p (g.pay y v i) := by
  by_cases hi : i ∈ Set.range g.rig.pivot
  · obtain ⟨j,rfl⟩ := hi
    erw [pay, g.rig_valid.post_pivot]
    rcases j with u|k
    · exact hy u
    · have : Price p (g.test v k) := .sum fun _ _ => times_price (hv _) _
      exact this.sub (dot_price _ hy)
  · erw [pay, g.rig.post_out _ hi]
    exact .zero

/-! ## Tanner dual -/

abbrev Index (_g : Gear r) := r.Lock ⊕ Bool

def gen : g.Index → r.Gen
  | .inl l => .inl l.1
  | .inr a => .inr a

def response (j) := g.m.pulse (g.gen j)

def signal (j : g.Index) (l : r.Lock) := hit j (.inl l)

def dual (j) := g.pay (g.response j) (g.signal j)

theorem gen_lifts : Lifts g.gen :=
  .sum_cases (.inl (.fst .id)) (.inr .id)

theorem dual_lifts : Lifts (Function.uncurry g.dual) :=
  g.pay_lifts (y := g.response) (v := g.signal)
    (call g.hm.pulse_lifts (feed g.gen_lifts (.fst .id)) (.snd .id))
    (hit_lifts (.fst .id) (.inl (.snd .id)))

theorem dual_price (j i) : Price (-s.volume) (g.dual j i) :=
  g.pay_price (g.hm.pulse_price _) (fun _ => (hit_price _ _).mono (by eprice [s.weight_pos])) i

theorem solved (j v) : g.m.solve (g.response j) v = hit (g.gen j) v := by
  by_cases e : g.gen j = v
  · subst v; rw [hit_self]; exact g.hm.on _
  · rw [hit_ne e]; exact g.hm.off e

theorem signal_on (c x) : ∑ y, g.signal (.inl (c,x)) (c,y) = 1 := by
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · exact hit_self _
  · intro y _ e
    exact hit_ne (by rintro ⟨⟩; exact e rfl)

theorem responds (j) : g.Compatible (g.response j) (g.signal j) := by
  intro c
  rw [nsmul_eq_mul, Nat.cast_ofNat]
  change g.m.solve (g.response j) (.inl c) = _
  rw [solved]
  by_cases e : g.gen j = .inl c
  · rw [e, hit_self]
    rcases j with ⟨_,_⟩|_ <;> cases e
    exact (g.signal_on ..).symm
  · rw [hit_ne e]
    exact (Finset.sum_eq_zero (fun _ _ => hit_ne (by rintro rfl; exact e rfl))).symm

theorem dual_port (u j) : (r.port u).dot (g.dual j) = g.response j u :=
  (g.paid (g.responds j)).1 u

theorem dual_lock (l j) : (g.lock l).dot (g.dual j) = hit j (.inl l) :=
  (g.paid (g.responds j)).2 l

theorem dual_root (a j) : (r.port (g.m.root a)).dot (g.dual j) = hit j (.inr a) := by
  rw [dual_port]
  change g.m.solve (g.response j) (.inr a) = _
  rw [solved]
  exact hit_congr (by cases j <;> simp [gen])

/-! ## Probe quarters -/

theorem quarters {f : t.Ex → Fin 4} (hf : Lifts f) :
    ∃ F, Lifts F ∧ (∀ x, (r.probe x).dot F = f x) ∧ (∀ l, (g.lock l).dot F = 0) := by
  let i := fun x => r.primary x none
  have hi : Function.Injective i := fun _ _ e => r.pod_injective (Prod.mk.inj e).1
  let y := Function.extend i f (fun _ => 0)
  have hy : Lifts y := lifts_extend (.pair r.pod_lifts (.const _)) hi hf (.const _)
  have c : g.Compatible y 0 := by
    intro k
    have hz (a : Fin 4) : 4 • a = 0 := by revert a; decide
    rw [hz]
    exact Finset.sum_const_zero.symm
  refine ⟨g.pay y 0, ?_, fun x => ((g.paid c).1 (i x)).trans (hi.extend_apply ..), (g.paid c).2⟩
  let : RepsGroup (Fin 4) (Fin 4) := {
    zero := .standard _
    add := fun h j => StandardZ.reads_iff.mpr ((h.ev_standard.and j.ev_standard).mono
      fun e => congrArg₂ (· + ·) e.1 e.2)
    neg := fun h => StandardZ.reads_iff.mpr (h.ev_standard.mono (congrArg Neg.neg))
  }
  have := g.pay_lifts (y := fun _ : Unit => y) (v := fun _ => 0)
    (feed hy (.snd .id)) (.const 0)
  exact feed this (f := fun i => ((),i)) (.pair (.const _) .id)

end Gear

/-! ## Ambient book -/

variable {r : Rack t}

/-- Installation in a book as all Tanner locks and probes. -/
structure Venue (g : Gear r) (b : Book) where
  wave : r.Wave → b.Wave
  lock : r.Lock → b.Lock
  probe : t.Ex → b.Probe
  hb : b.Structural s
  lifts_wave : Lifts wave
  lifts_lock : Lifts lock
  lifts_probe : Lifts probe
  inj_wave : Function.Injective wave
  inj_lock : Function.Injective lock
  inj_probe : Function.Injective probe
  weight (i) : b.weight (wave i) = r.weight i
  bond (i) : b.bond (wave i) = wave (r.bond i)
  charge (u) : b.charge ((r.port u).push wave) = g.m.charge u
  lockTeam (l) : b.lockTeam (lock l) = .tanner
  lock_eq (l) : b.lock (lock l) = (g.lock l).push wave
  probe_eq (x) : b.probe (probe x) = (r.probe x).push wave
  covers (l) : b.lockTeam l = .tanner → l ∈ Set.range lock
  all : Function.Surjective probe

namespace Venue

variable {g : Gear r} {b : Book} (z : Venue g b)

theorem team (i) : b.team (z.wave i) = .tanner := by
  rw [Book.team, z.weight]; cases i <;> rfl

theorem away {i} (h : b.team i ≠ .tanner) : i ∉ Set.range z.wave :=
  fun ⟨j,e⟩ => h (e ▸ z.team j)

theorem reserve_away {l} (hl : b.lockTeam l = .reserve) :
    ∀ i ∈ (b.lock l).support, i ∉ Set.range z.wave :=
  fun _ hi => z.away (by rw [z.hb.lock_support _ _ hi, hl]; decide)

@[elab_as_elim]
theorem lockCases {motive : b.Lock → Prop} (p : b.Lock)
    (tanner : ∀ l, motive (z.lock l))
    (reserve : ∀ l, b.lockTeam l = .reserve → motive l) : motive p := by
  rcases z.hb.lock_team p with h|h
  · exact reserve p h
  obtain ⟨l,rfl⟩ := z.covers p h
  exact tanner l

include z in
theorem quarters : b.Quarters := by
  intro f hf
  obtain ⟨F,hF,hp,hl⟩ := g.quarters (feed hf z.lifts_probe)
  let G := Function.extend z.wave F 0
  have eq : (fun i => G (z.wave i)) = F := funext (z.inj_wave.extend_apply _ _)
  refine ⟨G, lifts_extend z.lifts_wave z.inj_wave hF (.const _), fun p => ?_, fun p => ?_⟩
  · cases p using z.lockCases with
    | tanner => rw [z.lock_eq, Word.push_dot, eq, hl]
    | reserve _ h =>
      exact misses _ (fun i hi => Function.extend_apply' _ _ _ (z.reserve_away h i hi))
  · obtain ⟨x,rfl⟩ := z.all p
    rw [z.probe_eq, Word.push_dot, eq, hp]

def idx : g.Index → b.Index := Sum.map z.lock id

theorem inj_idx : Function.Injective z.idx := by
  rintro (l|a) (k|c) h
  · exact congrArg _ (z.inj_lock (Sum.inl.inj h))
  · contradiction
  · contradiction
  · exact congrArg _ (Sum.inr.inj h)

theorem lifts_idx : Lifts z.idx := .sum_cases (.inl z.lifts_lock) (.inr .id)

theorem block (j) : b.block (z.idx j) = .tanner := by
  cases j
  · exact z.lockTeam _
  · rfl

theorem outside {l} (h : b.lockTeam l = .reserve) : Sum.inl l ∉ Set.range z.idx := by
  rintro ⟨j,e⟩
  have := z.block j
  rw [e] at this
  change b.lockTeam l = _ at this
  rw [this] at h; contradiction

@[elab_as_elim]
theorem indexCases {motive : b.Index → Prop} (p : b.Index)
    (tanner : ∀ j, motive (z.idx j))
    (reserve : ∀ l, b.lockTeam l = .reserve → motive (.inl l)) : motive p := by
  rcases p with l|a
  · exact z.lockCases l (fun _ => tanner (.inl _)) reserve
  · exact tanner (.inr a)

/-! ## Net -/

def inner (j) := Function.extend z.wave (g.dual j) 0

def dual (u : b.Index) (i : b.Wave) :=
  Function.extend z.idx (fun j => z.inner j i)
    (Sum.elim (fun l => selfDual (b.lock l) i) 0) u

theorem inner_lifts : Lifts (Function.uncurry z.inner) :=
  LiftsOn.extension (g := fun p : g.Index × b.Wave => g.dual p.1) (h := fun _ => 0)
    z.lifts_wave z.inj_wave (call g.dual_lifts (.fst (.fst .id)) (.snd .id)) (.const _) (.snd .id)

theorem dual_lifts : Lifts (Function.uncurry z.dual) := by
  refine LiftsOn.extension (g := fun p j => z.inner j p.2)
    (h := fun p => Sum.elim (fun l => selfDual (b.lock l) p.2) 0)
    z.lifts_idx z.inj_idx (call z.inner_lifts (.snd .id) (.snd (.fst .id))) ?_ (.fst .id)
  exact switch₁ (feed selfDual_lifts (.pair (feed z.hb.lifts_lock (.fst .id)) (.snd .id))) (.const _)

def port (u) := (r.port u).push z.wave

theorem port_lifts : Lifts z.port :=
  feed (pushes z.lifts_wave) (r.port_lifts g.ht)

def root (a) := z.port (g.m.root a)

def net : b.Net where
  time := z.root false
  space := z.root true
  dual := z.dual
  dummy := Function.extend z.probe (fun x => z.port (r.pod x,true)) 0

theorem dummy_lifts : Lifts z.net.dummy :=
  lifts_extend z.lifts_probe z.inj_probe (feed z.port_lifts (.pair r.pod_lifts (.const _))) (.const _)

theorem basis_lifts : Lifts z.net.basis :=
  lifts_sum_elim z.hb.lifts_lock (lifts_standard _)

theorem probe_port (x) : b.probe (z.probe x) = z.port (r.primary x none) := z.probe_eq x

theorem dummy (x) : z.net.dummy (z.probe x) = z.port (r.pod x,true) :=
  z.inj_probe.extend_apply (fun x => z.port (r.pod x,true)) 0 x

theorem root_eq (a) : z.net.basis (.inr a) = z.port (g.m.root a) := by cases a <;> rfl

theorem root_low : Low (s.fy 100) (z.net.rootDet s) := by
  unfold Book.Net.rootDet
  rw [show b.charge z.net.time = _ from z.charge _, show b.charge z.net.space = _ from z.charge _]
  exact g.hm.area

theorem push_mem {w : Word r.Wave} {i} (hi : i ∈ (w.push z.wave).support) :
    ∃ a ∈ w.support, z.wave a = i := by
  rw [Finsupp.mem_support_iff] at hi
  by_cases h : i ∈ Set.range z.wave
  · obtain ⟨a,rfl⟩ := h
    rw [Word.push_apply z.inj_wave] at hi
    exact ⟨a,Finsupp.mem_support_iff.mpr hi,rfl⟩
  exact (hi (w.push_out h)).elim

theorem push_team {w : Word r.Wave} {i} (hi : i ∈ (w.push z.wave).support) :
    b.team i = .tanner := by
  obtain ⟨_,_,rfl⟩ := z.push_mem hi
  exact z.team _

theorem team_basis (u i) : i ∈ (z.net.basis u).support → b.team i = b.block u := by
  rcases u with l|a
  · exact z.hb.lock_support l i
  rw [root_eq]; exact z.push_team

theorem team_dummy (p i) (hi : i ∈ (z.net.dummy p).support) : b.weight i = .tanPort := by
  obtain ⟨_,rfl⟩ := z.all p
  rw [dummy] at hi
  obtain ⟨_,ha,rfl⟩ := z.push_mem hi
  rw [z.weight, r.weight_port ha]

theorem inside (j i) : z.net.dual (z.idx j) i = z.inner j i := by
  change z.dual _ _ = _
  rw [dual, z.inj_idx.extend_apply]

theorem dual_wave (j k) : z.net.dual (z.idx j) (z.wave k) = g.dual j k := by
  rw [inside, inner, z.inj_wave.extend_apply]

theorem dual_off (j) {i} (h : i ∉ Set.range z.wave) :
    z.net.dual (z.idx j) i = 0 := by
  rw [inside]; exact Function.extend_apply' _ _ _ h

theorem dual_self {l} (h : b.lockTeam l = .reserve) :
    z.net.dual (.inl l) = selfDual (b.lock l) := by
  funext i
  change z.dual _ _ = _
  rw [dual, Function.extend_apply' _ _ _ (z.outside h)]
  rfl

theorem price_dual (u i) : Price (-s.ny (s.v 230.30)) (z.net.dual u i) := by
  cases u using z.indexCases with
  | tanner j =>
    by_cases h : i ∈ Set.range z.wave
    · obtain ⟨k,rfl⟩ := h
      rw [dual_wave]
      dprice s.weight_pos [g.dual_price j k]
    · rw [z.dual_off _ h]
      exact .zero
  | reserve _ h =>
    rw [z.dual_self h]
    exact (selfDual_price ..).mono (by eprice [s.weight_pos])

theorem team_dual (u i) (hne : b.block u ≠ b.team i) : z.net.dual u i = 0 := by
  cases u using z.indexCases with
  | tanner j =>
    rw [block] at hne
    exact z.dual_off _ (z.away (Ne.symm hne))
  | reserve _ h =>
    rw [z.dual_self h]
    exact selfDual_out _ (fun hi => hne (z.hb.lock_support _ _ hi).symm)

theorem dual_push (w : Word r.Wave) (j) :
    (w.push z.wave).dot (z.net.dual (z.idx j)) = w.dot (g.dual j) := by
  rw [Word.push_dot, funext (z.dual_wave j)]

theorem dual_port (u j) :
    (z.port u).dot (z.net.dual (z.idx j)) = g.response j u := by
  rw [port, dual_push, Gear.dual_port]

theorem bi_inside (j k) : (z.net.basis (z.idx k)).dot (z.net.dual (z.idx j)) = hit j k := by
  rcases k with l|a
  · change (b.lock (z.lock l)).dot _ = _
    rw [z.lock_eq, dual_push, Gear.dual_lock]
  · change (z.net.basis (.inr a)).dot _ = _
    rw [root_eq, port, dual_push, Gear.dual_root]

theorem bi_outside {l} (h : b.lockTeam l = .reserve) (k) :
    (b.lock k).dot (z.net.dual (.inl l)) = hit l k := by
  rw [z.dual_self h]
  by_cases e : l = k
  · subst k
    rw [hit_self]
    refine self_dual _ ?_ (z.hb.lock_simple l)
    obtain ⟨_,hi,_⟩ := z.hb.res_pair _ h
    exact Finsupp.support_nonempty_iff.mp ⟨_,hi⟩
  · rw [hit_ne e]
    exact misses _ (fun _ hi => selfDual_out _ (fun hi' => e (z.hb.res_uniq _ _ _ h hi' hi)))

theorem bi_team (u v) (e : b.block u ≠ b.block v) :
    (z.net.basis v).dot (z.net.dual u) = hit u v := by
  rw [hit_ne (show u ≠ v from fun h => e (congrArg _ h))]
  exact misses _ (fun i hi => z.team_dual _ _ (by rwa [z.team_basis _ _ hi]))

theorem bi (u v) : (z.net.basis v).dot (z.net.dual u) = hit u v := by
  cases u using z.indexCases with
  | tanner j =>
    cases v using z.indexCases with
    | tanner k => exact (z.bi_inside j k).trans (hit_congr z.inj_idx.eq_iff.symm)
    | reserve l h =>
      apply z.bi_team
      rw [block]
      change Team.tanner ≠ b.lockTeam l
      rw [h]; decide
  | reserve l h =>
    rcases v with k|a
    · exact (z.bi_outside h k).trans (hit_congr (by simp only [Sum.inl.injEq]))
    apply z.bi_team
    change b.lockTeam l ≠ .tanner
    rw [h]; decide

end Venue
end Code
end
/-!
## The projection and probe coefficients

* Changing generators: annihilating the lock-root basis is equivalent
  (for liftable functionals) to annihilating the ports, cuts and
  reserve locks.
* The net projection fixes all these generators.
* Reading off the probe coefficients yields also their replicated,
  significant part (needed to transport cancellations).
-/

section
namespace Code
open Det ZoomCalc

variable [Zoom]

section
variable {A X : Type}

theorem dot_mul (w : Word A) (x : K) (f : A → K) :
    w.dot (fun i => x * f i) = x * w.dot f := by
  simp only [Word.dot_def, zsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem dot_sum (w : Word A) (s : Finset X) (f : X → A → K) :
    w.dot (fun i => ∑ x ∈ s, f x i) = ∑ x ∈ s, w.dot (f x) := by
  simp only [Word.dot_def, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem dot_int (w : Word A) (μ : MeasureZ X) (f : X → A → K) :
    w.dot (fun i => ∫ᶻ x, f x i ∂μ) = ∫ᶻ x, w.dot (f x) ∂μ := by
  simp only [Word.dot_def, zsmul_eq_mul, integralZ_sum, integralZ_const_mul]

theorem vec_price (w : Word A) (i) : Price 0 (w.vec i) := .intCast _

end

section
variable [GenericTheory]
variable {A R B S : Type} [Reps A R] [Tabular A] [Reps B S] [Tabular B]

/-- A large table with an exceptional part enumerated by a smaller table. -/
theorem exceptional {e : A → B} {f : B → K} {p q : ℝ}
    (c : Price 0 (tabCard A)) (d : Price p (tabCard B)) (pq : 0 ≤ p + q)
    (he : Lifts e) (hi : Function.Injective e) (hf : Lifts f)
    (ha : ∀ i, Price 0 (f (e i))) (hb : ∀ i, i ∉ Set.range e → Price q (f i)) :
    Price 0 (integralZ (tabZ B) f) := by
  let g := Function.extend e (f ∘ e) 0
  have hg : Lifts g := lifts_extend he hi (feed hf he) (.const _)
  have eq : integralZ (tabZ A) (f ∘ e) = integralZ (tabZ B) g :=
    tabInt_inj he hi (feed hf he) (fun _ => (hi.extend_apply (f ∘ e) 0 _).symm)
      (fun _ h => Function.extend_apply' _ _ _ h)
  have pg : Price 0 (integralZ (tabZ B) g) := by
    rw [← eq]
    simpa only [Function.comp_def, zero_add] using price_tabInt c (feed hf he) ha
  rw [← sub_add_cancel (integralZ _ f) (integralZ _ g)]
  refine Price.add ?_ pg
  rw [← integralZ_sub]
  refine (price_tabInt d (hf.sub hg) ?_).mono pq
  intro i; unfold g
  by_cases h : i ∈ Set.range e
  · obtain ⟨_,rfl⟩ := h
    rw [hi.extend_apply, Function.comp_apply, sub_self]
    exact .zero
  · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, sub_zero]
    exact hb i h

end

variable [Request] [Design] [Forecast]
variable {s : Stage} {h : Header s} {t : Ticket h}

namespace Venue

variable {r : Rack t} {g : Gear r} {b : Book} (z : Venue g b)

/-! ## Change of generators -/

/-- Cuts clipped using marks (rather than pivots). -/
def slab (k) := (g.clip true k).push z.wave

theorem slab_lifts : Lifts z.slab :=
  feed (pushes z.lifts_wave) (g.clip_lifts true)

def Null (f : b.Wave → K) : Prop :=
  ∀ v, (z.net.basis v).dot f = 0

structure Silent (f : b.Wave → K) : Prop where
  port (u) : (z.port u).dot f = 0
  slab (k) : (z.slab k).dot f = 0
  reserve (l) : b.lockTeam l = .reserve → (b.lock l).dot f = 0

theorem dot_sum_lock (f : b.Wave → K) (c) :
    ∑ x, (b.lock (z.lock (c,x))).dot f =
    4 • g.m.read (fun u => (z.port u).dot f) c := by
  simp only [z.lock_eq, port, Word.push_dot]
  exact g.dot_sum ..

theorem ports_null {f} (hf : Lifts f) (hn : z.Null f) (u) :
    (z.port u).dot f = 0 := by
  let y := fun u => (z.port u).dot f
  have hy : Lifts y := dot_lifts (f := fun _ => f) z.port_lifts (feed hf (.snd .id))
  have h : g.m.solve y = 0 := by
    funext v
    rcases v with c | a
    · simpa only [nsmul_eq_mul, Nat.cast_ofNat, Manifest.solve, y, Pi.zero_apply] using
        (z.dot_sum_lock f c).symm.trans (Finset.sum_eq_zero fun x _ => hn (.inl (z.lock (c,x))))
    · change (z.port (g.m.root a)).dot f = 0
      exact z.root_eq a ▸ hn (.inr a)
  exact congrFun (g.hm.detect y hy h) u

theorem silent {f} (hf : Lifts f) (hn : z.Null f) : z.Silent f where
  port := z.ports_null hf hn
  reserve l _ := hn (.inl l)
  slab k := by
    have hp : (fun u => (r.port u).dot (fun i => f (z.wave i))) = 0 := by
      funext u; rw [← Word.push_dot]
      exact z.ports_null hf hn _
    have hl (l) : (g.lock l).dot (fun i => f (z.wave i)) = 0 := by
      rw [← Word.push_dot, ← z.lock_eq]
      exact hn (.inl (z.lock l))
    rw [slab, Word.push_dot, Gear.clip_dot, hp, Word.dot_zero, sub_zero, Gear.cut_dot]
    simp only [hl, smul_zero, Finset.sum_const_zero]

theorem quiet {f} (hs : z.Silent f) : z.Null f := by
  rintro (l|a)
  · cases l using z.lockCases with
    | reserve l h => exact hs.reserve l h
    | tanner l =>
      change (b.lock (z.lock l)).dot f = 0
      rw [z.lock_eq, Word.push_dot]
      refine g.recover true _ g.compatible_zero ?_ ?_ l
      · intro u
        rw [← Word.push_dot]
        exact hs.port u
      · intro k
        rw [← Word.push_dot, Gear.price_zero]
        exact hs.slab k
  · rw [root_eq]
    exact hs.port _

/-! ## The projection -/

theorem dual_joint : Lifts (Function.uncurry z.net.dual) := z.dual_lifts

/-- Row of the deviation from identity. -/
def deviation (i) := z.net.proj i - hit i

theorem deviation_eq (w : Word b.Wave) (i) :
    w.dot (z.deviation i) = w.dot (z.net.proj i) - w.vec i := by
  rw [deviation, Word.dot_sub, hit_dot]

theorem project (w : Word b.Wave) (i) :
    w.dot (z.net.proj i) =
      ∫ᶻ u, (z.net.basis u).vec i * w.dot (z.net.dual u) ∂tabZ b.Index :=
  (dot_int w _ (fun u j => (z.net.basis u).vec i * z.net.dual u j)).trans
    (tabInt_congr fun _ => dot_mul ..)

section
variable [GenericTheory]

theorem proj_lifts (i) : Lifts (z.net.proj i) :=
  LiftsOn.tabInt (p := fun j u => (z.net.basis u).vec i * z.net.dual u j)
    ((entry (feed z.basis_lifts (.snd .id)) (.const i)).mul
      (call z.dual_joint (.snd .id) (.fst .id)))

theorem null (i) : z.Null (z.deviation i) := by
  intro v
  rw [deviation_eq, project, tabInt_single v, z.bi, hit_self, mul_one, sub_self]
  exact fun u h => by rw [z.bi, hit_ne h, mul_zero]

theorem projected (i) : z.Silent (z.deviation i) :=
  z.silent ((z.proj_lifts i).sub (hit_lifts (.const i) .id)) (z.null i)

theorem frame : z.net.FrameOK s where
  lifts_dual := z.dual_joint
  lifts_dummy := z.dummy_lifts
  root_low := z.root_low
  price_dual := z.price_dual
  team_dual := z.team_dual
  team_basis := z.team_basis
  diag u := (z.bi ..).trans (hit_self u)
  off _ _ h := (z.bi ..).trans (hit_ne (Ne.symm h))
  resolve p i := by
    obtain ⟨x,rfl⟩ := z.all p
    rw [probe_port, ← sub_eq_zero, ← deviation_eq]
    exact (z.projected i).port _
  team_dummy := z.team_dummy

end

/-! ## Probe coefficients -/

def lane (x : t.Ex) (j : r.bin × h.deck.V) := z.lock (r.row x j.1, j.2)

theorem lane_inj (x) : Function.Injective (z.lane x) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  cases z.inj_lock h
  rfl

theorem lane_lifts (x) : Lifts (z.lane x) :=
  feed z.lifts_lock (.pair (.inl (.pair (.const x) (.fst .id))) (.snd .id))

theorem coeff_lifts (p) : Lifts (z.net.coeff p) :=
  dot_lifts (.const _) z.dual_joint

theorem link_lifts (p) : Lifts (z.net.link p) :=
  feed (z.coeff_lifts p) (.inl .id)

theorem coeff_probe (x j) :
    z.net.coeff (z.probe x) (z.idx j) = g.m.pulse (g.gen j) (r.primary x none) := by
  rw [Book.Net.coeff, probe_port, dual_port]; rfl

theorem link_probe (x l) :
    z.net.link (z.probe x) (z.lock l) = g.m.pulse (.inl l.1) (r.primary x none) :=
  z.coeff_probe x (.inl l)

theorem supported (p l) (h : b.lockTeam l ≠ .tanner) : z.net.link p l = 0 := by
  refine misses _ (fun i hi => z.team_dual (.inl l) _ ?_)
  rw [Book.team, z.hb.probe_support p i hi]
  exact h

theorem root_tiny (p a) : Price (s.fy 0.02) (z.net.coeff p (.inr a)) := by
  obtain ⟨x,rfl⟩ := z.all p
  rw [show (Sum.inr a : b.Index) = z.idx (.inr a) from rfl, coeff_probe]
  exact g.hm.remote _ _ (fun _ e => by contradiction)

theorem uniform :
    ∃ a : r.bin → K, ∀ x j, z.net.link (z.probe x) (z.lane x j) = a j.1 := by
  obtain ⟨a,h⟩ := g.hm.uniform
  exact ⟨a, fun _ _ => (z.link_probe ..).trans (h ..)⟩

theorem near (x j) : Price 0 (z.net.link (z.probe x) (z.lane x j)) := by
  rw [lane, link_probe]
  exact g.hm.near ..

theorem remote (x l) (hl : l ∉ Set.range (z.lane x)) :
    Price (s.fy 0.02) (z.net.link (z.probe x) l) := by
  cases l using z.lockCases with
  | reserve _ h =>
    rw [supported _ _ _ (by rw [h]; decide)]
    exact .zero
  | tanner l =>
    rw [link_probe]
    apply g.hm.remote
    intro k e
    exact hl ⟨(k,l.2), congrArg z.lock (Prod.ext (Sum.inl.inj e.symm) rfl)⟩

variable [GenericTheory]

theorem mass (p) : Price 0 (∫ᶻ l, |z.net.link p l| ∂tabZ b.Lock) := by
  obtain ⟨x,rfl⟩ := z.all p
  have c : Price 0 (tabCard (r.bin × h.deck.V)) := by
    rw [tabCard_prod, tabCard_fin]
    dprice s.weight_pos [g.hm.cheap]
  exact exceptional c z.hb.lock_card (q := s.fy 0.02) (by eprice [s.weight_pos])
    (z.lane_lifts x) (z.lane_inj _) (z.link_lifts _).abs
    (fun _ => (z.near ..).abs) (fun l hl => (z.remote x l hl).abs)

theorem close (p i) :
    Price (s.fy 0.01) ((b.probe p).vec i -
      ∫ᶻ l, z.net.link p l * (b.lock l).vec i ∂tabZ b.Lock) := by
  have eq : (b.probe p).vec i =
      ∫ᶻ u, z.net.coeff p u * (z.net.basis u).vec i ∂tabZ b.Index :=
    (z.frame.resolve p i).symm.trans ((z.project _ i).trans (tabInt_congr fun _ => mul_comm ..))
  rw [eq, tabInt_sum ((z.coeff_lifts p).mul (entry z.basis_lifts (.const i)))]
  change Price _ ((∫ᶻ l, z.net.link p l * (b.lock l).vec i ∂tabZ b.Lock) + _ - _)
  rw [add_sub_cancel_left, tabInt_fintype]
  exact Price.sum fun a _ => ((z.root_tiny p a).mul (vec_price ..)).mono (by eprice [s.weight_pos])

end Venue
end Code
end

/-!
# Restricted bond-swap inverse

The projection span of the Tanner team has been re-presented
using ports and clipped cuts. This choice diagonalizes by blocks
the Gram form obtained from the bond swap:

* the ports are paired, coupling at mark bonds;
* because we used **marks** to clip, the cuts have zero mark
  coefficients. This leaves only the within-block Gram matrices,
  with inversion guaranteed by the brace.

There is also a disjoint component from reserve locks, easily
inverted.

See ADS, fabrication and restricted swap matrices.
-/

section
namespace Code
open Det ZoomCalc

variable [Zoom]

/-! ## Building a kernel from words -/

abbrev Mat (b : Book) := b.Wave → b.Wave → K

variable {b : Book}

/-- One contribution. The column variable runs through letters
of the word, and the row variable through another vector. -/
def roll {A R : Type} [Reps A R] [Tabular A]
    (v : A → Word b.Wave) (f : A → b.Wave → K) : Mat b :=
  fun i j => ∫ᶻ a, f a i * (v a).vec j ∂tabZ A

section
variable (b)
variable (m : b.Wave → K)

/-- Testing one output row through a bond mass. -/
def field (g : Mat b) (i j : b.Wave) : K := g i (b.bond j) * m j

def test (g : Mat b) (w : Word b.Wave) (i : b.Wave) :=
  w.dot (field b m g i)

/-- The bond Gram form on words. -/
def gram (w v : Word b.Wave) : K :=
  w.dot (fun j => m j * v.vec (b.bond j))

theorem test_add (g h w i) :
    test b m (g + h) w i = test b m g w i + test b m h w i := by
  have e : field b m (g + h) i = field b m g i + field b m h i :=
    funext (fun _ => add_mul ..)
  rw [test, e, Word.dot_add]; rfl

theorem test_roll {A R : Type} [Reps A R] [Tabular A] (v : A → Word b.Wave) (f w i) :
    test b m (roll v f) w i =
      ∫ᶻ a, f a i * gram b m w (v a) ∂tabZ A := by
  let p a j := f a i * (m j * (v a).vec (b.bond j))
  have e : field b m (roll v f) i = (fun j => ∫ᶻ a, p a j ∂tabZ A) := by
    funext j
    rw [field, roll, ← integralZ_mul_const]
    apply tabInt_congr
    intro a; unfold p
    rw [mul_assoc, mul_comm _ (m j)]
  rw [test, e, dot_int]
  exact tabInt_congr (fun _ => dot_mul ..)

end

section
variable [GenericTheory]
variable {A R : Type} [Reps A R] [Tabular A]
variable {v : A → Word b.Wave} {f : A → b.Wave → K}
variable (hv : Lifts v) (hf : Lifts (Function.uncurry f))
include hv hf

theorem roll_lifts : Lifts (Function.uncurry (roll v f)) :=
  LiftsOn.tabInt (p := fun (ij : b.Wave × b.Wave) a => f a ij.1 * (v a).vec ij.2)
    ((call hf (.snd .id) (.fst (.fst .id))).mul (entry (feed hv (.snd .id)) (.snd (.fst .id))))

theorem roll_price {p q : ℝ} (c : Price p (tabCard A)) (i j)
    (h : ∀ a, Price q (f a i)) :
    Price (p + q) (roll v f i j) :=
  price_tabInt c ((call hf .id (.const i)).mul (entry hv (.const j))) fun a =>
    ((h a).mul (vec_price ..)).mono (add_zero _).ge

theorem roll_span {x : b.Wave → K} (hx : Lifts x) {j : b.Wave}
    (e : ∀ a, (v a).dot x = (v a).vec j) (i) :
    (∫ᶻ k, x k * roll v f i k ∂tabZ b.Wave) = roll v f i j := by
  simp only [roll, ← integralZ_const_mul]
  rw [tabInt_swap (p := fun k a => x k * (f a i * (v a).vec k))]
  · refine tabInt_congr (fun a => ?_)
    rw [← e, Word.dot, ← tabInt_word, ← integralZ_const_mul]
    exact tabInt_congr fun k => by
      rw [smul_eq_mul, Word.vec_apply, mul_comm (x k), mul_assoc]
  · exact (feed hx (.fst .id)).mul ((call hf (.snd .id) (.const i)).mul
      (entry (feed hv (.snd .id)) (.fst .id)))

end

theorem vec_out {A : Type} (w : Word A) {i} (hi : i ∉ w.support) : w.vec i = 0 := by
  rw [Word.vec_apply, Finsupp.notMem_support_iff.mp hi, Int.cast_zero]

variable [Request] [Design] [Forecast]
variable {s : Stage} {h : Header s} {t : Ticket h}

namespace Venue

variable {r : Rack t} {g : Gear r} (z : Venue g b)

/-! ### Price levels -/

/-- Upper bound on mass exponents by weight. -/
abbrev cap (s : Stage) (w : Weight) := -s.pole w + s.ny (s.v 230.47)

/-- Desired inverse precision by weight. -/
abbrev level (s : Stage) (w : Weight) := s.pole w - s.ny (s.v 230.475)

theorem enough (s : Stage) (w) : level s w ≤ -s.volume + -cap s w := by
  eprice [s.weight_pos]

theorem levels (s : Stage) : level s .tanPort ≤ level s .tanNode := by
  simp only [level, Params.pole]
  rw [ite_eq_right (by decide), ite_eq_left trivial]
  eprice [s.weight_pos]

/-! ## Criteria on a component -/

structure Piece (t : Team) (w : Weight) (R : Mat b) : Prop where
  lifts : Lifts (Function.uncurry R)
  price (i j) : Price (level s w) (R i j)
  active (i j) : b.team i ≠ t → R i j = 0
  symm (i j) : R i j = R j i
  span (i j) : (∫ᶻ k, z.net.proj i k * R k j ∂tabZ b.Wave) = R i j

theorem piece [GenericTheory]
    {A T : Type} [Reps A T] [Tabular A] {v : A → Word b.Wave} {f : A → b.Wave → K}
    {t : Team} {w : Weight}
    (hv : Lifts v) (hf : Lifts (Function.uncurry f)) (c : Price (-s.volume) (tabCard A))
    (price : ∀ a i, Price (-cap s w) (f a i))
    (active : ∀ a i, b.team i ≠ t → f a i = 0)
    (span : ∀ a i, (v a).dot (z.deviation i) = 0)
    (symm : ∀ i j, roll v f i j = roll v f j i) :
    z.Piece t w (roll v f) where
  lifts := roll_lifts hv hf
  price i j := (roll_price hv hf c i j (fun a => price a i)).mono (enough s w)
  active _ _ h := tabInt_zero fun _ => by rw [active _ _ h, zero_mul]
  symm := symm
  span i j := by
    rw [symm i j, ← roll_span hv hf (z.proj_lifts i)]
    · exact tabInt_congr fun _ => by rw [symm]
    · exact fun a => by rw [← sub_eq_zero, ← deviation_eq]; exact span ..

section
variable {z} {t : Team} {w : Weight} {R : Mat b} (hp : z.Piece t w R)
include hp

theorem Piece.block (i j) (h : b.team i ≠ b.team j) : R i j = 0 := by
  by_cases e : b.team i = t
  · subst t; rw [hp.symm, hp.active _ _ (Ne.symm h)]
  exact hp.active _ _ e

theorem Piece.foreign (m) (v : Word b.Wave) (h : ∀ k ∈ v.support, b.team k ≠ t) (i) :
    test b m R v i = 0 := by
  refine misses _ (fun k hk => ?_)
  have : b.team (b.bond k) ≠ t := by rw [Book.team, z.hb.weight_bond]; exact h k hk
  rw [field, hp.symm, hp.active _ _ this, zero_mul]

end

/-! ## Reserve inverse -/

def diagonal (_z : Venue g b) (m l) := gram b m (b.lock l) (b.lock l)

def feature (m : b.Wave → K) (l : b.Lock) (i : b.Wave) :=
  if b.lockTeam l = .reserve then (b.lock l).vec i * (z.diagonal m l)⁻¹ else 0

def reserve (m : b.Wave → K) : Mat b := roll b.lock (z.feature m)

omit [Request] [Design] [Forecast] in
theorem int_low {a : ℤ} (ha : a ≠ 0) : Low 0 (a : K) := by
  simpa only [map_intCast] using (ExactPrice.real (Int.cast_ne_zero.mpr ha)).2

variable {m : b.Wave → K} (hm : b.Mass s m)

include hm in
theorem diag_low {l} (h : b.lockTeam l = .reserve) :
    Low (cap s .tanPort) (z.diagonal m l) := by
  classical
  obtain ⟨i,hi,hw,hk⟩ := z.hb.res_pair _ h
  have hj : b.bond i ∈ (b.lock l).support := (hk i hi).mpr (.inl rfl)
  let a : ℤ := 2 * b.lock l i * b.lock l (b.bond i)
  have e : z.diagonal m l = (a : K) * m i := by
    rw [diagonal, gram, Word.dot_def, ← Finset.add_sum_erase _ _ hi,
      Finset.sum_eq_single_of_mem _ (Finset.mem_erase.mpr ⟨z.hb.bond_ne i,hj⟩)]
    · simp only [Word.vec_apply, zsmul_eq_mul, z.hb.bond_bond, hm.symm, a, Int.cast_mul,
        Int.cast_ofNat]
      ring
    · intro k hk' hkj
      obtain ⟨hki,hs⟩ := Finset.mem_erase.mp hk'
      have : b.bond k ∉ (b.lock l).support := by
        rw [hk k hs]
        exact not_or.mpr ⟨hki,hkj⟩
      rw [vec_out _ this, mul_zero, smul_zero]
  rw [e]
  have ha : a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (Finsupp.mem_support_iff.mp hi))
      (Finsupp.mem_support_iff.mp hj)
  have low := hm.low i
  rw [hw] at low
  exact ((int_low ha).mul low).mono (zero_add _).le

include hm in
theorem feature_lifts : Lifts (Function.uncurry (z.feature m)) := by
  have hd : Lifts (z.diagonal m) :=
    dot_lifts (f := fun l j => m j * (b.lock l).vec (b.bond j))
      z.hb.lifts_lock ((feed hm.lifts (.snd .id)).mul
        (entry (feed z.hb.lifts_lock (.fst .id)) (feed z.hb.lifts_bond (.snd .id))))
  refine ((feed z.hb.lifts_lockTeam (.fst .id)).eq (.const Team.reserve)).split ?_ ?_
  · have hv : Lifts (fun p : b.Lock × b.Wave => (b.lock p.1).vec p.2) :=
      entry (feed z.hb.lifts_lock (.fst .id)) (.snd .id)
    exact ((hv.mono (Set.subset_univ _)).mul ((feed hd (.fst .id)).inv
      (fun _ hp => (z.diag_low hm hp.2).ne_zero))).congr fun _ hp => (ite_eq_left hp.2).symm
  · exact (LiftsOn.const 0).congr fun _ hp => (ite_eq_right hp.2).symm

include hm in
theorem reserve_piece [GenericTheory] : z.Piece .reserve .tanPort (z.reserve m) := by
  refine z.piece z.hb.lifts_lock (z.feature_lifts hm) z.hb.lock_card ?_ ?_
    (fun l i => z.null i (.inl l)) ?_
  · intro l i
    rw [feature]
    split
    next h => exact ((vec_price ..).mul (z.diag_low hm h).inv).mono (zero_add _).ge
    exact .zero
  · intro l i hi
    rw [feature]
    split
    next h => rw [vec_out, zero_mul]; exact fun hk => hi ((z.hb.lock_support _ _ hk).trans h)
    rfl
  · intro i j
    apply tabInt_congr
    intro l
    unfold feature
    split
    · ac_rfl
    · rw [zero_mul, zero_mul]

include z in
theorem gram_away {l} (h : b.lockTeam l = .reserve) {k} (e : k ≠ l) :
    gram b m (b.lock l) (b.lock k) = 0 :=
  misses _ (fun i hi => by
    rw [vec_out, mul_zero]
    exact fun hj => e (z.hb.res_bond _ _ _ h hi hj).symm)

include hm in
theorem reserve_test [GenericTheory] {l} (h : b.lockTeam l = .reserve) (i) :
    test b m (z.reserve m) (b.lock l) i = (b.lock l).vec i := by
  rw [reserve, test_roll, tabInt_single l]
  · rw [feature, ite_eq_left h]
    exact inv_mul_cancel_right₀ (z.diag_low hm h).ne_zero _
  · exact fun _ e => by rw [z.gram_away h e, mul_zero]

/-! ## Gram blocks -/

def markMass (m : b.Wave → K) (u) := m (z.wave (r.mark u))
def cellMass (m : b.Wave → K) (c i) := m (z.wave (r.wire c i))

theorem gram_push (v w : Word r.Wave) :
    gram b m (v.push z.wave) (w.push z.wave) =
    v.dot (fun i => m (z.wave i) * (w (r.bond i) : K)) := by
  rw [gram, Word.push_dot]
  simp only [Word.vec_apply, z.bond, Word.push_apply z.inj_wave]

theorem gram_port (u) (w : Word r.Wave) (hw : ∀ p k, w (r.rear p k) = 0) :
    gram b m (z.port u) (w.push z.wave) =
    z.markMass m u * (w (r.mark (r.mate u)) : K) := by
  have h : r.mark u ∈ (r.port u).support := (r.port_mem u).mpr ⟨_,r.leg_mark u⟩
  rw [port, gram_push, Word.dot_def, Finset.sum_eq_single_of_mem _ h]
  · rw [Rack.mark_leg, one_smul, Rack.bond_mark]; rfl
  · intro i hi hn
    obtain ⟨j,rfl⟩ := (r.port_mem _).mp hi
    cases j using tailCases
    · rw [Rack.bond_old, hw, Int.cast_zero, mul_zero, smul_zero]
    · exact (hn (r.leg_mark _)).elim

theorem gram_mate (u) : gram b m (z.port u) (z.port (r.mate u)) = z.markMass m u := by
  change gram b m _ ((r.port _).push _) = _
  rw [z.gram_port _ _ (r.port_rear _), Rack.mark_leg, Int.cast_one, mul_one]

theorem gram_far {u v} (e : v ≠ r.mate u) : gram b m (z.port u) (z.port v) = 0 := by
  change gram b m _ ((r.port _).push _) = _
  rw [z.gram_port _ _ (r.port_rear _), ← Rack.leg_mark, r.port_other e, Int.cast_zero, mul_zero]

theorem port_slab (u k) : gram b m (z.port u) (z.slab k) = 0 := by
  rw [slab, z.gram_port _ _ (g.clip_rear _ _), ← Rack.loc_mark, Gear.clip_loc, Int.cast_zero, mul_zero]

section
variable [GenericTheory]

theorem gram_slab (c k) (w : Word r.Wave) (hw : ∀ p j, w (r.rear p j) = 0) :
    gram b m (z.slab (c,k)) (w.push z.wave) =
    ∑ a, (h.deck.flow (g.b.cut k) a : K) *
      (z.cellMass m c a * (w (r.wire c (h.deck.flip a)) : K)) := by
  classical
  have hinj : Function.Injective (r.wire c) := fun _ _ e => (Prod.mk.inj (Sum.inr.inj e)).2
  rw [slab, gram_push, Word.dot, ← tabInt_word,
    tabInt_finset (Finset.univ.image (r.wire c)), Finset.sum_image hinj.injOn]
  · refine Finset.sum_congr rfl (fun _ _ => ?_)
    rw [Gear.clip_wire]; rfl
  · intro i hi
    cases i using Rack.waveCases with
    | leg u j =>
      cases j using tailCases
      · rw [Rack.bond_old, hw, Int.cast_zero, mul_zero, smul_zero]
      · rw [Rack.leg_mark, ← Rack.loc_mark, Gear.clip_loc, Int.cast_zero, zero_smul]
    | rear => rw [Gear.clip_rear, Int.cast_zero, zero_smul]
    | wire d a =>
      by_cases e : c = d
      · subst d; exact (hi (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
      rw [g.clip_other e, Int.cast_zero, zero_smul]

theorem slab_port (k u) : gram b m (z.slab k) (z.port u) = 0 := by
  obtain ⟨_,_⟩ := k
  rw [port, z.gram_slab _ _ _ (r.port_rear _)]
  simp only [Rack.port_wire, Int.cast_zero, mul_zero, Finset.sum_const_zero]

theorem slab_gram (c p q) :
    gram b m (z.slab (c,p)) (z.slab (c,q)) =
    g.b.gram (z.cellMass m c) p q := by
  rw [show z.slab (c,q) = (g.clip true _).push _ from rfl,
    z.gram_slab _ _ _ (g.clip_rear _ _)]
  simp only [Gear.clip_wire, Brace.gram]

theorem slab_far {c d} (e : d ≠ c) (p q) :
    gram b m (z.slab (c,p)) (z.slab (d,q)) = 0 := by
  rw [show z.slab (d,q) = (g.clip true _).push _ from rfl,
    z.gram_slab _ _ _ (g.clip_rear _ _)]
  simp only [g.clip_other e, Int.cast_zero, mul_zero, Finset.sum_const_zero]

end

/-! ## Port contribution -/

theorem port_team (u) : ∀ i ∈ (z.port u).support, b.team i = .tanner :=
  fun _ => z.push_team

theorem slab_team (k) : ∀ i ∈ (z.slab k).support, b.team i = .tanner :=
  fun _ => z.push_team

theorem unique_port {i u} (hi : i ∈ (z.port u).support) {v} (e : v ≠ u) :
    (z.port v).vec i = 0 := by
  obtain ⟨a,ha,rfl⟩ := z.push_mem hi
  obtain ⟨_,rfl⟩ := (r.port_mem _).mp ha
  rw [port, Word.vec_apply, Word.push_apply z.inj_wave, r.port_other e, Int.cast_zero]

def pair (m : b.Wave → K) (u i) :=
  (z.port (r.mate u)).vec i * (z.markMass m u)⁻¹

def ports (m : b.Wave → K) : Mat b := roll z.port (z.pair m)

theorem cross (x) :
    z.net.cross m (z.probe x) = z.markMass m (r.primary x none) := by
  rw [Book.Net.cross, probe_port, dummy]
  exact z.gram_mate _

section
include hm

theorem mark_symm (u) : z.markMass m (r.mate u) = z.markMass m u := by
  rw [markMass, ← Rack.bond_mark, ← z.bond, hm.symm]
  rfl

theorem mark_low (u) : Low (cap s .tanPort) (z.markMass m u) := by
  have := hm.low (z.wave (r.mark u))
  rw [z.weight] at this
  exact this

theorem cross_low (p) : Low (cap s .tanPort) (z.net.cross m p) := by
  obtain ⟨_,rfl⟩ := z.all p
  rw [cross]
  exact z.mark_low hm _

theorem pair_lifts : Lifts (Function.uncurry (z.pair m)) :=
  have hv : Lifts (z.markMass m) := feed hm.lifts (feed z.lifts_wave r.mark_lifts)
  (entry (feed z.port_lifts (feed r.mate_lifts (.fst .id))) (.snd .id)).mul
    ((feed hv (.fst .id)).inv (fun _ _ => (z.mark_low hm _).ne_zero))

variable [GenericTheory]

theorem ports_piece : z.Piece .tanner .tanPort (z.ports m) := by
  refine z.piece z.port_lifts (z.pair_lifts hm) g.port_card ?_ ?_
    (fun u i => (z.projected i).port u) ?_
  · intro u i
    exact ((vec_price ..).mul (z.mark_low hm u).inv).mono (zero_add _).ge
  · intro u i hi
    rw [pair, vec_out _ (fun h => hi (z.port_team _ _ h)), zero_mul]
  · intro i j
    refine tabInt_bij r.mate_lifts (Function.Involutive.bijective r.mate_mate)
      ((call (z.pair_lifts hm) .id (.const i)).mul (entry z.port_lifts (.const j))) ?_
    intro u
    rw [pair, pair, z.mark_symm hm, Rack.mate_mate]
    ac_rfl

theorem ports_test (u i) : test b m (z.ports m) (z.port u) i = (z.port u).vec i := by
  rw [ports, test_roll, tabInt_single (r.mate u)]
  · rw [gram_mate, pair, Rack.mate_mate, z.mark_symm hm,
      inv_mul_cancel_right₀ (z.mark_low hm _).ne_zero]
  · exact fun _ h => by rw [z.gram_far h, mul_zero]

theorem ports_echo (p i j) (hi : i ∈ (b.probe p).support) :
    z.ports m i j = (b.probe p).vec i * (z.net.dummy p).vec j / z.net.cross m p := by
  obtain ⟨x,rfl⟩ := z.all p
  rw [probe_port] at hi ⊢
  rw [(z.ports_piece hm).symm, ports, roll, tabInt_single (r.primary x none)]
  · rw [pair, dummy, cross, div_eq_mul_inv]
    exact (mul_comm ..).trans (mul_assoc _ _ _).symm
  · exact fun _ e => by rw [z.unique_port hi e, mul_zero]

omit hm in
theorem slab_ports (k i) : test b m (z.ports m) (z.slab k) i = 0 := by
  rw [ports, test_roll]
  exact tabInt_zero fun _ => by rw [slab_port, mul_zero]

end

/-! ## Within-cell inversion -/

structure Inverse (m : b.Wave → K) where
  val : r.Check → g.Key → g.Key → K
  lifts : Lifts val
  symm (c p q) : val c p q = val c q p
  price (c p q) : Price (-cap s .tanNode) (val c p q)
  right (c p q) :
    ∑ j, g.b.gram (z.cellMass m c) p j * val c j q = if p = q then 1 else 0

include hm in
theorem inverse : Nonempty (z.Inverse m) := by
  have hc : Lifts (z.cellMass m) :=
    .pi fun a => feed hm.lifts (feed z.lifts_wave (.inr (.pair .id (.const a))))
  have hs (c i) : z.cellMass m c (h.deck.flip i) = z.cellMass m c i := by
    change m (z.wave (r.bond (r.wire c i))) = _
    rw [← z.bond, hm.symm]; rfl
  have hl (c i) : Low (cap s .tanNode) (z.cellMass m c i) := by
    have := hm.low (z.wave (r.wire c i))
    rw [z.weight] at this
    exact this
  obtain ⟨R,hR,symm,price,right⟩ :=
    g.hb.invert (.of r.Check) _ _ hc hs (fun _ _ _ => hm.sign _ _ (z.team _) (z.team _)) hl
  exact ⟨⟨R,hR,symm,price,right⟩⟩

namespace Inverse

variable {z} (rj : z.Inverse m)

def column (k : g.Switch) (i) :=
  ∑ q, rj.val k.1 k.2 q * (z.slab (k.1,q)).vec i

def slabs : Mat b := roll z.slab rj.column

theorem column_lifts : Lifts (Function.uncurry rj.column) := by
  have hv (q) : Lifts (fun k : g.Switch => rj.val k.1 k.2 q) :=
    branch (.snd .id) (fun p => (feed ((rj.lifts.apply p).apply q) (.fst .id)).congr
      (fun _ h => by rw [h.2]))
  refine LiftsOn.sum (s := Finset.univ (α := g.Key))
    (f := fun q (p : g.Switch × b.Wave) => rj.val p.1.1 p.1.2 q * (z.slab (p.1.1,q)).vec p.2)
    (fun q _ => ?_)
  exact (feed (hv q) (.fst .id)).mul
    (entry (feed z.slab_lifts (.pair (.fst (.fst .id)) (.const q))) (.snd .id))

theorem column_price (k i) : Price (-cap s .tanNode) (rj.column k i) :=
  .sum (fun _ _ => ((rj.price ..).mul (vec_price ..)).mono (add_zero _).ge)

theorem cell_symm (c i j) :
    ∑ q, rj.column (c,q) i * (z.slab (c,q)).vec j =
    ∑ q, rj.column (c,q) j * (z.slab (c,q)).vec i := by
  simp only [column, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [rj.symm]; ac_rfl

theorem cell_test (c p i) :
    ∑ j, rj.column (c,j) i * g.b.gram (z.cellMass m c) p j = (z.slab (c,p)).vec i := by
  calc
    _ = ∑ q, (∑ j, g.b.gram (z.cellMass m c) p j * rj.val c j q) * (z.slab (c,q)).vec i := by
      simp only [column, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
    _ = _ := by simp only [rj.right, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]

theorem port_slabs (u i) : test b m rj.slabs (z.port u) i = 0 := by
  rw [slabs, test_roll]
  exact tabInt_zero fun _ => by rw [port_slab, mul_zero]

variable [GenericTheory]

theorem cells (i j) :
    rj.slabs i j =
      ∫ᶻ c, (∑ q, rj.column (c,q) i * (z.slab (c,q)).vec j) ∂tabZ r.Check :=
  (tabInt_prod ((call rj.column_lifts .id (.const i)).mul (entry z.slab_lifts (.const j)))).trans
    (tabInt_congr fun _ => tabInt_fintype _)

theorem slabs_piece : z.Piece .tanner .tanNode rj.slabs := by
  refine z.piece z.slab_lifts rj.column_lifts g.switch_card rj.column_price ?_
    (fun k i => (z.projected i).slab k) ?_
  · intro k i hi
    exact Finset.sum_eq_zero fun _ _ => by rw [vec_out _ (fun h => hi (z.slab_team _ _ h)), mul_zero]
  · intro i j
    change rj.slabs i j = rj.slabs j i
    rw [cells, cells]
    exact tabInt_congr fun _ => rj.cell_symm ..

theorem slabs_test (k i) : test b m rj.slabs (z.slab k) i = (z.slab k).vec i := by
  obtain ⟨c,p⟩ := k
  rw [slabs, test_roll, ← rj.cell_test]
  refine Eq.symm ((tabInt_fintype _).symm.trans (tabInt_inj (e := Prod.mk c)
    (lifts_standard _) (fun _ _ e => (Prod.mk.inj e).2) (lifts_standard _) ?_ ?_))
  · intro q
    rw [slab_gram]
  · rintro ⟨d,q⟩ hn
    have e : d ≠ c := by rintro rfl; exact hn ⟨_,rfl⟩
    rw [z.slab_far e, mul_zero]

/-! ## Combining -/

def matrix : Mat b := z.reserve m + z.ports m + rj.slabs

include hm

theorem tests (u i) :
    test b m rj.matrix (z.net.basis u) i = (z.net.basis u).vec i := by
  suffices hs : z.Silent (field b m rj.matrix i - hit i) by
    have := z.quiet hs u
    rw [Word.dot_sub, hit_dot] at this
    exact sub_eq_zero.mp this
  have reduce (w : Word b.Wave)
      (e : test b m (z.reserve m) w i + test b m (z.ports m) w i +
        test b m rj.slabs w i = w.vec i) :
      w.dot (field b m rj.matrix i - hit i) = 0 := by
    rw [Word.dot_sub, hit_dot, ← test, matrix, test_add, test_add, e, sub_self]
  refine ⟨fun p => reduce _ ?_, fun k => reduce _ ?_, fun l hl => reduce _ ?_⟩
  · rw [z.ports_test hm, rj.port_slabs, add_zero, (z.reserve_piece hm).foreign, zero_add]
    intro _ h; rw [z.port_team _ _ h]; decide
  · rw [z.slab_ports, add_zero, rj.slabs_test, (z.reserve_piece hm).foreign, zero_add]
    intro _ h; rw [z.slab_team _ _ h]; decide
  · have hr : ∀ i ∈ (b.lock l).support, b.team i ≠ .tanner := by
      intro _ h; rw [z.hb.lock_support _ _ h, hl]; decide
    rw [(z.ports_piece hm).foreign _ _ hr, rj.slabs_piece.foreign _ _ hr, add_zero, add_zero,
      z.reserve_test hm hl]

theorem resolvent : z.net.Resolvent s m rj.matrix := by
  have a := z.reserve_piece hm
  have b' := z.ports_piece hm
  have c := rj.slabs_piece
  refine {
    lifts := (a.lifts.add b'.lifts).add c.lifts
    symm i j := congrArg₂ (· + ·) (congrArg₂ (· + ·) (a.symm i j) (b'.symm i j)) (c.symm i j)
    team i j h := by simp only [matrix, Pi.add_apply, a.block i j h, b'.block i j h, c.block i j h, add_zero]
    span_eq i j := by
      simp only [matrix, Pi.add_apply, mul_add, integralZ_add, a.span, b'.span, c.span]
    left := rj.tests hm
    price i j := ((a.price i j).add (b'.price i j)).add ((c.price i j).mono (levels s))
    cross_low := z.cross_low hm
    echo := ?_
  }
  intro p i j hi
  have ht : b.team i ≠ .reserve := by rw [Book.team, z.hb.probe_support _ _ hi]; decide
  rw [← z.ports_echo hm _ _ _ hi, matrix, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    a.active _ _ ht, zero_add, add_sub_cancel_left]
  exact c.price i j

end Inverse

theorem valid [GenericTheory] : z.net.Valid s where
  toFrameOK := z.frame
  inverse _ hm := by
    obtain ⟨rj⟩ := z.inverse hm
    exact ⟨_, rj.resolvent hm⟩

end Venue

/-! ## Concluding the Tanner hardware theorem -/

theorem Gear.service [GenericTheory] {r : Rack t} (g : Gear r) : g.design.Service := by
  intro F V b e hf hb he hall
  let z : Venue g b := {
    wave := e.wave
    lock := e.lock
    probe := e.probe
    hb := hb
    lifts_wave := he.lifts_wave
    lifts_lock := he.lifts_lock
    lifts_probe := he.lifts_probe
    inj_wave := e.wave.injective
    inj_lock := e.lock.injective
    inj_probe := e.probe.injective
    weight := he.weight
    bond := he.bond
    charge := by
      intro u
      erw [Book.charge, Word.push_dot]
      exact Eq.trans (Word.dot_congr _ (g := F) (fun i _ => he.freq i)) ((g.meets F hf).1 u)
    lockTeam := he.lockTeam
    lock_eq := he.lock
    probe_eq := he.probe
    covers := hall.lock
    all := hall.probe rfl
  }
  exact ⟨z.quarters, z.net, z.valid, {
    dummy := z.dummy
    uniform := z.uniform
    near := z.near
    remote := z.remote
    lifts := z.link_lifts
    supported := z.supported
    mass := z.mass
    close := z.close
  }⟩

end Code
end

section

open ZoomCalc Code
variable [Request] [Design] [Forecast]

theorem codeTheory [BlockTheory] [BinaryTheory] [GenericTheory] : CodeTheory where
  provision s hs := by
    obtain ⟨d,b,hb⟩ := BlockTheory.brace s
    obtain ⟨q,hh,plans⟩ := BinaryTheory.schedule s d hs
    refine ⟨⟨d,q⟩,hh,?_⟩
    intro t ht
    obtain ⟨r,m,hm⟩ := plans t ht
    let g : Gear r := ⟨b,m,hb,hm,ht⟩
    exact ⟨_, g.ready hs, g.service⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Fab.codeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab
