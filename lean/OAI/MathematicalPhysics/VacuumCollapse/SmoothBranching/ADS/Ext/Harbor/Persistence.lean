module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Shed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSupNorm

/-!
# Persistent statements about the inherited exterior

ADS optical anchor, across early/late stages. A statement is
*persistent* if

* it's true at the standard port;
* for late stages, it's true at arbitrary ports subject to a readiness
  test (including some bounds on costs).

We can afford any one readiness test and combine finitely many.
We think of persistence as a filter on pairs of a port and a zoom.
The landing theorem (later) exports persistent statements to the
compact iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc
open Filter

section Persist
variable [Request] [Design] [Block]

/-- A countable list of costs of the real data,
moderate at startup. -/
structure Costs where
  cost : ℕ → Hy ℝ
  moderate : ∀ n, Moderate (cost n)

instance : Inhabited Costs := ⟨⟨fun _ => 0, fun _ => .const _⟩⟩

/-- At a late port we can assume that each cost has subpower
growth on the stage scale. -/
def Port.Ready [Zoom] (p : Port) (c : Costs) : Prop :=
  ∀ n, p.atWorld (c.cost n) ≲[thin] 1

/-- Base assumption for late ports. -/
structure Port.Future [Zoom] (p : Port) : Prop where
  dw : p.dw = 0
  scale : p.atWorld ADS.d ≐[thin] 1

/-- Persistent through late ports. We can impose a test and a cost. -/
def Later (P : [Zoom] → Port → Prop) : Prop :=
  ∃ test : Hy Prop, Ev test ∧ ∃ c : Costs,
    ∀ [Zoom] (p : Port), p.Future → Ev (p.atWorld test) → p.Ready c → P p

/-- Persistent across early and late ports. -/
structure Persists (P : [Zoom] → Port → Prop) : Prop where
  early : P standard
  later : Later P

variable {P Q : [Zoom] → Port → Prop}

namespace Later

theorem of_forall (h : ∀ [Zoom] (p : Port), p.Future → P p) : Later P :=
  ⟨True, Ev.of_forall trivial, default, fun p hp _ _ => h p hp⟩

theorem mono (h : Later P) (pq : ∀ [Zoom] (p : Port), P p → Q p) : Later Q := by
  obtain ⟨t, ht, c, hw⟩ := h
  exact ⟨t, ht, c, fun p hp h₁ h₂ => pq p (hw p hp h₁ h₂)⟩

theorem and (h : Later P) (g : Later Q) : Later (fun p => P p ∧ Q p) := by
  obtain ⟨t, ht, c, hw⟩ := h
  obtain ⟨t', ht', c', hw'⟩ := g
  let e : ℕ → Hy ℝ := fun n => if n.unpair.1 = 0 then c.cost n.unpair.2 else c'.cost n.unpair.2
  have me (n : ℕ) : Moderate (e n) := by
    by_cases hz : n.unpair.1 = 0
    · simpa only [e, ite_eq_left hz] using c.moderate n.unpair.2
    · simpa only [e, ite_eq_right hz] using c'.moderate n.unpair.2
  refine ⟨t ∧ t', ev_and.mpr ⟨ht, ht'⟩, ⟨e, me⟩, fun p hp ht hr => ?_⟩
  have ht : Ev (p.atWorld t) ∧ Ev (p.atWorld t') := ev_and.mp ht
  constructor
  · apply hw p hp ht.1
    intro n
    simpa only [e, Nat.unpair_pair, ite_true] using hr (Nat.pair 0 n)
  · apply hw' p hp ht.2
    intro n
    simpa only [e, Nat.unpair_pair, Nat.reduceEqDiff, ite_false] using hr (Nat.pair 1 n)

theorem mp (h : Later P) (hpq : Later (fun p => P p → Q p)) : Later Q :=
  (h.and hpq).mono fun _ ⟨a, b⟩ => b a

theorem ev {t : Hy Prop} (h : Ev t) : Later (fun p => Ev (p.atWorld t)) :=
  ⟨t, h, default, fun _ _ h _ => h⟩

theorem ready (c : Costs) : Later (fun p => p.Ready c) :=
  ⟨True, .of_forall trivial, c, fun _ _ _ h => h⟩

theorem future : Later (fun p => p.Future) := of_forall fun _ h => h

end Later

namespace Persists

theorem of_forall (h : ∀ [Zoom] (p : Port), P p) : Persists P :=
  ⟨h _, .of_forall fun _ _ => h _⟩

theorem mono (h : Persists P) (pq : ∀ [Zoom] (p : Port), P p → Q p) : Persists Q :=
  ⟨pq _ h.early, h.later.mono pq⟩

theorem and (h : Persists P) (g : Persists Q) : Persists (fun p => P p ∧ Q p) :=
  ⟨⟨h.early, g.early⟩, h.later.and g.later⟩

theorem mp (h : Persists P) (hpq : Persists (fun p => P p → Q p)) : Persists Q :=
  (h.and hpq).mono fun _ ⟨a, b⟩ => b a

theorem ev {t : Hy Prop} (h : Ev t) : Persists (fun p => Ev (p.atWorld t)) :=
  ⟨h, .ev h⟩

end Persists

/-- Regular port assumptions: scaling at d-powers. -/
structure Port.Scale [Zoom] (p : Port) : Prop where
  dw : p.dw = 1 ∨ p.dw = 0
  base : p.atWorld ADS.d ≐[thin] stepR p.dw

theorem Port.Future.toScale [Zoom] {p : Port} (h : p.Future) : p.Scale := by
  refine ⟨.inr h.dw, ?_⟩
  simpa only [h.dw, stepR_zero] using h.scale

theorem standard_scale : standard.Scale :=
  ⟨.inl rfl, by
    simp only [standard, Port.atWorld, stepR_eq, Block.zoom_eps, Real.rpow_one]
    exact ⟨.rfl,.rfl⟩⟩

theorem Persists.scale : Persists (fun p => p.Scale) :=
  ⟨standard_scale, .of_forall fun _ h => h.toScale⟩

omit [Request] [Design] [Block] in
theorem Port.sees (p : Port) {q : Hy Prop} (h : ∀ [UIdx], q) : Ev (p.atWorld q) :=
  .of_forall (fun [UIdx] => @h p.world)

namespace Port.Scale
variable [Zoom] {p : Port}

theorem same_pow (h : p.Scale) (a : ℝ) :
    p.atWorld (ADS.d ^ a) ≐[thin] stepR (p.dw * a) := by
  have dpos : Ev (0 < p.atWorld ADS.d) := p.sees (q := 0 < ADS.d) d_pos
  have hp [UIdx] : stepR (p.dw * a) = stepR p.dw ^ a := by
    rw [stepR_eq, stepR_eq, Real.rpow_mul Zoom.pos.le]
  simpa only [hp, Port.atWorld] using
    h.base.rpow (Budget.subpow_powers ..) (.const a) dpos
      (.of_forall (stepR_pos _))

theorem moderate_pow (h : p.Scale) (a : ℝ) : Moderate (p.atWorld (ADS.d ^ a)) :=
  (moderate_stepR _).of_bound ((h.same_pow a).1.mono thin_le_wide)

theorem reads_pow (h : p.Scale) (a : ℝ) :
    Reads (p.pow a) (p.atWorld (ADS.d ^ a)) :=
  (h.moderate_pow a).reads

theorem exact_pow (h : p.Scale) (a : ℝ) : ExactPrice (p.dw * a) (p.pow a) :=
  (h.reads_pow a).exactPrice_iff.mpr (h.same_pow a)

theorem pos_pow (h : p.Scale) (a : ℝ) : 0 < p.pow a :=
  lt_of_le_of_ne
    (Reads.zero.le (h.reads_pow a)
      (p.sees (q := 0 ≤ ADS.d ^ a) (Real.rpow_nonneg d_pos.le _)))
    (h.exact_pow a).ne_zero.symm

end Port.Scale

theorem standard_pow (a : ℝ) : standard.pow a = mon a :=
  (standard_scale.reads_pow a).uniq (T.mon_reads a)

/-! ## Persistent tame real families

Very general on purpose: through a compact aperture we can still read
*tame* at late stages, including arbitrary fixed numbers of derivatives.
Put all the relevant sup bounds in one cost list. Any desired readings
(germs at the representatives) can also be obtained elsewhere, by
translations, e.g. using periods.
-/

section Cargo
open scoped Topology ContDiff

variable {R S : Type}
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Startup data with through-aperture control. -/
structure Cargo (f : Hy (R → S)) (B : Hy (Set R)) : Prop where
  compact : Ev (IsCompact B)
  smooth : Ev (∀ x ∈ B, ContDiffAt ℝ ∞ f x)
  start (x : Hy R) : Ev (x ∈ B) → ∀ n, Moderate ‖iteratedFDeriv ℝ n f x‖

/-- Access to an aperture, allowing translations. -/
def Access (f : R → S) (B : Set R) (x : R) : Prop :=
  ∃ t, x + t ∈ B ∧ f =ᶠ[𝓝 x] (fun y => f (y + t))

omit [Request] [Design] [Block] [NormedSpace ℝ R] [NormedSpace ℝ S]
  [NormedAddCommGroup S] in
theorem Access.of_mem {f : R → S} {B : Set R} {x : R} (hx : x ∈ B) :
    Access f B x :=
  ⟨0, by rw [add_zero]; exact hx, .of_forall (fun y => by simp only [add_zero])⟩

namespace Cargo

private def Bill (f : R → S) (B : Set R) (n : ℕ) (v : ℝ) : Prop :=
  (v = 0 ∨ ∃ x ∈ B, v = ‖iteratedFDeriv ℝ n f x‖) ∧
  ∀ x, Access f B x → ContDiffAt ℝ n f x ∧ ‖iteratedFDeriv ℝ n f x‖ ≤ v

omit [Request] [Design] [Block] in
private theorem stow {f : R → S} {B : Set R} (hc : IsCompact B)
    (hs : ∀ x ∈ B, ContDiffAt ℝ ∞ f x) :
    ∃ c : ℕ → ℝ, ∀ n, Bill f B n (c n) := by
  apply Classical.skolem.mp
  intro n
  by_cases hB : B.Nonempty
  · have hle : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    obtain ⟨y, hy, hg⟩ := hc.exists_isMaxOn hB (f := fun x => ‖iteratedFDeriv ℝ n f x‖)
      (fun x hx => ((hs x hx).continuousAt_iteratedFDeriv hle).norm.continuousWithinAt)
    refine ⟨_, .inr ⟨y, hy, rfl⟩, ?_⟩
    rintro x ⟨t, ht, he⟩
    refine ⟨?_, ?_⟩
    · have h := (hs _ ht).of_le hle
      exact (h.comp (f := fun z => z + t) x
        (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq he
    · rw [(he.iteratedFDeriv ℝ n).eq_of_nhds,
        iteratedFDeriv_comp_add_right]
      exact hg ht
  exact ⟨0, .inl rfl, fun _ ⟨_, h, _⟩ => (hB ⟨_, h⟩).elim⟩

/-- Late derivative control on accessing representatives. -/
def Light [Zoom] (g : Hy (R → S)) (B : Hy (Set R)) : Prop :=
  ∀ x : Hy R, Ev (Access g B x) → ∀ n : ℕ,
    Ev (ContDiffAt ℝ n g x) ∧ ‖iteratedFDeriv ℝ n g x‖ ≲[thin] 1

variable {f : Hy (R → S)} {B : Hy (Set R)}

theorem later_light (h : Cargo f B) :
    Later (fun p => Light (p.atWorld f) (p.atWorld B)) := by
  obtain ⟨c,hc⟩ : ∃ c : Hy (ℕ → ℝ), Ev (∀ n, Bill f B n (c n)) :=
    ev_exists.mp ((ev_and.mpr ⟨h.compact, h.smooth⟩).mono fun ⟨a,b⟩ => stow a b)
  have cm (n) : Moderate (c n) := by
    rcases ev_or.mp ((hc.all n).mono fun z => z.1) with he|he
    · exact (Moderate.const _).congr (he.mono Eq.symm)
    · obtain ⟨x,hx⟩ := ev_exists.mp he
      exact (h.start x hx.left n).congr (hx.right.mono Eq.symm)
  refine ⟨_, hc, ⟨fun n => c n, cm⟩, ?_⟩
  intro _ p _ ht hp x hx n
  have ht : Ev (∀ n, Bill (p.atWorld f) (p.atWorld B) n (p.atWorld (c n))) := ht
  have ha := (ev_and.mpr ⟨ht,hx⟩).mono fun ⟨a,b⟩ => (a n).2 x b
  exact ⟨ha.left, .trans (.of_le (.of_forall (norm_nonneg _)) ha.right) (hp n)⟩

omit [Request] [Design] [Block] in
theorem Light.rateZ [Zoom] {A : Type} [Reps A R] {U : Set A}
    (h : Light f B)
    (ha : ∀ ⦃x⦄, x ∈ U → ∀ ⦃x' : Hy R⦄, Reads x x' → Ev (Access f B x')) :
    RateZ f U 0 0 := by
  intro x hx x' hr n
  simpa only [mul_zero, sub_zero, stepR_zero] using h x' (ha hx hr) n

end Cargo
end Cargo

end Persist

/-! ## Signals for transfer of strict inequalities

A strict inequality at K level is witnessed by a strict inequality
on representatives at some finite power precision. If the quantities
in the inequality have a **common recipe** (the expressions on
representatives are actually independent of the zoom), we can use
the early precision. This remains true under compact quantification,
for instance.

In detail: certify P with a signal (countably many internal tests);
whenever it fires we have P, and whenever P holds in the standard
setting the signal fires. We can also keep track of representatives
of some variables, certifying regardless of those.
-/

/-- A signal, allowed to depend on world and raw observations. -/
abbrev Signal (D : Type) := UIdx → D → ℕ → Prop

variable {D : Type}

/-- Detect a proposition by such a signal. -/
def Flashes (p : Port) (P : Prop) (z : Hy D) (s : Signal D) : Prop :=
  (p.dw = 1 → P → ∃ n, Ev (s p.world z n)) ∧
    ((∃ n, Ev (s p.world z n)) → P)

theorem Persists.of_flashes [Request] [Design] [Block]
    {P : [Zoom] → Port → Prop}
    (hp : P standard) (s : Signal Unit)
    (h : Persists (fun p => Flashes p (P p) () s)) :
    Persists P := by
  obtain ⟨n,hn⟩ := h.early.1 rfl hp
  have a := Persists.ev (t := fun [u : UIdx] => s u () n) hn
  exact (h.and a).mono fun _ ⟨g,h⟩ => g.2 ⟨n,h⟩

namespace Signal

def both (s t : Signal D) : Signal D :=
  fun u z n => (s u z n.unpair.1 ∧ t u z n.unpair.2)

def either (s t : Signal D) : Signal D :=
  fun u z n => s u z n ∨ t u z n

end Signal

namespace Flashes
variable {p : Port} {z : Hy D} {s t : Signal D} {A B : Prop}

theorem congr (h : Flashes p A z s) (e : A ↔ B) : Flashes p B z s :=
  (propext e) ▸ h

theorem both (h : Flashes p A z s) (g : A → Flashes p B z t) :
    Flashes p (A ∧ B) z (Signal.both s t) := by
  constructor
  · rintro hp ⟨a,b⟩
    obtain ⟨n,hn⟩ := h.1 hp a
    obtain ⟨m,hm⟩ := (g a).1 hp b
    exact ⟨Nat.pair n m, by simpa only [Signal.both,Nat.unpair_pair] using hn.and hm⟩
  · rintro ⟨i,hi⟩
    have a := h.2 ⟨_, hi.left⟩
    exact ⟨a, (g a).2 ⟨_,hi.right⟩⟩

theorem either (h : Flashes p A z s) (g : ¬ A → Flashes p B z t) :
    Flashes p (A ∨ B) z (Signal.either s t) := by
  constructor
  · intro hp ab
    by_cases a : A
    · obtain ⟨n,hn⟩ := h.1 hp a
      exact ⟨n,hn.mono Or.inl⟩
    obtain ⟨n,hn⟩ := (g a).1 hp (ab.resolve_left a)
    exact ⟨n,hn.mono Or.inr⟩
  · rintro ⟨i,hi⟩
    by_cases a : A
    · exact .inl a
    exact .inr ((g a).2 ⟨i,(ev_or.mp hi).resolve_left fun v => a (h.2 ⟨i,v⟩)⟩)

theorem imp (h : Flashes p (¬A) z s) (g : A → Flashes p B z t) :
    Flashes p (A → B) z (Signal.either s t) :=
  (h.either fun na => g (not_not.mp na)).congr imp_iff_not_or.symm

theorem not_and (h : Flashes p (¬A) z s) (g : A → Flashes p (¬B) z t) :
    Flashes p (¬(A ∧ B)) z (Signal.either s t) :=
  (h.imp g).congr _root_.not_and.symm

end Flashes

section Sign
variable [Request] [Design] [Block] {p : Port} {z : Hy D}

def Signal.positive (f : UIdx → D → ℝ) : Signal D :=
  fun u => letI := u; fun z n => d ^ (n : ℝ) < f u z

theorem Flashes.pos [Zoom] {x : K} {f : UIdx → D → ℝ}
    (hp : p.Scale) (hr : Reads x (f p.world z)) :
    Flashes p (0 < x) z (Signal.positive f) := by
  constructor
  · intro h hx
    obtain ⟨e, he⟩ := exists_mon_lt hx
    obtain ⟨n, hn⟩ := exists_nat_gt e
    refine ⟨n, (hp.reads_pow (n:ℝ)).ev_lt hr (lt_trans ?_ he)⟩
    have hi := (hp.exact_pow n).price.high (q := e) (by rwa [h, one_mul])
    simpa only [abs_of_pos (hp.pos_pow _), abs_of_pos (mon_pos _)]
      using hi.abs_lt (ExactPrice.mon e).low
  · rintro ⟨n,hn⟩
    exact lt_of_lt_of_le (hp.pos_pow n)
      ((hp.reads_pow n).le hr (hn.mono le_of_lt))

theorem Flashes.lt [Zoom] {x y : K} {f : UIdx → D → ℝ}
    (hp : p.Scale) (hr : Reads (y-x) (f p.world z)) :
    Flashes p (x < y) z (Signal.positive f) :=
  (pos hp hr).congr sub_pos

theorem Flashes.not_le [Zoom] {x y : K} {f : UIdx → D → ℝ}
    (hp : p.Scale) (hr : Reads (x-y) (f p.world z)) :
    Flashes p (¬ x ≤ y) z (Signal.positive f) :=
  (lt hp hr).congr _root_.not_le.symm

end Sign

section All

private theorem ev_finite_ex {n : ℕ} {w : Hy (ℕ → Prop)} (h : Ev (∃ i ≤ n, w i)) :
    ∃ i, Ev (w i) := by
  by_contra! g
  have f : Ev (∀ i ≤ n, ¬ w i) :=
    (eventually_all_finite (Set.finite_Iic n) (p := fun i u => ¬ @w u i)).mpr
      fun i _ => ev_not.mpr (g i)
  obtain ⟨u, ⟨i,hi,a⟩, c⟩ := (h.and f).exists_point
  exact c i hi a

variable [Request] [Design] [Block]
  {R : Type} [NormedAddCommGroup R]

def Signal.all (r : ℝ) (s : Signal (D × R)) : Signal D :=
  fun u => letI := u; fun z n => ∀ x, ‖x‖ ≤ d ^ r → ∃ i ≤ n, s u (z,x) i

variable [NormedSpace ℝ R]
  [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  [Cart A] [Reps A R] [RepsCart A R]
  {p : Port} {z : Hy D} {Q : A → Prop} {s : Signal (D × R)}

theorem Flashes.all (hp : p.Scale)
    (hn : ∀ {a : A} {x : Hy R}, Reads a x → Reads (Cart.size a) ‖x‖)
    (r : ℝ) (br : ∀ a, ¬ Q a → Cart.size a < p.pow r)
    (h : ∀ a (x : Hy R), Reads a x → Flashes p (Q a) (z,x) s) :
    Flashes p (∀ a, Q a) z (Signal.all r s) := by
  constructor
  · intro dw g
    refine uniformize (fun n x => ‖x‖ ≤ p.atWorld (d ^ r) →
      ∃ i ≤ n, s p.world (z,x) i) (.of_forall ?_) ?_
    · intro _ y n m nm hn hy
      obtain ⟨i,le,t⟩ := hn hy
      exact ⟨_, le.trans nm, t⟩
    intro x
    by_cases hx : Ev (‖x‖ ≤ p.atWorld (d ^ r))
    · have m : Moderate ‖x‖ := (hp.moderate_pow r).of_bound
        (.of_le (.of_forall (norm_nonneg _)) hx)
      obtain ⟨a,ha⟩ := m.exists_norm_value (A := A)
      obtain ⟨i,hi⟩ := (h a x ha).1 dw (g a)
      exact ⟨i, hi.mono fun a _ => ⟨i,le_rfl,a⟩⟩
    exact ⟨0, ev_imp.mpr fun g => (hx g).elim⟩
  · rintro ⟨n,g⟩ a
    by_contra g'
    obtain ⟨x,hx⟩ := exists_reads a
    apply g'
    apply (h a x hx).2
    refine ev_finite_ex (n := n) ?_
    have hb := (hn hx).ev_lt (hp.reads_pow _) (br a g')
    exact (g.and hb).mono fun ⟨c,b⟩ => c x b.le

end All

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
