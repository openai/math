module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAveragePersist

/-!
# Family grammars for the optical solver

* Panel lemma abstracts a grammar on families of whole series,
  closed under limits (with a mild proviso). It gives both the
  grammar and the session claims for a single-clock solver. Here
  we thread the Picard proof of `O.Average.Calculus` through the
  grammar: verify the invariant and hence validity of trials; get
  convergence uniformly in the family at each fixed order; hence
  grammar of generators. Also grammar of results — the
  degree-dependent but effectively finite sum for `gain` is
  obtained as a limit of partial sums.
* First application to a standalone axis.
* Second application to the stack and persistent theory. While
  solving at one axis we have full stacks of frozen shifts as extra
  parameters of the family. Input does not depend on faster
  shifts. To test the grammar, we always specialize the current
  clock to its frozen copy. This loses no information because of a
  compatibility condition (`Axis.Stable`) saying that the
  dependence on the frozen shifts is only through strictly
  slower clocks. We can impose the same compatibility on the
  targets of the limit passage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Proof

open Set Filter ZoomCalc
open Raw (PriceOn Above)

attribute [local irreducible] difZ

variable [Zoom]

variable {β σ i : Type} [Finite σ] [Finite i]

/-- Constant-in-clock series. -/
def hold (A : Series σ OH) : Series σ (OP i) := A.map inert

/-- Abstract grammar and guard for simultaneously running the iteration
through a family indexed by `β`.

Closure under limits can be conditional on the target depending only on
the local inputs. This matters when simulating a single axis out of a
whole stack, with frozen parameters included in the index set. -/
structure Panel (D : Set (MI σ)) (Ω : β → Port) (w ε : ℝ)
    (d : β → Device i) (B : β → Guard i) (Q : β → OH)
    (H : β → Series σ (OP i)) (Γ : (β → Series σ (OP i)) → Prop) : Prop where
  ε_pos : 0 < ε
  ε_le : ε ≤ w
  down : MI.Down D
  wide (b) : Wide w (Ω b)
  secure (b) : (B b).Secures (Ω b) w ε (d b) (Q b)
  start : Γ H
  lead (b) : EqOn (H b 0) (inert (Q b)) (over (Ω b))
  price (b) : PriceOn (Ω b) (-w) (Q b)

  well {F} : Γ F → ∀ b, ∀ n ∈ D, Well w (over (Ω b)) (F b n)
  good {F} : Γ F → ∀ b, ∀ n ∈ D, (B b).good (F b n)
  bound {F} : Γ F → ∀ n ∈ D, ∃ p, ∀ b, Above (Ω b) p (F b n)

  zero : Γ 0
  one : Γ 1
  χ : Γ (fun b => Series.C (inert (d b).χ))
  M (j k) : Γ (fun b => Series.C (inert ((d b).M j k)))
  add {F G} : Γ F → Γ G → Γ (F + G)
  mul {F G} : Γ F → Γ G → Γ (F * G)
  smul {F} : Γ F → ∀ q : ℚ, Γ ((q : KC) • F)
  deriv_x {F} : Γ F → ∀ j, Γ (fun b => (F b).map (dx j))
  deriv_p {F} : Γ F → ∀ j, Γ (fun b => (F b).map (dp j))
  mean {F} : Γ F → Γ (fun b => hold (meanS (F b)))
  J {F} : Γ F → (∀ b, ∀ n ∈ D, (B b).Admit (Ω b) (F b n)) →
    Γ (fun b => (F b).map (d b).J)

  limit {X} {F : ℕ → β → Series σ (OP i)} :
    (∀ k, Γ (F k)) →
    (∀ b c, d b = d c → H b = H c → X b = X c) →
    (∀ n ∈ D, ∀ p, ∀ᶠ k in atTop, ∀ b, Above (Ω b) p (F k b n - X b n)) →
    Γ X

namespace Panel
open scoped RealArith

variable {D : Set (MI σ)} {Ω : β → Port} {w ε : ℝ}
variable {d : β → Device i} {B : β → Guard i} {Q : β → OH}
variable {H : β → Series σ (OP i)} {Γ : (β → Series σ (OP i)) → Prop}
variable {F F' : β → Series σ (OP i)} {G : β → ℕ → Series σ (OP i)}

variable (P : Panel D Ω w ε d B Q H Γ)
include P

/-! ### Grammar calculations -/

theorem bound_at (h : Γ F) (b) (n) (hn : n ∈ D) :
    ∃ p, Above (Ω b) p (F b n) :=
  (P.bound h n hn).imp fun _ hp => hp b

theorem well_static {A : β → Series σ OH} (h : Γ (fun b => hold (A b))) (b) (n) (hn : n ∈ D) :
    Well w (Ω b) (A b n) :=
  (P.well h b n hn).freeze 0

theorem well_base {A : β → OH} (h : Γ (fun b => Series.C (inert (A b)))) (b) :
    Well w (Ω b) (A b) := by
  classical
  have u := P.well h b _ P.down.zero
  rw [Series.C_apply, ite_eq_left rfl] at u
  exact u.freeze 0

theorem prep (b) : (d b).Prepared D (Ω b) w ε (B b) (Q b) (H b) where
  ε_pos := P.ε_pos
  ε_le := P.ε_le
  down := P.down
  wide := P.wide b
  secure := P.secure b
  well_χ := P.well_base P.χ b
  well_M j k := P.well_base (P.M j k) b
  well := P.well P.start b
  bound := P.bound_at P.start b
  lead := P.lead b
  price := P.price b

theorem sub (h : Γ F) (h' : Γ F') : Γ (F - F') := by
  simpa only [Rat.cast_neg, Rat.cast_one, neg_one_smul, sub_eq_add_neg] using
    P.add h (P.smul h' (-1))

theorem sum {α : Type} {s : Finset α} {f : α → β → Series σ (OP i)}
    (h : ∀ j ∈ s, Γ (f j)) : Γ (fun b => ∑ j ∈ s, f j b) := by
  have e : (fun b => ∑ j ∈ s, f j b) = ∑ j ∈ s, f j :=
    funext fun _ => (Finset.sum_apply ..).symm
  rw [e]
  exact Finset.sum_induction _ _ (fun _ _ => P.add) P.zero h

theorem bracket (h : Γ F) (h' : Γ F') : Γ (fun b => brS (F b) (F' b)) := by
  simp only [brS_eq_sum]
  exact P.sum fun _ _ => P.sub
    (P.mul (P.deriv_p h _) (P.deriv_x h' _))
    (P.mul (P.deriv_x h _) (P.deriv_p h' _))

theorem osc (h : Γ F) : Γ (fun b => oscS (F b)) :=
  P.sub h (P.mean h)

theorem spins (g : ∀ ℓ, Γ (fun b => G b ℓ)) (ℓ) :
    Γ (fun b => spin (H b) (G b) ℓ) := by
  refine P.bracket (P.osc P.start) ?_
  cases ℓ with
  | zero => exact g _
  | succ _ => exact P.sub (g _) (g _)

theorem fluxes (g : ∀ ℓ, Γ (fun b => G b ℓ)) (ℓ) :
    Γ (fun b => hold (flux (H b) (G b) ℓ)) := by
  have h := P.smul (P.mean (P.spins g ℓ)) (ℓ + 1)⁻¹
  rw [Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at h
  exact h

theorem faults (g : ∀ ℓ, Γ (fun b => G b ℓ)) (ℓ) :
    Γ (fun b => (d b).fault (H b) (G b) ℓ) := by
  have k : Γ (fun b => kick (H b) (G b) ℓ) := by
    refine P.add ?_ (P.osc (P.spins g ℓ))
    split
    · exact P.osc P.start
    · exact P.zero
  have c : Γ (fun b => cross (H b) (G b) ℓ) :=
    P.sum fun j _ => P.bracket (P.fluxes g j) (g _)
  have e (b) : (kick (H b) (G b) ℓ).map (fun f => inert (d b).χ * f) =
      Series.C (inert (d b).χ) * kick (H b) (G b) ℓ := by
    ext : 1
    rw [Series.map_apply, Series.C_mul_apply]
  simp only [fault_eq, e]
  exact P.add (P.add (P.bracket (P.mean P.start) (g ℓ)) c) (P.mul P.χ k)

section

omit P [Finite i]

theorem hold_mul (A B : Series σ OH) :
    hold (A * B) = (hold A : Series σ (OP i)) * hold B := by
  ext n x : 2
  rw [hold, Series.map_apply, Series.mul_apply, Series.mul_apply]
  simp only [inert, Finset.sum_apply]
  rfl

omit [Finite σ] in
theorem hold_one : hold 1 = (1 : Series σ (OP i)) := by
  classical
  ext n : 1
  rw [hold, Series.map_apply, Series.one_apply, Series.one_apply]
  split <;> rfl

theorem trace_eq (M) (A : Series σ OH) :
    hold (A.map (trace M)) =
      (8 : KC)⁻¹ • ∑ j, ∑ k, Series.C (inert (M j k)) *
        (((hold A : Series σ (OP i)).map (dp k)).map (dp j)) := by
  ext n x : 2
  simp only [hold, Series.map_apply, Series.smul_apply, Series.sum_apply, Series.C_mul_apply,
    Pi.smul_apply, Finset.sum_apply]
  rfl

end

theorem tax {A : β → Series σ OH} (h : Γ (fun b => hold (A b))) :
    Γ (fun b => hold ((A b).map (trace (d b).M))) := by
  simp only [trace_eq]
  rw [show (8 : KC)⁻¹ = (↑(8⁻¹ : ℚ) : KC) by rw [Rat.cast_inv, Rat.cast_ofNat]]
  exact P.smul (P.sum fun j _ => P.sum fun k _ =>
    P.mul (P.M j k) (P.deriv_p (P.deriv_p h k) j)) _

theorem results (g : Γ (fun b => hold (gain (H b) (G b)))) :
    Γ (fun b => hold ((d b).result (H b) (G b))) := by
  have o : Γ (fun _ => hold 1) := by
    rw [hold_one]; exact P.one
  simp only [Device.result, hold_mul]
  exact P.mul (P.sub o (P.tax g)) (P.add (P.mean P.start) g)

/-! ### Iteration invariant -/

structure Holds (D : Set (MI σ)) (Ω : β → Port) (B : β → Guard i)
    (Γ : (β → Series σ (OP i)) → Prop) (G : β → ℕ → Series σ (OP i)) : Prop where
  ok (ℓ) : Γ (fun b => G b ℓ)
  hard (b ℓ) : ∀ n ∈ D, (B b).Hard (Ω b) (G b ℓ n)
  tail (b) : Tail D (Ω b) (G b)

variable [IntegrationTheory]

theorem valid (h : Holds D Ω B Γ G) (b) :
    (d b).Valid D (Ω b) w (B b) (H b) (G b) where
  wellG ℓ := P.well (h.ok ℓ) b
  boundG ℓ := P.bound_at (h.ok ℓ) b
  tailG ℓ n hn l := h.tail b ℓ n hn (Nat.lt_succ_of_le l)
  admitG ℓ n hn := ⟨P.good (h.ok ℓ) b n hn, h.hard b ℓ n hn⟩
  well_flux ℓ := P.well_static (P.fluxes h.ok ℓ) b
  tail_flux ℓ n hn l := order_flux (P.prep b) (h.tail b) ℓ n hn (Nat.lt_succ_of_le l)
  well_fault ℓ := P.well (P.faults h.ok ℓ) b
  admit_fault ℓ n hn :=
    ⟨P.good (P.faults h.ok ℓ) b n hn,
      hard_fault (P.prep b) (fun j => P.well (h.ok j) b) (h.hard b) ℓ hn⟩

theorem trials (k) : Holds D Ω B Γ (fun b => (d b).trial (H b) k) := by
  induction k with
  | zero =>
    simp only [Device.trial_zero]
    exact ⟨fun _ => P.zero, fun _ _ _ _ => .zero, fun _ _ => .zero⟩
  | succ k ih =>
    simp only [Device.trial_succ]
    exact {
      ok ℓ := P.sub (ih.ok ℓ)
        (P.J (P.faults ih.ok ℓ) (fun b => (P.valid ih b).admit_fault ℓ))
      hard b ℓ n hn := (ih.hard b ℓ n hn).sub
        ((P.secure b).preserves ((P.valid ih b).admit_fault ℓ n hn))
      tail b := update_tail (P.prep b) (P.valid ih b) }

/-! ### Convergence to a grammatical solution -/

theorem runs (n) (hn : n ∈ D) :
    ∃ T : PayScale σ, n ∈ T.degrees ∧
      ∀ b, Run (d b) D (Ω b) w ε (B b) (Q b) T (H b) := by
  obtain ⟨T, ht, hm, hp⟩ := tariff P.down hn (P.bound P.start) w
  exact ⟨T, hm, fun b => ⟨P.prep b, fun k => P.valid (P.trials k) b, ht, hp b⟩⟩

variable [ArcTheory] [TransferTheory] [FilterTheory] [GenericTheory]

theorem uniform (ℓ n) (hn : n ∈ D) (p) :
    ∀ᶠ k in atTop, ∀ b,
      Above (Ω b) p ((d b).trial (H b) k ℓ n - (d b).gen (H b) ℓ n) := by
  obtain ⟨T, hm, r⟩ := P.runs n hn
  filter_upwards [grow P.ε_pos (p - (T.fee n - 6 * T.w))] with k hk b
  exact ((r b).rate k ℓ hm).mono (by rarith [hk])

theorem gen (ℓ) : Γ (fun b => (d b).gen (H b) ℓ) :=
  P.limit (fun k => (P.trials k).ok ℓ) (by intros b c e f; rw [e, f]) (P.uniform ℓ)

theorem holds_gen : Holds D Ω B Γ (fun b => (d b).gen (H b)) where
  ok := P.gen
  hard b ℓ n hn := {
    support := by
      intro x hx
      refine zero_of_price fun p => ?_
      obtain ⟨k, h⟩ := (P.uniform ℓ n hn p).exists
      have hp := (h b x hx.1).sub_symm
      rw [((P.trials k).hard b ℓ n hn).support hx, Pi.zero_apply, sub_zero] at hp
      exact hp
    mean := by
      intro z hz
      refine zero_of_price fun p => ?_
      obtain ⟨k, h⟩ := (P.uniform ℓ n hn p).exists
      have hp := pay_mean ((P.well ((P.trials k).ok ℓ) b n hn).sub
        (P.well (P.gen ℓ) b n hn)).lifts (h b) z hz
      rw [Clock.mean_sub, Pi.sub_apply, ((P.trials k).hard b ℓ n hn).mean hz,
        Pi.zero_apply, zero_sub, price_neg_iff] at hp
      exact hp }
  tail b ℓ n hn l := by
    intro x hx
    refine zero_of_price fun p => ?_
    obtain ⟨k, h⟩ := (P.uniform ℓ n hn p).exists
    have hp := (h b x hx).sub_symm
    rw [(P.trials k).tail b ℓ n hn l hx, Pi.zero_apply, sub_zero] at hp
    exact hp

theorem gains : Γ (fun b => hold (gain (H b) ((d b).gen (H b)))) := by
  have h (k : ℕ) : Γ (fun b =>
      ∑ j ∈ Finset.range k, hold (flux (H b) ((d b).gen (H b)) j)) :=
    P.sum fun j _ => P.fluxes P.gen j
  refine P.limit h (by intros b c e f; rw [e, f]) ?_
  intro n hn p
  filter_upwards [eventually_ge_atTop n.size] with k hk b x hx
  have paid {a : KC} (ha : a = 0) : Price p a := ha.symm ▸ Price.zero
  apply paid
  rw [Pi.sub_apply, Series.sum_apply, Finset.sum_apply, sub_eq_zero]
  simp only [hold, Series.map_apply, gain_apply, inert, Finset.sum_apply]
  symm
  refine Finset.sum_subset (Finset.range_mono hk) fun j _ hj => ?_
  have hj' : n.size ≤ j := le_of_not_gt fun hj' => hj (Finset.mem_range.mpr hj')
  exact (P.valid P.holds_gen b).tail_flux j n hn hj' hx

theorem turn : Γ (fun b => hold ((d b).turn (H b))) := by
  simp only [Device.turn_eq]
  exact P.results P.gains

theorem session (b) : (d b).Session D (Ω b) w ε (B b) (Q b) (H b) where
  toPrepared := P.prep b
  gen := P.valid P.holds_gen b
  fault ℓ n hn := by
    obtain ⟨_, hm, r⟩ := P.runs n hn
    exact (r b).solve (P.valid P.holds_gen b) ℓ hm
  well_turn := P.well_static P.turn b
  lead_turn := by
    rw [Device.turn_eq, result_zero]
    exact mean_lead (P.lead b)
  trial k := P.valid (P.trials k) b
  limit ℓ n hn _ hx := by
    obtain ⟨_, hm, r⟩ := P.runs n hn
    exact (r b).limit ℓ hm hx

end Panel

/-! ## Series grammar from coefficient grammar -/

section

variable {Θ : Type} {A : Frame β σ Θ} {F G : β → Series σ (Wave Θ)}

def Text (A : Frame β σ Θ) (F : β → Series σ (Wave Θ)) : Prop :=
  ∀ n ∈ A.degrees, A.G n (fun b => F b n)

namespace Text

variable [Sub Θ] [Prices Θ] [Arcs Θ] {R : Type} [Reps Θ R]
variable (a : A.Master)
include a

section

omit [Finite σ]

theorem zero : Text A 0 := fun _ hn => a.zero hn

theorem add (h : Text A F) (k : Text A G) : Text A (F + G) :=
  fun n hn => a.add hn (h n hn) (k n hn)

theorem smul (h : Text A F) (c : KC) : Text A (c • F) :=
  fun n hn => a.smul hn (h n hn) c

theorem deriv_x (h : Text A F) (j) : Text A (fun b => (F b).map (dx j)) :=
  fun n hn => a.deriv_x hn (h n hn) j

theorem deriv_p (h : Text A F) (j) : Text A (fun b => (F b).map (dp j)) :=
  fun n hn => a.deriv_p hn (h n hn) j

theorem limit {X} {F : ℕ → β → Series σ (Wave Θ)}
    (h : ∀ k, Text A (F k))
    (hl : ∀ n ∈ A.degrees, ∀ p, ∀ᶠ k in atTop, ∀ b, Above (A.Ω b) p (F k b n - X b n)) :
    Text A X :=
  fun n hn => a.limit hn (fun k => h k n hn) (hl n hn)

end

theorem const {f} (h : A.G 0 f) : Text A (fun b => Series.C (f b)) := by
  classical
  intro n hn
  simp only [Series.C_apply]
  split
  · subst n; exact h
  · exact a.zero hn

theorem one : Text A 1 := by
  have h := const a a.one
  simp only [Pi.one_apply, map_one] at h
  exact h

theorem mul (h : Text A F) (k : Text A G) : Text A (F * G) := by
  intro n hn
  have e : (fun b => (F * G) b n) = ∑ x ∈ n.split, (fun b => F b x.1 * G b x.2) := by
    funext b
    rw [Pi.mul_apply, Series.mul_apply, Finset.sum_apply]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => a.add hn) (a.zero hn) fun x hx => ?_
  have f := h _ (a.down.mem hn (MI.fst_le hx))
  have g := k _ (a.down.mem hn (MI.snd_le hx))
  obtain rfl := MI.mem_split.mp hx
  exact a.mul hn f g

end Text

end

/-! ## Application: standalone axis -/

theorem solve [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
    {A : Frame β σ (Clock i)} {d B Q H}
    (s : A.Single d B Q) (t : A.Start Q H) : A.Solved d B Q H := by
  have a := s.master
  have P : Panel A.degrees A.Ω A.w A.ε d B Q H (Text A) := {
    ε_pos := a.ε_pos
    ε_le := a.ε_le
    down := a.down
    wide := a.wide
    secure := s.secure
    start := t.ok
    lead := t.lead
    price := t.price
    well h b n hn := a.well hn (h n hn) b
    good h b n hn := s.good hn (h n hn) b
    bound h n hn := a.bound hn (h n hn)
    zero := Text.zero a
    one := Text.one a
    χ := Text.const a s.χ
    M j k := Text.const a (s.M j k)
    add := Text.add a
    mul := Text.mul a
    smul h _ := Text.smul a h _
    deriv_x := Text.deriv_x a
    deriv_p := Text.deriv_p a
    mean h n hn := s.mean hn (h n hn)
    J h _ n hn := s.J hn (h n hn)
    limit h _ := Text.limit a h }
  exact ⟨P.session, P.gen, P.fluxes P.gen, P.turn,
    fun b => eq_inert (P.session b).lead_turn, t.price⟩

/-! ## Simulating an axis in a stack -/

variable {α : Type} [LinearOrder α] {ι : α → Type}

theorem well_focus [Finite α] [∀ c, Finite (ι c)]
    {Ω : Port} {f : GO ι} {w} (h : Well w (over Ω) f)
    (a : α) (θ : Clocks ι) : Well w (over Ω) (Clocks.focus a f θ) := by
  let u (x : Clock (ι a) × OpticK.Phase 4) := Function.update θ a x.1
  have lu : LiftsOn u (over Ω) := by
    refine .pi fun c => ?_
    by_cases e : c = a
    · subst c
      simp only [u, Function.update_self]
      exact .fst .id
    simp only [u, Function.update_of_ne e]
    exact .const _
  refine ⟨h.lifts.comp (lu.pair LiftsOn.id.snd) (fun _ hm => hm), fun x hx => ?_⟩
  have hu : Hol u (disc w x) := by
    refine hol_pi_iff.mpr fun c => ?_
    by_cases e : c = a
    · subst c
      simp only [u, Function.update_self]
      exact .fst .id
    simp only [u, Function.update_of_ne e]
    exact .const _
  refine (h.hol (u x, x.2) hx).comp (hu.pair Hol.id.snd) fun y hy => ?_
  rw [disc_prod] at hy ⊢
  refine ⟨high_pi_iff.mpr fun c => ?_, hy.2⟩
  change High _ (u y c - u x c)
  by_cases e : c = a
  · subst c
    simp only [u, Function.update_self]
    exact hy.1
  simp only [u, Function.update_of_ne e, sub_self]
  exact .zero

namespace Axis

section

variable (a : α)

abbrev Families (β σ : Type) (ι : α → Type) (a : α) :=
  β × Clocks ι → Series σ (OP (ι a))

/-- Ignore strictly faster shifts and the frozen copy of the current
shift. The only place the current shift enters is through the `OP`
clock argument. -/
def Stable (F : Families β σ ι a) : Prop :=
  ∀ b θ θ', (∀ c, a < c → θ c = θ' c) → F (b, θ) = F (b, θ')

/-- Diagonal specialization of the family. -/
def bind (F : Families β σ ι a) : β → Series σ (GO ι) :=
  fun b => ⟨fun n x => F (b, x.1) n (x.1 a, x.2)⟩

def zoomIn (H : β → Series σ (GO ι)) : Families β σ ι a :=
  fun x => focusS a (H x.1) x.2

omit [Finite σ]

omit [LinearOrder α] in
theorem bind_apply (F : Families β σ ι a) (b n x) :
    bind a F b n x = F (b, x.1) n (x.1 a, x.2) := rfl

theorem bind_zoomIn (H : β → Series σ (GO ι)) : bind a (zoomIn a H) = H := by
  funext b
  ext n x : 2
  change H b n (Function.update x.1 a (x.1 a), x.2) = _
  rw [Function.update_eq_self]

theorem zoomIn_stable [Finite α] {H : β → Series σ (GO ι)}
    (fr : ∀ b n, Clocks.Free (Iio a) (H b n)) : Stable a (zoomIn a H) := by
  intro b θ θ' h
  ext n x : 2
  refine congrFun ((fr b n).eq ?_) x.2
  intro c hc
  by_cases e : c = a
  · subst c; rw [Function.update_self, Function.update_self]
  rw [Function.update_of_ne e, Function.update_of_ne e]
  exact h _ ((not_lt.mp hc).lt_of_ne (Ne.symm e))

variable {a} {F : Families β σ ι a}

theorem Stable.focus (h : Stable a F) (b n θ) :
    Clocks.focus a (bind a F b n) θ = F (b, θ) n := by
  funext x
  rw [Clocks.focus, bind_apply]
  simp only [Function.update_self]
  rw [h b _ θ (fun c hc => Function.update_of_ne hc.ne' ..)]

theorem Stable.free (h : Stable a F) (b n) : Clocks.Free (Iio a) (bind a F b n) := by
  intro c hc θ t z
  change c < a at hc
  simp only [bind_apply, Function.update_of_ne hc.ne']
  rw [h b _ θ (fun k hk => Function.update_of_ne (hc.trans hk).ne' ..)]

end

variable {a : α}

omit [LinearOrder α] in
theorem bind_mul (F G : Families β σ ι a) : bind a (F * G) = bind a F * bind a G := by
  funext b
  ext n x : 2
  rw [Pi.mul_apply, Series.mul_apply, bind_apply, Pi.mul_apply, Series.mul_apply,
    Finset.sum_apply, Finset.sum_apply]
  rfl

omit [Finite σ] [LinearOrder α] in
theorem bind_one : bind a (1 : Families β σ ι a) = 1 := by
  classical
  funext b
  ext n x : 2
  rw [Pi.one_apply, bind_apply, Pi.one_apply, Series.one_apply, Series.one_apply]
  split <;> rfl

omit [LinearOrder α] in
theorem bind_held (f : β → Clocks ι → OH) :
    bind a (fun x => Series.C (inert (f x.1 x.2))) =
      (fun b => Series.C (fun x => f b x.1 x.2) : β → Series σ (GO ι)) := by
  classical
  funext b
  ext n x : 2
  rw [bind_apply, Series.C_apply, Series.C_apply]
  split <;> rfl

omit [Finite σ] in
theorem Stable.bind_mean [∀ c, Finite (ι c)] {F : Families β σ ι a} (h : Stable a F) :
    bind a (fun x => hold (meanS (F x))) =
      fun b => (bind a F b).map (Clocks.mean a) := by
  funext b
  ext n x : 2
  rw [Series.map_apply, Clocks.mean, h.focus]
  rfl

omit [Finite σ] in
theorem Stable.bind_J {F : Families β σ ι a} (h : Stable a F)
    (d : β → Clocks ι → Device (ι a)) :
    bind a (fun x => (F x).map (d x.1 x.2).J) =
      fun b => (bind a F b).map (primitive a (d b)) := by
  funext b
  ext n x : 2
  rw [Series.map_apply, primitive, Clocks.act, h.focus]
  rfl

/-- Axis grammar, tested on the diagonal specialization. -/
structure Grammar (A : Frame β σ (Clocks ι)) (a : α)
    (P : (β → Series σ (GO ι)) → Prop) (F : Families β σ ι a) : Prop where
  stable : Stable a F
  text : Text A (bind a F)
  pass : P (bind a F)

variable [Finite α] [∀ c, Finite (ι c)]
variable {A : Frame β σ (Clocks ι)} {L : β → Rig ι} {B : β → Guards ι} {Q : β → OH}
variable {H : β → Series σ (GO ι)} {P : (β → Series σ (GO ι)) → Prop} {s : Set α}

variable (master : A.Master)
variable (axis : A.At a (fun b => (L b).dev a) (fun b => B b a) Q)
variable (start : A.Start Q H)
variable (fr : ∀ b n, Clocks.Free (Iio a) (H b n))
variable (pass : A.Persistent L B s P) (mem : a ∈ s) (hp : P H)
include master axis start fr pass mem hp

theorem panel :
    Panel A.degrees (fun x => A.Ω x.1) A.w A.ε
      (fun x => (L x.1).dev a x.2) (fun x => B x.1 a x.2) (fun x => Q x.1)
      (zoomIn a H) (Grammar A a P) where
  ε_pos := master.ε_pos
  ε_le := master.ε_le
  down := master.down
  wide _ := master.wide _
  secure _ := axis.secure _ _
  start := ⟨zoomIn_stable a fr,
    by rw [bind_zoomIn]; exact start.ok, by rw [bind_zoomIn]; exact hp⟩
  lead x := fun _ hz => start.lead x.1 hz
  price _ := start.price _
  well {F} h x n hn := by
    rcases x with ⟨b, θ⟩
    rw [← h.stable.focus]
    exact well_focus (master.well hn (h.text n hn) b) _ _
  good {F} h x n hn := by
    rcases x with ⟨b, θ⟩
    rw [← h.stable.focus]
    exact axis.good hn (h.text n hn) (fun _ => h.stable.free _ _) _ _
  bound {F} h n hn := by
    obtain ⟨p, hp'⟩ := master.bound hn (h.text n hn)
    use p
    rintro ⟨b, θ⟩
    rw [← h.stable.focus]
    exact fun _ hz => hp' b _ hz
  zero := ⟨fun _ _ _ _ => rfl, Text.zero master, pass.zero⟩
  one :=
    ⟨fun _ _ _ _ => rfl,
      by rw [bind_one]; exact Text.one master, by rw [bind_one]; exact pass.one⟩
  χ := by
    refine ⟨?_, ?_, ?_⟩
    · intro b θ θ' e
      dsimp only
      rw [axis.stable b θ θ' e]
    · rw [bind_held (fun b θ => ((L b).dev a θ).χ)]
      exact Text.const master axis.χ
    · rw [bind_held (fun b θ => ((L b).dev a θ).χ)]
      exact pass.χ mem
  M j k := by
    refine ⟨?_, ?_, ?_⟩
    · intro b θ θ' e
      dsimp only
      rw [axis.stable b θ θ' e]
    · rw [bind_held (fun b θ => ((L b).dev a θ).M j k)]
      exact Text.const master (axis.M j k)
    · rw [bind_held (fun b θ => ((L b).dev a θ).M j k)]
      exact pass.M mem j k
  add h k :=
    ⟨fun b _ _ e => congrArg₂ (· + ·) (h.stable b _ _ e) (k.stable b _ _ e),
      Text.add master h.text k.text, pass.add h.text k.text h.pass k.pass⟩
  mul h k := by
    refine ⟨fun b _ _ e => congrArg₂ (· * ·) (h.stable b _ _ e) (k.stable b _ _ e), ?_, ?_⟩
    · rw [bind_mul]
      exact Text.mul master h.text k.text
    · rw [bind_mul]
      exact pass.mul h.text k.text h.pass k.pass
  smul h q :=
    ⟨fun b _ _ e => congrArg ((q : KC) • ·) (h.stable b _ _ e),
      Text.smul master h.text _, pass.smul q h.text h.pass⟩
  deriv_x h j :=
    ⟨fun b _ _ e => by rw [h.stable b _ _ e],
      Text.deriv_x master h.text j, pass.deriv_x h.text h.pass j⟩
  deriv_p h j :=
    ⟨fun b _ _ e => by rw [h.stable b _ _ e],
      Text.deriv_p master h.text j, pass.deriv_p h.text h.pass j⟩
  mean h := by
    refine ⟨fun b _ _ e => by rw [h.stable b _ _ e], ?_, ?_⟩
    · rw [h.stable.bind_mean]
      exact fun n hn => axis.mean hn (h.text n hn) (fun b => h.stable.free b n)
    · rw [h.stable.bind_mean]
      exact pass.mean mem h.text (fun n _ b => h.stable.free b n) h.pass
  J h adm := by
    refine ⟨?_, ?_, ?_⟩
    · intro b θ θ' e
      dsimp only
      rw [h.stable b _ _ e, axis.stable b _ _ e]
    · rw [h.stable.bind_J (fun b => (L b).dev a)]
      exact fun n hn => axis.J hn (h.text n hn) (fun b => h.stable.free b n)
    · rw [h.stable.bind_J (fun b => (L b).dev a)]
      refine pass.J mem h.text (fun n _ b => h.stable.free b n) ?_ h.pass
      intro n hn b θ
      rw [h.stable.focus]
      exact adm (b, θ) n hn
  limit {X F} h co cv := by
    have cv' : ∀ n ∈ A.degrees, ∀ p, ∀ᶠ k in atTop, ∀ b,
        Above (A.Ω b) p (bind a (F k) b n - bind a X b n) := by
      intro n hn p
      filter_upwards [cv n hn p] with k hk b x hx
      exact hk (b, x.1) (x.1 a, x.2) hx
    exact ⟨fun b _ _ e => co _ _ (axis.stable b _ _ e) (zoomIn_stable a fr b _ _ e),
      Text.limit master (fun k => (h k).text) cv',
      pass.limit (fun k => (h k).text) (fun k => (h k).pass) cv'⟩

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]

theorem carries :
    P (fun b => axisTurn a ((L b).dev a) (H b)) ∧
      (∀ ℓ, P (fun b => axisGen a ((L b).dev a) (H b) ℓ)) ∧
      (∀ ℓ, P (fun b => axisFlux a ((L b).dev a) (H b) ℓ)) := by
  have p := panel master axis start fr pass mem hp
  exact ⟨p.turn.pass, fun ℓ => (p.gen ℓ).pass, fun ℓ => (p.fluxes p.gen ℓ).pass⟩

omit pass mem hp in
theorem solves :
    A.AxisAverage a (fun b => (L b).dev a) (fun b => B b a) Q H := by
  have t : A.Persistent L B univ (fun _ => True) := by constructor <;> intros <;> trivial
  have p := panel master axis start fr t (mem_univ a) trivial
  refine {
    session b θ := p.session (b, θ)
    gen ℓ := (p.gen ℓ).text
    flux ℓ := (p.fluxes p.gen ℓ).text
    turn := ⟨p.turn.text, fun b x hx => (p.session (b, x.1)).lead_turn hx, start.price⟩
    free := ?_ }
  intro b n c hc θ u z
  change c ≤ a at hc
  have h := p.turn.stable b (Function.update θ c u) θ
    (fun j hj => Function.update_of_ne (hc.trans_lt hj).ne' ..)
  exact congrArg (fun f : Series σ (OP (ι a)) => f n (0, z)) h

end Axis

variable [Finite α] [∀ c, Finite (ι c)]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]
variable {A : Frame β σ (Clocks ι)}

theorem average_at {a : α} {d B Q H}
    (axis : A.At a d B Q) (master : A.Master) (start : A.Start Q H)
    (fr : ∀ b n, Clocks.Free (Iio a) (H b n)) :
    A.AxisAverage a d B Q H := by
  -- Extend the records arbitrarily to other axes for this specialization.
  let L (b) : Rig ι :=
    ⟨Function.update (fun _ _ => ⟨0, 0, 0⟩) a (d b)⟩
  let B' (b) : Guards ι :=
    Function.update (fun _ _ => ⟨∅, fun _ => True, fun _ _ => True⟩) a (B b)
  have e : (fun b => (L b).dev a) = d := by
    simp only [L, Function.update_self]
  have e' : (fun b => B' b a) = B := funext fun _ => Function.update_self ..
  rw [← e, ← e'] at axis ⊢
  exact Axis.solves master axis start fr

/-! ## Stack -/

theorem average {L B Q H} (h : A.Armed L B Q) (t : A.Start Q H) :
    A.Averaged L B Q H := by
  have cuts {s} (hs : IsLowerSet s) :
      A.Start Q (fun b => (L b).cut (H b) s) ∧
      ∀ b n, Clocks.Free s ((L b).cut (H b) s n) := by
    induction s, hs using Clocks.cutInduction with
    | empty =>
      simp only [Rig.cut_empty]
      exact ⟨t, fun _ _ _ hc => False.elim hc⟩
    | step a ih =>
      simp only [Rig.cut_Iic]
      have v := average_at (h.axis a) h.master ih.1 ih.2
      exact ⟨v.turn, v.free⟩
  have v (a) := average_at (h.axis a) h.master
    (cuts (isLowerSet_Iio a)).1 (cuts (isLowerSet_Iio a)).2
  exact ⟨fun b a => (v a).session b, fun a => (v a).gen, fun a => (v a).flux,
    fun hs => (cuts hs).1, fun hs => (cuts hs).2⟩

end Proof
end

section

open ZoomCalc Set

theorem providePersist [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [GenericTheory] :
    PersistTheory where
  step := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pass h t a mem hp
    have v := Proof.average h t
    obtain ⟨after, gen, flux⟩ :=
      Proof.Axis.carries h.master (h.axis a)
        (v.cut (isLowerSet_Iio a)) (v.free (isLowerSet_Iio a)) pass mem hp
    refine ⟨?_, gen, flux⟩
    simp only [Rig.cut_Iic]
    exact after

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Avg.providePersist

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg
