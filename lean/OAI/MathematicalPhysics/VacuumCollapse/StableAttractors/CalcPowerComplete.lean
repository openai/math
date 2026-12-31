module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPowerBall
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcAttain

/-!
# Completeness for abstract power balls

If membership in each ball is a `Sat` predicate (`IsSat`), then sequences
that are Cauchy (here quantified via step sizes) have a limit.
Even better: given an explicit modulus we can pick such limits by an
internal operation,
`iterLimit`. This is useful for solving parametrized equations. See also
`ContractsOn` here, a general contraction principle in this setting.

When using the `sati` tactic with `h : B.IsSat`, first
`unfold PowerBall.IsSat at h` so the tactic will recognize it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
noncomputable section
public section
open scoped Sat.Tactic

theorem Scale.isSat_ball (K : Scale) (E : ℋ (Type*))
    [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E] :
    (K.ball E).IsSat := by
  intro a
  change Sat (K.Bd (E := E) a)
  sati

namespace PowerBall

variable {K : Scale} {A : ℋ (Type*)} [∀ [Cur], AddCommGroup A] [∀ [Cur], Module ℝ A]
  {B : PowerBall K A} {x y z : ℋ A} {a b : ℝ}

theorem Bd.sub_refl : B.Bd a (x - x) :=
  Bd.zero.congr (Ev.all (sub_self _).symm)

theorem Bd.sub_symm (h : B.Bd a (x - y)) : B.Bd a (y - x) :=
  h.neg.congr (Ev.all (neg_sub ..))

theorem Bd.sub_trans (h : B.Bd a (x - y)) (h' : B.Bd a (y - z)) : B.Bd a (x - z) :=
  (h.add h').congr (Ev.all (sub_add_sub_cancel ..))

theorem IsSat.prod {A' : ℋ (Type*)} [∀ [Cur], AddCommGroup A'] [∀ [Cur], Module ℝ A']
    {B' : PowerBall K A'} (h : B.IsSat) (h' : B'.IsSat) : (B.prod B').IsSat := by
  intro a
  change Sat fun x : ℋ (A × A') => B.Bd a x.1 ∧ B'.Bd a x.2
  unfold IsSat at h h'
  sati

@[sat_rule]
theorem sat_negl {X : ℋ (Type*)} {f : (ℋ X) → ℋ A} {B : (ℋ X) → PowerBall K A}
    (h : ∀ n : ℕ, Sat fun x : ℋ X => (B x).Bd (-(n : ℝ)) (f x)) :
    Sat fun x : ℋ X => (B x).Negl (f x) := by
  refine (Sat.all h).iff fun x => ⟨fun hx a => ?_, fun hx n => hx _⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (-a)
  exact (hx n).mono (neg_le.mp hn.le)

/-- One ball being Sat is enough. -/
theorem IsSat.of_bd (h : Sat (B.Bd a)) : B.IsSat := by
  intro b
  refine (h.comp (fun x => (K.val ^ (a-b)) • x)).iff fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact (Bd.of_smul (K.pow_mag _).lo hx).mono (sub_sub_cancel ..).le
  · exact (hx.smul (K.pow_mag _).bd).mono (sub_add_cancel ..).le

/-- `IsSat` also implies closedness in the exponent. By hypothesis,
scaling x down by even a slight power puts it in ball a. By saturation we can
use a scalar of exponent at least zero, then divide through by it. -/
theorem IsSat.close (hs : B.IsSat) (h : ∀ b, a < b → B.Bd b x) : B.Bd a x := by
  unfold IsSat at hs
  have hc : Sat fun c : ℋ ℝ => B.Bd a (c • x) := by sati
  obtain ⟨c, hlo, _, hc⟩ := hc.small_unit K (fun b hb => by
    have hx := h (a-b) (by rwa [lt_sub_comm, sub_self])
    exact (hx.smul (K.pow_mag b).bd).mono (add_sub_cancel ..).le)
  exact (Bd.of_smul hlo hc).mono (sub_zero _).le

/-! ### Cauchy sequences with explicit rates -/

variable {r : ℕ → ℝ} {u : ℋ (ℕ → A)} {P : (ℋ A) → Prop}

theorem tail_bd (hr : Antitone r)
    (hu : ∀ n, B.Bd (r n) (u (n+1) - u n))
    {i n : ℕ} (h : i ≤ n) : B.Bd (r i) (u n - u i) := by
  induction n, h using Nat.le_induction with
  | base => exact Bd.sub_refl
  | succ n hn ih => exact ((hu n).mono (hr hn)).sub_trans ih

/-- Quantitative completeness on a Sat locus: find an x on it satisfying
the given convergence rate. Typically `r` tends to minus infinity.
Finite satisfiability follows from `tail_bd`. -/
theorem IsSat.complete_in (hs : B.IsSat) (hp : Sat P) (hup : ∀ n, P (u n))
    (hr : Antitone r) (hu : ∀ n, B.Bd (r n) (u (n+1) - u n)) :
    ∃ x : ℋ A, P x ∧ ∀ n, B.Bd (r n) (x - u n) := by
  unfold IsSat at hs
  apply hp.compact_nat_in (Q := fun n x => B.Bd (r n) (x - u n))
  · intro; sati
  · exact fun n => ⟨u n, hup n, fun _ hi => tail_bd (u := u) hr hu hi⟩

theorem IsSat.complete (hs : B.IsSat)
    (hr : Antitone r) (hu : ∀ n, B.Bd (r n) (u (n+1) - u n)) :
    ∃ x : ℋ A, ∀ n, B.Bd (r n) (x - u n) :=
  let ⟨x, _, hx⟩ := hs.complete_in (u := u) (Sat.const True) (fun _ => trivial) hr hu
  ⟨x, hx⟩

private def GoodLimit (B : PowerBall K A) (r : ℕ → ℝ) (lim : ℋ ((ℕ → A) → A)) : Prop :=
  ∀ u : ℋ (ℕ → A), (∃ x : ℋ A, ∀ n, B.Bd (r n) (x - u n)) →
    ∀ n, B.Bd (r n) (lim u - u n)

/-- Universal internal limit operation at rate `r`, for Sat balls. -/
def iterLimit {A : ℋ (Type*)} {_add : ∀ [Cur], AddCommGroup A}
    {_mod : ∀ [Cur], Module ℝ A} (B : PowerBall K A) (r : ℕ → ℝ) : ℋ ((ℕ → A) → A) :=
  @Classical.epsilon _ _ (GoodLimit B r)

/-- On any input that has some limit at this rate,
the chosen operation works. No hypothesis on `r` is needed here. -/
theorem IsSat.iterLimit_bd (hs : B.IsSat)
    (h : ∃ x : ℋ A, ∀ n, B.Bd (r n) (x - u n)) :
    ∀ n, B.Bd (r n) (B.iterLimit r u - u n) := by
  unfold IsSat at hs
  have : ∃ f : ℋ ((ℕ → A) → A), GoodLimit B r f :=
    Sat.selector (R := fun (u : ℋ (ℕ → A)) (x : ℋ A) => ∀ n, B.Bd (r n) (x - u n)) (by sati)
  exact Classical.epsilon_spec this u h

theorem IsSat.iterLimit_step (hs : B.IsSat)
    (hr : Antitone r) (hu : ∀ n, B.Bd (r n) (u (n+1) - u n)) :
    ∀ n, B.Bd (r n) (B.iterLimit r u - u n) :=
  hs.iterLimit_bd (hs.complete hr hu)

/-! ### Contraction principle -/

/-- A (not necessarily internal) self-map of a locus, contracting by a fixed
positive gain in the exponent. -/
structure ContractsOn (B : PowerBall K A) (q : ℝ)
    (P : (ℋ A) → Prop) (F : (ℋ A) → (ℋ A)) : Prop where
  pos : 0 < q
  maps (x : ℋ A) : P x → P (F x)
  step (x y : ℋ A) : P x → P y → ∀ a, B.Bd a (x - y) → B.Bd (a-q) (F x - F y)

variable {q : ℝ}

/-- Bootstrap a moderate distance to a stronger bound by fixed-step gains. -/
theorem Modt.improve (hx : B.Modt x) (hq : 0 < q)
    (h : ∀ b, B.Bd (b+q) x → a ≤ b → B.Bd b x) : B.Bd a x := by
  obtain ⟨c, hx⟩ := hx
  exact arch_back (fun b => B.Bd b x) hq c (fun _ => hx.mono) fun b e hb => h b hb e

namespace ContractsOn
variable {F : (ℋ A) → (ℋ A)}

/-- Contraction on a ball from a one-step error bound and local
contractivity (for exponents at most the ball exponent). -/
theorem ball {c : ℋ A} (hq : 0 < q) (hc : B.Bd b (F c - c))
    (h : ∀ x y : ℋ A, B.Bd b (x - c) → B.Bd b (y - c) →
      ∀ a ≤ b, B.Bd a (x - y) → B.Bd (a-q) (F x - F y)) :
    B.ContractsOn q (fun x => B.Bd b (x - c)) F where
  pos := hq
  maps x hx :=
    ((h x c hx .sub_refl b le_rfl hx).mono (sub_le_self _ hq.le)).sub_trans hc
  step x y hx hy a hxy := by
    rcases le_total a b with hab | hba
    · exact h x y hx hy a hab hxy
    · exact (h x y hx hy b le_rfl (hx.sub_trans hy.sub_symm)).mono (sub_le_sub_right hba q)

/-- Stability by the residual difference. -/
theorem residual (hf : B.ContractsOn q P F)
    (hx : P x) (hy : P y) (hxy : B.Modt (x - y)) :
    B.Bd a (x - y) ↔ B.Bd a ((F x - x) - (F y - y)) := by
  constructor
  · intro h
    exact (((hf.step x y hx hy a h).mono (sub_le_self _ hf.pos.le)).sub h).congr
      (Ev.all (sub_sub_sub_comm ..))
  · intro h
    refine hxy.improve hf.pos fun b hb hab => ?_
    have h' := hf.step x y hx hy _ hb
    rw [add_sub_cancel_right] at h'
    refine (h'.sub (h.mono hab)).congr ?_
    evt []
    rw [sub_sub_sub_comm (F x) x, sub_sub_cancel]

theorem stable (hf : B.ContractsOn q P F)
    (hx : P x) (hy : P y) (hxy : B.Modt (x - y))
    (hex : B.Bd a (F x - x)) (hey : B.Bd a (F y - y)) :
    B.Bd a (x - y) :=
  (hf.residual hx hy hxy).mpr (hex.sub hey)

/-- Uniqueness modulo negligible within a moderate-distance class. -/
theorem unique (hf : B.ContractsOn q P F)
    (hx : P x) (hy : P y) (hxy : B.Modt (x - y))
    (hex : B.Negl (F x - x)) (hey : B.Negl (F y - y)) :
    B.Negl (x - y) :=
  fun a => hf.stable hx hy hxy (hex a) (hey a)

theorem iter_mem (hf : B.ContractsOn q P F) (hx : P x) (n : ℕ) : P (F^[n] x) := by
  have mapsTo : Set.MapsTo F {x | P x} {x | P x} := fun _ => hf.maps _
  exact mapsTo.iterate n hx

private theorem advance (hf : B.ContractsOn q P F)
    (hx : P x) (hy : P y) {n : ℕ} (h : B.Bd (a - n*q) (y - F^[n] x)) :
    B.Bd (a - ((n+1 : ℕ) : ℝ)*q) (F y - F^[n+1] x) := by
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_sub, Function.iterate_succ_apply']
  exact hf.step _ _ hy (hf.iter_mem hx n) _ h

theorem iter_step (hf : B.ContractsOn q P F)
    (hx : P x) (h : B.Bd a (F x - x)) (n : ℕ) :
    B.Bd (a - n*q) (F^[n+1] x - F^[n] x) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero]
    exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hf.advance hx (hf.iter_mem hx _) ih

private theorem rate (hq : 0 < q) (a : ℝ) : Antitone (fun n : ℕ => a - n*q) :=
  fun _ _ h => sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hq.le) _

theorem negl_of_iter_limit (hf : B.ContractsOn q P F)
    (hx : P x) (hy : P y) (h : ∀ n : ℕ, B.Bd (a - n*q) (y - F^[n] x)) :
    B.Negl (F y - y) := by
  intro b
  obtain ⟨n, hn⟩ := Archimedean.arch (a-b) hf.pos
  rw [nsmul_eq_mul] at hn
  apply ((hf.advance hx hy (h n)).sub_trans (h (n+1)).sub_symm).mono
  exact (rate hf.pos a (Nat.le_succ n)).trans (sub_le_comm.mp hn)

/-- Existence of a fixed point modulo negligible, by completeness and
Picard iteration. Stability and uniqueness in moderate-distance class. -/
theorem exists_fixed (hf : B.ContractsOn q P F)
    (hs : B.IsSat) (hp : Sat P) (hx : P x) (h : B.Bd a (F x - x)) :
    ∃ y : ℋ A, P y ∧ B.Bd a (y - x) ∧ B.Negl (F y - y) := by
  obtain ⟨y, hy, hy'⟩ := hs.complete_in (u := fun n => F^[n] x) hp (hf.iter_mem hx)
    (rate hf.pos a) (hf.iter_step hx h)
  refine ⟨y, hy, ?_, hf.negl_of_iter_limit hx hy hy'⟩
  simpa only [Nat.cast_zero, zero_mul, sub_zero, Function.iterate_zero_apply] using hy' 0

end ContractsOn
end PowerBall

/-- Iterating on sequences vs internal iteration at a fixed number of steps. -/
theorem iter_seq {A : ℋ (Type*)} (f : ℋ (A → A)) (x : ℋ A) (n : ℕ) [Cur] :
    ((fun (x : ℋ A) => (f x : ℋ A))^[n]) x = f^[n] x := by
  have h : Function.Semiconj (fun u : ℋ A => (u : A)) (fun u => (f u : ℋ A)) f :=
    fun _ => rfl
  exact h.iterate_right n x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
