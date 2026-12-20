module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Diffuse

/-!
# Bundle schedule and mesh-port assignment

Subpack defines a box. Each role subdivides it into bundles.
Each bundle gets its own mesh port in the box.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Geo

open scoped Classical
open Finset Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Refresh

variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]

/-- Heads inside a box. -/
def headsIn (t u : ℕ) (l : Vec k) := {j ∈ heads k u | top t j = l}

lemma partition {t u : ℕ} (h : u ≤ t) (l : Vec k) (c : Vec k → ℝ) :
    (∑ j ∈ headsIn t u l, ∑ i ∈ packet u j, c i) = ∑ i ∈ packet t l, c i := by
  calc
    _ = ∑ j ∈ heads k u, ∑ i ∈ packet u j, if top t i = l then c i else 0 := by
      rw [headsIn, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      rw [ite_sum_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [← mem_packet.mp hi, top_top h]
    _ = _ := by rw [sum_packets, ← sum_filter]; rfl

lemma headsIn_card {t u : ℕ} (h : u ≤ t) (tk : t ≤ k)
    (l : Vec k) (hl : l ∈ heads k t) :
    ((headsIn t u l).card : ℝ) = 2 ^ t / 2 ^ u := by
  have eq := partition h l (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_packet tk hl] at eq
  rw [eq_div_iff (by positivity)]
  push_cast at eq
  rw [← eq, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun j hj => ?_
  rw [card_packet (h.trans tk) (mem_filter.mp hj).1]
  simp

/-- Mesh data; `M` ports, `d` permutation directions. -/
structure Batch where
  M : ℕ
  d : ℕ
  large : 2 ≤ M
  mesh : Euc.Mesh M d

instance (b : Batch) : NeZero b.M := ⟨by have := b.large; omega⟩

/-- Size exponents: subpack `t`; bundles `u` per role. -/
structure Sizes (D : Type) where
  t : ℕ
  u : Role D → ℕ

namespace Sizes

def slotsOf (s : Sizes D) (l : Vec k) (r : Role D) :=
  headsIn s.t (s.u r) l

/-- Bundle IDs in box at subpack head `l`. -/
def reservations (s : Sizes D) (l : Vec k) := univ.sigma (s.slotsOf l)

end Sizes

abbrev Ticket (D : Type) (k : ℕ) := Σ _ : Role D, Vec k

variable (a : Batch)

/-- Port assignment, injective on actual reservations. -/
def encoder (s : Sizes D) (l : Vec k) : Ticket D k → Fin a.M :=
  Classical.epsilon (fun e => Set.InjOn e ↑(s.reservations l))

lemma enc_inj {s : Sizes D} {l : Vec k} (h : (s.reservations l).card ≤ a.M) :
    Set.InjOn (encoder a s l) ↑(s.reservations l) := by
  obtain ⟨e⟩ : Nonempty (s.reservations l ↪ Fin a.M) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine Classical.epsilon_spec
    (p := fun (e : Ticket D k → Fin a.M) => Set.InjOn e ↑(s.reservations l)) ?_
  refine ⟨fun x => if hx : x ∈ s.reservations l then e ⟨x, hx⟩ else 0, ?_⟩
  intro x hx y hy h
  simp only [mem_coe] at hx hy
  beta_reduce at h
  rw [dite_eq_left hx, dite_eq_left hy] at h
  exact congrArg Subtype.val (e.injective h)

/-- Slot/role location (subpack head and mesh port). -/
def spot (s : Sizes D) (r : Role D) (i : Vec k) : Vec k × Fin a.M :=
  (top s.t i, encoder a s (top s.t i) ⟨r, top (s.u r) i⟩)

structure SoundSizes (s : Sizes D) (k : ℕ) : Prop where
  ut r : s.u r ≤ s.t
  small {l : Vec k} : l ∈ heads k s.t → (s.reservations l).card ≤ a.M

lemma spot_eq {s : Sizes D} (h : SoundSizes a s k) (r r' : Role D) (i j : Vec k) :
    spot a s r i = spot a s r' j ↔ r = r' ∧ top (s.u r) i = top (s.u r) j := by
  have valid r (i : Vec k) : (⟨r, top (s.u r) i⟩ : Ticket D k) ∈ s.reservations (top s.t i) :=
    mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨top_mem, top_top (h.ut _) _⟩⟩
  constructor
  · simp only [spot, Prod.mk.injEq]
    rintro ⟨e, hj⟩
    have vi := valid r i
    rw [e] at hj vi
    have hp := enc_inj a (h.small top_mem) vi (valid _ _) hj
    have := congrArg Sigma.fst hp
    change r = r' at this
    subst r'
    simpa using hp
  · rintro ⟨rfl, eq⟩
    have hl := congrArg (top s.t) eq
    rw [top_top (h.ut _), top_top (h.ut _)] at hl
    simp [spot, hl, eq]

def localSizes (w : View k D (k + 1)) : Sizes D where
  t := spanWin (child w none)
  u r := min (min (spanWin (child w none)) (spanWin (child w r)))
    (cut k (a.M * forecast w r / 16))

variable (f : Fabric D B (Y × Vec k)) (good : f.Good)

/--
Local schedule: for bundle size, take minimum of subpack sizes
at both ends and cut further according to role forecast.
-/
def schedule (b : B) : Sizes D where
  t := span f b
  u r := min (min (span f b) (span f (nb f b r))) (cut k (a.M * rel f b r / 16))

lemma local_win b : localSizes a (win f _ b) = schedule a f b := by
  simp only [localSizes, child_win, forecast_win]; rfl

lemma ub b r : (schedule a f b).u r ≤ span f b :=
  (min_le_left ..).trans (min_le_left ..)

include good in
lemma u_back b r :
    (schedule a f (nb f b r)).u (back r) = (schedule a f b).u r := by
  simp only [schedule, nb_back f good, rel_back f good]
  rw [min_comm (span _ _)]

/-- Non-singleton bundle forecast cap in relative units. -/
lemma u_low {b r} (h : (schedule a f b).u r ≠ 0) :
    2 ^ (schedule a f b).u r * rel f b r ≤ 16 * (2 : ℝ) ^ k / a.M := by
  have le : (schedule a f b).u r ≤ cut k (a.M * rel f b r / 16) := min_le_right ..
  have p := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) le
  have mp : 0 < a.M := by have := a.large; omega
  rw [le_div_iff₀ (by positivity)]
  have hi := cut_low ((Nat.pos_of_ne_zero h).trans_le le).ne'
  have := rel0 f b r
  linarith only [hi, mul_le_mul_of_nonneg_right p
    (show 0 ≤ a.M * rel f b r by positivity)]

/--
Number of bundles for one role inside a subpack: either due to
subpack boundaries (pay via span ratio) or forecast pressure.
-/
lemma role_card b r :
    2 ^ span f b / (2 : ℝ) ^ (schedule a f b).u r ≤
      8 * g D + rel f b r * a.M * 2 ^ span f b / (8 * 2 ^ k) := by
  have := g0 D
  have := rel0 f b r
  by_cases h : min (span f b) (span f (nb f b r)) ≤ cut k (a.M * rel f b r / 16)
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    simp only [schedule, min_eq_left h]
    rw [div_le_iff₀ (by positivity), mul_comm]
    rcases min_choice (span f b) (span f (nb f b r)) with h | h
    · rw [h]
      exact le_mul_of_one_le_right (by positivity) (by linarith [g1 D])
    · rw [h]
      exact span_ratio f b r
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have lt := lt_of_not_ge h
    have lt' := lt.trans_le ((min_le_left ..).trans (span_le ..))
    have hi := mul_le_mul_of_nonneg_left (cut_high lt'.ne)
      (show 0 ≤ (2 : ℝ) ^ span f b by positivity)
    simp only [schedule, min_eq_right lt.le]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hi]

/-- Required mesh size against role count. -/
def Room (D : Type) [Fintype D] : Prop := 16 * (g D) ^ 2 ≤ a.M

/--
Enough ports: in non-singleton case, summing `role_card` works
by total forecast cap (`span_low`), body + exits at twice body forecast.
-/
lemma schedule_ok (room : Room a D) b : SoundSizes a (schedule a f b) k := by
  refine ⟨ub a f b, ?_⟩
  intro l hl
  rw [Sizes.reservations, card_sigma]
  have card r := headsIn_card (ub a f b r) (span_le ..) l hl
  rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
  simp only [Sizes.slotsOf]
  change (∑ r, ((headsIn (span f b) ((schedule a f b).u r) l).card : ℝ)) ≤ _
  simp_rw [card]
  unfold Room at room
  by_cases h : span f b = 0
  · rw [h]
    calc
      _ ≤ ∑ _ : Role D, (1 : ℝ) := by
        refine sum_le_sum fun _ _ => ?_
        rw [div_le_one (by positivity), pow_zero]
        exact one_le_pow₀ (by norm_num)
      _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_one, ← g]
        nlinarith [g1 D]
  refine (sum_le_sum (fun r _ => role_card a f b r)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← g,
    ← sum_div, ← sum_mul, ← sum_mul, rel_sum]
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  have : 0 ≤ (a.M : ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left room (show 0 ≤ (2 : ℝ) ^ k by positivity),
    mul_le_mul_of_nonneg_right (span_low f h) this,
    mul_nonneg this (show 0 ≤ (2 : ℝ) ^ k by positivity)]

end OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Refresh
