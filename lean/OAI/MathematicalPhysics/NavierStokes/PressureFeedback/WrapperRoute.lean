module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Pressure


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Notation for symbol amplitude: a few lemmas -/

namespace PressureFeedback.Principal.Realm.At

open Analysis.AsymptoticField
open scoped FastCol Fast

variable [Scale] {X ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Realm X ι} {x : X} {a b : R.A} {A B : ℝ}

lemma nonneg (h : R.At x a A) : 0 ≤ A := (norm_nonneg _).trans (h 0)

lemma mono (h : R.At x a A) (e : A ≤ B) : R.At x a B := fun θ => (h θ).trans e

lemma zero (e : 0 ≤ A) : R.At x 0 A := fun _ => by rwa [map_zero, norm_zero]

lemma add (ha : R.At x a A) (hb : R.At x b A) : R.At x (a + b) A :=
  fun θ => by rw [map_add]; trop [ha θ, hb θ]

lemma sub (ha : R.At x a A) (hb : R.At x b A) : R.At x (a - b) A :=
  fun θ => by rw [map_sub]; trop [ha θ, hb θ]

lemma smul (ha : R.At x a A) (z : 𝓒) : R.At x (z • a) (‖z‖ * A) :=
  fun θ => by rw [map_smul]; trop [ha θ]

lemma mul (ha : R.At x a A) (hb : R.At x b B) : R.At x (a * b) (A * B) :=
  fun θ => by rw [map_mul]; trop [ha θ, hb θ]

lemma sum {α : Type} {s : Finset α} {f : α → R.A} (hn : 0 ≤ A)
    (hf : ∀ i ∈ s, R.At x (f i) A) : R.At x (∑ i ∈ s, f i) A := by
  intro θ
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hn fun i hi => hf i hi θ

lemma viaV {v : Vec R.A} (h : ‖v‖ ≤ A) (i) : R.At x (v i) A :=
  fun _ => (eval_norm_le ..).trans ((norm_le_pi_norm _ _).trans h)

end PressureFeedback.Principal.Realm.At

/-! ## Choosing the cut -/

namespace PressureFeedback.Vertical.Wrapper

open Analysis.AsymptoticField Set PressureFeedback Principal Realm
open scoped FastCol Matrix Matrix.Norms.Elementwise Principal.Fast

variable [Scale]

/-- Schedule data entering the encounter test. No restriction on
the choice of dummy wavelength, besides being nonzero. -/
structure Route where
  n : ℕ
  ℓ : ℕ → 𝓡
  /-- Frequency charge at the starting level, in physical units.
  May include a floor if dealing with a nonzero probe mode. -/
  ν : ℝ
  /-- Room for principal inversion costs. -/
  E : ℝ

namespace Route

variable (d : Route)

def levels := Ico 1 d.n
def real := Ico 2 d.n

def length (q : ℕ) : 𝓒 := d.ℓ q

def ω (q : ℕ) := ‖d.ℓ q‖⁻¹

/-- Leaf level. -/
def b : ℕ :=
  max 1 (Nat.findGreatest (fun q => d.ω q ≤ d.ν * d.E ^ 24) (d.n - 1))

def active := Ico d.b d.n

/-- Physical frequency charge of the detail level. -/
def freq (q : ℕ) := if q = d.b then d.ν else d.ω q

structure OK : Prop where
  start : 1 < d.n
  wave : ∀ q ∈ d.levels, d.ℓ q ≠ 0
  ν_pos : 0 < d.ν
  room : 1 < d.E
  pitch : ∀ q ∈ d.real, ∀ u ∈ d.real, q < u → d.ω q * d.E ^ 100 ≤ d.ω u

lemma leaf : 1 ≤ d.b := le_max_left ..

variable {d} {q u : ℕ}

lemma level (hq : q ∈ d.active) : q ∈ d.levels :=
  ⟨d.leaf.trans hq.1, hq.2⟩

lemma length_norm (q) : ‖d.length q‖ = ‖d.ℓ q‖ := by
  simp [length]

lemma slow (hne : 2 ≤ d.b) : d.ω d.b ≤ d.ν * d.E ^ 24 := by
  refine Nat.findGreatest_of_ne_zero (P := fun q => d.ω q ≤ d.ν * d.E ^ 24)
    (n := d.n - 1) (m := d.b) ?_ (by omega)
  unfold b at *
  omega

lemma fast (hq : q ∈ Ioo d.b d.n) : d.ν * d.E ^ 24 < d.ω q := by
  refine lt_of_not_ge fun le => not_le.mpr hq.1 <|
    le_trans ?_ (le_max_right ..)
  exact Nat.le_findGreatest (Nat.le_sub_one_of_lt hq.2) le

namespace OK
variable (h : d.OK)
include h

lemma end_lt : d.b < d.n :=
  max_lt h.start <|
    (Nat.findGreatest_le _).trans_lt (Nat.sub_lt (by have := h.start; omega) (by decide))

lemma length_ne (hq : q ∈ d.levels) : d.length q ≠ 0 := by
  rw [← norm_pos_iff, length_norm, norm_pos_iff]
  exact h.wave _ hq

lemma basic : 1 < d.E ∧ 0 < d.ν := ⟨h.room, h.ν_pos⟩

lemma ω_pos (hq : q ∈ d.levels) : 0 < d.ω q :=
  inv_pos.mpr (norm_pos_iff.mpr (h.wave q hq))

lemma low (hq : q ∈ d.active) : d.ν ≤ d.freq q := by
  rw [freq]
  split
  · rfl
  next he => trop [h.basic, fast ⟨lt_of_le_of_ne hq.1 (Ne.symm he), hq.2⟩]

lemma high (hq : q ∈ d.active) (hr : 2 ≤ q) :
    d.ω q ≤ d.freq q * d.E ^ 24 := by
  rw [freq]
  split
  · subst q; exact slow hr
  · trop [h.ω_pos (level hq), h.room]

lemma slower (hq : q ∈ d.active) (hu : u ∈ d.real) (hlt : u < q) :
    d.ω u * d.E ^ 76 ≤ d.freq q := by
  have hr := hu.1.trans hlt.le
  trop [h.pitch u hu q ⟨hr, hq.2⟩ hlt, h.high hq hr, h.room,
    h.ω_pos (q := u) ⟨(Nat.le_succ 1).trans hu.1, hu.2⟩]

end OK
end Route

/-! ## Loading a packet -/

variable {X ι : Type} [Fintype ι] [DecidableEq ι]

/-- Inputs to principal packet inversion. -/
structure Chart (R : Realm X ι) extends Route where
  /-- Carrier covector (in radians, absolute units). -/
  ζ : Vec R.A
  k : ι → Vec R.A
  C : ℝ
  width : ℕ → ℝ

variable {R : Realm X ι}

namespace Chart

variable (d : Chart R)

abbrev p : Packet R where
  b := d.b
  ξ q := if q = d.b then d.length q • d.ζ else 0
  k := d.k
  C := d.C
  freq q := d.freq q * ‖d.ℓ q‖ / d.E
  width := d.width

/-- Full oscillatory derivative: carrier plus angle terms for all slots
(omits only the passive angles at level zero), in absolute units. -/
def D (j : Fin 3) : R.Op :=
  LinearMap.mulLeft 𝓒 (cI • d.ζ j) +
    ∑ i ∈ Finset.univ.filter (1 ≤ R.lev ·),
      (d.length (R.lev i))⁻¹ • ((LinearMap.mulLeft 𝓒 (d.k i j)).comp (R.d i))

lemma D_apply (j a) :
    d.D j a = cI • (d.ζ j * a) +
      ∑ i ∈ Finset.univ.filter (1 ≤ R.lev ·),
        (d.length (R.lev i))⁻¹ • (d.k i j * R.d i a) := by
  simp only [D, LinearMap.add_apply, LinearMap.mulLeft_apply, smul_mul_assoc,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

lemma leaf_shift : d.p.ξ d.b = d.length d.b • d.ζ := ite_eq_left rfl

lemma fast_shift {q} (hq : d.b < q) : d.p.ξ q = 0 := ite_eq_right hq.ne'

/-- Parameter and frequency checks. -/
structure Ready : Prop extends Route.OK d.toRoute where
  end_eq : R.n = d.n
  short : d.n ≤ 1000
  angles : Fintype.card ι ≤ 1000
  dummy (i) : R.lev i ≠ 1
  price : 1 < d.C
  fee : d.p.price ≤ d.E
  width (q) : d.width q ∈ Ioc (R.rate q) d.C
  carrier : Fixed d.ζ ∧ ‖d.ζ‖ ≤ d.ν * d.E
  waves (i) : Fixed (d.k i) ∧ ‖d.k i‖ ≤ d.E
  modes {q m} : q ∈ d.active → d.p.Mode q m →
    let v := d.p.freqVec q m
    (∀ x θ, d.p.freq q ≤ ‖R.ve x θ v‖) ∧ Packet.Reciprocal (v ⬝ᵥ v)

namespace Ready

variable {d} (h : d.Ready)
include h

lemma valid : d.p.Valid := by
  have eq : d.p.slots = d.active := by
    rw [Packet.slots, h.end_eq]; rfl
  exact
   { b_lt := h.end_lt.trans_eq h.end_eq.symm
     slot_cap := h.end_eq.le.trans h.short
     angle_cap := h.angles
     price := h.price
     width_gt := fun _ => (h.width _).1
     width_le := fun _ => (h.width _).2
     freq_pos := fun {q} hq => by
       rw [eq] at hq
       exact div_pos (mul_pos (h.ν_pos.trans_le (h.low hq))
         (norm_pos_iff.mpr (h.wave _ (Route.level hq)))) (one_pos.trans h.room)
     fixed_ξ := fun {q} hq => by
       rw [eq] at hq
       rcases hq.1.eq_or_lt with rfl | lt
       · rw [leaf_shift]
         have c := h.carrier.1
         refine ⟨fun x θ => ?_, fun i => (c.free i).smul _, fun {_} hT {_} ht θ => ?_⟩
         · rw [map_smul, star_smul, c.real, Route.length]
           simp
         · rw [map_smul, map_smul, c.tube hT ht]
       · rw [fast_shift d lt]
         exact ⟨by simp, Realm.freeV_zero, by simp⟩
     fast := fun _ => fast_shift d
     fixed_k := fun i _ => (h.waves i).1
     lower := fun hq hm => (h.modes (eq ▸ hq) hm).1
     recip := fun hq hm => (h.modes (eq ▸ hq) hm).2 }

lemma here {q} (hq : q ∈ d.p.slots) : d.p.Here q := ⟨h.valid, hq⟩

lemma active {q} (hq : q ∈ d.p.slots) : q ∈ d.active :=
  ⟨hq.1, hq.2.trans_eq h.end_eq⟩

lemma length {q} (hq : q ∈ d.p.slots) : d.length q ≠ 0 :=
  h.length_ne (Route.level (h.active hq))

lemma cost : d.C ≤ d.E :=
  le_trans (le_self_pow₀ h.price.le (by decide : 1000000000 ≠ 0)) h.fee

end Ready

/-! ## Principal derivative -/

abbrev slots := Finset.Ico d.b R.n

lemma slot {q} (hq : q ∈ d.slots) : q ∈ d.p.slots := Finset.mem_Ico.mp hq

/-- Total principal derivative, absolute units. -/
def main (j : Fin 3) : R.Op :=
  ∑ q ∈ d.slots, (d.length q)⁻¹ • ((d.p.D q j).comp (d.p.proj q))

lemma main_apply (j a) :
    d.main j a = ∑ q ∈ d.slots, (d.length q)⁻¹ • d.p.D q j (d.p.proj q a) := by
  simp only [main, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

/-- A scalar operator commuting with angular derivatives and the
coefficient multiplications. -/
structure Preserves (L : R.Op) : Prop where
  da i a : L (R.d i a) = R.d i (L a)
  k i j a : L (d.k i j * a) = d.k i j * L a
  z j a : L (d.ζ j * a) = d.ζ j * L a

namespace Preserves

variable {d} {L : R.Op} (h : d.Preserves L)
include h

lemma xi (q j a) : L (d.p.ξ q j * a) = d.p.ξ q j * L a := by
  change L ((if q = d.b then _ else (0 : Vec R.A)) j * a) =
    (if q = d.b then _ else (0 : Vec R.A)) j * L a
  split
  · rw [Pi.smul_apply, smul_mul_assoc, map_smul, h.z, smul_mul_assoc]
  · simp

lemma full (j a) : L (d.D j a) = d.D j (L a) := by
  simp only [D_apply, map_add, map_sum, map_smul, h.da, h.k, h.z]

lemma localD (q j a) : L (d.p.D q j a) = d.p.D q j (L a) := by
  have k i j a : L (d.p.k i j * a) = d.p.k i j * L a := h.k ..
  simp only [Packet.D_apply, map_add, map_sum, map_smul, h.da, k, h.xi]

lemma proj (q a) : d.p.proj q (L a) = L (d.p.proj q a) :=
  R.part_comm _ _ _ (fun i _ => h.da i) a

lemma main (j a) : L (d.main j a) = d.main j (L a) := by
  simp only [main_apply, map_sum, map_smul, h.proj, h.localD]

end Preserves

namespace Ready

variable {d} (h : d.Ready)
include h

lemma da (i) : d.Preserves (R.d i) := by
  have mul {b} (hb : R.free 0 b) (a) : R.d i (b * a) = b * R.d i a := by
    rw [R.d_mul, hb.d_eq_zero (Nat.zero_le _), zero_mul, zero_add]
  exact ⟨R.d_comm i, fun s j => mul ((h.waves s).1.free j),
    fun j => mul (h.carrier.1.free j)⟩

omit h in
lemma mult {b} (hb : R.free 0 b) : d.Preserves (LinearMap.mulLeft 𝓒 b) := by
  refine ⟨fun i a => ?_, fun _ _ _ => mul_left_comm .., fun _ _ => mul_left_comm ..⟩
  rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
    R.d_mul, hb.d_eq_zero (Nat.zero_le _), zero_mul, zero_add]

-- Use a double-commutant argument to show each derivative preserves
-- the ingredients of both; in particular the two triples commute.
lemma double (L : R.Op) (hc : ∀ M, d.Preserves M → ∀ a, M (L a) = L (M a)) :
    d.Preserves L := by
  have m {b} (hb : R.free 0 b) (a) : L (b * a) = b * L a := (hc _ (mult hb) a).symm
  exact ⟨fun i a => (hc _ (h.da i) a).symm,
    fun i j => m ((h.waves i).1.free j), fun j => m (h.carrier.1.free j)⟩

lemma full_preserves (j) : d.Preserves (d.D j) :=
  h.double _ (fun _ hM => hM.full _)

lemma main_preserves (j) : d.Preserves (d.main j) :=
  h.double _ (fun _ hM => hM.main _)

omit h in
lemma diagonal {q} (hq : q ∈ d.p.slots) {a} (ha : d.p.proj q a = a) (j) :
    d.main j a = (d.length q)⁻¹ • d.p.D q j a := by
  rw [main_apply, Finset.sum_eq_single_of_mem q (Finset.mem_Ico.mpr hq), ha]
  intro q' hq' ne
  rw [← ha, Packet.proj, Packet.proj,
    R.part_part (d.slot hq').1 hq.1, ite_eq_right ne, map_zero, smul_zero]

lemma diagonal_proj {q} (hq : q ∈ d.p.slots) (a j) :
    d.p.proj q (d.main j a) = (d.length q)⁻¹ • d.p.D q j (d.p.proj q a) := by
  rw [(h.main_preserves j).proj, diagonal hq ((h.here hq).proj_proj a)]

lemma eq_iff (a b) :
    a = b ↔ ∀ q ∈ d.p.slots, d.p.proj q a = d.p.proj q b := by
  refine ⟨by rintro rfl; simp, fun e => ?_⟩
  rw [← R.sum_part h.valid.b_lt a, ← R.sum_part h.valid.b_lt b]
  exact Finset.sum_congr rfl fun q hq => e q (d.slot hq)

/-- Reassembling principal constraints, one global derivative. -/
lemma sol (a) : d.p.Sol a ↔ div d.main a = 0 := by
  rw [h.eq_iff, Packet.Sol]
  refine forall₂_congr fun q hq => ?_
  simp only [div_apply, map_zero, map_sum, vec_apply, h.diagonal_proj hq, ← Finset.smul_sum]
  rw [smul_eq_zero_iff_right (inv_ne_zero (h.length hq))]

lemma grad (b) : d.p.Grad b ↔ ClosedFor d.main b := by
  rw [Packet.Grad, ClosedFor]
  simp only [h.eq_iff (d.main _ _) _]
  constructor
  · intro g i j q hq
    rw [h.diagonal_proj hq, h.diagonal_proj hq]
    congr 1
    exact g q hq i j
  · intro g q hq i j
    have e := g i j q hq
    rw [h.diagonal_proj hq, h.diagonal_proj hq] at e
    exact smul_right_injective _ (inv_ne_zero (h.length hq)) e

end Ready
end Chart

/-! ## Discrepancy of derivatives -/

namespace Chart.Ready

variable {d : Chart R} (h : d.Ready) {q : ℕ}
include h

omit h in
-- On detail q, only the slower frequencies are lost. The carrier term is
-- lost only above the leaf; angular derivatives from higher slots vanish.
private lemma delta_eq (hq : q ∈ d.p.slots) {a} (ha : d.p.proj q a = a) (j) :
    d.D j a - d.main j a =
      (cI • (d.ζ j * a) - (d.length q)⁻¹ • cI • (d.p.ξ q j * a)) +
      ∑ i ∈ (Finset.univ.filter (1 ≤ R.lev ·)).filter (R.lev · ≠ q),
        (d.length (R.lev i))⁻¹ • (d.k i j * R.d i a) := by
  have eq : ((Finset.univ.filter (1 ≤ R.lev ·)).filter (R.lev · = q)) = R.slot q := by
    ext i
    simpa using fun (hi : R.lev i = q) => hi ▸ d.leaf.trans hq.1
  have e : ∑ i ∈ R.slot q, (d.length (R.lev i))⁻¹ • (d.k i j * R.d i a) =
      (d.length q)⁻¹ • ∑ i ∈ R.slot q, d.p.k i j * R.d i a := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [R.mem_slot.mp hi]
  rw [D_apply, diagonal hq ha, Packet.D_apply, smul_add,
    ← Finset.sum_filter_add_sum_filter_not _ (R.lev · = q), eq, e]
  abel

/-- Missed frequency is cheap on each detail, measured against
the detail frequency charge. -/
lemma delta (hq : q ∈ d.p.slots) {a} (ha : d.p.proj q a = a)
    {x A} (hb : R.At x a A) (j) :
    R.At x (d.D j a - d.main j a) (d.freq q / d.E ^ 23 * A) := by
  rw [delta_eq hq ha]
  have hn : 0 ≤ d.freq q / d.E ^ 23 * A := by
    trop [hb.nonneg, h.basic, h.low (h.active hq)]
  apply At.add
  · rcases (h.active hq).1.eq_or_lt with eq | gt
    · subst q
      rw [leaf_shift, Pi.smul_apply, smul_mul_assoc,
        smul_comm _ cI, inv_smul_smul₀ (h.length hq), sub_self]
      exact .zero hn
    rw [fast_shift d gt, Pi.zero_apply, zero_mul, smul_zero, smul_zero, sub_zero]
    refine (((At.viaV h.carrier.2 j).mul hb).smul cI).mono ?_
    rw [Route.freq, ite_eq_right gt.ne']
    trop [hb.nonneg, h.basic, Route.fast ⟨gt, (h.active hq).2⟩]
  refine At.sum hn fun i hi => ?_
  rcases Finset.mem_filter.mp hi with ⟨hi, ne⟩
  rcases lt_or_gt_of_ne ne with lt | gt
  · have hr : R.lev i ∈ d.real :=
      ⟨lt_of_le_of_ne (Finset.mem_filter.mp hi).2 (h.dummy i).symm,
        (R.lt i).trans_eq h.end_eq⟩
    refine (((At.viaV (h.waves i).2 j).mul (R.at_d hb i)).smul _).mono ?_
    rw [norm_inv, Route.length_norm, ← Route.ω]
    trop [hb.nonneg, h.room, R.one_le_rate (R.lev i),
      ((h.width _).1.le.trans (h.width (R.lev i)).2).trans h.cost,
      h.ω_pos (q := R.lev i) ⟨(Finset.mem_filter.mp hi).2, hr.2⟩,
      h.slower (h.active hq) hr lt]
  · rw [← ha, (R.free_part _ _ _).d_eq_zero gt, mul_zero, smul_zero]
    exact .zero hn

end Chart.Ready

/-! ## Repairing the derivative constraints

There are two derivatives at play:

* `Chart.D` oscillatory derivative, against all angles (excluding
  level 0) plus carrier;
* `Chart.main` principal packet derivative, diagonal on detail
  levels: drops interference from slower slots, and from the
  packet shift on fast slots.

Here we collect the homotopies of the latter into a single triple of
operators `H`, contracting against `main`. Then

* `H` pays an inverse frequency (detail charge, always ≥
  carrier charge, hence the latter estimate for total H)
* `(D-main)H` gains an inverse separation factor
* `H` commutes with either derivative

We also have pointwise estimates: an amplitude at a point of the
workspace, uniform in all angles, suffices there.

Thus we can cheaply correct from `main` constraints to true
constraints or conversely. Use in two opposite ways:

* RX ("constructive"): principal solution → true
  div-curl solution by `blow` and `draw`,
  at derivative D + slow derivatives.
* RR ("coercive"): given approximate constraint solution →
  exact principal constraint solution.
-/
namespace Chart

variable (d : Chart R)

/-- Local homotopy in slot units; only used on d.p.slots. -/
def potential (q : ℕ) : Vec R.Op :=
  Classical.epsilon (d.p.Homotopy q)

/-- Corresponding homotopy in absolute units. -/
def part (q : ℕ) : Vec R.Op := d.length q • d.potential q

/-- Total packet homotopy. -/
def H : Vec R.Op := fun j => ∑ q ∈ d.slots, d.part q j

lemma part_apply (q j a) : d.part q j a = d.length q • d.potential q j a := rfl

lemma H_apply (j a) : d.H j a = ∑ q ∈ d.slots, d.part q j a :=
  LinearMap.sum_apply ..

/-- Solenoidal part via skew potential. -/
def blow (L : Vec R.Op) : Vec R.A →ₗ[𝓒] Vec R.A where
  toFun a i := ∑ j, (L j (d.H j (a i)) - L j (d.H i (a j)))
  map_add' := by
    intro a b
    funext i
    simp only [Pi.add_apply, map_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by abel
  map_smul' := by
    intro c a
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Finset.smul_sum, smul_sub]

lemma blow_apply (L a i) :
    d.blow L a i = ∑ j, (L j (d.H j (a i)) - L j (d.H i (a j))) := rfl

/-- Closed part via scalar potential. -/
def draw (L : Vec R.Op) : Vec R.A →ₗ[𝓒] Vec R.A :=
  (grad L).comp (div d.H)

lemma draw_apply (L b i) : d.draw L b i = ∑ j, L i (d.H j (b j)) :=
  map_sum (L i) (fun j => d.H j (b j)) Finset.univ

lemma div_blow (L) (c : ∀ i j a, L i (L j a) = L j (L i a)) (a) :
    div L (d.blow L a) = 0 := by
  simp only [div_apply, blow_apply, map_sum, map_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => c ..

lemma closed_draw (L) (c : ∀ i j a, L i (L j a) = L j (L i a)) (b) :
    ClosedFor L (d.draw L b) :=
  fun i j => c i j _

namespace Ready

variable {d} (h : d.Ready) {q : ℕ}
include h

lemma local_potential (hq : q ∈ d.p.slots) : d.p.Homotopy q (d.potential q) :=
  Classical.epsilon_spec (Packet.Here.homotopy ⟨h.valid, hq⟩)

lemma detail (hq : q ∈ d.p.slots) (j a) : d.p.proj q (d.part q j a) = d.part q j a := by
  rw [part_apply, map_smul, (h.local_potential hq).after]

lemma H_part (hq : q ∈ d.p.slots) (j a) : d.part q j (d.p.proj q a) = d.part q j a := by
  rw [part_apply, part_apply, (h.local_potential hq).before]

lemma commute {L : R.Op} (hL : d.Preserves L) (j a) : L (d.H j a) = d.H j (L a) := by
  rw [H_apply, H_apply, map_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [part_apply, part_apply, map_smul,
    (h.local_potential (d.slot hq)).natural L (hL.proj _) (fun i a => (hL.localD q i a).symm)]

lemma commute_full (i j a) : d.D i (d.H j a) = d.H j (d.D i a) :=
  h.commute (h.full_preserves i) j a

lemma commute_main (i j a) : d.main i (d.H j a) = d.H j (d.main i a) :=
  h.commute (h.main_preserves i) j a

/-- The packet homotopy identity. -/
lemma contraction (a) : ∑ j, d.main j (d.H j a) = a := by
  simp only [H_apply, map_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl ?_).trans (R.sum_part h.valid.b_lt a)
  intro q hq
  have hq := d.slot hq
  refine (Finset.sum_congr rfl ?_).trans ((h.local_potential hq).contraction a)
  intro j _
  rw [diagonal hq (h.detail hq ..), part_apply, map_smul,
    inv_smul_smul₀ (h.length hq)]

lemma blow_id (a i) :
    d.blow d.main a i = a i - d.H i (div d.main a) := by
  rw [blow_apply, Finset.sum_sub_distrib, h.contraction, div_apply, map_sum]
  simp only [h.commute_main]

lemma blow_sol {a} (ha : d.p.Sol a) : d.blow d.main a = a := by
  funext i
  rw [h.blow_id, (h.sol a).mp ha, map_zero, sub_zero]

/-- Projection formula: remove a homotopy applied to curl. -/
lemma draw_id (b i) :
    d.draw d.main b i = b i - ∑ j, d.H j (d.main j (b i) - d.main i (b j)) := by
  simp only [draw_apply, map_sub, ← h.commute_main, Finset.sum_sub_distrib, h.contraction]
  exact (sub_sub_cancel ..).symm

lemma draw_grad {b} (hb : d.p.Grad b) : d.draw d.main b = b := by
  have g := (h.grad b).mp hb
  funext i
  rw [h.draw_id, Finset.sum_eq_zero, sub_zero]
  intro j _
  rw [g j i, sub_self, map_zero]

lemma part_bound (hq : q ∈ d.p.slots) {x a B} (ha : R.At x a B) (j) :
    R.At x (d.part q j a) (d.E ^ 2 / d.freq q * B) := by
  rw [part_apply]
  refine (((h.local_potential hq).bound j ha).smul _).mono ?_
  change ‖d.length q‖ *
    (d.C ^ 10000 * B / (d.freq q * ‖d.ℓ q‖ / d.E)) ≤ _
  rw [← Route.length_norm]
  have : d.C ^ 10000 ≤ d.E :=
    le_trans (pow_le_pow_right₀ h.price.le (by decide : 10000 ≤ 1000000000)) h.fee
  trop [this, h.basic, h.low (h.active hq), h.price,
    norm_pos_iff.mpr (h.length hq), ha.nonneg]

lemma each {x a B} (ha : R.At x a B) (j) :
    R.At x (d.H j a) (d.E ^ 2 / d.ν * B) := by
  rw [H_apply]
  apply At.sum (by trop [h.basic, ha.nonneg])
  intro q hq
  exact (h.part_bound (d.slot hq) ha j).mono
    (by trop [h.basic, h.low (h.active (d.slot hq)), ha.nonneg])

lemma delta_H {x a B} (ha : R.At x a B) (i j) :
    R.At x (d.D i (d.H j a) - d.main i (d.H j a)) (B / d.E ^ 21) := by
  simp only [H_apply, map_sum, ← Finset.sum_sub_distrib]
  apply At.sum (by trop [h.basic, ha.nonneg])
  intro q hq
  have hq := d.slot hq
  refine (h.delta hq (h.detail hq j a) (h.part_bound hq ha j) i).mono ?_
  trop [h.basic, h.low (h.active hq), ha.nonneg]

lemma H_delta {x a B} (ha : R.At x a B) (i j) :
    R.At x (d.H j (d.D i a) - d.H j (d.main i a)) (B / d.E ^ 21) := by
  rw [← h.commute_full, ← h.commute_main]
  exact h.delta_H ha i j

end Ready
end Chart
end PressureFeedback.Vertical.Wrapper

end

end OAI.MathematicalPhysics.NavierStokes
