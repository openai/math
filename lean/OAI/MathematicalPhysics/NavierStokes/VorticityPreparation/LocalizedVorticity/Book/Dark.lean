module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Book.Renew

/-!
# Dark steps and routes

A low dark step is a Links tile followed by a reset on its buffer.
This defines an **exactly linear** program at the scalar cuts.

For a single step, moreover the matrix is sparse (matching bus
wiring); its coefficients are relatively accurate where nonzero
and exactly zero elsewhere, by linearity **bus by bus**.

These are our joins and our copies. We can reliably propagate
relative errors through positive routes; divisions only by known
nominal coefficients. At the end of the file:

* `Weaves`: a matrix program with individual gains.
* `Copies`: special case for copying.
* Synthesis from `Links`: `Links.Loaded.issue` and
  `Links.Driven.weaves`.
* Synthesis from positive routes: `Travel.issue`.
-/

open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Book
open Set SDK
open scoped Finance Fees

variable {ι κ σ : Type}

/-! ## Linear algebra at cuts -/

/-- Real coordinate units, e.g. input rows of an identity routing. -/
def basis (i j : ι) : ℝ := by
  classical exact if i = j then 1 else 0

theorem basis_symm (i j : ι) : basis i j = basis j i := by
  by_cases h : i = j
  · rw [h]
  simp [basis, h, Ne.symm h]

@[simp] theorem basis_self (i : ι) : basis i i = 1 := by simp [basis]

def unit (i j : ι) : ℂ := basis i j

theorem unit_null {i j : ι} (h : i ≠ j) : unit i j = 0 := by simp [unit, basis, h]

@[simp] theorem unit_self (i : ι) : unit i i = 1 := by simp [unit]

theorem unit_volume (i : ι) : Volume 1 (unit i) := by
  classical intro j; simp only [unit, basis]; split <;> simp

theorem unit_test {m} (i : ι) : Tests m (fun _ => unit i) := fun _ => Test.real _

theorem by_basis [Fintype ι] {F : (ι → ℂ) → κ → ℂ} (h : IsLinearMap ℂ F)
    (v) (j) : F v j = ∑ i, F (unit i) j * v i := by
  have hv : ∑ i, v i • unit i = v := by
    classical
    funext i
    simp [Finset.sum_apply, unit, basis, apply_ite Complex.ofReal]
  let f := h.mk' _
  change f v j = ∑ i, f (unit i) j * v i
  conv_lhs => rw [← hv, map_sum]
  simp [Finset.sum_apply, mul_comm]

theorem test_basis [Fintype ι] {m : Mode} {F : ℂ → (ι → ℂ) → κ → ℂ}
    (h : ∀ z ∈ disk, IsLinearMap ℂ (F z))
    (hb : ∀ i, Tests m (fun z => F z (unit i)))
    {v} (hv : Tests m v) :
    Tests m (fun z => F z (v z)) :=
  fun j => (Test.sum Finset.univ (fun i _ => (hb i j).mul (hv i))).congr
    (fun z hz => by_basis (h z hz) _ _)

/-- Auxiliary dark step: fixed tip; signals-in to signals-out for each
choice of environment and profiles. -/
structure Dark (ι κ : Type) extends Tip κ where
  response : Env → (ι → VF) → (ι → ℂ) → κ → ℂ

/-- Dark linear program with the stated activation budget. -/
structure LinearSound (c : Caps) (E : ℝ) (x : ι → R3) (y : κ → R3)
    (A p q : ℝ) (U : Dark ι κ) : Prop extends Polished c E U.toTip where
  linear {e f} : Initialized c E U.score e f → IsLinearMap ℂ (U.response e f)
  tests {m e f v} : Testing c E U.score m e f → Tests m v →
    Tests m (fun z => U.response (e z) (f z) (v z))
  shadow {e f v} : Initialized c E U.score e f → Volume A v →
    Models c E U.score x y e f (U.profile e) v (U.response e f v) 0 p q

def Relative (δ a : ℝ) (x : ℂ) := ‖x - a‖ ≤ δ * |a|

/-- Column-wise relative accuracy for a target matrix with real coefficients
(can be signed). -/
def Accurate (c : Caps) (E δ : ℝ) (M : κ → ι → ℝ)
    (U : Dark ι κ) :=
  ∀ {e f}, Initialized c E U.score e f →
    ∀ j i, Relative δ (M j i) (U.response e f (unit i) j)

def Dark.seq (U : Dark ι κ) (V : Dark κ σ) : Dark ι σ where
  toTip := V.toTip.pre U.score
  response e f v := V.response e (U.profile e) (U.response e f v)

variable {c : Caps} {E : ℝ} {x : ι → R3} {y : κ → R3} {z : σ → R3}

section
variable {S T : MotionSchedule} {μ : Type} {e : Env} {f : ι → VF} {g : κ → VF} {p : μ → VF}

/-- Concatenation in darkness (including between tiles not at
a scalar cut). -/
theorem seq_dark [c.Funds]
    {A : Board ι} {B : Board κ} {C : Board μ} {a b d l}
    (h : Shadow c S A B e f g 0 a b)
    (k : Shadow c T B C e g p 0 d l) (hs : S.b = T.a) :
    Shadow c (S.seq T) A C e f p 0 (a * d) (b * l) :=
  (h.seq k hs).congr (fun _ _ => by rw [splice]; split <;> rfl)

end

namespace LinearSound
variable [c.Funds] {A B p q r s : ℝ} {U : Dark ι κ}

theorem mono (h : LinearSound c E x y A p q U)
    (hb : B ≤ A) (hp : p ≤ r) (hq : q ≤ s) :
    LinearSound c E x y B r s U :=
  { h with shadow he hv := (h.shadow he (hv.mono hb)).mono hp hq }

theorem seq (h : LinearSound c E x y A p q U)
    {V : Dark κ σ} (k : LinearSound c E y z B r s V)
    (le : Consecutive U.score V.score)
    (hb : ∀ {e f v}, Initialized c E U.score e f →
      Volume A v → Volume B (U.response e f v)) :
    LinearSound c E x z A (p * r) (q * s) (U.seq V) where
  toPolished := k.toPolished.pre le
  linear he :=
    let a := h.linear (he.left le)
    let b := k.linear (he.right le h.toPolished)
    ⟨fun _ _ => by simp only [Dark.seq, a.map_add, b.map_add],
      fun _ _ => by simp only [Dark.seq, a.map_smul, b.map_smul]⟩
  tests he hv := k.tests (he.right le h.toPolished) (h.tests (he.left le) hv)
  shadow he hv := seq_dark (h.shadow (he.left le) hv)
    (k.shadow (he.right le h.toPolished) (hb (he.left le) hv)) le.eq

end LinearSound

namespace Relative
variable {δ δ' a : ℝ} {x : ℂ}

theorem mono (h : Relative δ a x) (le : δ ≤ δ') : Relative δ' a x :=
  h.trans (mul_le_mul_of_nonneg_right le (abs_nonneg _))

theorem zero_iff : Relative δ 0 x ↔ x = 0 := by simp [Relative]

theorem norm (h : Relative δ a x) (le : δ ≤ 1) : ‖x‖ ≤ 2 * |a| := by
  have := h.mono le
  rw [Relative, one_mul] at this
  exact (norm_le_norm_sub_add ..).trans ((add_le_add_left this ‖(a : ℂ)‖).trans (by
    rw [Complex.norm_real, Real.norm_eq_abs, two_mul]))

end Relative

/-! ## Links with resets as sparse matrix programs -/

namespace Links

def matrix (L : Links ι κ σ) (j : κ) (i : ι) : ℝ := by
  classical
  exact if L.src i = L.dst j then L.weight i else 0

variable {L : Links ι κ σ} {i : ι} {j : κ}

theorem linked (h : L.src i = L.dst j) : L.matrix j i = L.weight i := ite_eq_left h
theorem unlinked (h : L.src i ≠ L.dst j) : L.matrix j i = 0 := ite_eq_right h

variable [Fintype ι]

theorem act_unit (L : Links ι κ σ) (i j) : L.act (unit i) j = L.matrix j i := by
  classical
  simp [act, matrix, unit, basis, apply_ite Complex.ofReal]

theorem valid_sum (ok : L.Valid) {A : ℝ} {f : ι → ℂ} (hA : 0 ≤ A)
    (hf : ∀ i, L.src i = L.dst j → ‖f i‖ ≤ A) :
    ‖∑ i ∈ fiber L.src (L.dst j), f i‖ ≤ 2 * A := by
  refine (norm_sum_le_of_le _ (fun i hi => hf i (mem_fiber.mp hi))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ok.card _) hA

theorem act_bound (ok : L.Valid) {A : ℝ} {v : ι → ℂ} (hA : 0 ≤ A) (hv : Volume A v) :
    Volume (2 * (2 * A)) (L.act v) := by
  intro j
  refine valid_sum ok (by positivity) ?_
  intro i _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (ok.setting i).2 (hv i) (norm_nonneg _) (by norm_num)

/-- Dark stencil program. -/
structure Driven (L : Links ι κ σ) (c : Caps) (E : ℝ)
    (x : ι → R3) (y : κ → R3) (U : Dark ι κ) : Prop
    extends LinearSound c E x y (Low.cap c) (Low.price c) (Low.cost c) U where
  valid : L.Valid
  accurate : Accurate c E (Low.err E / 2) L.matrix U

namespace Driven

variable {U : Dark ι κ} (h : L.Driven c E x y U) {e f}
variable (he : Initialized c E U.score e f)
include h he

theorem weight (hw : L.src i = L.dst j) :
    Relative (Low.err E / 2) (L.weight i) (U.response e f (unit i) j) :=
  linked hw ▸ h.accurate he j i

theorem apply (v : ι → ℂ) (j) :
    U.response e f v j =
      ∑ i ∈ fiber L.src (L.dst j), U.response e f (unit i) j * v i := by
  rw [by_basis (h.linear he) v]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro i _ hi
  have w := h.accurate he j i
  rw [unlinked (mt mem_fiber.mpr hi), Relative.zero_iff] at w
  rw [w, zero_mul]

theorem bound [c.Funds] (ha : c.Allows E) {A} (hA : 0 ≤ A) {v} (hv : Volume A v) :
    Volume (8 * A) (U.response e f v) := by
  intro j
  rw [h.apply he, show 8 * A = 2 * ((2 * 2) * A) by ring]
  refine valid_sum h.valid (by positivity) (fun i hi => ?_)
  rw [norm_mul]
  refine mul_le_mul ?_ (hv i) (norm_nonneg _) (by norm_num)
  exact ((h.weight he hi).norm (by pay [ha])).trans
    (mul_le_mul_of_nonneg_left (h.valid.setting i).2 (by norm_num))

end Driven

def drive (L : Links ι κ σ) (c : Caps) (E : ℝ) (x : ι → R3)
    (y : κ → R3) (S : MotionSchedule) (R : Reset κ) :
    Dark ι κ where
  toTip := R.toTip.pre S
  response e f v j := R.read e j ((L.tile c E x y S).dark c e (encode f v) j)

/-! ### Calibrating the dark passages -/

variable [money : License c] [Fintype κ] [Fintype σ] {S : MotionSchedule} {e : Env}

namespace Runs
variable (h : L.Runs c E x y S)
include h

local notation "T" => L.tile c E x y S

theorem play {f} (he : c.Spring ∅ E S.I e) (hf : Fueled c E f) {α}
    (hm : ∀ i, ‖α i‖ ≤ wick c) :
    (T).Safe c e f α ∧ ∀ j,
      Low.Target c E ((T).out c e f α j)
        (L.act (fun i => c.reg.read (f i)) j) := by
  obtain ⟨hfired, hn⟩ := h.played he hf hm
  have hs := hf.safe h.allows hf.has he hm (hfired.light h.allows)
  have hb := act_bound h.toValid (by pay [h.allows]) (hf.read h.allows)
  exact ⟨hs, fun j =>
    Low.target h.allows ((money.kit.receipt h.ready hs).has j)
      (hn j) ((hb j).trans (by pay [h.allows]))⟩

theorem listen {f} (he : Initialized c E S e f) {v} (hv : Volume 5 v) :
    (T).Safe c e (encode f v) 0 ∧ ∀ j,
      Low.Target c E ((T).dark c e (encode f v) j) (L.act v j) := by
  rw [← Tile.out_dark]
  simpa only [encode_read he.profiles] using h.play (he.mild.spring h.allows)
    (encode_fueled h.allows he.profiles hv)
    (α := 0) (fun _ => by rw [Pi.zero_apply, norm_zero]; pay)

variable [KernelTheory] [Chamber.ViscousTheory]
variable {f : ι → VF}

theorem passenger (he : Initialized c E S e f) : (T).Passenger c e 0 :=
  have hb : Volume 5 (0 : ι → ℂ) := fun i => by rw [Pi.zero_apply, norm_zero]; norm_num
  have hs := (h.listen he hb).1
  hs.fired.dark h.ready hs.calm

theorem packet (he : Initialized c E S e f) (v) (j) :
    IsPacket (bufferRad c E) ((T).dark c e (encode f v) j) :=
  (h.passenger he).has (encode_isPacket he.profiles) j

theorem shadow (he : Initialized c E S e f) {v} (hv : Volume (Low.cap c) v) :
    Shadow c S (c.cut E x) (buffer c E y) e (encode f v)
      ((T).dark c e (encode f v)) 0 (c.u 900) (c.u 35000) := by
  refine h.ready.dark_shadow money.kit.toKiln he.mild.toRegular
    (encode_isPacket he.profiles) (fun i =>
      (encode_sup h.allows he.profiles i).mono (by finance [hv i])) ?_
  intro _ _ _ hw hf hb hs
  obtain ⟨safe, goal⟩ := h.play (he.mild.spring_nudge h.allows hw le_rfl)
    ⟨hf, fun i => (hb i).mono (by pay [h.allows])⟩ (fun _ => hs)
  exact ⟨⟨safe, fun j => (goal j).budget h.allows⟩, fun _ => trivial⟩

theorem budget (he : Initialized c E S e f) {v} (hv : Volume (Low.cap c) v) (j) :
    SupLe ((T).dark c e (encode f v) j) (c.u 500) := by
  let z := (c.u 400 : ℂ)
  have hz : ‖z‖ = c.u 400 := Complex.norm_of_nonneg (by pay)
  have hz' : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ (by finance : 0 < c.u 400))
  have hv' : Volume 5 (z⁻¹ • v) := fun i => by
    rw [Pi.smul_apply, norm_smul, norm_inv, hz]
    pay [hv i]
  have ht := ((h.listen he hv').2 j).sup.smul z
  have hp := (h.passenger he).smul (encode_isPacket (u := z⁻¹ • v) he.profiles) z
  rw [← encode_smul, smul_inv_smul₀ hz'] at hp
  rw [Tile.dark, hp, Pi.smul_apply]
  rw [Tile.dark] at ht
  exact ht.mono (by rw [hz]; finance [h.allows])

variable {R : Reset κ}
variable (r : Low.Restores c E y R) (le : Consecutive S R.score)
include r le

local notation "U" => L.drive c E x y S R

theorem linear (he : Initialized c E (S.seq R.score) e f) :
    IsLinearMap ℂ ((U).response e f) := by
  have hl := he.left le
  have hw := he.mild.mono le.right_subset
  have hp := h.passenger hl
  have valid (v) : (T).A.Has (encode f v) := encode_isPacket hl.profiles
  constructor
  · intro v w
    funext j
    simp only [drive, Tile.dark, Pi.add_apply, encode_add, hp.add (valid v) (valid w)]
    exact r.add hw (h.packet hl v j) (h.packet hl w j) j
  · intro a v
    funext j
    simp only [drive, Tile.dark, Pi.smul_apply, encode_smul, hp.smul (valid v)]
    exact r.smul hw (h.packet hl v j) j a

theorem tests {m w g v}
    (ht : Testing c E (S.seq R.score) m w g) (hv : Tests m v) :
    Tests m (fun z => (U).response (w z) (g z) (v z)) := by
  refine test_basis (F := fun z => (U).response (w z) (g z))
    (fun z hz => h.linear r le (ht.point z hz)) ?_ hv
  intro i j
  have hl := ht.left le
  have hr := ht.mono le.right_subset
  have op z hz := h.listen (hl.point z hz) ((unit_volume i).mono (by norm_num))
  refine r.test_read hr.env ?_ hr.mild
    (fun z hz => ((op z hz).2 j).packet) (fun z hz => ((op z hz).2 j).sup) j
  simp_rw [← Tile.out_dark]
  exact (money.kit.tests h.ready hl.env (encode_test hl.profile (unit_test i))
    (fun _ => Test.zero) (fun z hz => (op z hz).1)).2 j

/-- No spurious coefficients: a column off-bus is exactly zero.
On-bus we calibrate with the unit input at just one column. -/
theorem accurate :
    Accurate c E (Low.err E / 2) L.matrix (U) := by
  intro e f he j i
  have hl := he.left le
  have hr := he.mild.mono le.right_subset
  by_cases hw : L.src i = L.dst j
  · have ht := (h.listen hl ((unit_volume i).mono (by norm_num))).2 j
    rw [act_unit] at ht
    exact (ht.accuracy h.allows r hr j).trans (by
      rw [linked hw]
      pay [h.allows, (h.setting i).1])
  · have ht : (T).dark c e (encode f (unit i)) j = 0 :=
      (h.passenger hl).bus_zero (fun i' heq => by
        rw [encode, unit_null (by rintro rfl; exact hw heq), zero_smul])
    rw [unlinked hw, Relative.zero_iff]
    simp only [drive, ht]
    simpa using r.smul hr (IsPacket.zero _) j 0

theorem driven : L.Driven c E x y (U) where
  valid := h.toValid
  toPolished := r.toPolished.pre le
  linear := h.linear r le
  tests := h.tests r le
  accurate := h.accurate r le
  shadow {e f v} he hv := by
    have hl := he.left le
    have s := r.shadow (he.mild.mono le.right_subset) (h.packet hl v) (h.budget hl hv)
    exact (seq_dark (h.shadow hl hv) s le.eq).mono (by finance) (by finance)

end Runs

theorem Loaded.issue [KernelTheory] [Chamber.ViscousTheory]
    {l : Reel} {D : Bay} (hL : L.Loaded (D.base c l E) x y)
    (s : Cranes c l) (hd : D.valid c l E)
    {a b} (ht : Steps (Low.tick c) 1 a b) :
    ∃ U, L.Driven c E (D.abs x) (D.abs y) U ∧ Paid c (D.Area l) a b U.score := by
  obtain ⟨t, R, ht, _, r, hq⟩ := Low.appoint s hd ⟨_, hL.outlet, rfl⟩ ht
  obtain ⟨S, hp, run⟩ := supply s hd hL ht
  exact ⟨_, run.driven r (hp.consecutive hq), hp.seq hq⟩

end Links
end VorticityPreparation.LocalizedVorticity.Book

/-!
## Dark routing

Solve linear routings of our size with **relative accuracy**
for each coefficient. We charge net gain errors by the length of
the route, using positivity so the charge survives every fan-in,
regardless of very low-weight paths. This also takes care of
completely unlit paths: coefficients in missing pieces of the
matrix vanish identically.

-/

namespace VorticityPreparation.LocalizedVorticity.Book
open Set SDK
open scoped Finance Fees

namespace Relative

variable {δ η a b : ℝ} {x y : ℂ}

/-- On one more edge with half-step uncertainty η/2, lose η. -/
theorem step (h : Relative (η / 2) a x) (k : Relative δ b y)
    (hd : δ ≤ 1) (he : 0 ≤ η) :
    Relative (δ + η) (a * b) (x * y) := by
  calc
    ‖x * y - ↑(a * b)‖ = ‖a * (y - b) + (x - a) * y‖ := by rw [Complex.ofReal_mul]; congr 1; ring
    _ ≤ ‖a * (y - b)‖ + ‖(x - a) * y‖ := norm_add_le ..
    _ ≤ |a| * (δ * |b|) + η / 2 * |a| * (2 * |b|) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left k (abs_nonneg _))
        (mul_le_mul h (k.norm hd) (norm_nonneg _) (by positivity))
    _ = _ := by rw [abs_mul]; ring

theorem sum {ι : Type} {a : ι → ℝ} {x : ι → ℂ} {s : Finset ι}
    (ha : ∀ i ∈ s, 0 ≤ a i) (h : ∀ i ∈ s, Relative δ (a i) (x i)) :
    Relative δ (∑ i ∈ s, a i) (∑ i ∈ s, x i) := by
  rw [Relative, abs_of_nonneg (Finset.sum_nonneg ha),
    Finset.mul_sum, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
  exact norm_sum_le_of_le _ fun i hi => by
    simpa [abs_of_nonneg (ha i hi)] using (show ‖x i - a i‖ ≤ _ from h i hi)

end Relative

variable {I ι κ σ : Type} {c : Caps} {E : ℝ}
variable {x : ι → R3} {y : κ → R3}

/-- Propagate relative accuracy along a route for any particular column. -/
def Tracks (c : Caps) (E η : ℝ) (v : ι → I → ℝ) (w : κ → I → ℝ)
    (U : Dark ι κ) : Prop :=
  ∀ {e f}, Initialized c E U.score e f →
    ∀ {δ}, δ + η ≤ 1 → ∀ (r : I) (a : ι → ℂ), (∀ i, Relative δ (v i r) (a i)) →
    ∀ j, Relative (δ + η) (w j r) (U.response e f a j)

variable {U : Dark ι κ} {v : ι → I → ℝ} {w : κ → I → ℝ} {η : ℝ}

theorem Tracks.seq (h : Tracks c E η v w U) {u : σ → I → ℝ} {η' : ℝ} {V : Dark κ σ}
    (k : Tracks c E η' w u V) (hn : 0 ≤ η')
    (le : Consecutive U.score V.score) (profile : Polished c E U.toTip) :
    Tracks c E (η + η') v u (U.seq V) := by
  intro e f he δ hd r a ha
  rw [← add_assoc] at hd ⊢
  exact k (he.right le profile) hd _ _
    (h (he.left le) ((le_add_of_nonneg_right hn).trans hd) _ _ ha)

theorem Tracks.accurate {w : κ → ι → ℝ} (h : Tracks c E η basis w U) (hη : η ≤ 1) :
    Accurate c E η w U := by
  intro e f he j i
  rw [← zero_add η]
  exact h he (by simpa) i _ (fun j => by simp [Relative, unit, basis_symm i j]) j

variable {L : Links ι κ σ}

theorem Links.Pushes.result [Fintype ι] (p : L.Pushes v w) (hv : 0 ≤ v) : 0 ≤ w := by
  intro j r
  change 0 ≤ w j r
  rw [p.target]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (p.pos i).le (hv i r))

theorem Links.Driven.tracks [c.Funds] [Fintype ι] (ha : c.Allows E)
    (h : L.Driven c E x y U) (p : L.Pushes v w) (hv : 0 ≤ v) :
    Tracks c E (Low.err E) v w U := by
  intro e f he δ hd r a hx j
  have herr : 0 ≤ Low.err E := by pay [ha]
  have hδ := (le_add_of_nonneg_right herr).trans hd
  rw [p.target, h.apply he]
  exact Relative.sum (fun i _ => mul_nonneg (p.pos i).le (hv i r))
    (fun i hi => (h.weight he (mem_fiber.mp hi)).step (hx i) hδ herr)

namespace Travel

variable [License c] [KernelTheory] [Chamber.ViscousTheory]
variable {l : Reel} {D : Bay} (s : Cranes c l) (hd : D.valid c l E)
variable [Fintype ι] [Fintype κ] {n : ℕ} {a b A : ℝ}
include s hd

omit [License c] [KernelTheory] [Chamber.ViscousTheory] s hd in
private theorem inlet (ha : 0 ≤ A) (hb : 8 ^ n * A ≤ Low.cap c) : A ≤ Low.cap c :=
  (le_mul_of_one_le_left ha (one_le_pow₀ (by norm_num))).trans hb

theorem solve (h : Travel (D.base c l E) n x y v w) (hv : 0 ≤ v)
    (ht : Steps (Low.tick c) n a b) (ha : 0 ≤ A) (hb : 8 ^ n * A ≤ Low.cap c) :
    ∃ U, LinearSound c E (D.abs x) (D.abs y) A (Low.price c ^ n) (Low.cost c ^ n) U ∧
      Tracks c E (n * Low.err E) v w U ∧
      Paid c (D.Area l) a b U.score := by
  induction h generalizing a A with
  | last edge =>
    obtain ⟨_, _, _, low, p⟩ := edge
    obtain ⟨U, g, hp⟩ := low.issue s hd ht
    rw [pow_one, pow_one, Nat.cast_one, one_mul]
    exact ⟨U, g.toLinearSound.mono (inlet ha hb) le_rfl le_rfl, g.tracks hd.allows p hv, hp⟩
  | @cons _ _ _ _ _ _ _ _ _ _ _ _ n edge _ ih =>
    obtain ⟨_, _, _, low, p⟩ := edge
    rw [Nat.add_comm n] at ht ⊢
    obtain ⟨t, ht, ht'⟩ := ht.split (by pay)
    obtain ⟨U, g, hp⟩ := low.issue s hd ht

    have hs := g.toLinearSound.mono (inlet ha hb) le_rfl le_rfl
    rw [pow_succ, mul_assoc] at hb
    obtain ⟨V, k, t', hq⟩ := ih (p.result hv) ht' (by positivity) hb
    rw [pow_add, pow_one, pow_add, pow_one, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have le := hp.consecutive hq
    exact ⟨_, hs.seq k le (fun he => g.bound he hd.allows ha),
      Tracks.seq (g.tracks hd.allows p hv) t' (by pay [hd.allows]) le g.toPolished,
      hp.seq hq⟩

end Travel

/-! ## Strand gains

Read the columns on our cut in units of their target coefficients.
Worth doing at this point (versus just reading the response): at
subsequent joins, *different* paths with their different gains may
end up in the same matrix coefficient, and there can even be severe
cancellation there. Thus for those joins we keep the individual
gains for the paths. Holomorphy presents no problem: target weights
are fixed real before the score, hence also the tests for zero weights
and all divisions done here are by fixed scalars.
-/
namespace Relative

def gain (a : ℝ) (x : ℂ) : ℂ := if a = 0 then 1 else x / a

variable {δ a : ℝ} {t : ℂ}

theorem shape (h : Relative δ a t) : t = a * gain a t := by
  rw [gain]
  split
  · subst a
    simp [zero_iff.mp h]
  · rename_i ha
    rw [mul_div_cancel₀ t (Complex.ofReal_ne_zero.mpr ha)]

theorem accurate (h : Relative δ a t) (hd : 0 ≤ δ) :
    ‖gain a t - 1‖ ≤ δ := by
  by_cases ha : a = 0
  · simpa [gain, ha]
  have hp := abs_pos.mpr ha
  refine le_of_mul_le_mul_right ?_ hp
  nth_rw 1 [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul]
  rw [sub_mul, mul_comm _ (a : ℂ), ← h.shape, one_mul]
  exact h

theorem test {m f} (h : Test m f) (a : ℝ) : Test m (fun z => gain a (f z)) := by
  by_cases ha : a = 0
  · simpa only [gain, ite_eq_left ha] using (Test.one (m := m))
  · simpa only [gain, ite_eq_right ha] using h.div_real a

end Relative

/-- Gains associated to a wiring. -/
structure Weave (ι κ : Type) extends Tip κ where
  gain : Env → (ι → VF) → κ → ι → ℂ

/-- Application of a matrix with gains, row-by-row. -/
def row [Fintype ι] (r : ι → ℝ) (g v : ι → ℂ) : ℂ :=
  ∑ i, r i * g i * v i

/-- A dark matrix program with explicitly assigned near-unit gains. -/
structure Weaves [Fintype ι] (c : Caps) (E : ℝ)
    (x : ι → R3) (y : κ → R3) (M : κ → ι → ℝ) (W : Weave ι κ) : Prop
    extends Polished c E W.toTip where
  gain {e f} : Initialized c E W.score e f →
    ∀ j i, ‖W.gain e f j i - 1‖ ≤ Mid.err E
  tests {m e f} : Testing c E W.score m e f → ∀ j, Tests m (fun z => W.gain (e z) (f z) j)
  shadow {e f v} : Initialized c E W.score e f → Volume (Mid.cap c) v →
    Models c E W.score x y e f (W.profile e) v (fun j => row (M j) (W.gain e f j) v)
      0 (Mid.price c) (Mid.cost c)

def Dark.weave (U : Dark ι κ) (M : κ → ι → ℝ) : Weave ι κ where
  toTip := U.toTip
  gain e f j i := Relative.gain (M j i) (U.response e f (unit i) j)

section
variable [Fintype ι]

theorem LinearSound.weaves [c.Funds]
    (h : LinearSound c E x y (Mid.cap c) (Mid.price c) (Mid.cost c) U)
    (ha : c.Allows E)
    {M} (hw : Accurate c E η M U) (hη : η ≤ Mid.err E) :
    Weaves c E x y M (U.weave M) where
  toPolished := h.toPolished
  gain he j i := ((hw he j i).mono hη).accurate (by pay [ha])
  tests ht j i := Relative.test (h.tests ht (unit_test i) j) _
  shadow {e f v} he hv := by
    have eq : U.response e f v =
        (fun j => row (M j) ((U.weave M).gain e f j) v) := by
      funext j
      rw [by_basis (h.linear he)]
      exact Finset.sum_congr rfl (fun i _ => congrArg (· * v i) (hw he j i).shape)
    rw [← eq]
    exact h.shadow he hv

theorem Links.Driven.weaves [c.Funds] (h : L.Driven c E x y U) (ha : c.Allows E) :
    Weaves c E x y L.matrix (U.weave L.matrix) :=
  (h.toLinearSound.mono (by finance) (by finance) (by finance)).weaves ha h.accurate
    (by pay [ha])

omit [Fintype ι] in
theorem basis_nonneg : 0 ≤ (basis : ι → ι → ℝ) := by
  intro i j
  change 0 ≤ basis i j
  unfold basis; split <;> norm_num

theorem Travel.issue [Fintype κ]
    [License c] [KernelTheory] [Chamber.ViscousTheory]
    {l : Reel} {D : Bay} (s : Cranes c l) (hd : D.valid c l E) {n M a b}
    (h : Travel (D.base c l E) n x y basis M) (hn : (n : ℝ) ≤ steps c)
    (ht : Steps (Low.tick c) n a b) :
    ∃ W, Weaves c E (D.abs x) (D.abs y) M W ∧ Paid c (D.Area l) a b W.score := by
  have pow (i) : c.u i ^ n ≤ c.u (i + 1) := by
    rw [← Real.rpow_natCast]
    exact c.pow_u_bump i 1 (by push_cast; pay [hn])
  have rise : (8 : ℝ) ^ n ≤ c.u 2 :=
    (pow_le_pow_left₀ (by norm_num) (by finance : (8 : ℝ) ≤ c.u 1) _).trans (pow 1)
  obtain ⟨U, hu, t, hp⟩ := h.solve s hd basis_nonneg ht (A := Mid.cap c)
    (by pay) (by finance [rise])
  have hη : n * Low.err E ≤ Mid.err E := by pay [hd.allows, hn]
  have hk : Accurate c E (n * Low.err E) M U := Tracks.accurate t (hη.trans (by pay [hd.allows]))
  exact ⟨_, (hu.mono le_rfl ((pow 1000).trans (by norm_num; finance))
    ((pow 50000).trans (by norm_num; finance))).weaves hd.allows hk hη, hp⟩

end

section
variable [Fintype ι]

theorem row_basis (i : ι) (g v) : row (basis i) g v = g i * v i := by
  classical
  simp [row, basis, apply_ite Complex.ofReal]

theorem row_add (a b : ι → ℝ) (g v) : row (a + b) g v = row a g v + row b g v := by
  simp [row, add_mul, Finset.sum_add_distrib]

theorem row_smul (t : ℝ) (a : ι → ℝ) (g v) : row (t • a) g v = t * row a g v := by
  simp [row, mul_assoc, Finset.mul_sum]

theorem row_sum (s : Finset I) (a : I → ι → ℝ) (g v) :
    row (∑ i ∈ s, a i) g v = ∑ i ∈ s, row (a i) g v := by
  unfold row
  rw [Finset.sum_comm]
  simp [Finset.sum_apply, Finset.sum_mul]

end

/-! ## The special case of wiring by copying -/

def pull (p : κ → ι) (g : κ → ℂ) (v : ι → ℂ) (j : κ) :=
  g j * v (p j)

def Weave.copy (W : Weave ι κ) (p : κ → ι) : Keeper ι κ :=
  ⟨W.toTip, fun e f j => W.gain e f j (p j)⟩

theorem Weaves.copies [Fintype ι] {W : Weave ι κ} {p : κ → ι}
    (h : Weaves c E x y (basis ∘ p) W) : Copies c E x y p (W.copy p) where
  toPolished := h.toPolished
  gain he hf j := h.gain ⟨he, hf⟩ j _
  test_gain te tf he hf j := h.tests ⟨te, tf, fun z hz => ⟨he z hz, hf z hz⟩⟩ j _
  shadow he hf hv := by
    have hs := h.shadow ⟨he, hf⟩ hv
    simp only [Function.comp_apply, row_basis] at hs
    exact hs

theorem Copies.tests {p : κ → ι} {D : Keeper ι κ} (h : Copies c E x y p D) {m e f}
    (t : Testing c E D.score m e f) : Tests m (fun z => D.gain (e z) (f z)) :=
  h.test_gain t.env t.profile t.mild (fun z hz => (t.point z hz).profiles)

variable [c.Funds]

theorem mid_bound (ha : c.Allows E) {z : ℂ} (hz : ‖z - 1‖ ≤ Mid.err E) : ‖z‖ ≤ 2 :=
  (norm_le_norm_sub_add z 1).trans
    ((add_le_add (hz.trans (by pay [ha] : Mid.err E ≤ 1)) norm_one.le).trans (by norm_num))

theorem mid_err (ha : c.Allows E) : Mid.err E ≤ ε E := by
  unfold ε
  pay [ha]

namespace Copies
variable {p : κ → ι} {D : Keeper ι κ}

theorem bound (h : Copies c E x y p D) (ha : c.Allows E)
    {e f} (he : Initialized c E D.score e f) : Volume 2 (D.gain e f) :=
  fun _ => mid_bound ha (h.gain he.mild he.profiles _)

theorem volume (h : Copies c E x y p D) (ha : c.Allows E)
    {e f} (he : Initialized c E D.score e f) {A v} (hv : Volume A v) :
    Volume (2 * A) (pull p (D.gain e f) v) := by
  intro j
  rw [pull, norm_mul]
  exact mul_le_mul (h.bound ha he j) (hv _) (norm_nonneg _) (by norm_num)

end Copies
end VorticityPreparation.LocalizedVorticity.Book

end

end OAI.MathematicalPhysics.NavierStokes
