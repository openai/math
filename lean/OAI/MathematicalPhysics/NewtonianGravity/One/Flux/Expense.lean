module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Probes
public import OAI.MathematicalPhysics.NewtonianGravity.JacobiDefs
import OAI.MathematicalPhysics.NewtonianGravity.One.Angle
import OAI.MathematicalPhysics.NewtonianGravity.JacobiBasic
import OAI.MathematicalPhysics.NewtonianGravity.One.UTrop
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Flux.Shear

open Ul
open scoped Gauge RealInnerProductSpace FastEntropy

variable [World] {d : ℕ} {g : Gauge (Ul ℝ)} {ε : Ul ℝ}

@[ultra] def J (x y z v p q : Ul (V d)) :=
  uwedge x v + uwedge y p + uwedge z q

@[ultra] def K (v p q : Ul (V d)) := un v ^ 2 + un p ^ 2 + un q ^ 2

@[ultra] def shift (x y z v p : Ul (V d)) :=
  (un z ^ 2)⁻¹ • uspin (uwedge x v + uwedge y p) z

/-- Sheared q. -/
@[ultra] def q' (x y z v p q : Ul (V d)) := q + shift x y z v p

/-! ## Identities -/

section

variable {x y z v p q v₂ p₂ q₂ : Ul (V d)} {a : Axis d}

theorem moment (Ω : Ul (Biv d)) (hz : uspin Ω z = 0) :
    inn (uspin Ω x) (v - v₂) + inn (uspin Ω y) (p - p₂) =
      inn Ω (J x y z v p q - J x y z v₂ p₂ q₂) := by
  transfer [hz]
  intro h
  simp only [inner_sub_right, inner_add_right, ← inner_spin_left, h, inner_zero_left, add_zero]
  rw [add_sub_add_comm]

theorem orth (x y z v p q : Ul (V d)) : inn z (q' x y z v p q) = inn z q := by
  transfer
  rw [inner_add_right, real_inner_smul_right, inner_self_spin, mul_zero, add_zero]

theorem shear_tang (x y v p q : Ul (V d)) (hz : 0 < un z) (ha : a.Along z) :
    a.tang (q' x y z v p q) =
      a.tang ((un z ^ 2)⁻¹ • uspin (J x y z v p q) z) := by
  have az : a.tang z = 0 := by rw [← ha.eq, a.tang_smul, a.tang_dir, smul_zero]
  have e : (un z ^ 2)⁻¹ • uspin (J x y z v p q) z =
      q' x y z v p q - (inn q z / un z ^ 2) • z := by
    transfer [hz]
    intro h
    rw [map_add spin, add_apply, spin_wedge, real_inner_self_eq_norm_sq]
    vector [h]
  rw [e, a.tang_sub, a.tang_smul, az, smul_zero, sub_zero]

/-- Given sheared q and p, q itself depends affinely on v. -/
theorem affine {v₃ q₃ : Ul (V d)} {u : Ul ℝ}
    (hv : v₂ - v = u • (v₃ - v))
    (he : q' x y z v₂ p q₂ = q' x y z v p q)
    (hf : q' x y z v₃ p q₃ = q' x y z v p q) :
    q₂ - q = u • (q₃ - q) := by
  rw [sub_eq_iff_eq_add.mp hv] at he
  transfer [he, hf]
  intro e f
  vector [e, f]

/-- Strong convexity of energy, even counting just v. -/
theorem chordK {v₃ q₃ : Ul (V d)} {u : Ul ℝ}
    (hu : u ∈ Set.Icc (0 : Ul ℝ) 1)
    (hv : v₂ - v = u • (v₃ - v)) (hq : q₂ - q = u • (q₃ - q))
    (h₂ : K v₂ p q₂ - K v p q ≼⟦g⟧ ε)
    (h₃ : K v₃ p q₃ - K v p q ≼⟦g⟧ ε) :
    u * (1 - u) * un (v₃ - v) ^ 2 ≼⟦g⟧ ε := by
  have e :
      u * (1 - u) * un (v₃ - v) ^ 2 + u * (1 - u) * un (q₃ - q) ^ 2 =
      u * (K v₃ p q₃ - K v p q) - (K v₂ p q₂ - K v p q) := by
    rw [sub_eq_iff_eq_add.mp hv, sub_eq_iff_eq_add.mp hq]
    transfer
    simp only [← real_inner_self_eq_norm_sq]
    vector
  utrop [hu.1, hu.2, e, h₂, h₃]

end

variable {α : Type*} {s : Set α}
variable {v p q : α → Ul (V d)} {T P Q : Ul ℝ}

/-! ## Costing v and p with chord hypothesis -/

theorem vp {b c : Ul (V d)} (hd : d = 2 ∨ d = 3) (hc : un c ^ (d - 2) ≠ 0)
    (hv : ∀ i ∈ s, un (v i) ≼⟦g⟧ T)
    (hp : ∀ i ∈ s, un (p i) ≼⟦g⟧ P)
    (h : ∀ i ∈ s, ∀ j ∈ s,
      inn b (v i - v j) + inn c (p i - p j) ≼⟦g⟧ ε)
    (chord : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, p j = p i → p k = p i →
      ∀ u ∈ Set.Icc (0 : Ul ℝ) 1,
      v j - v i = u • (v k - v i) → u * (1 - u) * un (v k - v i) ^ 2 ≼⟦g⟧ ε) :
    Code g s (fun i => pair (v i) (p i))
      (fun _ => T ^ (d - 2) * (P ^ 2 * (ε / un c) ^ (d - 2) * ε)) := by
  rcases hd with rfl | rfl
  · simp only [Nat.sub_self, pow_zero, one_mul, mul_one]
    apply Code.swap
    refine (Code.vnorm hp).prod (σ := fun _ => ε) ?_
    intro l _
    refine Code.chord rfl fun i hi j hj k hk => ?_
    exact chord i hi.1 j hj.1 k hk.1 (hj.2.trans hi.2.symm) (hk.2.trans hi.2.symm)
  simp only [show 3 - 2 = 1 from rfl, pow_one] at hc ⊢
  obtain ⟨a, ha⟩ := Axis.exists_along (by decide) b
  apply Code.change (a.change.on_fst)
  simp only [fst_pair, snd_pair]
  apply Code.unassoc
  have long : Code g s (fun i => a.long (v i)) (fun _ => T) :=
    Code.real fun i hi => by utrop [hv i hi]
  refine long.prod (σ := fun _ => P ^ 2 * (ε / un c) * ε) ?_
  intro l _
  apply Code.swap
  have ne : c ≠ 0 := mt un_eq_zero.mpr hc
  refine (Code.inner (r := P) (ε := ε) ne ?_ ?_).prod (σ := fun _ => ε) ?_
  · exact fun i hi j hj => by utrop [hp i hi.1, hp j hj.1]
  · intro i hi j hj
    have e := h i hi.1 j hj.1
    rwa [ha.inn_eq, a.long_sub, hi.2, hj.2, sub_self, mul_zero, zero_add] at e
  intro m _
  refine Code.chord rfl fun i hi j hj k hk u hu e => ?_
  have e' : v j - v i = u • (v k - v i) := by
    apply a.injective
    · rw [a.long_sub, a.long_smul, a.long_sub, hi.1.2, hj.1.2, hk.1.2, sub_self, mul_zero]
    · rwa [a.tang_sub, a.tang_smul, a.tang_sub]
  rw [← a.tang_sub]
  change u * (1 - u) * un (a.tang (v k - v i)) ^ 2 ≼⟦g⟧ ε
  utrop [chord i hi.1.1 j hj.1.1 k hk.1.1
    (hj.2.trans hi.2.symm) (hk.2.trans hi.2.symm) u hu e']

/-! ## All velocities -/

/-- Energy and angular constraints on a pair of points. -/
def Near (g : Gauge (Ul ℝ)) (ε : Ul ℝ) (x y z v p q w r s : Ul (V d)) : Prop :=
  un (J x y z v p q - J x y z w r s) ≼⟦g⟧ ε ∧
  K v p q - K w r s ≼⟦g⟧ ε

section

variable {x y z : Ul (V d)}

theorem shift_borel (x y z : Ul (V d)) :
    Cloud.Borel (fun a : Ul (V d × V d) => shift x y z a.fst a.snd) := by
  transfer
  rw [Cloud.mapB_iff]
  refine ⟨trivial, Continuous.measurable ?_⟩
  fun_prop

theorem code_q' (hz : 0 < un z)
    (hq : ∀ i ∈ s, un (q i) ≼⟦g⟧ Q)
    (h : ∀ i ∈ s, ∀ j ∈ s, Near g ε x y z (v i) (p i) (q i) (v j) (p j) (q j)) :
    Code g s (fun i => q' x y z (v i) (p i) (q i)) (fun _ => Q * (ε / un z) ^ (d - 1)) := by
  obtain ⟨a, ha⟩ := Axis.exists_along_of_ne (un_pos_iff.mp hz)
  refine Code.axis a ((Code.real ?_).prod_of (Code.vdiam ?_))
  · intro i hi
    have e := orth x y z (v i) (p i) (q i)
    rw [ha.inn_eq] at e
    utrop [e, hz, hq i hi]
  · intro i hi j hj
    have e (k l) : uspin k z - uspin l z = uspin (k - l) z := by transfer; vector
    rw [shear_tang _ _ _ _ _ hz ha, shear_tang _ _ _ _ _ hz ha, ← a.tang_sub, ← smul_sub, e]
    utrop [hz, (h i hi j hj).1]

theorem velocities (hd : d = 2 ∨ d = 3) (hz : 0 < un z)
    {Ω : Ul (Biv d)} (hΩ : un Ω ≼⟦g⟧ 1) (ann : uspin Ω z = 0)
    (lev : un (uspin Ω y) ^ (d - 2) ≠ 0)
    (hv : ∀ i ∈ s, un (v i) ≼⟦g⟧ T)
    (hp : ∀ i ∈ s, un (p i) ≼⟦g⟧ P)
    (hq : ∀ i ∈ s, un (q i) ≼⟦g⟧ Q)
    (h : ∀ i ∈ s, ∀ j ∈ s, Near g ε x y z (v i) (p i) (q i) (v j) (p j) (q j)) :
    Code g s (fun i => pair (pair (v i) (p i)) (q i))
      (fun _ => (Q * (ε / un z) ^ (d - 1)) *
        (T ^ (d - 2) * (P ^ 2 * (ε / un (uspin Ω y)) ^ (d - 2) * ε))) := by
  apply Code.change (Change.shear (shift_borel x y z))
  simp only [fst_pair, snd_pair]
  apply Code.swap
  refine (code_q' hz hq h).prod ?_
  intro l _
  refine vp (b := uspin Ω x) hd lev (fun i hi => hv i hi.1) (fun i hi => hp i hi.1) ?_ ?_
  · intro i hi j hj
    rw [moment (q := q i) (q₂ := q j) Ω ann]
    utrop [hΩ, (h i hi.1 j hj.1).1]
  · intro i hi j hj k hk ej ek u hu hv'
    have qj := hj.2.trans hi.2.symm
    have qk := hk.2.trans hi.2.symm
    have hj' := (h j hj.1 i hi.1).2
    have hk' := (h k hk.1 i hi.1).2
    rw [ej] at qj hj'
    rw [ek] at qk hk'
    exact chordK hu hv' (affine hv' qj qk) hj' hk'

end

/-! ## Incorporating position prices -/

variable {y z : α → Ul (V d)} {M N : Ul ℝ}

theorem lever (hd : d = 2 ∨ d = 3) (z : Ul (V d))
    (hy : ∀ i ∈ s, un (y i) ≼⟦g⟧ M) :
    ∃ Ω, un Ω ≼⟦g⟧ 1 ∧ uspin Ω z = 0 ∧
      Code g s y (fun i => M ^ 2 * un (uspin Ω (y i)) ^ (d - 2)) := by
  rcases hd with rfl | rfl
  · refine ⟨0, by utrop, by transfer; vector, ?_⟩
    simp only [Nat.sub_self, pow_zero, mul_one]
    exact Code.vnorm hy
  obtain ⟨Ω, hΩ, h⟩ := exists_omega z rfl
  refine ⟨Ω, by rw [hΩ], h, ?_⟩
  have h := Code.lever (g := g) (r := M) (s := s) (p := y) (.inr rfl) hΩ 0
    (fun i hi j hj => by utrop [hy i hi, hy j hj])
  simpa only [sub_zero, show 3 - 2 = 1 from rfl, pow_one] using h

theorem triple {x : Ul (V d)} (hd : d = 2 ∨ d = 3)
    (hv : ∀ i ∈ s, un (v i) ≼⟦g⟧ T)
    (hp : ∀ i ∈ s, un (p i) ≼⟦g⟧ P)
    (hq : ∀ i ∈ s, un (q i) ≼⟦g⟧ Q)
    (hy : ∀ i ∈ s, un (y i) ≼⟦g⟧ M)
    (hz : ∀ i ∈ s, un (z i) ≼⟦g⟧ N)
    (h : ∀ i ∈ s, ∀ j ∈ s, y i = y j → z i = z j →
      Near g ε x (y i) (z i) (v i) (p i) (q i) (v j) (p j) (q j)) :
    Code g s (fun i => pair (z i) (pair (y i) (pair (pair (v i) (p i)) (q i))))
      (fun _ => ε ^ (1 + bivDim d) * T ^ (d - 2) * (M * P) ^ 2 * (N * Q)) := by
  refine (Code.vradial (by omega) hz).peel fun a _ na => ?_
  have pos : 0 < un (z a) := (un_nonneg _).lt_of_ne' (by
    intro he
    exact na (by rw [he, zero_pow (by omega), mul_zero]))
  obtain ⟨Ω, hΩ, ann, L⟩ := lever hd (z a) hy
  refine (L.subset (fun i hi => hi.1)).peel fun b _ nb => ?_
  have lev : un (uspin Ω (y b)) ^ (d - 2) ≠ 0 := right_ne_zero_of_mul nb
  refine (velocities (x := x) (ε := ε) hd pos hΩ ann lev
    (fun i hi => hv i hi.1.1) (fun i hi => hp i hi.1.1) (fun i hi => hq i hi.1.1) ?_).mono ?_
  · intro i hi j hj
    have k := h i hi.1.1 j hj.1.1 (hi.2.trans hj.2.symm) (hi.1.2.trans hj.1.2.symm)
    rwa [hi.2, hi.1.2] at k
  · intro i hi
    rw [hi.1.2, hi.2]
    have bd : bivDim d = (d - 1) + (d - 2) := by rcases hd with rfl | rfl <;> rfl
    rw [bd, div_pow, div_pow, pow_add, pow_add]
    utrop [na, nb]

end OAI.MathematicalPhysics.NewtonianGravity.One.Flux.Shear

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Flux.Box

open Ul
open scoped Gauge FastEntropy

/-! ## The box

Index modes in a full Jacobi frame as

   0 | middle (k modes) | penultimate, last.

Positions are bounded by sizes `r i`. Speeds are bounded by
sizes `s i`, except making allowance at `Soft` indices: 0
and the first middle index, where we allow an extra factor
`(r 0 / |x 0|)^(1/2)`, x the position variable (if x 0 is zero,
no speed bound at these indices).

The cost monomial looks like `∏ i, (r i * s i)^d`, with
exponents dropped to 2 and 1 for the penultimate and last modes
(angular), and exponent for `s 0` dropped to d−2 (energy).
Indeed, the extra speed factor cancels against the radial rate at
`x 0` instead of contributing to final cost.
-/

public abbrev Slot (k : ℕ) := Fin (k + 3)

variable {k d : ℕ}

@[expose] public def mid (i : Fin k) : Slot k := i.succ.castSucc.castSucc
@[expose] public def pen : Slot k := (Fin.last _).castSucc
@[expose] public def last : Slot k := Fin.last _

public abbrev Soft (i : Slot k) : Prop := i.val < 2 ∧ i.val ≤ k

theorem soft0 : Soft (0 : Slot k) := ⟨Nat.zero_lt_succ _, Nat.zero_le _⟩
theorem hard_pen : ¬Soft (pen : Slot k) := fun h => Nat.not_succ_le_self k h.2
theorem hard_last : ¬Soft (last : Slot k) := fun h => Nat.not_lt_of_ge (Nat.le_add_left ..) h.1

@[ext] public structure Widths (k : ℕ) (𝕜 : Type) where
  r : Slot k → 𝕜
  s : Slot k → 𝕜
  D : 𝕜

variable [World] {ι : Type} [Fintype ι] [DecidableEq ι]

public structure Widths.Pos (w : Widths k (Ul ℝ)) : Prop where
  r i : 0 < w.r i
  s i : 0 < w.s i
  D : 0 < w.D

section

variable (w : Widths k (Ul ℝ))

@[expose] public def Widths.area (i) := w.r i * w.s i

@[expose] public def Widths.rest (d : ℕ) := ∏ i, w.area (mid i) ^ d

@[expose] public def Widths.expense (d : ℕ) :=
  w.r 0 ^ d * w.s 0 ^ (d - 2) * w.rest d * w.area pen ^ 2 * w.area last

end

@[expose, ultra] public def read (m : Mass ι) (a : Mode ι) (u : Ul (Config ι d)) :=
  std (fun y => a.read m y) u

variable (m : Mass ι) (J : Jacobi ι (Slot k))

@[expose, ultra] public def x (i : Slot k) (z : Ul (Phase ι d)) := read m (J.mode i) z.fst
@[expose, ultra] public def v (i : Slot k) (z : Ul (Phase ι d)) := read m (J.mode i) z.snd
@[ultra] def cen (z : Ul (Phase ι d)) := std (fun z => m.com z) z

public structure Fit (g : Gauge (Ul ℝ)) (w : Widths k (Ul ℝ)) (z : Ul (Phase ι d)) : Prop where
  size i : un (x m J i z) ≼⟦g⟧ w.r i
  hard i : ¬Soft i → un (v m J i z) ≼⟦g⟧ w.s i
  soft i : Soft i → un (x m J 0 z) * un (v m J i z) ^ 2 ≼⟦g⟧ w.r 0 * w.s i ^ 2

/-! ## Coordinates -/

@[ultra] def middle (z : Ul (Phase ι d)) : Ul (Modes (Fin k) d) :=
  std (fun z i => J.read m z (mid i)) z

omit [World] in
theorem sum_slots {G : Type} [AddCommMonoid G] (f : Slot k → G) :
    ∑ i, f i = (∑ i, f (mid i)) + (f 0 + f pen + f last) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_succ,
    add_comm (f _), add_assoc, add_assoc, ← add_assoc (f _)]
  rfl

/-- Split and reorder modes in costing order. -/
def layout (d k : ℕ) :
    Modes (Slot k) d ≃ₗ[ℝ] V d × Modes (Fin k) d × V d × V d × (V d × V d) × V d where
  toFun z := ((z (Fin.castSucc (Fin.castSucc 0))).1, fun i => z (mid i),
    (z last).1, (z pen).1, ((z (Fin.castSucc (Fin.castSucc 0))).2, (z pen).2), (z last).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun
    | (x, m, z, y, (v, p), q) => Fin.snoc (Fin.snoc (Fin.cons (x, v) m) (y, p)) (z, q)
  left_inv z := by
    dsimp only
    refine funext (Fin.lastCases ?_ (Fin.lastCases ?_ (Fin.cases ?_ (fun i => ?_)))) <;>
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ, pen, last, mid,
        Prod.mk.eta]
  right_inv := by
    rintro ⟨x, m, z, y, ⟨v, p⟩, q⟩
    simp only [pen, last, mid, Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ]

theorem spin (hm : m.Pos) (z : Ul (Phase ι d)) :
    m.uJ z = uwedge (cen m z).fst (cen m z).snd +
      (std Modes.J (middle m J z) +
        Shear.J (x m J 0 z) (x m J pen z) (x m J last z)
          (v m J 0 z) (v m J pen z) (v m J last z)) := by
  transfer
  rw [J.J_eq hm, Modes.J, sum_slots]
  rfl

theorem energy (hm : m.Pos) (z : Ul (Phase ι d)) :
    m.uH z = (un (cen m z).snd ^ 2 +
      (std (fun u : Modes (Fin k) d => ∑ i, ‖(u i).2‖ ^ 2) (middle m J z) +
        Shear.K (v m J 0 z) (v m J pen z) (v m J last z))) / 2 - std m.U z.fst := by
  transfer
  rw [Mass.H, J.K_eq hm, sum_slots]
  rfl

variable {m J} {g : Gauge (Ul ℝ)} {z z' : Ul (Phase ι d)}

theorem same_pos (hm : m.Pos) (c : cen m z = cen m z') (f : middle m J z = middle m J z')
    (hx : x m J 0 z = x m J 0 z') (hy : x m J pen z = x m J pen z')
    (hz : x m J last z = x m J last z') : z.fst = z'.fst := by
  transfer [c, f, hx, hy, hz]
  rename_i i
  generalize z.rep i = u, z'.rep i = v
  intro c f hx hy hz
  suffices (u.1, v.2) = v by exact (congrArg Prod.fst this :)
  apply (J.coords hm).injective
  refine Prod.ext (Prod.ext (congrArg Prod.fst c :) rfl) (funext ?_)
  refine Fin.lastCases ?_ (Fin.lastCases ?_ (Fin.cases ?_ (fun a => ?_))) <;>
    refine Prod.ext ?_ rfl
  exacts [hz, hy, hx, (congrArg Prod.fst (congrFun f a) :)]

variable {e ε : Ul ℝ} {j : Ul (Biv d)}

theorem near (hm : m.Pos) (h : Slab m e j ε z) (h' : Slab m e j ε z')
    (c : cen m z = cen m z') (f : middle m J z = middle m J z')
    (hx : x m J 0 z = x m J 0 z') (hy : x m J pen z = x m J pen z')
    (hz : x m J last z = x m J last z') :
    Shear.Near g ε (x m J 0 z) (x m J pen z) (x m J last z)
      (v m J 0 z) (v m J pen z) (v m J last z)
      (v m J 0 z') (v m J pen z') (v m J last z') := by
  have hJ : un (m.uJ z - m.uJ z') ≼⟦g⟧ ε := by
    vtrop [h.2.2.2.2, h'.2.2.2.2]
  have hE : (m.uH z - m.uH z') * 2 ≼⟦g⟧ ε := by
    rw [← sub_sub_sub_cancel_right (m.uH z) (m.uH z') e]
    utrop [h.2.2.2.1, h'.2.2.2.1]
  rw [spin m J hm, spin m J hm, c, f, ← hx, ← hy, ← hz,
    add_sub_add_left_eq_sub, add_sub_add_left_eq_sub] at hJ
  rw [energy m J hm, energy m J hm, c, f, same_pos hm c f hx hy hz,
    sub_sub_sub_cancel_right, ← sub_div, div_mul_cancel₀ _ two_ne_zero,
    add_sub_add_left_eq_sub, add_sub_add_left_eq_sub] at hE
  exact ⟨hJ, hE⟩

/-! ## Putting the rates together -/

open Module Cloud
variable {S : Set (Ul (Phase ι d))}

omit [DecidableEq ι] in
theorem code_cen (h : ∀ z ∈ S, Slab m e j ε z) :
    Code g S (cen m) (fun _ => ε ^ (2 * d)) := by
  rw [show 2 * d = finrank ℝ (V d × V d) by
    rw [two_mul, finrank_prod, finrank_euclideanSpace_fin]]
  refine Code.norm fun z hz => ?_
  obtain ⟨-, hx, hv, -⟩ := h z hz
  have eq : cen m z = std (Real.sqrt m.total) •
      pair (m.uc Finset.univ z.fst) (m.uc Finset.univ z.snd) := by transfer; rfl
  rw [eq]
  utrop [hx, hv]

theorem code_pi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α : Type*} {s : Set α} {p : α → Ul (Fin k → E)} {r : Fin k → Ul ℝ}
    (h : ∀ i, Code g s (fun x => (p x).at i) (fun _ => r i)) :
    Code g s p (fun _ => ∏ i, r i) := by
  induction k with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact Code.dim_zero finrank_zero_of_subsingleton
  | succ k ih =>
    let q (x : α) := std (fun (f : Fin (k + 1) → E) (i : Fin k) => f i.succ) (p x)
    have hq : Code g s q (fun _ => ∏ i : Fin k, r i.succ) := by
      refine ih fun i => (h i.succ).congr fun x _ => ?_
      unfold q; transfer; rfl
    rw [Fin.prod_univ_succ]
    refine ((h 0).prod_of hq).via
      (Change.linear (Fin.consLinearEquiv ℝ (fun _ => E)).symm) ?_
    intro x _
    unfold q
    transfer; rfl

variable {w : Widths k (Ul ℝ)} {f : Ul ℝ}

theorem softProd (k : ℕ) (hf : 1 ≼⟦g⟧ f) :
    (∏ i : Fin k, if Soft (mid i) then f else 1) ≼⟦g⟧ f := by
  cases k with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact hf
  | succ k =>
    have h₀ : Soft (mid (0 : Fin (k + 1))) := ⟨by exact Nat.lt_succ_self _, Nat.succ_pos _⟩
    have h (i : Fin k) : ¬Soft (mid i.succ) :=
      fun h => Nat.not_lt_of_ge (Nat.le_add_left 2 i.val) h.1
    rw [Fin.prod_univ_succ]
    simp only [ite_eq_left h₀, ite_eq_right (h _), Finset.prod_const_one, mul_one]
    rfl

theorem code_middle
    (fit : ∀ z ∈ S, Fit m J g w z)
    (hf : 1 ≼⟦g⟧ f)
    (hv : ∀ z ∈ S, ∀ i, Soft i → un (v m J i z) ≼⟦g⟧ w.s i * f) :
    Code g S (middle m J) (fun _ => w.rest d * f ^ d) := by
  let fee i := w.area (mid i) ^ d * (if Soft (mid i) then f ^ d else 1)
  refine (code_pi (r := fee) ?_).mono (fun _ _ => ?_)
  · intro i
    rw [show (fun z => (middle m J z).at i) =
      (fun z : Ul (Phase ι d) => pair (x m J (mid i) z) (v m J (mid i) z)) by
        funext z; transfer; rfl]
    have cx := Code.vnorm fun z hz => (fit z hz).size (mid i)
    unfold fee Widths.area
    rw [mul_pow]
    by_cases h : Soft (mid i)
    · rw [ite_eq_left h, mul_assoc, ← mul_pow]
      exact cx.prod_of (Code.vnorm fun z hz => hv z hz _ h)
    · rw [ite_eq_right h, mul_one]
      exact cx.prod_of (Code.vnorm fun z hz => (fit z hz).hard _ h)
  · unfold fee Widths.rest
    rw [Finset.prod_mul_distrib]
    have hg : 1 ≼⟦g⟧ f ^ d := by simpa only [one_pow] using Cloud.pow_mono hf d
    utrop [softProd k hg]

/-- Ambient cost of the box on a joint slab. -/
theorem code (hd : d = 2 ∨ d = 3) (hm : m.Pos)
    (h0 : 0 < w.r 0)
    (slab : ∀ z ∈ S, Slab m e j ε z)
    (fit : ∀ z ∈ S, Fit m J g w z) :
    Code g S id (fun _ => ε ^ (2 * d + 1 + bivDim d) * w.expense d) := by
  refine Code.via (k := fun z =>
    pair (cen m z) (pair (x m J 0 z) (pair (middle m J z)
    (pair (x m J last z) (pair (x m J pen z)
    (pair (pair (v m J 0 z) (v m J pen z)) (v m J last z))))))) ?_
    (Change.linear ((J.coords hm).toLinearEquiv.trans
      ((LinearEquiv.refl ℝ _).prodCongr (layout d k)))) ?_
  swap
  · intro z _
    transfer; rfl
  -- Pay first for center and first position, then fix these.
  apply Code.assoc
  refine ((code_cen slab).prod_of (Code.vradial (by omega)
    (fun z hz => (fit z hz).size 0))).slice ?_
  intro U hU a ha const nz
  have pos : 0 < un (x m J 0 a) := (un_nonneg _).lt_of_ne' (by
    intro he
    exact nz a ha (by rw [he, zero_pow (by omega), mul_zero, mul_zero]))
  -- Inflation factor on soft indices.
  let f := sqrt (w.r 0 / un (x m J 0 a))
  have big : 1 ≼⟦g⟧ f := by utrop [(fit a (hU ha)).size 0, pos, h0]
  have ex z hz := (pair_inj.mp (const z hz)).2
  have hv (z) (hz : z ∈ U) (i) (hi : Soft i) : un (v m J i z) ≼⟦g⟧ w.s i * f := by
    have h := (fit z (hU hz)).soft i hi
    rw [ex z hz] at h
    utrop [pos, h0, h]
  -- Pay middle modes; conclude by triple charge on each fiber.
  refine ((code_middle (fun z hz => fit z (hU hz)) big hv).prod
    (σ := fun _ => ε ^ (1 + bivDim d) * (w.s 0 * f) ^ (d - 2) * w.area pen ^ 2 * w.area last)
    ?_).mono ?_
  · intro b _
    exact Shear.triple (x := x m J 0 a) hd (fun z hz => hv z hz.1 _ soft0)
      (fun z hz => (fit z (hU hz.1)).hard _ hard_pen)
      (fun z hz => (fit z (hU hz.1)).hard _ hard_last)
      (fun z hz => (fit z (hU hz.1)).size _)
      (fun z hz => (fit z (hU hz.1)).size _)
      (by
        intro z hz z' hz'
        obtain ⟨c, h⟩ := pair_inj.mp ((const z hz.1).trans (const z' hz'.1).symm)
        rw [← ex z hz.1]
        exact near hm (slab z (hU hz.1)) (slab z' (hU hz'.1)) c (hz.2.trans hz'.2.symm) h)
  · intro z hz
    rw [ex z hz, add_assoc, pow_add ε (2 * d), Widths.expense]
    have hn := nz a ha
    rcases hd with rfl | rfl
    · rw [show 2 - 1 = 1 from rfl] at hn ⊢
      rw [Nat.sub_self]
      utrop [pos, h0, hn]
    · rw [show 3 - 1 = 2 from rfl] at hn ⊢
      rw [show 3 - 2 = 1 from rfl]
      utrop [pos, h0, hn]

/-! ## Open probes

A point fitting our bounds, with dummy coordinate ≼D, belongs to
the target at some level h≼1; conversely all points of such a target
fit.
-/

variable (m J)

def score (w : Widths k ℝ) (z : Phase ι d × ℝ) (i : Slot k) : ℝ :=
  |z.2| / w.D +
  ‖(J.mode i).read m z.1.1‖ / w.r i +
  if Soft i then
    ‖(J.mode 0).read m z.1.1‖ * ‖(J.mode i).read m z.1.2‖ ^ 2 / (w.r 0 * w.s i ^ 2)
  else ‖(J.mode i).read m z.1.2‖ / w.s i

public def probe (w : Widths k ℝ) : Probe (Phase ι d × ℝ) where
  hit h := {z | ∀ i, score m J w z i < h}
  mono _ _ le _ hz i := (hz i).trans_le le
  isOpen h := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
    by_cases hi : Soft i
    · simp only [score, ite_eq_left hi]; fun_prop
    · simp only [score, ite_eq_right hi]; fun_prop

@[ultra] def uscore (w : Widths k (Ul ℝ)) (z : Ul (Phase ι d × ℝ)) (i : Slot k) :=
  |z.snd| / w.D +
  un (x m J i z.fst) / w.r i +
  if Soft i then
    un (x m J 0 z.fst) * un (v m J i z.fst) ^ 2 / (w.r 0 * w.s i ^ 2)
  else un (v m J i z.fst) / w.s i

public def Widths.pack (w : Widths k (Ul ℝ)) : Ul (Widths k ℝ) :=
  seq fun l => ⟨fun i => (w.r i).rep l, fun i => (w.s i).rep l, w.D.rep l⟩

public theorem Widths.pack_eq (w : Widths k (Ul ℝ)) (v : Ul (Widths k ℝ))
    (hr : ∀ i, w.r i = (std Widths.r v).at i)
    (hs : ∀ i, w.s i = (std Widths.s v).at i)
    (hd : w.D = std Widths.D v) :
    w.pack = v := by
  unfold pack
  transfer [hr, hs, hd]
  exact fun hr hs hd => Widths.ext (funext hr) (funext hs) hd

@[expose, ultra] public def uprobe (w : Widths k (Ul ℝ)) : Ul (Probe (Phase ι d × ℝ)) :=
  std (probe m J) w.pack

variable {m J} {z : Ul (Phase ι d × ℝ)}

theorem hit {h : Ul ℝ} :
    z ∈ Probe.uhit (uprobe m J w) h ↔ ∀ i, uscore m J w z i < h := by
  unfold uprobe Widths.pack
  transfer
  refine forall_congr' fun i => ?_
  dsimp only [score]
  congr!

theorem witness
    (fit : Fit m J g w z.fst) (ds : z.snd ≼⟦g⟧ w.D) :
    ∃ h, h ≼⟦g⟧ 1 ∧ z ∈ Probe.uhit (uprobe m J w) h := by
  obtain ⟨i, hi⟩ := Finite.exists_max (uscore m J w z)
  refine ⟨_, ?_, hit.mpr fun k => (hi k).trans_lt (lt_add_one _)⟩
  unfold uscore
  split
  · utrop [fit.size i, fit.soft i ‹_›, ds]
  · utrop [fit.size i, fit.hard i ‹_›, ds]

theorem in_box (hw : w.Pos)
    {h : Ul ℝ} (hh : h ≼⟦g⟧ 1) (hz : z ∈ Probe.uhit (uprobe m J w) h) :
    Fit m J g w z.fst ∧ z.snd ≼⟦g⟧ w.D := by
  have bound i : z.snd ≼⟦g⟧ w.D ∧ un (x m J i z.fst) ≼⟦g⟧ w.r i ∧
      (if Soft i then
        un (x m J 0 z.fst) * un (v m J i z.fst) ^ 2 ≼⟦g⟧ w.r 0 * w.s i ^ 2
      else un (v m J i z.fst) ≼⟦g⟧ w.s i) := by
    have hi := hit.mp hz i
    unfold uscore at hi
    by_cases hs : Soft i
    · rw [ite_eq_left hs] at hi ⊢
      utrop [hi, hh, hw.D, hw.r i, hw.r 0, hw.s i]
    · rw [ite_eq_right hs] at hi ⊢
      utrop [hi, hh, hw.D, hw.r i, hw.s i]
  refine ⟨⟨fun i => (bound i).2.1, ?_, ?_⟩, (bound 0).1⟩
  · intro i hi
    simpa only [ite_eq_right hi] using (bound i).2.2
  · intro i hi
    simpa only [ite_eq_left hi] using (bound i).2.2

/-- Fee bound from one paid point. The box expense computed by
`code` must also include the price D for the dummy coordinate. -/
public theorem charge (hd : d = 2 ∨ d = 3) (hm : m.Pos)
    (hw : w.Pos)
    {z : Ul (Phase ι d)} {t B : Ul ℝ}
    (fit : Fit m J g w z) (ds : t ≼⟦g⟧ w.D)
    (paid : Paid m B (uprobe m J w) z t) :
    B ≼⟦g⟧ w.expense d * w.D := by
  obtain ⟨h, hh, hz⟩ :=
    witness (z := pair z t) (m := m) (J := J) (w := w) (g := g)
      (by rwa [fst_pair]) (by rwa [snd_pair])
  obtain ⟨ε, hε, -, C, hi, hC⟩ := paid h hz 1 zero_lt_one
  have good x hx := in_box hw hh (hC x hx).1
  have phase := code (S := fst '' C.set) hd hm (hw.r 0)
    (Set.forall_mem_image.mpr fun x hx => (hC x hx).2)
    (Set.forall_mem_image.mpr fun x hx => (good x hx).1)
  have dummy : Code g C.set snd (fun _ => w.D) := Code.real fun x hx => (good x hx).2
  have enc := (Code.of_cost phase.cost_id).prod_of dummy
  have cost := (enc.congr (f' := id) (fun x _ => pair_fst_snd x)).cost_id C Set.Subset.rfl
  utrop [pow_ne_zero (2 * d + 1 + bivDim d) hε.ne', hi, cost]

omit [World] in
public theorem jacobi_finite : Finite (Jacobi ι (Slot k)) := by
  have : Finite (Mode ι) :=
    Finite.of_injective (fun a => (a.left, a.right)) fun _ _ e =>
      Mode.ext (Prod.mk.inj e).1 (Prod.mk.inj e).2
  exact Finite.of_injective Jacobi.mode fun _ _ => Jacobi.ext

end OAI.MathematicalPhysics.NewtonianGravity.One.Flux.Box
