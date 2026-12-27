module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Packets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Rest.Shade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Touch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap

/-!
# Tape rectangles in dual form

The rectangles used in the triangles; crossings on every sub-interval.
We work in the dual *lattice* of the specialization space (no duality
functor needed). Also the polygon estimate specialized here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open H SharedCat Film

namespace Rest
open _root_.CategoryTheory CategoryTheory Real Set OrderDual

variable {A : Arith} {T : Tape A}
variable {σ : Shift A} {D w : ℝ} {p : Nat.Primes} {F : Level}
variable {I J : Stripe F} {H a b η l t : ℝ}

section
open H.Depth
variable {d e : Depth A} {X : A.C}

lemma pull_down_red (h : e ≤ d) (X : A.C) : (e.down (d.red X)).pull (d.π X) = e.down X := by
  rw [← push_down_of_epi e (d.π X), Subobject.pull_push, kernel_π]
  exact sup_eq_right.mpr (down_mono h _)

/-- Condition on a suffix (=after projection to a shorter reduction). -/
lemma spec_suffix (h : e ≤ d) (S : Cut X) :
    d.spec S ⊔ e.down (d.red X) = (e.spec S).pull (proj h X) := by
  apply Subobject.pull_injective (d.π X)
  rw [Subobject.pull_sup, pull_down_red h, ← Subobject.pull_comp, π_proj]
  simp only [spec, Subobject.pull_push, kernel_π]
  rw [sup_comm (d.down X), sup_assoc, sup_eq_right.mpr (down_mono h _), sup_comm]

/-- Transfer an inclusion of specializations to a sub-interval. -/
lemma spec_prefix_le [Bundle X] (h : e ≤ d) (f : Depth A) {S T : Cut X}
    (hle : f.spec S ≤ f.spec T) :
    d.spec S ⊓ e.down (d.red X) ≤ d.spec T ⊔ (f+e).down (d.red X) := by
  rw [spec, ← Subobject.push_inf_pull, pull_down_red h, inf_comm,
      ← onSub_of_saturated _ _ (saturated_sat _),
      spec, ← push_down_of_epi _ (d.π X), ← Subobject.push_sup]
  apply Subobject.push_mono
  refine (e.onSub_mono ((spec_le_iff _).mp hle)).trans ?_
  rw [onSub_sup, add_down]
  exact sup_le_sup (onSub_le ..) le_rfl
end

section
variable (T σ D w)

abbrev Box := (Subobject ((σ D).red (T.obj w)))ᵒᵈ

attribute [scoped instance] H.torsion_complete

scoped instance [ChainComplete A] (U : A.C) [Torsion U] :
    CompleteLattice (Subobject U) :=
  LengthLattice.completeLattice

def P (d : ℝ) : Box T σ D w :=
  toDual ((σ d).down _)

def X (I : Stripe F) (x : ℝ) : Box T σ D w :=
  toDual ((σ D).spec (T.K w I x))

def digit (p : Nat.Primes) (x : ℝ) :=
  (x * logPeriod p) • Pole.atBase (.finite p)

def Y (p : Nat.Primes) (x : ℝ) : Box T σ D w :=
  toDual ((σ D).spec (T.cut w (digit p x)))

structure Active [Shifts A] (_T : Tape A) (σ : Shift A) (D w : ℝ) (p : Nat.Primes)
    (F : Level) (H : ℝ) : Prop where
  time : 0 ≤ D
  at_p : ∀ d, σ d ≤ A.shiftP p d
  unram : F.Unram p
  height : 0 ≤ H
  fit : H * logPeriod p ≤ w

lemma Pm : Monotone (P T σ D w) :=
  fun _ _ h => Depth.down_mono (σ.monotone h) _

lemma P_zero : P T σ D w 0 = ⊥ := by simp [P]

lemma P_full : P T σ D w D = ⊤ :=
  congrArg toDual ((σ D).kills_iff_down.mp ((σ D).kills_red _))

end

lemma digit_nonneg (p) {x} (h : 0 ≤ x) : 0 ≤ digit p x :=
  smul_nonneg (mul_nonneg h (logPeriod_pos p).le) (Pole.atBase_nonneg _)

lemma digit_mono (p) : Monotone (digit p) :=
  fun _ _ h => smul_le_smul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (logPeriod_pos p).le) (Pole.atBase_nonneg _)

lemma width_digit (p x) : (digit p x).width = x * logPeriod p := by
  rw [digit,Pole.width_smul,Pole.width_atBase,mul_one]

-- Crossings, via transfer to any subinterval
private lemma tile [T.Base] {S R : Cut (T.obj w)} {d e : ℝ} (hd : 0 ≤ d) (hde : d ≤ e)
    (he : e ≤ D) (h : (σ (e-d)).spec R ≤ (σ (e-d)).spec S) :
    toDual ((σ D).spec S) ⊓ P T σ D w e ≤
      toDual ((σ D).spec R) ⊔ P T σ D w d := by
  have k := spec_prefix_le (σ.monotone (hde.trans he)) _ h
  rw [← σ.map_add (sub_nonneg.mpr hde) hd, sub_add_cancel] at k
  exact k

lemma X_mono [T.Base] (h : I ≤ J) (ha : 0 ≤ a) (hb : a ≤ b) :
    X T σ D w I a ≤ X T σ D w J b :=
  (σ D).spec_mono (T.K_rat _ w (ha.trans hb)) (T.K_rat _ w ha) (T.K_anti w h ha hb)

lemma X_prefix {d} (h : σ d ≤ σ D) :
    X T σ D w I a ⊓ P T σ D w d =
      toDual (((σ d).spec (T.K w I a)).pull (Depth.proj h _)) :=
  congrArg toDual (spec_suffix h _)

namespace Active
variable [Shifts A]
variable (h : Active T σ D w p F H)
include h

lemma fits (ha : a ≤ H) : a * logPeriod p ≤ w :=
  (mul_le_mul_of_nonneg_right ha (logPeriod_pos p).le).trans h.fit

lemma bound : H ∈ Icc 0 H := ⟨h.height,le_rfl⟩

lemma larger {w' : ℝ} (hw : w ≤ w') : Active T σ D w' p F H :=
  { h with fit := h.fit.trans hw }

variable [T.Good] [ChainComplete A]

lemma cross_jump {v : FPlace F} (hp : v.p = p)
    (hv : ∀ d, σ d ≤ A.shiftAt F (.finite v) d) {i : ℤ}
    (hJ : I.shift (F.jump v i) = J)
    (hη : η ≤ min (exp I.x) (exp J.x) * logPeriod p) :
    Cross D (P T σ D w) (X T σ D w I) (X T σ D w J) H η := by
  subst p J
  intro d e hd hde he x y hx hxy hy tim
  apply tile hd hde.le he
  apply T.K_cross I h.unram i hx hxy (h.fits hy)
  exact (hv _).trans (Shift.monotone _
    (tim.trans (mul_le_mul_of_nonneg_right hη (sub_nonneg.mpr hxy))))

lemma cross_digit (hη : η ≤ exp I.x * logPeriod p) :
    Cross D (P T σ D w) (X T σ D w I) (Y T σ D w p) H η := by
  intro d e hd hde he x y hx hxy hy tim
  apply tile hd hde.le he
  apply T.K_digit I p hx (h.fits hy)
  refine (h.at_p _).trans (Shift.monotone _
    ((tim.trans (mul_le_mul_of_nonneg_right hη (sub_nonneg.mpr hxy))).trans_eq ?_))
  ring

lemma grid (I : Stripe F) : Grid D (P T σ D w) (X T σ D w I) H (σ.weight * I.κ) := by
  refine ⟨h.time,P_zero ..,P_full ..,(Pm ..).monotoneOn _,
    fun _ hx _ _ => X_mono le_rfl hx.1,
    mul_nonneg σ.weight_pos.le I.κ_pos.le, ?_⟩
  intro x hx d hd
  rw [X_prefix (σ.monotone hd.2), size_toDual, ← colen_eq, colen_pull,
    T.K_spec_colen_of_active _ _ hx.1 (h.fits hx.2), σ.cost_apply hd.1]
  ring

lemma digits : Grid D (P T σ D w) (Y T σ D w p) H (σ.weight * logPeriod p) := by
  refine ⟨h.time,P_zero ..,P_full ..,(Pm ..).monotoneOn _,
    fun _ hx _ _ hxy => T.spec_cut_antitone _ _ (digit_nonneg p hx.1) (digit_mono p hxy),
    mul_nonneg σ.weight_pos.le (logPeriod_pos p).le, ?_⟩
  intro x hx d hd
  change size (toDual ((σ D).spec (T.cut w (digit p x)) ⊔ (σ d).down _)) = _
  rw [spec_suffix (σ.monotone hd.2), size_toDual, ← colen_eq, colen_pull,
    T.colen_spec_cut _ (digit_nonneg p hx.1)
      ((width_digit ..).trans_le (h.fits hx.2)), width_digit, σ.cost_apply hd.1]
  ring

end Active

section
variable [Shifts A] [ChainComplete A] (T) [T.Good]

theorem deficit_many (v : FPlace F)
    (hu : F.Unram v.p) (U : Stripe F)
    {ι : Type} (s : Finset ι) (k : ι → ℤ) (hk : ∀ i ∈ s, k i ≤ 0)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (w) (hw : (∑ i ∈ s, a i) * logPeriod v.p ≤ w) (D) :
    let η i := Real.exp U.x * (F.jump v (k i)).R * logPeriod v.p
    let d := A.shiftAt F (.finite v) D
    let X i := d.spec (T.K w (U.shift (F.jump v (k i))) (a i))
    ∑ i ∈ s, η i * a i ≤ D →
      F.mass (.finite v) * U.κ *
        (∑ i ∈ s, ∑ j ∈ s, if k i < k j then η i * a i * a j else 0) ≤
        (∑ i ∈ s, colen (X i)) - colen (s.inf X) := by
  intro r d Z hD
  let J i := U.shift (F.jump v (k i))
  let σ := A.shiftAt F (.finite v)
  have hp := logPeriod_pos v.p
  have rr (i) : r i = exp (J i).x * logPeriod v.p := by
    unfold J; rw [Stripe.shift_x, exp_add]; rfl
  have hr (i) : 0 < r i := (rr i).symm ▸ mul_pos (exp_pos _) hp
  have cmp (i j) : r i < r j ↔ k i < k j := by
    rw [rr,rr,mul_lt_mul_iff_left₀ hp, exp_lt_exp]
    simp [J,mul_lt_mul_iff_left₀ hp]
  have h : Active T σ D w v.p F (∑ i ∈ s, a i) :=
    ⟨le_trans (Finset.sum_nonneg (fun i hi => mul_nonneg (hr i).le (ha i hi))) hD,
      A.shiftAt_le_shiftP F v,hu,Finset.sum_nonneg ha,hw⟩
  have q := deficit (A := fun i => X T σ D w (J i)) (fun i _ => hr i) ha le_rfl hD
    (h.grid U)
    (fun i _ => by
      have g := h.grid (J i)
      rwa [show (J i).κ = U.κ from U.shift_κ _] at g)
    (fun i hi => by
      apply h.cross_jump rfl (fun _ => le_rfl) (i := -k i) (by simp [J])
      rw [rr,min_eq_left (exp_le_exp.mpr (by
        unfold J; rw [Stripe.shift_x,Level.jump_t]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
          (by exact_mod_cast hk i hi) hp.le)))])
  simp only [cmp,show σ.weight = _ from A.weight_shiftAt ..] at q
  apply q.trans_eq
  change (∑ i ∈ s, size (toDual (Z i))) - size (toDual (s.inf Z)) = _
  simp only [size_toDual,colen_eq]

end

/-! ## Radial image -/

/-- Dual image for the p-operator decreasing width from u to w. -/
def φ (p : Nat.Primes) (w : ℝ) {u : ℝ} (Z : Box T σ D u) : Box T σ D w :=
  toDual ((ofDual Z).pull ((σ D).redMap (T.radix p w u)))

variable {u s : ℝ}

lemma φ_gc : GaloisConnection (φ (T := T) (σ := σ) (D := D) (u := u) p w)
    (fun Z => toDual ((ofDual Z).push ((σ D).redMap (T.radix p w u)))) :=
  fun _ _ => Subobject.push_le_iff_le_pull.symm

lemma φ_mono : Monotone (φ (T := T) (σ := σ) (D := D) (u := u) p w) :=
  φ_gc.monotone_l

lemma φ_loss_mono (p) (w) {Z Z' : Box T σ D u} (h : Z ≤ Z') :
    size Z - size (φ p w Z) ≤ size Z' - size (φ p w Z') := by
  have he : dist (φ p w Z') (φ p w Z) ≤ dist Z' Z := Torsion.dist_pull_le ..
  rw [dist_eq_size_sub (φ_mono h), dist_eq_size_sub h] at he
  linarith only [he]

lemma φ_pref (d) :
    φ p w (P T σ D u d) ≤ P T σ D w d := by
  change (σ d).down _ ≤ ((σ d).down _).pull _
  rw [← Depth.redMap_pull_kernel]
  exact le_trans (by rw [Subobject.pull_bot,Depth.kernel_π]) (Subobject.pull_mono _ bot_le)

variable [T.Base]

lemma φ_packet (h : w ≤ u) (ha : 0 ≤ a) :
    φ p w (X T σ D u I a) ≤ X T σ D w I a :=
  (φ_gc _ _).mpr (((σ D).spec_push_le (T.K_rat I w ha) _).trans
    ((σ D).spec_mono ((T.K_rat I w ha).push _) (T.K_rat I u ha)
      (T.push_radix_cut_le p h (I.pole_nonneg ha))))

lemma φ_digit (h : w ≤ u) (he : u - w = s * logPeriod p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ s + b) :
    φ p w (Y T σ D u p a) ≤ Y T σ D w p b := by
  apply (φ_gc _ _).mpr
  refine ((σ D).spec_push_le (T.rational_cut w (digit_nonneg p hb)) _).trans ?_
  rw [T.push_radix_cut p h (digit_nonneg p hb)]
  apply T.spec_cut_antitone _ _ (digit_nonneg p ha)
  rw [he,digit,digit,← add_smul,← add_mul]
  exact digit_mono p hab

end Rest
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
