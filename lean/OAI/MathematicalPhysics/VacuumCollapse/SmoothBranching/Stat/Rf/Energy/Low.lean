module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyTelescope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Trace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact

/-!
# Low-order ideal and energy

For the energy estimates of Rf5 and Rf8 we need a rough periodic
pseudo-differential calculus with controlled loss. Here we handle the
algebraic bookkeeping and construct energy certificates from principal
identities.

A scale is given by

* a height multiplier H ≥ 0 (think Λ, the order-one bracket,
  truncated at a very high frequency),
* a rate L ≥ 1 (think the first derivative bound on the rough
  coefficients).

We use an algebra of regular operators (bounded, with height
commutator of cost L). Two such operators are identified if their
difference times H has cost L. A generator is considered as a
regular operator times H, modulo errors costing L.

Bounds/costs refer to L², up to sharp factors.

`Plate` gives principal identities in this algebra that imply static
energy estimates; adding dependence on time, this yields `Meter`.
The regularizer built into our energy matches the shape of the ideal
so we get coercivity directly from the left inverse modulo low order.

To establish `Plate`, we also give an abstract rough-symbol mechanism:

* `Bench`: some atoms of order-zero symbols, closed under multiplication
  and star; left quantization is regular and respects these operations
  in the algebra.
* `Bench.Hull`: closure under testing against additive probes of symbols
  (as in `Trace`). Includes sums, and still closed under the operations.
* `sketch`: finite-window truncation of left quantization, representing
  the same class when large enough. It is also a probe.
* Thus by testing, the operations still work in the hull!
* `Bench.Rep`: the operator is represented by the symbol (same class).
  The class only depends on symbol values at the visible lattice,
  where height ≠ 0. This makes it easy to transfer spectral identities
  into a `Plate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped FilterAll

section

open Micro Ultra Set
open scoped FastInstances

variable {I J K : Type}

structure Ruler where
  h : Λ 3 → ℝ
  L : ℝ

namespace Ruler

structure Valid (s : Ruler) : Prop where
  sign (k) : 0 ≤ s.h k
  bounded : ∃ c : ℝ, 0 ≤ c ∧ ∀ k, s.h k ≤ c
  one : 1 ≤ s.L

def H (s : Ruler) : FOp 3 I I := diagOp fun k => s.h k.1

def d (s : Ruler) (k : Λ 3) : ℝ := s.L / (s.L + s.h k)

def D (s : Ruler) : FOp 3 I I := diagOp fun k => s.d k.1

private theorem adj_real (f : Port I → ℝ) :
    adj (diagOp fun k => ↑(f k)) = diagOp fun k => ↑(f k) := by
  rw [adj_diagOp]
  congr 1
  funext k
  exact Complex.conj_ofReal _

theorem adj_H (s : Ruler) : adj (s.H (I := I)) = s.H := adj_real _
theorem adj_D (s : Ruler) : adj (s.D (I := I)) = s.D := adj_real _

theorem adj_comp_H (s : Ruler) (A : FOp 3 I J) :
    adj (A ∘ₗ s.H) = s.H ∘ₗ adj A := by
  rw [adj_comp_of_finSupp, adj_H]
  intro i
  rw [H, diagOp_unit]
  exact (FinSupp.unit i).smul _

theorem adj_H_comp (s : Ruler) (A : FOp 3 I J) :
    adj (s.H ∘ₗ A) = adj A ∘ₗ s.H := by
  rw [H, adj_diagOp_comp, ← adj_diagOp]
  exact congrArg (fun B => adj A ∘ₗ B) s.adj_H

private theorem bd_real (f : Λ 3 → ℝ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ k, |f k| ≤ c) :
    Bd 1 1 (diagOp fun k : Port I => ↑(f k.1)) c := by
  apply bd_diagOp hc
  intro i
  simpa only [Wt.one_apply, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs] using hf i.1

namespace Valid

variable {s : Ruler}

theorem H_maps (v : s.Valid) : Maps 1 1 (s.H (I := I)) :=
  let ⟨_, hc, h⟩ := v.bounded
  (bd_real _ hc (fun k => (abs_of_nonneg (v.sign k)).le.trans (h k))).maps

theorem pos (v : s.Valid) : 0 < s.L := zero_lt_one.trans_le v.one

theorem D_bd (v : s.Valid) : Bd 1 1 (s.D (I := I)) 1 := by
  apply bd_real _ zero_le_one
  intro k
  unfold d
  have hp := add_pos_of_pos_of_nonneg v.pos (v.sign k)
  rw [abs_of_pos (div_pos v.pos hp), div_le_one hp]
  exact le_add_of_nonneg_right (v.sign _)

theorem D_identity (v : s.Valid) (x : FSeq 3 I) :
    s.D x + s.L⁻¹ • s.H (s.D x) = x := by
  funext k
  have hp := add_pos_of_pos_of_nonneg v.pos (v.sign k.1)
  have e : s.d k.1 + s.L⁻¹ * s.h k.1 * s.d k.1 = 1 := by
    have := v.pos
    unfold d
    field_simp
  change ↑(s.d _) * x k + (↑(s.L⁻¹) : ℂ) * (↑(s.h _) * (↑(s.d _) * x k)) = _
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, e, Complex.ofReal_one, one_mul]

theorem DH_bd (v : s.Valid) : Bd 1 1 (s.D (I := I) ∘ₗ s.H) s.L := by
  rw [D, H, diagOp_comp]
  apply bd_diagOp v.pos.le
  intro k
  have hp := add_pos_of_pos_of_nonneg v.pos (v.sign k.1)
  rw [Wt.one_apply, one_mul, mul_one, Pi.mul_apply, ← Complex.ofReal_mul, d,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (div_pos v.pos hp).le (v.sign _)),
    div_mul_eq_mul_div, div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left v.pos.le) v.pos.le

end Valid
end Ruler

/-- Sharp L² operator cost. -/
abbrev MaxFee (A : Hy (FOp 3 I J)) (c : Hy ℝ) :=
  OBd sharp 1 1 A c

/-- Operator algebra for energy estimates. -/
structure Regular (s : Hy Ruler) (A : Hy (FOp 3 I J)) : Prop where
  fee : MaxFee A 1
  comm : MaxFee (s.H ∘ₗ A - A ∘ₗ s.H) s.L

/-- Equality modulo the low-order ideal. -/
structure Near (s : Hy Ruler) (A B : Hy (FOp 3 I J)) : Prop where
  left : Regular s A
  right : Regular s B
  fee : MaxFee ((A - B) ∘ₗ s.H) s.L

/-- A principal model for an order-one operator. -/
structure Model (s : Hy Ruler) (A B : Hy (FOp 3 I J)) : Prop where
  regular : Regular s B
  fee : MaxFee (A - B ∘ₗ s.H) s.L

variable {s : Hy Ruler}
variable {A B A' B' : Hy (FOp 3 I J)} {U V : Hy (FOp 3 J K)} {c : Hy ℝ}

namespace MaxFee

theorem congr_fit (h : MaxFee A c) (e : Ev (∀ x, Fits 1 x → A x = B x)) :
    MaxFee B c :=
  h.congr_ap fun _ hx => filter_all _i => (¡e) _ ¡hx.fits

theorem post (h : MaxFee A c) (g : MaxFee U 1) : MaxFee (U ∘ₗ A) c := by
  simpa only [one_mul] using g.comp h

theorem pre (h : MaxFee U c) (g : MaxFee A 1) : MaxFee (U ∘ₗ A) c := by
  simpa only [mul_one] using h.comp g

theorem star (h : MaxFee A c) : MaxFee (adj A) c := by
  simpa only [inv_one] using h.adj

end MaxFee

namespace Regular

theorem add (h : Regular s A) (g : Regular s B) : Regular s (A+B) where
  fee := h.fee.add g.fee
  comm := (h.comm.add g.comm).congr (.of_forall (by
    intro; rw [LinearMap.comp_add, LinearMap.add_comp, sub_add_sub_comm]))

theorem sub (h : Regular s A) (g : Regular s B) : Regular s (A-B) where
  fee := h.fee.sub g.fee
  comm := (h.comm.sub g.comm).congr (.of_forall (by
    intro; rw [LinearMap.comp_sub, LinearMap.sub_comp, sub_sub_sub_comm]))

theorem commutes (h : MaxFee A 1) (e : Ev (s.H ∘ₗ A = A ∘ₗ s.H)) : Regular s A :=
  ⟨h, RBd.zero.congr (e.mono (fun e => (sub_eq_zero.mpr e).symm))⟩

theorem zero : Regular (I := I) (J := J) s 0 :=
  .commutes RBd.zero (.of_forall (by intro; rw [LinearMap.comp_zero, LinearMap.zero_comp]))

theorem id : Regular (I := I) s LinearMap.id :=
  .commutes (RBd.of_ball (.of_forall (Bd.of_unit_ball (fun _ hx => hx)))) (.of_forall rfl)

theorem comp (g : Regular s U) (h : Regular s A) : Regular s (U ∘ₗ A) where
  fee := h.fee.post g.fee
  comm := ((g.comm.pre h.fee).add (h.comm.post g.fee)).congr (.of_forall (by
    intro
    simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc, sub_add_sub_cancel]))

theorem adjoint (h : Regular s A) : Regular s (adj A) where
  fee := h.fee.star
  comm := h.comm.star.neg.congr (.of_forall (by
    intro; rw [adj_sub, neg_sub, s.adj_H_comp, s.adj_comp_H]))

theorem congr_fit (h : Regular s A) (v : Ev s.Valid)
    (e : Ev (∀ x, Fits 1 x → A x = B x)) : Regular s B where
  fee := h.fee.congr_fit e
  comm := h.comm.congr_fit (filter_all _i => fun x hx => by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply]
    rw [(¡e) _ hx, (¡e) _ ((¡v).H_maps.ap hx)])

theorem near (h : Regular s A) : Near s A A :=
  ⟨h,h,RBd.zero.congr (.of_forall (by intro; rw [sub_self, LinearMap.zero_comp]))⟩

end Regular

namespace Near

theorem other (h : Near s A B) : MaxFee (s.H ∘ₗ (A - B)) s.L :=
  ((h.left.sub h.right).comm.add h.fee).congr (.of_forall (sub_add_cancel ..))

theorem symm (h : Near s A B) : Near s B A :=
  ⟨h.right, h.left, h.fee.neg.congr (.of_forall (by
    intro; rw [LinearMap.sub_comp, LinearMap.sub_comp, neg_sub]))⟩

theorem trans (h : Near s A B) (g : Near s B B') : Near s A B' :=
  ⟨h.left, g.right, (h.fee.add g.fee).congr (.of_forall (by
    intro; rw [← LinearMap.add_comp, sub_add_sub_cancel]))⟩

theorem add (h : Near s A B) (g : Near s A' B') : Near s (A+A') (B+B') :=
  ⟨h.left.add g.left, h.right.add g.right, (h.fee.add g.fee).congr (.of_forall (by
    intro; rw [← LinearMap.add_comp, sub_add_sub_comm]))⟩

theorem post (h : Near s A B) (g : Regular s U) : Near s (U ∘ₗ A) (U ∘ₗ B) :=
  ⟨g.comp h.left, g.comp h.right, (h.fee.post g.fee).congr (.of_forall (by
    intro; rw [← LinearMap.comp_assoc, LinearMap.comp_sub]))⟩

theorem pre (h : Near s U V) (g : Regular s A) : Near s (U ∘ₗ A) (V ∘ₗ A) :=
  ⟨h.left.comp g, h.right.comp g,
    ((h.fee.pre g.fee).sub (g.comm.post (h.left.sub h.right).fee)).congr (.of_forall (by
      intro
      rw [← LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc, sub_sub_cancel,
        LinearMap.comp_assoc]))⟩

theorem comp (h : Near s U V) (g : Near s A B) : Near s (U ∘ₗ A) (V ∘ₗ B) :=
  (g.post h.left).trans (h.pre g.right)

theorem adjoint (h : Near s A B) : Near s (adj A) (adj B) :=
  ⟨h.left.adjoint, h.right.adjoint, h.other.star.congr (.of_forall (by
    intro; rw [s.adj_H_comp, adj_sub]))⟩

theorem of_fit (h : Regular s A) (v : Ev s.Valid)
    (e : Ev (∀ x, Fits 1 x → A x = B x)) : Near s A B :=
  ⟨h, h.congr_fit v e,
    MaxFee.congr_fit RBd.zero (filter_all _i => fun x hx => by
      rw [LinearMap.zero_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        (¡e) _ ((¡v).H_maps.ap hx), sub_self])⟩

theorem of_eq (h : Regular s A) (e : Ev (A = B)) : Near s A B :=
  ⟨h, ⟨h.fee.congr e, h.comm.congr (e.mono fun e => by rw [e])⟩,
    h.near.fee.congr (e.mono fun e => by rw [e])⟩

theorem adj_comp (v : Ev s.Valid) (h : Regular s U) (g : Regular s A) :
    Near s (adj (U ∘ₗ A)) (adj A ∘ₗ adj U) :=
  .of_fit (h.comp g).adjoint v (filter_all _i => fun x hx =>
    (¡h.fee.maps).adj_comp ¡g.fee.maps (by simpa only [inv_one] using hx))

theorem adj_adj (v : Ev s.Valid) (h : Regular s A) :
    Near s (adj (adj A)) A :=
  .of_fit h.adjoint.adjoint v (filter_all _i => fun _ hx => (¡h.fee.maps).adj_adj hx)

end Near

namespace Model

theorem trans (h : Model s A B) (g : Near s B B') : Model s A B' :=
  ⟨g.right, (h.fee.add g.fee).congr (.of_forall (by
    intro; rw [LinearMap.sub_comp, sub_add_sub_cancel]))⟩

theorem add (h : Model s A B) (g : Model s A' B') : Model s (A+A') (B+B') :=
  ⟨h.regular.add g.regular, (h.fee.add g.fee).congr (.of_forall (by
    intro; rw [LinearMap.add_comp, sub_add_sub_comm]))⟩

theorem post (h : Model s A B) (g : Regular s U) : Model s (U ∘ₗ A) (U ∘ₗ B) :=
  ⟨g.comp h.regular, (h.fee.post g.fee).congr (.of_forall (by
    intro; rw [LinearMap.comp_sub, LinearMap.comp_assoc]))⟩

theorem pre (h : Model s U V) (g : Regular s A) : Model s (U ∘ₗ A) (V ∘ₗ A) :=
  ⟨h.regular.comp g,
    ((h.fee.pre g.fee).add (g.comm.post h.regular.fee)).congr (.of_forall (by
      intro
      simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc, sub_add_sub_cancel]))⟩

theorem adjoint (h : Model s A B) : Model s (adj A) (adj B) :=
  ⟨h.regular.adjoint, (h.fee.star.add h.regular.adjoint.comm).congr (.of_forall (by
    intro; rw [adj_sub, s.adj_comp_H, sub_add_sub_cancel]))⟩

theorem high (g : Regular s A) : Model s (A ∘ₗ s.H) A :=
  ⟨g, RBd.zero.congr (.of_forall (sub_self _).symm)⟩

theorem high_left (g : Regular s A) : Model s (s.H ∘ₗ A) A :=
  ⟨g, g.comm⟩

theorem congr (h : Model s A B) (e : Ev (A = A')) : Model s A' B :=
  ⟨h.regular, h.fee.congr (e.mono (fun e => by rw [e]))⟩

theorem out (h : Model s A 0) : MaxFee A s.L := by
  simpa only [LinearMap.zero_comp, sub_zero] using h.fee

theorem maps (h : Model s A B) (v : Ev s.Valid) : Ev (Maps 1 1 A) :=
  filter_all _i => by
    have f := (¡h.fee.maps).add ((¡h.regular.fee.maps).comp (¡v).H_maps)
    rwa [sub_add_cancel] at f

end Model

/-! ## Energy construction -/

def gram (A : FOp 3 I J) : FOp 3 I I := adj A ∘ₗ A

/-- Energy ‖Rx‖² + ‖Dx‖², where D=L/(L+H). -/
def armor (s : Ruler) (R : FOp 3 I J) : FOp 3 I I :=
  gram R + gram s.D

private theorem pair_comm_re (x y : Arr I) :
    (pair x y).re = (pair y x).re := by rw [← conj_pair, Complex.conj_re]

theorem armor_pair (s : Ruler) (R : FOp 3 I J) {x : FSeq 3 I} (hx : FinSupp x) (y : FSeq 3 I) :
    pair x (armor s R y) = pair (R x) (R y) + pair (s.D x) (s.D y) := by
  rw [armor, gram, gram, LinearMap.add_apply, pair_add_right,
    LinearMap.comp_apply, LinearMap.comp_apply, hx.pair_adj, hx.pair_adj]

theorem armor_sym (s : Ruler) (R : FOp 3 I J) {S} (hS : S.Finite) :
    SymOn S (armor s R) := by
  intro x y hx hy
  rw [armor_pair _ _ (hx.finSupp hS), armor_pair _ _ (hy.finSupp hS),
      Complex.add_re, Complex.add_re, pair_comm_re (R x), pair_comm_re (s.D x)]

theorem armor_norm {s : Ruler} (v : s.Valid) {R : FOp 3 I J} (h : Maps 1 1 R)
    {x : FSeq 3 I} (hx : FinSupp x) :
    (pair x (armor s R x)).re = wnorm 1 (R x)^2 + wnorm 1 (s.D x)^2 := by
  rw [armor_pair _ _ hx, (h.ap (hx.fits _)).pair_self,
    (v.D_bd.maps.ap (hx.fits _)).pair_self, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_re]

theorem H_pos {s : Ruler} (v : s.Valid) {x : FSeq 3 I} (hx : Fits 1 x) :
    0 ≤ (pair x (s.H x)).re := by
  apply (Complex.hasSum_re (hx.hasSum_pair_one (v.H_maps.ap hx))).nonneg
  intro k
  change 0 ≤ (starRingEnd ℂ (x k) * (↑(s.h k.1) * x k)).re
  rw [mul_comm _ (x k), ← mul_assoc, mul_comm _ (x k), Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (Complex.normSq_nonneg _) (v.sign _)

theorem Regular.gram (h : Regular s A) : Regular s (gram A) :=
  h.adjoint.comp h

theorem regular_D (v : Ev s.Valid) : Regular (I := I) s s.D :=
  .commutes (RBd.of_ball (filter_all _i => (¡v).D_bd)) (.of_forall (by
    intro
    rw [Ruler.D, Ruler.H, diagOp_comp, diagOp_comp, mul_comm]))

theorem near_D (v : Ev s.Valid) : Near (I := I) s s.D 0 :=
  ⟨regular_D v, .zero, RBd.of_ball (filter_all _i => by
    rw [sub_zero]; exact (¡v).DH_bd)⟩

theorem near_armor (v : Ev s.Valid) (h : Regular s A) : Near s (armor s A) (gram A) := by
  have n : Near (I := I) s (gram s.D) 0 := by
    simpa only [LinearMap.comp_zero] using! ((near_D (I := I) v).post (regular_D v).adjoint)
  simpa only [add_zero] using! h.gram.near.add n

theorem armor_lip (hA : MaxFee A 1) (hB : MaxFee B 1) (h : MaxFee (A-B) c) (s : Hy Ruler) :
    MaxFee (armor s A - armor s B) c :=
  ((h.star.pre hA).add (h.post hB.star)).congr (.of_forall (by
    intro
    rw [armor, armor, add_sub_add_right_eq_sub, gram, gram, adj_sub,
        LinearMap.sub_comp, LinearMap.comp_sub, sub_add_sub_cancel]))

/-- The low ideal is low even measured against the bounded multiplier D. -/
theorem Near.pay (h : Near s A B) (v : Ev s.Valid) (x : Hy (FSeq 3 I))
    (hx : OBall sharp 1 (s.D x) c) :
    OBall sharp 1 ((A-B) x) c := by
  have high := (h.fee.ap hx).rsmul (a := s.L⁻¹) (.refl _)
  have low := (h.left.sub h.right).fee.ap₁ hx
  refine (low.add (high.trans (.of_ev_eq (filter_all _i => by
    rw [← mul_assoc, inv_mul_cancel₀ (¡v).pos.ne', one_mul])))).congr ?_
  exact filter_all _i => by
    rw [LinearMap.comp_apply, ← LinearMap.map_smul_of_tower, ← map_add, (¡v).D_identity]

/-- Symmetric principal data. `R` determines the energy.
Only algebraic identities modulo low-order errors are needed.

`B` models A (principal part `B∘H`).
`R` has a left inverse `S`.
S is not required to be an inverse on the other side.
The symmetrizer is `gram R`; the dissipation is `gram Q`. -/
structure Plate (s : Hy Ruler) (A B : Hy (FOp 3 I I)) (R : Hy (FOp 3 I J))
    (S : Hy (FOp 3 J I)) (Q : Hy (FOp 3 I K)) : Prop where
  model : Model s A B
  reg : Regular s R
  inv : Regular s S
  inv_near : Near s (S ∘ₗ R) LinearMap.id
  diss : Regular s Q
  sign : Near s (gram R ∘ₗ B + adj (gram R ∘ₗ B) + gram Q) 0

namespace Plate
open scoped Ultra.Grow

variable {A B : Hy (FOp 3 I I)} {R : Hy (FOp 3 I J)} {S : Hy (FOp 3 J I)}
  {Q : Hy (FOp 3 I K)}
variable (p : Plate s A B R S Q) (v : Ev s.Valid)
include p v

theorem armor_fee : MaxFee (armor s R) 1 := (near_armor v p.reg).left.fee

theorem defect :
    MaxFee (armor s R ∘ₗ A + adj (armor s R ∘ₗ A) + adj Q ∘ₗ s.H ∘ₗ Q) s.L := by
  have a := near_armor v p.reg
  have g := (p.model.post a.left).trans (a.pre p.model.regular)
  have d := (Model.high_left p.diss).post p.diss.adjoint
  exact (((g.add g.adjoint).add d).trans p.sign).out

theorem coercive {x : Hy (FSeq 3 I)} (hx : Ev (FinSupp x)) :
    wnorm 1 x ^ 2 ≲[sharp] (pair x (armor s R x)).re := by
  let c : Hy ℝ := wnorm 1 (R x) + wnorm 1 (s.D x)
  have r : OBall sharp 1 (R x) c :=
    .of_ball (filter_all _i => ((¡p.reg.fee.maps).ap ((¡hx).fits 1)).self.mono
      (le_add_of_nonneg_right (wnorm_nonneg ..)))
  have d : OBall sharp 1 (s.D x) c :=
    .of_ball (filter_all _i => ((¡v).D_bd.maps.ap ((¡hx).fits 1)).self.mono
      (le_add_of_nonneg_left (wnorm_nonneg ..)))
  have b : OBall sharp 1 x c :=
    ((p.inv_near.symm.pay v x d).add (p.inv.fee.ap₁ r)).congr (.of_forall (sub_add_cancel ..))
  have e : c ^ 2 ≲[sharp] (pair x (armor s R x)).re := by
    apply sharp.of_at (sharp.const 2)
    exact filter_all _i => by
      dsimp only [c]
      rw [armor_norm ¡v ¡p.reg.fee.maps ¡hx, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      nlinarith only [sq_nonneg (wnorm 1 (R x) - wnorm 1 (s.D x))]
  have g : wnorm 1 x ≲[sharp] c := b.norm
  ugrow [g, e]

theorem dissipative {x : Hy (FSeq 3 I)} (hx : Ev (FinSupp x)) :
    (pair x (armor s R (A x))).re⁺ ≲[sharp] s.L * wnorm 1 x ^ 2 := by
  have ball : OBall sharp 1 x (wnorm 1 x) :=
    .of_ball (filter_all _i => ((¡hx).fits 1).self)
  have d := ball.pair_one ((p.defect v).ap ball)
  simp only [show ∀ w z : ℝ, w * (z*w) = z * w^2 from fun _ _ => by ring] at d
  refine Budget.Bound.trans (.of_le (.of_forall (posPart_nonneg _)) ?_) d
  exact filter_all _i => by
    rw [LinearMap.add_apply, LinearMap.add_apply, pair_add_right, pair_add_right,
        (¡hx).pair_adj, LinearMap.comp_apply, LinearMap.comp_apply,
        (¡hx).pair_adj, LinearMap.comp_apply]
    refine sup_le ?_ (norm_nonneg _)
    by_cases h : (pair x (armor s R (A x))).re ≤ 0
    · exact h.trans (norm_nonneg _)
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.add_re, pair_comm_re _ x]
    have nn := H_pos ¡v ((¡p.diss.fee.maps).ap ((¡hx).fits 1))
    linarith only [nn,h]

end Plate

theorem armor_meter (v : Ev s.Valid) {T : Hy ℝ}
    {S : Hy (Set (Port I))} (hS : Ev S.Finite)
    {G : Hy (ℝ → FOp 3 I I)} {R : Hy (ℝ → FOp 3 I J)}
    (plate : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) →
      ∃ (B : Hy (FOp 3 I I)) (Ri : Hy (FOp 3 J I)) (Q : Hy (FOp 3 I K)),
        Plate s (G t) B (R t) Ri Q)
    (lip : ∀ a b : Hy ℝ, Ev (a ∈ Icc 0 T) → Ev (b ∈ Icc 0 T) →
      MaxFee (R b - R a) (s.L * (b-a))) :
    Meter S T s.L G (fun t => armor s (R t)) where
  finite := hS
  sym := filter_all _i => fun t _ => armor_sym s _ ¡hS
  nn := ev_forall.mpr fun t => ev_imp.mpr fun ht => by
    obtain ⟨_, _, _, p⟩ := plate t ht
    exact filter_all _i => fun x hx => by
      rw [armor_norm ¡v ¡p.reg.fee.maps (hx.finSupp ¡hS)]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  bound ht :=
    let ⟨_, _, _, p⟩ := plate _ ht
    p.armor_fee v
  lip ha hb :=
    let ⟨_, _, _, a⟩ := plate _ ha
    let ⟨_, _, _, b⟩ := plate _ hb
    armor_lip b.reg.fee a.reg.fee (lip _ _ ha hb) s
  coercive ht hx :=
    let ⟨_, _, _, p⟩ := plate _ ht
    p.coercive v (filter_all _i => (¡hx).finSupp ¡hS)
  sign ht hx :=
    let ⟨_, _, _, p⟩ := plate _ ht
    p.dissipative v (filter_all _i => (¡hx).finSupp ¡hS)

end

open scoped Extensions.Matrix

open Micro Ultra Set Trace
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {I J K : Type}

/-! ## Probing the left quantization -/

def pane (p : ℝ) : FOp 3 I I := projOp (fball p)

variable [Fintype I] [Fintype J] [Fintype K]

def sketch (p : ℝ) (a : MSym 3 I J) : FOp 3 I J :=
  pane p ∘ₗ qt 0 a ∘ₗ pane p

omit [Fintype J] in
theorem sketch_add (p : ℝ) (a b : MSym 3 I J) :
    sketch p (a+b) = sketch p a + sketch p b := by
  simp only [sketch, map_add, LinearMap.add_comp, LinearMap.comp_add]

omit [Fintype J] in
theorem sketch_box (p : ℝ) (a : MSym 3 I J) :
    Box (fball p) (fball p) (sketch p a) :=
  ⟨(inSupp_projOp.comp _).comp _, outSupp_projOp.comp _⟩

omit [Fintype J] in
theorem sketch_mat (p : ℝ) (a : MSym 3 I J) {j : Port J} {i : Port I}
    (hj : j ∈ fball p) (hi : i ∈ fball p) :
    mat (sketch p a) j i = analyze (fun x => a (x, freq i.1) j.2 i.2) (j.1 - i.1) := by
  change projOp _ (qt 0 a (projOp _ (unit i))) j = _
  rw [projOp_eqOn hj, (supported_unit hi).proj]
  simpa only [qtCenter, zero_smul, add_zero, xhat_entry] using!
    mat_qt 0 a j.1 j.2 i.1 i.2

theorem weak_sketch (p : ℝ) : WeakProbe (sketch (I := I) (J := J) p) := by
  refine .of_box (finite_fball p) (finite_fball p) (sketch_box p) ?_
  intro j hj i hi
  simp only [sketch_mat _ _ hj hi]
  exact ((probe_analyze (j.1 - i.1)).pointwise
    (fun _ => LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ j.2 i.2))
    continuous_const).precomp
      (continuous_id.prodMk (continuous_const (y := freq i.1)))

omit [Fintype J] in
theorem sketch_visible (p : ℝ) (s : Ruler) (a b : MSym 3 I J)
    (e : ∀ k, s.h k ≠ 0 → ∀ x, a (x, freq k) = b (x, freq k)) :
    sketch p a ∘ₗ s.H = sketch p b ∘ₗ s.H := by
  have h (c : MSym 3 I J) : Box (fball p) (fball p) (sketch p c ∘ₗ s.H) :=
    ⟨.of_read (fun _ _ g => (sketch_box p c).1.read (fun i hi =>
      congrArg ((↑(s.h i.1) : ℂ) * ·) (g hi))), (sketch_box p c).2.comp _⟩
  apply (h a).ext (h b) (finite_fball _)
  intro j hj i hi
  rw [Ruler.H, mat_comp_diagOp, mat_comp_diagOp]
  by_cases g : s.h i.1 = 0
  · rw [g, Complex.ofReal_zero, mul_zero, mul_zero]
  · simp only [sketch_mat _ _ hj hi, e _ g]

private def multiply :
    Matrix K J ℂ →L[ℝ] Matrix J I ℂ →L[ℝ] Matrix K I ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (· * ·) Matrix.add_mul Matrix.smul_mul Matrix.mul_add
      (fun _ _ _ => Matrix.mul_smul ..)))

private def backward :
    Matrix J I ℂ →L[ℝ] Matrix K J ℂ →L[ℝ] Matrix K I ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (fun a c => c * a) (fun _ _ _ => Matrix.mul_add ..)
      (fun _ _ _ => Matrix.mul_smul ..) (fun _ _ _ => Matrix.add_mul ..)
      (fun _ _ _ => Matrix.smul_mul ..)))

private def dagger : Matrix J I ℂ →L[ℝ] Matrix I J ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => aᴴ
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun _ _ => Matrix.conjTranspose_smul .. }

/-! ## Removing the box -/

section Pane
omit [Fintype I] [Fintype J]

theorem pane_comm (s : Ruler) (p : ℝ) :
    s.H ∘ₗ pane (I := I) p = pane p ∘ₗ s.H := by
  rw [pane, projOp, Ruler.H, diagOp_comp, diagOp_comp, mul_comm]

private theorem finite_window {x : FSeq 3 I} (hx : FinSupp x) :
    ∃ p : ℝ, ∀ q, p ≤ q → pane q x = x := by
  obtain ⟨p, h⟩ := (hx.finite.image kb).bddAbove
  refine ⟨p, fun q e => Supported.proj ?_⟩
  intro i g
  exact of_not_not (fun n => g ((h (show kb i ∈ kb '' Function.support x from ⟨i,n,rfl⟩)).trans e))

variable {s : Hy Ruler} {p : Hy ℝ}

theorem regular_pane : Regular s (pane (I := I) p) :=
  .commutes (RBd.of_ball (.of_forall (bd_projOp ..))) (.of_forall (pane_comm ..))

/-- Cover the support of H by the pane where we work with the sketch. -/
def Covered (s : Ruler) (p : ℝ) : Prop :=
  ∀ k, s.h k ≠ 0 → brk (freq k) ≤ p

theorem Covered.pane_H {s : Ruler} {p : ℝ} (h : Covered s p) :
    pane (I := I) p ∘ₗ s.H = s.H := by
  apply LinearMap.ext
  intro x
  refine Supported.proj ?_
  intro i g
  have e : s.h i.1 = 0 := of_not_not (mt (h _) g)
  change (↑(s.h i.1) : ℂ) * _ = _
  rw [e, Complex.ofReal_zero, zero_mul]

theorem near_pane (h : Ev (Covered s p)) :
    Near s (pane (I := I) p) LinearMap.id :=
  ⟨regular_pane, .id, RBd.zero.congr (filter_all _i => by
    rw [LinearMap.sub_comp, LinearMap.id_comp, (¡h).pane_H, sub_self])⟩

theorem near_sandwich (h : Ev (Covered s p)) {A : Hy (FOp 3 I J)}
    (reg : Regular s A) :
    Near s (pane p ∘ₗ A ∘ₗ pane p) A := by
  simpa only [LinearMap.id_comp, LinearMap.comp_id] using
    (near_pane h).comp (reg.near.comp (near_pane h))

theorem fee_of_sandwich {A : Hy (FOp 3 I J)} (rows : Ev (ByRows 1 A)) {c : Hy ℝ}
    (test : ∀ p : Hy ℝ, MaxFee (pane p ∘ₗ A ∘ₗ pane p) c) :
    MaxFee A c := by
  apply RBd.of_pair rows
  intro x y hx hy bx by'
  obtain ⟨p, hp⟩ := ev_exists.mp (hx.mono fun h => finite_window h)
  obtain ⟨q, hq⟩ := ev_exists.mp (hy.mono fun h => finite_window h)
  have f := RBall.pair (RBall.of_ball by') ((test (max p q)).ap_one (RBall.of_ball bx))
  simp only [one_mul] at f
  refine Budget.Bound.trans (.of_ev_eq ?_) f
  exact filter_all _i => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, (¡hp) _ (le_max_left ..)]
    erw [← pair_projOp]
    erw [(¡hq) _ (le_max_right ..)]

private theorem pane_comm_left (s : Ruler) (p : ℝ) (A : FOp 3 I J) :
    s.H ∘ₗ pane p ∘ₗ A = pane p ∘ₗ s.H ∘ₗ A := by
  rw [← LinearMap.comp_assoc, pane_comm, LinearMap.comp_assoc]

theorem regular_of_sandwich (v : Ev s.Valid)
    {A : Hy (FOp 3 I J)} (rows : Ev (ByRows 1 A))
    (test : ∀ p : Hy ℝ, Regular s (pane p ∘ₗ A ∘ₗ pane p)) :
    Regular s A := by
  have f := fee_of_sandwich rows fun q => (test q).fee
  refine ⟨f, fee_of_sandwich ?_ ?_⟩
  · exact filter_all _i => (((¡v).H_maps.comp ¡f.maps).sub
      ((¡f.maps).comp (¡v).H_maps)).byRows
  · intro q
    refine (test q).comm.congr (.of_forall ?_)
    intro
    simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc, pane_comm_left,
      pane_comm]

end Pane

/-! ## The hull -/

/-- Elementary tests for a rough symbol calculus. -/
structure Bench where
  s : Hy Ruler
  valid : Ev s.Valid
  p : Hy ℝ
  cover : Ev (Covered s p)
  atom {I J : Type} [Fintype I] [Fintype J] (a : Hy (MSym 3 I J)) : Prop
  cont {I J : Type} [Fintype I] [Fintype J] {a : Hy (MSym 3 I J)} :
    atom a → Ev (Continuous a)
  reg {I J : Type} [Fintype I] [Fintype J] {a : Hy (MSym 3 I J)} :
    atom a → Regular s (qt 0 a)
  mul {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {a : Hy (MSym 3 J K)} {b : Hy (MSym 3 I J)} :
    atom a → atom b →
    atom (fun z => a z * b z) ∧ Near s (qt 0 a ∘ₗ qt 0 b)
      (qt 0 (fun z => a z * b z))
  star {I J : Type} [Fintype I] [Fintype J] {a : Hy (MSym 3 I J)} :
    atom a → atom (fun z => (a z)ᴴ) ∧
      Near s (adj (qt 0 a)) (qt 0 (fun z => (a z)ᴴ))

namespace Bench

/-- Trace closure via testing. -/
structure Hull (b : Bench) (a : Hy (MSym 3 I J)) : Prop where
  cont : Ev (Continuous a)
  test {r : Hy ℝ} (P : Hy (MSym 3 I J → ℝ)) (hP : Ev (Probe P))
    (h : ∀ c : Hy (MSym 3 I J), b.atom c → P c ≲[sharp] r) :
    P a ≲[sharp] r

variable {b : Bench}
variable {a d : Hy (MSym 3 I J)} {c : Hy (MSym 3 J K)}

theorem sketch_reg (ha : b.atom a) (p : Hy ℝ) :
    Regular b.s (sketch p a) :=
  regular_pane.comp ((b.reg ha).comp regular_pane)

theorem sketch_near (ha : b.atom a) :
    Near b.s (sketch b.p a) (qt 0 a) :=
  near_sandwich b.cover (b.reg ha)

theorem mul_near (hc : b.atom c) (ha : b.atom a) :
    Near b.s (sketch b.p c ∘ₗ sketch b.p a) (sketch b.p (fun z => c z * a z)) :=
  ((sketch_near hc).comp (sketch_near ha)).trans
    ((b.mul hc ha).2.trans (sketch_near (b.mul hc ha).1).symm)

theorem star_near (ha : b.atom a) :
    Near b.s (adj (sketch b.p a)) (sketch b.p (fun z => (a z)ᴴ)) :=
  (sketch_near ha).adjoint.trans ((b.star ha).2.trans (sketch_near (b.star ha).1).symm)

theorem hull_atom (ha : b.atom a) : b.Hull a := ⟨b.cont ha, fun _ _ h => h a ha⟩

namespace Hull

theorem add (ha : b.Hull a) (hd : b.Hull d) : b.Hull (a+d) where
  cont := filter_all _i => (¡ha.cont).add ¡hd.cont
  test P hP h := Budget.Bound.trans
    (.of_ev_eq (filter_all _i => (¡hP).add a d)) ((ha.test P hP h).add (hd.test P hP h))

theorem congr (ha : b.Hull a) (e : Ev (a = d)) : b.Hull d where
  cont := filter_all _i => ¡e ▸ ¡ha.cont
  test P hP h := Budget.Bound.trans
    (.of_ev_eq (e.mono (fun e => congrArg P e.symm))) (ha.test P hP h)

theorem star (ha : b.Hull a) : b.Hull (fun z => (a z)ᴴ) where
  cont := filter_all _i => dagger.continuous.comp ¡ha.cont
  test P hP h := ha.test (fun c => P (fun z => (c z)ᴴ))
    (filter_all _i => (¡hP).pointwise (fun _ => dagger) continuous_const)
    (fun _ hc => h _ (b.star hc).1)

theorem mul (hc : b.Hull c) (ha : b.Hull a) :
    b.Hull (fun z => c z * a z) where
  cont := filter_all _i => (multiply.continuous.comp ¡hc.cont).clm_apply ¡ha.cont
  test P hP h := hc.test (fun c => P (fun z => c z * a z))
    (filter_all _i => (¡hP).pointwise (fun z => backward (a z))
      (backward.continuous.comp ¡ha.cont))
    fun f hf => ha.test (fun a => P (fun z => f z * a z))
      (filter_all _i => (¡hP).pointwise (fun z => multiply (f z))
        (multiply.continuous.comp ¡(b.cont hf)))
      (fun _ hg => h _ (b.mul hf hg).1)

section Test

variable {Y Z W : Type} {P : MSym 3 I J → FOp 3 Y Z}

private theorem pre (h : WeakProbe P) (A : FOp 3 W Y) :
    WeakProbe (fun c => P c ∘ₗ A) :=
  h.linear_of (· ∘ₗ A) (fun _ _ => LinearMap.add_comp ..) (fun _ _ => LinearMap.smul_comp ..)

private theorem post (h : WeakProbe P) (B : FOp 3 Z W) :
    WeakProbe (fun c => B ∘ₗ P c) :=
  h.linear_of (B ∘ₗ ·) (fun _ _ => LinearMap.comp_add ..) (fun _ _ => LinearMap.comp_smul ..)

private theorem adjoint (h : WeakProbe P) : WeakProbe (fun c => adj (P c)) :=
  h.linear_of adj adj_add fun r x => by
    change adj ((↑r : ℂ) • x) = _
    rw [adj_smul, Complex.conj_ofReal]
    rfl

theorem test_fee (ha : b.Hull a) (P : Hy (MSym 3 I J → FOp 3 Y Z))
    (hP : Ev (WeakProbe P)) {r : Hy ℝ}
    (h : ∀ d : Hy (MSym 3 I J), b.atom d → MaxFee (P d) r) :
    MaxFee (P a) r :=
  (g_polar (opGauge_evValid 1 1)).mpr fun L hL =>
    ha.test (fun c => L (P c)) (filter_all _i => (¡hP) L)
      (fun d hd => (g_polar (opGauge_evValid 1 1)).mp (h d hd) L hL)

end Test

theorem all_reg (ha : b.Hull a) (p : Hy ℝ) : Regular b.s (sketch p a) where
  fee := ha.test_fee (sketch p) (.of_forall (weak_sketch _))
    (fun _ hd => (sketch_reg hd p).fee)
  comm := ha.test_fee (fun c => b.s.H ∘ₗ sketch p c - sketch p c ∘ₗ b.s.H)
    (.of_forall ((post (weak_sketch _) _).sub (pre (weak_sketch _) _)))
    (fun _ hd => (sketch_reg hd p).comm)

theorem reg (ha : b.Hull a) : Regular b.s (sketch b.p a) := ha.all_reg _

theorem full_reg (ha : b.Hull a) : Regular b.s (qt 0 a) :=
  regular_of_sandwich b.valid (.of_forall fun [UIdx] => (produces_qt _ _).byRows) ha.all_reg

theorem sketch_star (ha : b.Hull a) :
    Near b.s (adj (sketch b.p a)) (sketch b.p (fun z => (a z)ᴴ)) :=
  ⟨ha.reg.adjoint, ha.star.reg, ha.test_fee
      (fun d => (adj (sketch b.p d) - sketch b.p (fun z => (d z)ᴴ)) ∘ₗ b.s.H)
      (.of_forall (by
        intro
        apply pre
        apply WeakProbe.sub
        · exact adjoint (weak_sketch _)
        · exact (weak_sketch (I := J) (J := I) b.p).pointwise
            (fun _ => dagger (J := J) (I := I)) continuous_const))
      (fun _ hd => (star_near hd).fee)⟩

theorem sketch_mul (hc : b.Hull c) (ha : b.Hull a) :
    Near b.s (sketch b.p c ∘ₗ sketch b.p a) (sketch b.p (fun z => c z * a z)) := by
  refine ⟨hc.reg.comp ha.reg, (hc.mul ha).reg, ?_⟩
  refine hc.test_fee
    (fun d => (sketch b.p d ∘ₗ sketch b.p a - sketch b.p (fun z => d z * a z)) ∘ₗ b.s.H) ?_ ?_
  · exact filter_all _i => by
      apply pre
      apply WeakProbe.sub
      · exact pre (weak_sketch _) _
      · exact (weak_sketch (I := I) (J := K) b.p).pointwise
          (fun z => backward (K := K) (a z)) (backward.continuous.comp ¡ha.cont)
  · intro d hd
    refine ha.test_fee
      (fun e => (sketch b.p d ∘ₗ sketch b.p e - sketch b.p (fun z => d z * e z)) ∘ₗ b.s.H)
      ?_ (fun _ he => (mul_near hd he).fee)
    exact filter_all _i => by
      apply pre
      apply WeakProbe.sub
      · exact post (weak_sketch _) _
      · exact (weak_sketch (I := I) (J := K) b.p).pointwise
          (fun z => multiply (I := I) (d z)) (multiply.continuous.comp ¡(b.cont hd))

end Hull

/-- An operator represented modulo low-order errors. -/
structure Rep (b : Bench) (A : Hy (FOp 3 I J)) (a : Hy (MSym 3 I J)) : Prop where
  hull : b.Hull a
  near : Near b.s A (sketch b.p a)

theorem Hull.rep (ha : b.Hull a) : Rep b (sketch b.p a) a :=
  ⟨ha, ha.reg.near⟩

theorem Hull.rep_full (ha : b.Hull a) : Rep b (qt 0 a) a :=
  ⟨ha, (near_sandwich b.cover ha.full_reg).symm⟩

namespace Rep

variable {A D : Hy (FOp 3 I J)} {C : Hy (FOp 3 J K)}

theorem regular (ha : Rep b A a) : Regular b.s A := ha.near.left

theorem via (ha : Rep b A a) (n : Near b.s D A) : Rep b D a :=
  ⟨ha.hull, n.trans ha.near⟩

theorem add (ha : Rep b A a) (hd : Rep b D d) : Rep b (A+D) (a+d) :=
  ⟨ha.hull.add hd.hull, by simpa only [sketch_add] using ha.near.add hd.near⟩

theorem comp (hc : Rep b C c) (ha : Rep b A a) :
    Rep b (C ∘ₗ A) (fun z => c z * a z) :=
  ⟨hc.hull.mul ha.hull, (hc.near.comp ha.near).trans (hc.hull.sketch_mul ha.hull)⟩

theorem adjoint (ha : Rep b A a) :
    Rep b (adj A) (fun z => (a z)ᴴ) :=
  ⟨ha.hull.star, ha.near.adjoint.trans ha.hull.sketch_star⟩

theorem gram (ha : Rep b A a) : Rep b (gram A) (fun z => (a z)ᴴ * a z) :=
  ha.adjoint.comp ha

theorem visible (ha : Rep b A a) (hd : Rep b D d)
    (e : Ev (∀ k, b.s.h k ≠ 0 → ∀ x, a (x, freq k) = d (x, freq k))) :
    Near b.s A D :=
  ha.near.trans (Near.trans
    ⟨ha.hull.reg, hd.hull.reg, RBd.zero.congr (filter_all _i => by
      rw [LinearMap.sub_comp, sketch_visible _ _ _ _ ¡e, sub_self])⟩ hd.near.symm)

theorem invisible (ha : Rep b A a)
    (e : Ev (∀ k, b.s.h k ≠ 0 → ∀ x, a (x, freq k) = 0)) :
    Near b.s A 0 := by
  exact ha.near.trans ⟨ha.hull.reg, .zero, RBd.zero.congr (filter_all _i => by
    rw [sub_zero, sketch_visible b.p b.s a 0 ¡e, sketch, map_zero, LinearMap.zero_comp,
      LinearMap.comp_zero, LinearMap.zero_comp])⟩

end Rep
end Bench

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy
