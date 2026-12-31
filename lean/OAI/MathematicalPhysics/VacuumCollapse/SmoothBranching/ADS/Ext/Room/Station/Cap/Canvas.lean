module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Cap.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Angular stress

Second file on the relief mechanism (see `Cap` for motivation).
Here we construct the untapered stress solving for an applied force on
a cap; we prove regularity and some algebraic identities. We also verify symmetry. Subsequent files verify divergence.

## Ansatz

Suppose we wish to realize a force by the divergence of a
contravariant density on a polar cap, respecting symmetries. The
density must be tangent at constant spatial radius, as later we
want to cut it radially. Work in stationary symmetry, and write
`T` for the time Killing vector, `k` the Killing covector `g T`,
`n=(0,x,y,z)` for the radial normal.

We seek density `|z| C`, `C n=0`. This is a convenient factor:
spatially the horizontal derivatives lifted tangent to the sphere
are divergence free with respect to `|z|` times spatial volume.
Write `u=(x,y)`, `E` the tangent lift of the dilation field `u`.

Ansatz:
* Horizontal block of C: `v⊗u + u⊗v - dot(u,v) I` (horizontal
  projection implicit).
* Horizontal components of `C k`: `m u`.
* Remaining freedom (addition of `T⊗T`): fix algebraically by
  the radial component of the divergence equation, an order-zero
  equation by tangency.

Project the divergence equation on `k`. Since this gives a conserved
current for homogeneous divergence, we expect a decoupled equation.
With the ansatz this in fact gives an Euler equation of weight 2 for
`m`, which we solve in the first step.

Now project horizontally. Using axial symmetry, we get an Euler
equation of weight 3 for `v`. The order-zero Christoffel term in
this equation involves `v` only through a term bilinear in `u,v`.
Thus the second step is still a regular integration, and completes
the ansatz.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Cap

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

section
open scoped KArith
open Matrix Ell

variable [Zoom]

/-! ### The ansatz -/

def T : KV 4 := axis 0

def Z : KV 4 := axis 3

def TT : KMat 4 4 := vecMulVec T T

def n (x : KV 4) : KV 4 := ![0, x 1, x 2, x 3]

def u (x : KV 4) : KV 4 := ![0, x 1, x 2, 0]

def ρ (x : KV 4) : K := |x 3|

def spin (a b : KV 4) : KMat 4 4 :=
  vecMulVec a b + vecMulVec b a - (a ⬝ᵥ b) • (1 : KMat 4 4)

/-- Connection action. -/
def Γ (g : KFieldM) (x : KV 4) (B : KMat 4 4) : KV 4 :=
  fun i => ∑ a, ∑ b, EE.Spot.christ g x i a b * B a b

structure Canvas where
  g : KFieldM
  f : KFieldV

namespace Canvas
variable (c : Canvas)

def k (x : KV 4) : KV 4 := c.g x *ᵥ T

def F (x : KV 4) : KV 4 := (ρ x)⁻¹ • c.f x

def P (x : KV 4) : KMat 4 4 :=
  (1 - (c.k x 0)⁻¹ • vecMulVec T (c.k x)) *
  (1 - (x 3)⁻¹ • vecMulVec Z (n x))

def L (x : KV 4) (B : KMat 4 4) : K :=
  n x ⬝ᵥ Γ c.g x B - (B.trace - B 0 0)

def tie (x : KV 4) (B : KMat 4 4) : KMat 4 4 :=
  B - (c.L x B / c.L x TT) • TT

def first : Euler where
  n := 1
  f x := (c.k x ⬝ᵥ c.F x) • T
  u _ := 0
  M _ _ _ := 0
  left := by intros _ _ _ _ _; simp
  right := by intros _ _ _ _ _; simp
  scale := by intros; simp

def m (x : KV 4) : K := c.first.y x 0

def drop (x : KV 4) : KMat 4 4 :=
  (c.m x / c.k x 0) •
    (vecMulVec T (c.P x *ᵥ u x) + vecMulVec (c.P x *ᵥ u x) T)

def base (x : KV 4) : KMat 4 4 :=
  c.tie x (c.drop x) + ((n x ⬝ᵥ c.F x) / c.L x TT) • TT

def ink (x a b : KV 4) : KMat 4 4 :=
  c.tie x (c.P x * spin a b * (c.P x)ᵀ)

theorem linearΓ (g : KFieldM) (x : KV 4) : Lin (Γ g x) := by
  intro a v w
  funext i
  simp only [Γ,Pi.add_apply,Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib,mul_left_comm _ a, ← Finset.mul_sum]

theorem linearL (x : KV 4) : Lin (c.L x) := by
  intro a v w
  rw [L,linearΓ,dotProduct_add,dotProduct_smul,trace_add,trace_smul]
  simp only [L,Matrix.add_apply, Matrix.smul_apply,smul_eq_mul]
  karith

theorem linearTie (x : KV 4) : Lin (c.tie x) := by
  intro a v w
  simp only [tie,c.linearL x a v w,smul_eq_mul,add_div,mul_div_assoc,add_smul,smul_sub,
    mul_smul,add_sub_add_comm]

theorem spin_comm (a b : KV 4) : spin a b = spin b a := by
  rw [spin,spin,dotProduct_comm,add_comm]

theorem spin_lin (a : KV 4) : Lin (spin a) := by
  intro r v w
  rw [spin,vecMulVec_add,vecMulVec_smul,add_vecMulVec,smul_vecMulVec,
    dotProduct_add,dotProduct_smul,smul_eq_mul,add_smul,mul_smul]
  rw [add_add_add_comm,add_sub_add_comm,spin,spin,smul_sub,smul_add]

def dye (x a b : KV 4) : KV 4 := -Γ c.g x (c.ink x a b)

theorem dye_comm (x a b : KV 4) : c.dye x a b = c.dye x b a := by
  simp only [dye,ink,spin_comm a b]

theorem linearDye (x a : KV 4) : Lin (c.dye x a) := by
  intro r v w
  rw [dye,ink,spin_lin, mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,
    c.linearTie,linearΓ, neg_add,← smul_neg]
  rfl

def second : Euler where
  n := 2
  f x := c.F x - Γ c.g x (c.base x)
  u := u
  M := c.dye
  left x b := by
    rw [show (fun a => c.dye x a b) = c.dye x b from funext (fun a => c.dye_comm x a b)]
    exact c.linearDye _ _
  right := c.linearDye
  scale t x := by
    funext i
    rcases four i with rfl|rfl|rfl|rfl
    · exact (mul_zero t).symm
    · rfl
    · rfl
    · exact (mul_zero t).symm

def v : KFieldV := c.second.y

def C (x : KV 4) : KMat 4 4 :=
  c.base x + c.ink x (u x) (c.v x)

def B (x : KV 4) : KMat 4 4 := ρ x • c.C x

end Canvas

/-! ### Function algebra -/

variable {w : ℝ} {r : Probes} {x : KV 4}

theorem fair_n : FairV w r none n := by
  intro i
  rcases four i with rfl|rfl|rfl|rfl
  · exact Fair.zero
  · exact Fair.coord 1 (by decide)
  · exact Fair.coord 2 (by decide)
  · exact Fair.coord 3 (by decide)

theorem fair_u : FairV w r none u := by
  intro i
  rcases four i with rfl|rfl|rfl|rfl
  · exact Fair.zero
  · exact Fair.coord 1 (by decide)
  · exact Fair.coord 2 (by decide)
  · exact Fair.zero

theorem fair_T : FairV w r none (fun _ => T) := fair_axis _

theorem fair_Z : FairV w r none (fun _ => Z) := fair_axis _

def FairM (w : ℝ) (r : Probes) (p : Option ℝ) (f : KFieldM) : Prop :=
  ∀ i j, Fair w r p (fun x => f x i j)

theorem FairM.one : FairM w r none (fun _ => 1) := by
  intro i j
  simp only [one_apply]
  split
  · exact Fair.one
  · exact Fair.zero

section

variable {p : Option ℝ} {f : KV 4 → K} {a b : KFieldV} {A H : KFieldM}

theorem Fair.smulV (hf : Fair w r p f) (ha : FairV w r none a) :
    FairV w r p (fun x => f x • a x) := fun i => hf.mul (ha i)

theorem Fair.smulV' (hf : Fair w r none f) (ha : FairV w r p a) :
    FairV w r p (fun x => f x • a x) := fun i => hf.mul' (ha i)

theorem Fair.smul (hf : Fair w r p f) (ha : FairM w r none A) :
    FairM w r p (fun x => f x • A x) := fun i j => hf.mul (ha i j)

theorem Fair.smul' (hf : Fair w r none f) (ha : FairM w r p A) :
    FairM w r p (fun x => f x • A x) := fun i j => hf.mul' (ha i j)

theorem FairV.zero : FairV w r p (fun _ => 0) := fun _ => Fair.zero

theorem FairV.dot (ha : FairV w r none a) (hb : FairV w r p b) :
    Fair w r p (fun x => a x ⬝ᵥ b x) :=
  .sum (fun i => (ha i).mul' (hb i))

theorem FairV.neg (ha : FairV w r p a) :
    FairV w r p (fun x => -a x) := fun i => (ha i).neg

theorem FairV.sub (ha : FairV w r p a) (hb : FairV w r p b) :
    FairV w r p (fun x => a x - b x) := fun i => (ha i).sub (hb i)

theorem FairV.prod (ha : FairV w r p a) (hb : FairV w r none b) :
    FairM w r p (fun x => vecMulVec (a x) (b x)) := fun i j => (ha i).mul (hb j)

theorem FairV.prod' (ha : FairV w r none a) (hb : FairV w r p b) :
    FairM w r p (fun x => vecMulVec (a x) (b x)) := fun i j => (ha i).mul' (hb j)

theorem fair_TT : FairM w r none (fun _ => TT) := fair_T.prod fair_T

theorem FairM.add (ha : FairM w r p A) (hb : FairM w r p H) :
    FairM w r p (fun x => A x + H x) := fun i j => (ha i j).add (hb i j)

theorem FairM.sub (ha : FairM w r p A) (hb : FairM w r p H) :
    FairM w r p (fun x => A x - H x) := fun i j => (ha i j).sub (hb i j)

theorem FairM.mul (ha : FairM w r p A) (hb : FairM w r none H) :
    FairM w r p (fun x => A x * H x) :=
  fun i j => .sum (s := Finset.univ) (fun k => (ha i k).mul (hb k j))

theorem FairM.mul' (ha : FairM w r none A) (hb : FairM w r p H) :
    FairM w r p (fun x => A x * H x) :=
  fun i j => .sum (s := Finset.univ) (fun k => (ha i k).mul' (hb k j))

theorem FairM.transpose (ha : FairM w r p A) :
    FairM w r p (fun x => (A x)ᵀ) := fun i j => ha j i

theorem FairM.trace (ha : FairM w r p A) :
    Fair w r p (fun x => (A x).trace) := .sum (fun i => ha i i)

theorem FairM.mv (ha : FairM w r none A) (hb : FairV w r p b) :
    FairV w r p (fun x => A x *ᵥ b x) :=
  fun i => .sum (s := Finset.univ) (fun j => (ha i j).mul' (hb j))

theorem FairV.spin (ha : FairV w r none a) (hb : FairV w r p b) :
    FairM w r p (fun x => spin (a x) (b x)) :=
  ((ha.prod' hb).add (hb.prod ha)).sub ((ha.dot hb).smul .one)

end

def Firm (z : K) : Prop := (0.000001 : K) ≤ |z|

theorem Firm.ne {z : K} (hz : Firm z) : z ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by karith) hz)

theorem Firm.inv {z : K} (hz : Firm z) : Bounded z⁻¹ := by
  refine ⟨1000000,?_⟩
  rw [map_ofNat,abs_inv,inv_eq_one_div]
  apply (div_le_iff₀ (abs_pos.mpr hz.ne)).mpr
  unfold Firm at hz
  karith [hz]

structure Key (w : ℝ) (r : Probes) (f : KV 4 → K) : Prop where
  fair : Fair w r none f
  firm : ∀ {x}, Inside x → Firm (f x)

section
variable {p : Option ℝ} {f g : KV 4 → K}

theorem Key.exact (hf : Key w r f) (hx : Inside x) : ExactPrice 0 (f x) := by
  have he := hf.firm hx
  unfold Firm at he
  zprice +sign [Bounded.price (hf.fair.tiny hx),he]

theorem Key.div [ArcTheory] (hg : Key w r g) (hf : Fair w r p f) :
    Fair w r p (fun x => f x / g x) := by
  refine ⟨hf.toGood.div hg.fair.toGood (fun _ => hg.exact), fun hx => ?_⟩
  rw [div_eq_mul_inv]
  exact (hf.tiny hx).mul (hg.firm hx).inv

theorem Key.inv [ArcTheory] (hg : Key w r g) :
    Fair w r none (fun x => (g x)⁻¹) := by simpa using hg.div Fair.one

end

theorem key_z : Key w r (fun x => x 3) :=
  ⟨Fair.coord 3 (by decide),fun hx => le_trans (by karith) hx.z_large.le⟩

theorem keyρ [ElemTheory] : Key w r ρ := by
  refine ⟨⟨⟨(LiftsOn.id.apply 3).abs,?_⟩,fun hx =>
    (hx.bounded 3 (by decide)).of_le (abs_abs _).le⟩,fun hx => ?_⟩
  · intro a ha
    have q (t) (ht : t ∈ delta) := (ha.inside t ht).z_exact
    have q0 := q 0 zero_mem_delta
    unfold ρ
    simp only [← K.sqrt_sq_eq_abs]
    refine ((ha.arc.apply 3).pow _).sqrt (p := 0) ?_ (fun t ht => ?_)
    · zprice [q0]
    · zprice [q t ht,q0]
  · rw [Firm,ρ,abs_abs]
    exact le_trans (by karith) hx.z_large.le

namespace Canvas

/-! ### Regularity -/

structure Ready (c : Canvas) (w : ℝ) (r : Probes) (p : ℝ) : Prop where
  f : FairV w r (some p) c.f
  metric : FairM w r none c.g
  connection : ∀ i j k, Fair w r none (fun x => EE.Spot.christ c.g x i j k)
  time : ∀ {x}, Inside x → Firm (c.k x 0)
  radial : ∀ {x}, Inside x → Firm (c.L x TT)

namespace Ready

variable {c : Canvas} {p : ℝ} {q : Option ℝ} {a b : KFieldV} {A : KFieldM}
  (h : c.Ready w r p)
include h

theorem fk : FairV w r none c.k := h.metric.mv fair_T

theorem key : Key w r (fun x => c.k x 0) := ⟨h.fk 0,h.time⟩

theorem fgamma (ha : FairM w r q A) :
    FairV w r q (fun x => Γ c.g x (A x)) :=
  fun i => .sum fun j => .sum fun k => (h.connection i j k).mul' (ha j k)

theorem fL (ha : FairM w r q A) :
    Fair w r q (fun x => c.L x (A x)) :=
  (fair_n.dot (h.fgamma ha)).sub (ha.trace.sub (ha 0 0))

theorem lock : Key w r (fun x => c.L x TT) := ⟨h.fL fair_TT,h.radial⟩

variable [ArcTheory]

theorem ftie (ha : FairM w r q A) : FairM w r q (fun x => c.tie x (A x)) :=
  ha.sub ((h.lock.div (h.fL ha)).smul fair_TT)

theorem fP : FairM w r none c.P :=
  (FairM.one.sub (h.key.inv.smul (fair_T.prod h.fk))).mul
    (FairM.one.sub (key_z.inv.smul (fair_Z.prod fair_n)))

theorem fink (ha : FairV w r none a) (hb : FairV w r q b) :
    FairM w r q (fun x => c.ink x (a x) (b x)) :=
  h.ftie ((h.fP.mul' (ha.spin hb)).mul h.fP.transpose)

variable [ElemTheory]

theorem fF : FairV w r (some p) c.F :=
  keyρ.inv.smulV' h.f

theorem step₁ : c.first.Ready w r p :=
  ⟨(h.fk.dot h.fF).smulV fair_T, FairV.zero, fun _ _ _ _ => FairV.zero⟩

variable [GenericTheory] [IntegrationTheory] [SolveTheory]

theorem fm : Fair w r (some p) c.m := h.step₁.fair 0

theorem fdrop : FairM w r (some p) c.drop :=
  let hu := h.fP.mv fair_u
  (h.key.div h.fm).smul ((fair_T.prod hu).add (hu.prod fair_T))

theorem fbase : FairM w r (some p) c.base :=
  (h.ftie h.fdrop).add ((h.lock.div (fair_n.dot h.fF)).smul fair_TT)

theorem step₂ : c.second.Ready w r p :=
  ⟨h.fF.sub (h.fgamma h.fbase), fair_u, fun _ _ ha hb =>
    (h.fgamma (h.fink ha hb)).neg⟩

theorem fv : FairV w r (some p) c.v := h.step₂.fair

theorem fC : FairM w r (some p) c.C := h.fbase.add (h.fink fair_u h.fv)

theorem fB : FairM w r (some p) c.B := keyρ.fair.smul' h.fC

theorem m_eq (hw : 0 ≤ w) (hx : disc 0 x ⊆ cap) :
    2 * c.m x + difZ c.m x (velocity x) = c.k x ⬝ᵥ c.F x := by
  have H := congrFun (h.step₁.equation hw hx) 0
  have d := (h.step₁.fair.hol hw hx).hasDifZ (velocity x)
  rw [show difZ c.m x (velocity x) = _ from (d.apply 0).difZ]
  simpa [one_add_one_eq_two,first,m,T,axis] using H

theorem v_eq (hw : 0 ≤ w) (hx : disc 0 x ⊆ cap) :
    (3 : K) • c.v x + difZ c.v x (velocity x) = c.F x - Γ c.g x (c.C x) := by
  rw [C,(linearΓ _ _).add,← sub_sub,sub_eq_add_neg (_ - _)]
  rw [show (3 : K) = (c.second.n : K)+1 by change _ = (↑(2:ℕ) : K)+1; norm_num]
  exact h.step₂.equation hw hx

end Ready

variable (c : Canvas)

/-! ### Algebraic identities -/

theorem dot_T (a : KV 4) : T ⬝ᵥ a = a 0 := single_one_dotProduct ..

theorem dot_Z (a : KV 4) : Z ⬝ᵥ a = a 3 := single_one_dotProduct ..

def piece (x : KV 4) : KMat 4 4 :=
  c.P x * spin (u x) (c.v x) * (c.P x)ᵀ

private theorem split_C (x : KV 4) :
    ∃ d : K, c.C x = c.drop x + c.piece x + d • TT := by
  refine ⟨-(c.L x (c.drop x) / c.L x TT) + ((n x ⬝ᵥ c.F x) / c.L x TT)
    - (c.L x (c.piece x) / c.L x TT),?_⟩
  rw [sub_smul,add_smul,neg_smul]
  simp only [piece,C,base,tie,ink,sub_eq_add_neg]
  ac_rfl

private theorem symm_add (a b : KV 4) : (vecMulVec a b + vecMulVec b a).IsSymm := by
  rw [Matrix.IsSymm,transpose_add,transpose_vecMulVec,transpose_vecMulVec,add_comm]

theorem symmC (x : KV 4) : (c.C x).IsSymm := by
  have s : (spin (u x) (c.v x)).IsSymm :=
    (symm_add _ _).sub (isSymm_one.smul _)
  have t : TT.IsSymm := transpose_vecMulVec T T
  obtain ⟨d,e⟩ := c.split_C x
  rw [e]
  refine .add (.add ((symm_add _ _).smul _) ?_) (t.smul d)
  rw [piece,Matrix.IsSymm,transpose_mul,transpose_transpose,transpose_mul,s.eq,mul_assoc]

theorem symmB (x : KV 4) : (c.B x).IsSymm := (c.symmC x).smul _

private theorem L_tie (e : c.L x TT ≠ 0) (A) : c.L x (c.tie x A) = 0 := by
  rw [tie,(c.linearL x).sub,(c.linearL x).smul,smul_eq_mul,div_mul_cancel₀ _ e,sub_self]

theorem balance (e : c.L x TT ≠ 0) : c.L x (c.C x) = n x ⬝ᵥ c.F x := by
  rw [C,base,ink,(c.linearL x).add,c.L_tie e,add_zero,(c.linearL x).add,
    c.L_tie e,zero_add,(c.linearL x).smul,smul_eq_mul,div_mul_cancel₀ _ e]

private theorem outer (a b w : KV 4) : vecMulVec a b *ᵥ w = (b ⬝ᵥ w) • a := by
  rw [vecMulVec_mulVec,op_smul_eq_smul]

private def cut (a b : KV 4) (d : K) : KMat 4 4 :=
  1 - d⁻¹ • vecMulVec a b

private theorem cut_eq (a b : KV 4) (d : K) (v : KV 4) :
    (cut a b d)ᵀ *ᵥ v = v - (d⁻¹ * (a ⬝ᵥ v)) • b := by
  rw [cut,transpose_sub,transpose_one,transpose_smul,transpose_vecMulVec,
    sub_mulVec,one_mulVec,smul_mulVec,outer,smul_smul]

private theorem P_eq (x v : KV 4) :
    (c.P x)ᵀ *ᵥ v =
      (cut Z (n x) (x 3))ᵀ *ᵥ (v - ((c.k x 0)⁻¹ * v 0) • c.k x) := by
  rw [P, transpose_mul,← mulVec_mulVec, ← dot_T v, ← cut_eq]
  rfl

private theorem Ph {v : KV 4} (x) (h : v 0 = 0) (z : v 3 = 0) : (c.P x)ᵀ *ᵥ v = v := by
  rw [c.P_eq,h,mul_zero,zero_smul,sub_zero,cut_eq,dot_Z,z,mul_zero,zero_smul,sub_zero]

private theorem Pn (hx : Inside x) : (c.P x)ᵀ *ᵥ n x = 0 := by
  rw [c.P_eq,show n x 0 = 0 from rfl,mul_zero,zero_smul,sub_zero,
    cut_eq,dot_Z,show n x 3 = x 3 from rfl,inv_mul_cancel₀ hx.zn,one_smul,sub_self]

private theorem Pk (hk : c.k x 0 ≠ 0) : (c.P x)ᵀ *ᵥ c.k x = 0 := by
  rw [c.P_eq,inv_mul_cancel₀ hk,one_smul,sub_self,mulVec_zero]

private theorem test (x a b : KV 4) :
    (c.P x *ᵥ a) ⬝ᵥ b = ((c.P x)ᵀ *ᵥ b) ⬝ᵥ a := by
  rw [dotProduct_comm,dotProduct_mulVec,mulVec_transpose]

private theorem mul_null {w : KV 4} (hw : (c.P x)ᵀ *ᵥ w = 0) :
    ∃ d : K, c.C x *ᵥ w = ((c.m x / c.k x 0) * w 0) • (c.P x *ᵥ u x) +
      (d * w 0) • T := by
  obtain ⟨d,e⟩ := c.split_C x
  refine ⟨d,?_⟩
  rw [e,add_mulVec,add_mulVec,piece,← mulVec_mulVec,hw,mulVec_zero,add_zero,
    drop,smul_mulVec,add_mulVec,outer,outer,c.test,hw,zero_dotProduct,zero_smul,
    zero_add,dot_T,smul_smul,TT,smul_mulVec,outer,dot_T,smul_smul]

theorem tangential (hx : Inside x) : c.C x *ᵥ n x = 0 := by
  obtain ⟨_,e⟩ := c.mul_null (c.Pn hx)
  simpa only [show n x 0 = 0 from rfl,mul_zero,zero_smul,add_zero] using e

def Horiz (i : Fin 4) : Prop := i = 1 ∨ i = 2

variable {i j : Fin 4}

private theorem Ph' (x) (hi : Horiz i) : (c.P x)ᵀ *ᵥ axis i = axis i := by
  rcases hi with rfl|rfl <;> apply c.Ph <;> simp [axis]

private theorem horiz (x a : KV 4) (hi : Horiz i) : (c.P x *ᵥ a) i = a i := by
  have e := c.test x a (axis i)
  rwa [c.Ph' _ hi,dotProduct_single_one,single_one_dotProduct] at e

private theorem T_zero (hi : Horiz i) : T i = 0 := by
  rcases hi with rfl|rfl <;> simp [T,axis]

theorem current (hk : c.k x 0 ≠ 0) (hi : Horiz i) :
    (c.C x *ᵥ c.k x) i = c.m x * x i := by
  obtain ⟨_,e⟩ := c.mul_null (c.Pk hk)
  rw [e,div_mul_cancel₀ _ hk,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    T_zero hi,smul_zero,add_zero,c.horiz _ _ hi]
  rcases hi with rfl|rfl <;> rfl

theorem block (x : KV 4) (hi : Horiz i) (hj : Horiz j) :
    c.C x i j = spin (u x) (c.v x) i j := by
  have hp : c.piece x i j = spin (u x) (c.v x) i j := by
    suffices (c.piece x *ᵥ axis j) i = (spin (u x) (c.v x) *ᵥ axis j) i by
      rw [mulVec_single_one,mulVec_single_one] at this
      exact this
    rw [piece,← mulVec_mulVec,c.Ph' _ hj,← mulVec_mulVec,c.horiz _ _ hi]
  obtain ⟨_,e⟩ := c.split_C x
  rw [e]
  simp [hp,TT,drop,vecMulVec_apply,T_zero hi,T_zero hj]

end Canvas
end

/-! ### Symmetries -/

open Matrix Ell

variable [Zoom]

inductive Action
  | shift (t : K)
  | rot (z : K)
  | rev

namespace Action

def pt : Action → KV 4 → KV 4
  | shift t => AxK.shiftT t
  | rot z => AxK.rot z
  | rev => AxK.rev

def R : Action → KMat 4 4
  | shift _ => 1
  | rot z => AxK.rotM z
  | rev => AxK.revM

def sign : Action → K
  | shift _ => 1
  | rot _ => 1
  | rev => -1

def time : Action → K
  | shift t => t
  | rot _ => 0
  | rev => 0

variable (a : Action)

def V : KV 4 →ₗ[K] KV 4 := mulVecLin a.R

def M : KMat 4 4 →ₗ[K] KMat 4 4 where
  toFun A := a.R * A * a.Rᵀ
  map_add' A B := by rw [mul_add,add_mul]
  map_smul' c A := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem V_eq (x) : a.V x = a.R *ᵥ x := rfl

theorem M_eq (A) : a.M A = a.R * A * a.Rᵀ := rfl

private theorem cases_sign : a.sign = 1 ∨ a.sign = -1 := by cases a <;> simp [sign]

theorem cancel (z : K) : a.sign * (a.sign * z) = z := by
  rcases a.cases_sign with h|h <;> simp [h]

theorem square (z : K) : (a.sign * z)^2 = z^2 := by
  rcases a.cases_sign with h|h <;> simp [h]

variable [AxK.Theory]

theorem ortho : a.R * a.Rᵀ = 1 := by
  cases a
  · simp [R]
  · rw [R,AxK.transpose_rotM, ← AxK.rotM_add, add_neg_cancel, AxK.rotM_zero]
  · rw [R,AxK.transpose_revM, AxK.revM_mul_self]

theorem affine (x) : a.pt x = a.V x + a.time • T := by
  cases a
  · rw [pt,AxK.shiftT_eq_add_smul,V_eq,R,one_mulVec,time,AxK.dt_eq]; rfl
  · rw [pt,V_eq,R,AxK.rotM_mulVec,time,zero_smul,add_zero]
  · rw [pt,V_eq,R,AxK.revM_mulVec,time,zero_smul,add_zero]

theorem timeV (x) : a.V x 0 = a.sign * x 0 := by
  cases a
  · rw [V_eq,R,one_mulVec,sign,one_mul]
  · rw [V_eq,R,AxK.rotM_mulVec,sign,one_mul]; rfl
  · rw [V_eq,R,AxK.revM_mulVec,sign,neg_one_mul]; rfl

theorem zV (x) : a.V x 3 = a.sign * x 3 := by
  cases a
  · rw [V_eq,R,one_mulVec,sign,one_mul]
  · rw [V_eq,R,AxK.rotM_mulVec,sign,one_mul]; rfl
  · rw [V_eq,R,AxK.revM_mulVec,sign,neg_one_mul]; rfl

theorem time_pt (x) : a.pt x 0 = a.sign * x 0 + a.time := by
  simp [a.affine,a.timeV,T,axis]

theorem z_pt (x) : a.pt x 3 = a.sign * x 3 := by
  simp [a.affine,a.zV,T,axis]

theorem ortho' : a.Rᵀ * a.R = 1 := mul_eq_one_comm.mp a.ortho

theorem dot (x y) : a.V x ⬝ᵥ a.V y = x ⬝ᵥ y := by
  rw [V_eq,V_eq,dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,a.ortho',one_mulVec]

private theorem surj : Function.Surjective a.V :=
  fun x => ⟨a.Rᵀ *ᵥ x,by rw [V_eq,mulVec_mulVec,a.ortho,one_mulVec]⟩

private theorem test {v w : KV 4} (h : ∀ x, v ⬝ᵥ a.V x = w ⬝ᵥ a.V x) : v = w := by
  funext i
  obtain ⟨x,e⟩ := a.surj (axis i)
  simpa [e,axis] using h x

theorem VT : a.V T = a.sign • T := by
  apply a.test
  intro x
  rw [a.dot,smul_dotProduct,Canvas.dot_T,Canvas.dot_T,a.timeV,smul_eq_mul,a.cancel]

theorem VZ : a.V Z = a.sign • Z := by
  apply a.test
  intro x
  rw [a.dot,smul_dotProduct,Canvas.dot_Z,Canvas.dot_Z,a.zV,smul_eq_mul,a.cancel]

theorem mv (A x) : a.M A *ᵥ a.V x = a.V (A *ᵥ x) := by
  rw [M_eq,V_eq,V_eq,mulVec_mulVec,mul_assoc,a.ortho',mul_one,mulVec_mulVec]

theorem col (A) : a.M A *ᵥ T = a.sign • a.V (A *ᵥ T) := by
  rw [← a.mv,a.VT,mulVec_smul]
  rcases a.cases_sign with h|h <;> simp [h]

theorem entry (A) : a.M A 0 0 = A 0 0 := by
  have e := congrFun (a.col A) 0
  rw [Pi.smul_apply,a.timeV, smul_eq_mul,a.cancel,T, mulVec_single_one,mulVec_single_one] at e
  exact e

theorem trace (A) : (a.M A).trace = A.trace := by
  rw [M_eq,trace_mul_cycle,a.ortho',one_mul]

theorem one : a.M 1 = 1 := by rw [M_eq,mul_one,a.ortho]

theorem mul (A B) : a.M (A*B) = a.M A * a.M B := by
  rw [M_eq,M_eq,M_eq,← mul_assoc _ _ a.Rᵀ,← mul_assoc _ _ B,mul_assoc _ a.Rᵀ,
    ← mul_assoc a.Rᵀ a.R,a.ortho',one_mul]

omit [AxK.Theory] in
theorem transpose (A) : a.M Aᵀ = (a.M A)ᵀ := by
  simp [M_eq,transpose_mul,mul_assoc]

omit [AxK.Theory] in
theorem prod (x y) : a.M (vecMulVec x y) = vecMulVec (a.V x) (a.V y) := by
  rw [M_eq,V_eq,V_eq,mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

theorem MTT : a.M TT = TT := by
  rw [TT,a.prod,a.VT,smul_vecMulVec,vecMulVec_smul]
  rcases a.cases_sign with h|h <;> simp [h]

theorem Mspin (x y) : a.M (spin x y) = spin (a.V x) (a.V y) := by
  rw [spin,spin,map_sub,map_add,a.prod,a.prod,map_smul,a.one,a.dot]

theorem rad_pt (x) : rad (a.pt x) = rad x := by
  rw [← radius,← radius]
  cases a
  · rw [pt,AxK.srad_shiftT]
  · rw [pt,AxK.srad_rot]
  · rw [pt,AxK.srad_rev]

theorem inside {x} (hx : Inside x) : Inside (a.pt x) := by
  constructor
  · rw [a.rad_pt]; exact hx.low
  · rw [a.rad_pt]; exact hx.high
  · rw [a.z_pt,a.square]; exact hx.z

theorem rho_pt (x) : ρ (a.pt x) = ρ x := by
  rw [ρ,ρ,a.z_pt]
  rcases a.cases_sign with h|h <;> simp [h]

theorem n_pt (x) : n (a.pt x) = a.V (n x) := by
  have e (x) : n x = x - x 0 • T := by
    funext i
    rcases four i with rfl|rfl|rfl|rfl <;> simp [n,T,axis]
  rw [e,e,map_sub,map_smul,a.VT,a.time_pt,a.affine,add_smul,add_sub_add_right_eq_sub,
    smul_smul,mul_comm a.sign]

theorem u_pt (x) : u (a.pt x) = a.V (u x) := by
  have e (x) : u x = n x - x 3 • Z := by
    funext i
    rcases four i with rfl|rfl|rfl|rfl <;> simp [n,u,Z,axis]
  rw [e,e,map_sub,map_smul,a.VZ,a.z_pt,a.n_pt,smul_smul,mul_comm a.sign]

theorem turn {x} (hx : Inside x) (t) :
    contract t (a.pt x) = a.pt (contract t x) := by
  have er := a.rad_pt x
  rw [rad,a.z_pt,a.square,rad] at er
  have ez : contract t (a.pt x) 3 = a.sign * contract t x 3 := by
    rw [z_c,z_c,root,a.z_pt,a.square,add_right_cancel er,← root]
    rcases a.cases_sign with h|h
    · simp [h]
    · simp only [h,neg_one_mul,neg_lt_zero]
      rcases hx.zn.lt_or_gt with l|l
      · rw [ite_eq_right l.not_gt,ite_eq_left l,neg_neg]
      · rw [ite_eq_left l,ite_eq_right l.not_gt]
  have e (x) : contract t x = x 0 • T + t • u x + contract t x 3 • Z := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply]
    rcases four i with rfl|rfl|rfl|rfl <;> simp [T,Z,axis,u,time_c,x_c,y_c]
  rw [a.affine (contract t x), e,e x,map_add,map_add,map_smul,map_smul,map_smul,
    a.VT,a.VZ,smul_smul,smul_smul,ez,a.time_pt,a.u_pt,add_smul,
    mul_comm (x 0),mul_comm (contract t x 3)]
  rw [add_right_comm _ (a.time • T), add_right_comm _ (a.time • T)]

theorem matrix {g : KFieldM} (hg : KSymM g) (x) :
    g (a.pt x) = a.M (g x) := by
  cases a
  · rw [pt,M_eq,R,(hg.toric x).time,one_mul,transpose_one,mul_one]
  · exact (hg.toric x).axial _
  · rw [pt,M_eq,R,AxK.transpose_revM]
    exact hg.rev _

omit [AxK.Theory] in
theorem vector {f : KFieldV} (hf : KSymV f) (x) :
    f (a.pt x) = a.V (f x) := by
  cases a
  · rw [pt,V_eq,R,hf.time x,one_mulVec]
  · exact hf.axial _ _
  · exact hf.rev _

omit [AxK.Theory] in
theorem scalar {w : ℝ} {r} {c} (hc : Mask w r c) (x) : c (a.pt x) = c x := by
  cases a
  · exact hc.time _ _
  · exact hc.axial _ _
  · exact hc.rev _

theorem toSym {g : KFieldM} (hg : ∀ x, (g x).IsSymm)
    (h : ∀ (a : Action) x, g (a.pt x) = a.M (g x)) : KSymM g where
  symm := hg
  toric x := by
    refine ⟨fun t => ?_, fun z => h (rot z) x⟩
    simpa [pt,M_eq,R] using h (shift t) x
  rev x := by
    unfold AxK.ReversibleAt
    simpa only [pt,M_eq,R,AxK.transpose_revM] using h rev x

variable [GenericTheory] [IntegrationTheory] [SolveTheory]

theorem euler {w : ℝ} {r} {p} {e : Euler} (he : e.Ready w r p)
    (hf : ∀ x, Inside x → e.f (a.pt x) = a.V (e.f x))
    (hu : ∀ x, e.u (a.pt x) = a.V (e.u x))
    (hm : ∀ x v z, e.M (a.pt x) (a.V v) (a.V z) = a.V (e.M x v z))
    {x} (hx : Inside x) :
    e.y (a.pt x) = a.V (e.y x) := by
  refine (he.intertwine hx (a.inside hx) a.V ?_ ?_).symm
  · intro t ht
    rw [a.turn hx,hf _ (hx.maps ht)]
  · intro t _ v
    rw [a.turn hx,hu,hm]

end Action

namespace Canvas

def NaturalΓ (g : KFieldM) : Prop :=
  ∀ (a : Action) x B, Γ g (a.pt x) (a.M B) = a.V (Γ g x B)

structure Setup (c : Canvas) (w : ℝ) (r : Probes) (p : ℝ) : Prop
    extends c.Ready w r p where
  budget : 0 ≤ w
  symmetrized : KSymM c.g
  symmetrizedForce : KSymV c.f
  natural : NaturalΓ c.g

namespace Setup

variable {w p : ℝ} {r} {c : Canvas} (h : c.Setup w r p)
variable [AxK.Theory] (a : Action) {x : KV 4}

include h

theorem k_pt (x) : c.k (a.pt x) = a.sign • a.V (c.k x) := by
  rw [k,a.matrix h.symmetrized,a.col,k]

theorem k0_pt (x) : c.k (a.pt x) 0 = c.k x 0 := by
  rw [h.k_pt,Pi.smul_apply,a.timeV,smul_eq_mul,a.cancel]

theorem F_pt (x) : c.F (a.pt x) = a.V (c.F x) := by
  rw [F,F,a.vector h.symmetrizedForce,map_smul,a.rho_pt]

theorem P_pt (x) : c.P (a.pt x) = a.M (c.P x) := by
  rw [P,h.k0_pt,h.k_pt,a.z_pt,a.n_pt,P,a.mul,map_sub,map_sub,a.one,
    map_smul,map_smul,a.prod,a.prod,a.VT,a.VZ,smul_vecMulVec,smul_vecMulVec,vecMulVec_smul]
  rcases a.cases_sign with e|e <;> simp [e]

theorem L_pt (x A) : c.L (a.pt x) (a.M A) = c.L x A := by
  rw [L,L,a.n_pt,h.natural,a.dot,a.trace,a.entry]

theorem LT_pt (x) : c.L (a.pt x) TT = c.L x TT := by
  simpa only [a.MTT] using h.L_pt a x TT

theorem tie_pt (x A) : c.tie (a.pt x) (a.M A) = a.M (c.tie x A) := by
  rw [tie,tie,h.L_pt,h.LT_pt,map_sub,map_smul,a.MTT]

theorem ink_pt (x y z) : c.ink (a.pt x) (a.V y) (a.V z) = a.M (c.ink x y z) := by
  rw [ink,ink, ← h.tie_pt,a.mul,a.mul,a.Mspin,h.P_pt,a.transpose]

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [SolveTheory]

theorem m_pt (hx : Inside x) : c.m (a.pt x) = a.sign * c.m x := by
  have hf : ∀ x, Inside x → c.first.f (a.pt x) = a.V (c.first.f x) := by
    intro y _
    simp only [first,h.k_pt,h.F_pt,smul_dotProduct,a.dot,map_smul,a.VT,
      smul_eq_mul,smul_smul]
    rw [mul_comm]
  rw [m,m,a.euler h.step₁ hf (fun _ => (map_zero a.V).symm)
    (fun _ _ _ => (map_zero a.V).symm) hx,a.timeV]

theorem drop_pt (hx : Inside x) : c.drop (a.pt x) = a.M (c.drop x) := by
  rw [drop,drop,h.m_pt a hx,h.k0_pt,h.P_pt,a.u_pt,a.mv,
    map_smul,map_add,a.prod,a.prod,a.VT,smul_vecMulVec,vecMulVec_smul,
    ← smul_add,smul_smul,mul_div_assoc,mul_comm a.sign]

theorem base_pt (hx : Inside x) : c.base (a.pt x) = a.M (c.base x) := by
  rw [base,base,h.drop_pt a hx,h.tie_pt,h.F_pt,a.n_pt,a.dot,h.LT_pt,map_add,map_smul,a.MTT]

theorem v_pt (hx : Inside x) : c.v (a.pt x) = a.V (c.v x) := by
  refine a.euler h.step₂ ?_ a.u_pt ?_ hx
  · intro y hy
    simp only [second,h.F_pt,h.base_pt a hy,h.natural a,map_sub]
  · intro y b z
    simp only [second,dye,h.ink_pt,h.natural a,map_neg]

theorem C_pt (hx : Inside x) : c.C (a.pt x) = a.M (c.C x) := by
  rw [C,C,h.base_pt a hx,a.u_pt,h.v_pt a hx,h.ink_pt,map_add]

theorem B_pt (hx : Inside x) : c.B (a.pt x) = a.M (c.B x) := by
  rw [B,B,a.rho_pt,h.C_pt a hx,map_smul]

theorem B_time (hx : Inside x) (t) : c.B (AxK.shiftT t x) = c.B x := by
  simpa [Action.pt, Action.M_eq, Action.R] using h.B_pt (.shift t) hx

theorem v_rot (hx : Inside x) (t) : c.v (AxK.rot t x) = AxK.rot t (c.v x) := by
  rw [← AxK.rotM_mulVec t (c.v x)]
  exact h.v_pt (.rot t) hx

end Setup
end Canvas

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Cap
