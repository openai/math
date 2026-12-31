module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Modal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.ModalGauge
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Liouville

/-!
# Polar modes

We construct a conserved mass charge in the monopole, and prove that polar modes of
zero charge satisfying the estimates are pure gauge. In ℓ ≥ 2 we pass through the
Zerilli equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Modal

set_option autoImplicit false

noncomputable section

open Dir Bi Slot
variable [Strip]

/-!
# Polar monopole

We reduce to a single mass term in one step. For this,
a gauge parameter is obtained by integrating a closed pair.
-/

namespace Monopole
attribute [local irreducible] D N eig
variable {a : A Scalar}

lemma potential (he : a.mirror = a) (hs : Solution 0 a) :
    ∃ g, Regular 3 g ∧ D g + F*g = a d n + a p nq ∧ N g + g = a n n := by
  let u := a d n + a p nq
  let v := a n n
  have hu : Regular 2 u := ((hs.reg d n).add (hs.reg p nq)).of_le (by decide)
  have hv : Regular 2 v := (hs.reg n n).of_le (by decide)
  have link : D v - N u + x*v = 0 := by
    rw [show N u = _ from map_add N _ _]
    -- W_np,nq gives N(a_p,nq) + x*v + a_n,dn = 0.
    have w : N (a p nq) + x*v + a n dn = 0 := by
      strip_ring [!eig_zero, congrFun (congrFun he n) pq, hs.eqn.nn]
    strip_ring [w, hs.eqn.tor dn n]
  have closed : D (r*v) - N (r*u) + r*u + (x-F)*(r*v) = 0 := by
    rw [D_mul r_regular (hv.of_le (by decide)), N_mul r_regular (hu.of_le (by decide)), D_r, N_r]
    strip_ring [link]
  obtain ⟨f,hf,hd,hn⟩ := exists_primitive (r_regular.mul hu) (r_regular.mul hv)
    (by decide) (by decide) closed
  refine ⟨x*f, x_regular.mul hf, ?_, ?_⟩
  · rw [D_mul x_regular (hf.of_le (by decide)), D_x, hd]
    strip_ring [x_mul_r]
  · rw [N_mul x_regular (hf.of_le (by decide)), N_x, hn]
    strip_ring [x_mul_r]

def row (s t k : Scalar) : Z Scalar
  | vec .d => s
  | vec .n => t
  | rot .dn => k
  | _ => 0

def angular (c : Scalar) : Z Scalar
  | rot .dq => c
  | _ => 0

def reduced (s t i j c : Scalar) : A Scalar
  | d => row s 0 i
  | n => row t 0 j
  | p => angular c
  | q => (angular c).mirror

lemma pattern (he : a.mirror = a) (hm : A.Moded 0 a)
    (hd : a d n = 0) (hn : a n n = 0)
    (hh : a p q = 0) (hw : a p nq = 0) :
    ∃ s t i j c, a = reduced s t i j c := by
  have hp : a p = angular (a p dq) := by
    funext k
    cases k with
    | vec l | rot l =>
      cases l <;> first | rfl | exact hh | exact hw | exact hm _ _ (by decide)
  have hq : a q = (angular (a p dq)).mirror := by
    rw [← hp]
    exact congrFun he.symm q
  have hd' : a d pq = 0 := by strip_ring [congrFun (congrFun he d) pq]
  have hn' : a n pq = 0 := by strip_ring [congrFun (congrFun he n) pq]
  refine ⟨a d d, a n d, a d dn, a n dn, a p dq, ?_⟩
  funext l
  cases l with
  | p => exact hp
  | q => exact hq
  | d | n =>
    funext k
    cases k with
    | vec l | rot l =>
      cases l <;>
        first | rfl | exact hd | exact hn | exact hd' | exact hn' | exact hm _ _ (by decide)

lemma reduced_result (he : a.mirror = a) (hs : RegSolution 0 a)
    (hd : a d n = 0) (hn : a n n = 0)
    (hh : a p q = 0) (hw : a p nq = 0) :
    (∀ y y', mass a y = mass a y') ∧ (mass a = 0 → a = 0) := by
  obtain ⟨s,t,i,j,c,rfl⟩ := pattern he hs.mode hd hn hh hw
  have e := hs.eqn
  have d0 : D (0 : Scalar) = 0 := map_zero _
  have n0 : N (0 : Scalar) = 0 := map_zero _
  have : s = c := by strip_ring [d0, e.tor dp q]
  have : t = 0 := by strip_ring [n0, e.tor np q]
  have : j = 0 := by strip_ring [n0, e.nn]
  subst s t j
  have : i = -c := by strip_ring [d0, e.diag, e.tr]
  subst i
  have dc : D c = -(F*c) := by strip_ring [e.dd]
  have nc : N c = -c := by strip_ring [d0, e.sym np dq]

  have mass_eq : mass (reduced c 0 (-c) 0 c) = r*c := by strip_ring
  rw [mass_eq]
  constructor
  · have hc : Regular 1 c := (hs.reg p dq).of_le (by decide)
    refine constant_of_DN_zero (r_regular.mul hc) ?_ ?_
    · rw [D_mul r_regular hc, D_r, dc]
      strip_ring
    · rw [N_mul r_regular hc, N_r, nc]
      strip_ring
  · intro h
    have hc : c = 0 := by rw [← one_mul c, ← x_mul_r, mul_assoc, h, mul_zero]
    rw [hc]
    funext l k
    cases k with
    | vec m | rot m => cases l <;> cases m <;> strip_ring

public theorem solve (he : a.mirror = a) (hs : Solution 0 a) :
    (∀ y y', mass a y = mass a y') ∧
    (mass a = 0 → ∃ z : Z Scalar, z.mirror = z ∧ Primitive 0 a z) := by
  obtain ⟨g,hg,dg,ng⟩ := potential he hs
  let z := row (a p q - F*g) g (-(a p nq) - x*g)
  have zm : Z.Moded 0 z := by
    rintro (i | i) h <;> cases i <;> first | rfl | exact False.elim ((by decide : ¬0 < 0) h)
  have zr : ∀ k, Regular 3 (z k) := by
    have h₁ := (hs.reg p q).sub (F_regular.mul hg)
    have h₂ := (hs.reg p nq).neg.sub (x_regular.mul hg)
    rintro (i | i) <;> cases i <;>
      first | exact h₁ | exact hg | exact h₂ | exact Regular.zero
  have ze : z.mirror = z := by
    funext k
    cases k with
    | vec i | rot i => cases i <;> strip_ring

  let b := a - (scalarOps 0).gauge z
  have hd : b d n = 0 := by strip_ring [dg]
  have hn : b n n = 0 := by strip_ring [ng]
  have hh : b p q = 0 := by strip_ring
  have hw : b p nq = 0 := by strip_ring
  have hmass : mass a = mass b := by strip_ring
  have be : b.mirror = b := by unfold b; rw [A.mirror_sub, he, gauge_even 0 ze]
  obtain ⟨const,zero⟩ := reduced_result be (hs.sub_gauge zm zr) hd hn hh hw
  rw [hmass]
  exact ⟨const, fun h => ⟨z, ze, primitive_of_sub_zero zm zr (zero h)⟩⟩

end Monopole

namespace Polar
open scoped SmoothBranching.RealArith

/-!
# Polar angular gauge

For every polar mode ℓ≥1 we use the same algebraic gauge. Of the ten
slots of the P-component of the connection one-form, we set the following
six to zero:

  d, n, q, dn, dq, nq.

The gauge-fixing matrix has determinant up to sign L M², where
L=ℓ(ℓ+1)/2, M=L−1+3x.

This leaves the three spin-two slots and the pq slot free. It works
particularly well with the mixed components of the Weyl equations:
the same matrix is inverted again to determine the D and N components.
The p slot of the P-component will be a multiple of the Zerilli scalar.
-/

/-- The eigenvalue, viewed as a constant function. -/
def L (ℓ : ℕ) : Scalar := fun _ => eig ℓ

def K (ℓ : ℕ) := L ℓ - 1

def M (ℓ : ℕ) := K ℓ + 3 * x

def C (ℓ : ℕ) := K ℓ * (M ℓ)⁻¹

omit [Strip] in
lemma eig_one_le (j : ℕ) : 1 ≤ eig (j+1) := by
  unfold eig; push_cast; rarith [Nat.cast_nonneg (α := ℝ) j, sq_nonneg (j : ℝ)]

omit [Strip] in
lemma eig_high (j : ℕ) : 1 < eig (j+2) := by
  unfold eig; push_cast; rarith [Nat.cast_nonneg (α := ℝ) j, sq_nonneg (j : ℝ)]

attribute [local irreducible] D N eig

lemma L_inv (j : ℕ) : L (j+1) * (L (j+1))⁻¹ = 1 :=
  funext fun _ => mul_inv_cancel₀ (zero_lt_one.trans_le (eig_one_le j)).ne'

omit [Strip] in
lemma denominator_pos (j : ℕ) (z : ℝ) (hz : 0 < z) :
    0 < eig (j+1) - 1 + 3*z := by
  rarith [eig_one_le j, hz]

lemma M_ne (j : ℕ) (y : Base) : M (j+1) y ≠ 0 :=
  (denominator_pos j _ (x_pos y)).ne'

lemma M_inv (j : ℕ) : M (j+1) * (M (j+1))⁻¹ = 1 :=
  funext fun y => mul_inv_cancel₀ (M_ne j y)

lemma M_C (j : ℕ) : M (j+1) * C (j+1) = K (j+1) := by
  strip_ring [M_inv j]

/-- Six components (also used to store a mirror-even row). -/
@[ext (iff := false)]
structure Row where
  zd : Scalar
  zn : Scalar
  za : Scalar
  zdn : Scalar
  zda : Scalar
  zna : Scalar

instance : Zero Row := ⟨⟨0,0,0,0,0,0⟩⟩

def slice (z : Z Scalar) : Row :=
  ⟨z d, z n, z q, z dn, z dq, z nq⟩

def Row.even (v : Row) : Z Scalar
  | vec d => v.zd
  | vec n => v.zn
  | vec p | vec q => v.za
  | rot dn => v.zdn
  | rot dp | rot dq => v.zda
  | rot np | rot nq => v.zna
  | rot pq => 0

lemma Row.even_mirror (v : Row) : v.even.mirror = v.even := by
  funext k
  cases k with
  | vec i => cases i <;> rfl
  | rot i => cases i <;> first | rfl | exact neg_zero

lemma even_slice {z : Z Scalar} (hz : z.mirror = z) : (slice z).even = z := by
  funext k
  have h := congrFun hz k
  cases k with
  | vec i | rot i =>
    cases i <;> first | rfl | exact h | strip_ring [h]

def matrix (ℓ : ℕ) (v : Row) : Row :=
  slice ((scalarOps ℓ).gauge v.even p)

/-- Invert the angular gauge matrix. -/
def solve (ℓ : ℕ) (v : Row) : Row :=
  let zd := (M ℓ)⁻¹ * ((L ℓ - F) * v.zd + F * (F * v.zn - v.za + v.zdn) - v.zda)
  let zn := (M ℓ)⁻¹ * (v.zd + (L ℓ - F) * v.zn - v.za - v.zdn - v.zna)
  let za := (L ℓ)⁻¹ * (zd + F * zn - v.za)
  let zda := zd - F * za - v.zd
  let zna := zn - za - v.zn
  ⟨zd, zn, za, v.zdn + zda - F * zna, zda, zna⟩

lemma matrix_solve (j : ℕ) (v : Row) :
    matrix (j+1) (solve (j+1) v) = v := by
  apply Row.ext <;> strip_ring [L_inv j, M_inv j]

lemma solve_matrix (j : ℕ) (v : Row) :
    solve (j+1) (matrix (j+1) v) = v := by
  apply Row.ext <;> strip_ring [L_inv j, M_inv j]

lemma solve_zero (ℓ : ℕ) : solve ℓ 0 = 0 := by
  apply Row.ext <;> strip_ring

structure Controlled (f : Scalar) : Prop where
  reg : Regular 3 f
  bdd : Bdd f

namespace Controlled

variable {f g : Scalar}

lemma add (hf : Controlled f) (hg : Controlled g) : Controlled (f + g) :=
  ⟨hf.reg.add hg.reg, hf.bdd.add hg.bdd⟩

lemma sub (hf : Controlled f) (hg : Controlled g) : Controlled (f - g) :=
  ⟨hf.reg.sub hg.reg, hf.bdd.sub hg.bdd⟩

lemma mul (hf : Controlled f) (hg : Controlled g) : Controlled (f * g) :=
  ⟨hf.reg.mul hg.reg, hf.bdd.mul hg.bdd⟩

lemma const (c : ℝ) : Controlled (fun _ => c) := ⟨.const c, .const c⟩

lemma reg_one (hf : Controlled f) : Regular 1 f := hf.reg.of_le (by decide)

end Controlled

lemma controlled_M (ℓ : ℕ) : Controlled (M ℓ) :=
  (Controlled.const (eig ℓ - 1)).add ((Controlled.const 3).mul ⟨x_regular, bdd_x⟩)

lemma controlled_M_inv (j : ℕ) : Controlled (M (j+1))⁻¹ :=
  ⟨(controlled_M _).reg.inv (M_ne j),
    Bdd.comp_x ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀
      fun z hz => (denominator_pos j z hz.1).ne')⟩

lemma controlled_C (j : ℕ) : Controlled (C (j+1)) :=
  (Controlled.const (eig (j+1) - 1)).mul (controlled_M_inv j)

lemma controlled_solve (j : ℕ) (z : Z Scalar) (hz : ∀ k, Controlled (z k)) (k : Slot) :
    Controlled ((solve (j+1) (slice z)).even k) := by
  let w := solve (j+1) (slice z)
  have hF : Controlled F := ⟨F_regular, bdd_F⟩
  have hM := controlled_M_inv j
  have hLF := (Controlled.const (eig (j+1))).sub hF
  have hd : Controlled w.zd :=
    hM.mul (((hLF.mul (hz d)).add
      (hF.mul (((hF.mul (hz n)).sub (hz q)).add (hz dn)))).sub (hz dq))
  have hn : Controlled w.zn :=
    hM.mul (((((hz d).add (hLF.mul (hz n))).sub (hz q)).sub (hz dn)).sub (hz nq))
  have ha : Controlled w.za :=
    (Controlled.const (eig (j+1))⁻¹).mul ((hd.add (hF.mul hn)).sub (hz q))
  have hda : Controlled w.zda := (hd.sub (hF.mul ha)).sub (hz d)
  have hna : Controlled w.zna := (hn.sub ha).sub (hz n)
  have hdn : Controlled w.zdn := ((hz dn).add hda).sub (hF.mul hna)
  change Controlled (w.even k)
  cases k with
  | vec i | rot i =>
    cases i <;> dsimp only [Row.even]
    all_goals first | assumption | exact Controlled.const 0

/-- Remaining angular components after gauge fixing. -/
def angular (h u w s : Scalar) : Z Scalar
  | vec p => h
  | rot dp => u
  | rot np => w
  | rot pq => s
  | _ => 0

def raw (top bottom : Row) (h u w s : Scalar) : A Scalar
  | d => top.even
  | n => bottom.even
  | p => angular h u w s
  | q => (angular h u w s).mirror

def ansatz (ℓ : ℕ) (top bottom : Row) (h u w : Scalar) :=
  raw top bottom h u w (- (K ℓ * h))

lemma eq_raw {a : A Scalar} (he : a.mirror = a) (hs : slice (a p) = 0) :
    ∃ top bottom h u w s, a = raw top bottom h u w s := by
  have ep : a p = angular (a p p) (a p dp) (a p np) (a p pq) := by
    funext k
    cases k with
    | vec i =>
      cases i
      · exact congrArg Row.zd hs
      · exact congrArg Row.zn hs
      · rfl
      · exact congrArg Row.za hs
    | rot i =>
      cases i
      · exact congrArg Row.zdn hs
      · rfl
      · exact congrArg Row.zda hs
      · rfl
      · exact congrArg Row.zna hs
      · rfl
  refine ⟨slice (a d), slice (a n), a p p, a p dp, a p np, a p pq, ?_⟩
  funext i
  cases i
  · exact (even_slice (congrFun he d)).symm
  · exact (even_slice (congrFun he n)).symm
  · exact ep
  · exact (congrFun he q).symm.trans (congrArg Z.mirror ep)

lemma eq_ansatz (j : ℕ) {a : A Scalar} (he : a.mirror = a) (hs : slice (a p) = 0)
    (hw : IsWeyl ((scalarOps (j+1)).curl a)) :
    ∃ top bottom h u w, a = ansatz (j+1) top bottom h u w := by
  obtain ⟨top, bottom, h, u, w, s, rfl⟩ := eq_raw he hs
  have : s = - (K (j+1) * h) := by
    strip_ring [hw.tor pq p]
  subst s
  exact ⟨_, _, _, _, _, rfl⟩

lemma slice_sub {z z' : Z Scalar} (h : slice z = slice z') :
    slice (z - z') = 0 := by
  apply Row.ext
  · exact sub_eq_zero.mpr (congrArg Row.zd h)
  · exact sub_eq_zero.mpr (congrArg Row.zn h)
  · exact sub_eq_zero.mpr (congrArg Row.za h)
  · exact sub_eq_zero.mpr (congrArg Row.zdn h)
  · exact sub_eq_zero.mpr (congrArg Row.zda h)
  · exact sub_eq_zero.mpr (congrArg Row.zna h)

lemma all_Mode (j : ℕ) (z : Z Scalar) : Z.Moded (j+1) z := by
  intro k hk
  have : k.spin.natAbs ≤ 1 := by
    cases k with
    | vec i | rot i => cases i <;> decide
  omega

/-- Reduction: enough to show that there is no nonzero solution in the
ansatz. -/
lemma reduce_to_ansatz (j : ℕ)
    (vanish : ∀ top bottom h u w,
      RegSolution (j+1) (ansatz (j+1) top bottom h u w) →
      Estimates (j+1) (ansatz (j+1) top bottom h u w) →
      ansatz (j+1) top bottom h u w = 0)
    (a : A Scalar) (he : a.mirror = a)
    (ha : Solution (j+1) a) (hb : Estimates (j+1) a) :
    ∃ z : Z Scalar, z.mirror = z ∧ Primitive (j+1) a z := by
  let z := (solve (j+1) (slice (a p))).even
  have hz : z.mirror = z := Row.even_mirror _
  have hm := all_Mode j z
  have hc := controlled_solve j (a p) (fun k => ⟨ha.reg p k, hb.pb k⟩)
  have hr (k : Slot) : Regular 3 (z k) := (hc k).reg
  refine ⟨z, hz, primitive_of_sub_zero hm hr ?_⟩
  have ha' := ha.sub_gauge hm hr
  have hb' := hb.sub_gauge hr (fun k => (hc k).bdd)
  obtain ⟨top, bottom, h, u, w, eq⟩ := eq_ansatz j
    (by rw [A.mirror_sub, he, gauge_even _ hz])
    (slice_sub (matrix_solve j (slice (a p))).symm)
    ha'.eqn
  rw [eq] at ha' hb' ⊢
  exact vanish _ _ _ _ _ ha' hb'

/-!
# Polar mixed equations

In the above angular gauge, mixed components of the curvature
computed from the ansatz have a simple triangular structure. Six of
them (the same slice as the angular gauge) determine the two rows
algebraically; their coefficient matrix is exactly the angular gauge
matrix again. The others give differential relations among the three
remaining angular unknowns.
-/

lemma middle {c : W Scalar} (hc : IsWeyl c) (hp : c pq dn = 0) :
    c dp nq = c pq pq / 2 ∧ c np dq = c pq pq / 2 := by
  constructor <;>
    strip_ring [hp, hc.sym dn pq, hc.alt, hc.tr, hc.diag, hc.sym np dq]

section Rows

variable (j : ℕ) {v w : Row} {h u b : Scalar}
variable (hc : IsWeyl ((scalarOps (j+1)).curl (ansatz (j+1) v w h u b)))
include hc

lemma row_top :
    v = solve (j+1) ⟨0, 0, 0,
      -(K (j+1) * (u + F*h)), 0, L (j+1) * K (j+1) * h⟩ := by
  refine (solve_matrix j v).symm.trans ?_
  apply congrArg (solve (j+1))
  have mid := (middle hc (by strip_ring)).1
  have dz := map_zero (D (K := ℝ))
  apply Row.ext
  · strip_ring [dz, hc.tor dp d]
  · strip_ring [dz, hc.tor dp n]
  · strip_ring [dz, hc.tor dp q]
  · strip_ring [dz, hc.dP]
  · strip_ring [dz, hc.dd]
  · strip_ring [dz, mid]

lemma row_bottom :
    w = solve (j+1) ⟨0, 0, 0,
      K (j+1) * (b + h), L (j+1) * K (j+1) * h, 0⟩ := by
  refine (solve_matrix j w).symm.trans ?_
  apply congrArg (solve (j+1))
  have mid := (middle hc (by strip_ring)).2
  have nz := map_zero (N (K := ℝ))
  apply Row.ext
  · strip_ring [nz, hc.tor np d]
  · strip_ring [nz, hc.tor np n]
  · strip_ring [nz, hc.tor np q]
  · strip_ring [nz, hc.nP]
  · strip_ring [nz, mid]
  · strip_ring [nz, hc.nn]

lemma top_slots :
    v.za = -(C (j+1) * F * h) ∧
    v.zda = -(C (j+1) * F * u) := by
  rw [row_top j hc]
  constructor <;> strip_ring [L_inv j]

lemma bottom_slots :
    w.za = -(C (j+1) * h) ∧
    w.zda = C (j+1) * (F*b + (2*F - L (j+1))*h) := by
  rw [row_bottom j hc]
  constructor <;> strip_ring [L_inv j]

end Rows

lemma row_zero_even : (0 : Row).even = 0 := by
  funext k
  cases k with
  | vec i | rot i => cases i <;> rfl

lemma ansatz_zero (ℓ : ℕ) : ansatz ℓ 0 0 0 0 0 = 0 := by
  simp only [ansatz, mul_zero, neg_zero]
  funext i
  cases i
  · exact row_zero_even
  · exact row_zero_even
  · funext k
    cases k with
    | vec l | rot l => cases l <;> rfl
  · funext k
    cases k with
    | vec l | rot l => cases l <;> first | rfl | exact neg_zero

lemma reconstruct (j : ℕ) {v w : Row} {h u b : Scalar}
    (hc : IsWeyl ((scalarOps (j+1)).curl (ansatz (j+1) v w h u b)))
    (hh : h = 0) (hu : u = 0) (hb : b = 0) :
    ansatz (j+1) v w h u b = 0 := by
  have hv := row_top j hc
  have hw := row_bottom j hc
  subst h u b
  simp only [mul_zero, add_zero, neg_zero] at hv hw
  rw [hv.trans (solve_zero _), hw.trans (solve_zero _), ansatz_zero]

lemma dipole (v w : Row) (h u b : Scalar)
    (ha : RegSolution 1 (ansatz 1 v w h u b)) :
    ansatz 1 v w h u b = 0 :=
  reconstruct 0 ha.eqn (ha.mode p p (by decide)) (ha.mode p dp (by decide))
    (ha.mode p np (by decide))

/-- A closed subsystem sufficient for Zerilli evolution, the outgoing
Hessian formula, and reconstruction. -/
structure Reduced (ℓ : ℕ) (h u b α : Scalar) : Prop where
  ch : Controlled h
  cu : Controlled u
  cb : Controlled b
  dh : D h = -u - (1 + C ℓ)*F*h
  nh : N h = -b - (1 + C ℓ)*h
  nu : N u = C ℓ * (F*b + (2*F - L ℓ)*h) - x*h
  extreme : α = D u - x*u + C ℓ*F*u
  far : ∃ δ ∈ Set.Ioo (0:ℝ) 1, Far δ α

lemma reduced_high (j : ℕ) {v w : Row} {h u b : Scalar}
    (ha : RegSolution (j+2) (ansatz (j+2) v w h u b))
    (he : Estimates (j+2) (ansatz (j+2) v w h u b)) :
    Reduced (j+2) h u b ((scalarOps (j+2)).curl (ansatz (j+2) v w h u b) dp dp) := by
  obtain ⟨va, vda⟩ := top_slots (j+1) ha.eqn
  obtain ⟨wa, wda⟩ := bottom_slots (j+1) ha.eqn
  refine ⟨⟨ha.preg p, he.pb p⟩, ⟨ha.preg dp, he.pb dp⟩,
    ⟨ha.preg np, he.pb np⟩, ?_, ?_, ?_, ?_, he.far⟩
  · strip_ring [ha.eqn.tor dp p, va]
  · strip_ring [ha.eqn.tor np p, wa]
  · strip_ring [(ha.eqn.sym np dp).trans ha.eqn.pp, wda]
  · strip_ring [vda]

/-!
# Polar elimination via Zerilli

In our angular gauge, the spin-two slot h gives a Zerilli scalar ψ = r h.
We derive the wave equation and outgoing Hessian identity from the small
first-order system above, and use scalar Liouville.

For ℓ=1 there are no spin-two slots; this case was handled algebraically.
-/

section Potential
open Set

/-- Zerilli potential (normalization as in `Liouville`). -/
def potential (ℓ : ℕ) (z : ℝ) :=
  let c := (eig ℓ - 1) / (eig ℓ - 1 + 3*z)
  c * (eig ℓ - 2*(1-c)*(1/2-z)) + (1-c)*z

lemma potential_C1 (j : ℕ) :
    ContDiffOn ℝ 1 (potential (j+2)) (Ico 0 Strip.edge) := by
  have hc : ContDiffOn ℝ 1 (fun z => (eig (j+2) - 1) / (eig (j+2) - 1 + 3*z))
      (Ico 0 Strip.edge) :=
    contDiffOn_const.div (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
      (fun z hz => ne_of_gt (by rarith [eig_high j, hz.1]))
  exact (hc.mul (contDiffOn_const.sub
    ((contDiffOn_const.mul (contDiffOn_const.sub hc)).mul
      (contDiffOn_const.sub contDiffOn_id)))).add ((contDiffOn_const.sub hc).mul contDiffOn_id)

omit [Strip] in
lemma potential_pos (j : ℕ) (z : ℝ) (hz : z ∈ Ioc (0:ℝ) (1/2)) :
    0 < potential (j+2) z := by
  let c := (eig (j+2) - 1) / (eig (j+2) - 1 + 3*z)
  have hp := denominator_pos (j+1) z hz.1
  have hc : 0 < c := div_pos (sub_pos.mpr (eig_high j)) hp
  have hc' : c < 1 := (div_lt_one hp).mpr (by rarith [hz.1])
  have h : 0 < eig (j+2) - 2*(1-c)*(1/2-z) := by
    rarith [eig_high j, hc, hc' * hz.1]
  exact add_pos (mul_pos hc h) (mul_pos (sub_pos.mpr hc') hz.1)

lemma potential_comp (ℓ : ℕ) :
    potential ℓ ∘ x = C ℓ * (L ℓ - 2*(1-C ℓ)*F) + (1-C ℓ)*x :=
  rfl

end Potential

lemma D_M (ℓ : ℕ) : D (M ℓ) = -(3*F*x) := by
  change D ((fun _ => eig ℓ - 1) + (3:ℝ) • x) = _
  rw [map_add, D_const, map_smul, D_x]
  strip_ring

lemma N_M (ℓ : ℕ) : N (M ℓ) = -(3*x) := by
  change N ((fun _ => eig ℓ - 1) + (3:ℝ) • x) = _
  rw [map_add, N_const, map_smul, N_x]
  strip_ring

attribute [local irreducible] C

lemma M_cancel (j : ℕ) {a b : Scalar} (h : M (j+1) * a = M (j+1) * b) :
    a = b :=
  funext fun y => mul_left_cancel₀ (M_ne j y) (congrFun h y)

lemma D_C (j : ℕ) :
    D (C (j+1)) = C (j+1) * (1-C (j+1)) * F := by
  have h : D (M (j+1) * C (j+1)) = 0 := (M_C j) ▸ D_const (eig (j+1) - 1)
  rw [D_mul (controlled_M _).reg_one (controlled_C _).reg_one, D_M] at h
  apply M_cancel j
  rw [eq_neg_of_add_eq_zero_right h]
  strip_ring [M_C j]

lemma N_C (j : ℕ) :
    N (C (j+1)) = C (j+1) * (1-C (j+1)) := by
  have h : N (M (j+1) * C (j+1)) = 0 := (M_C j) ▸ N_const (eig (j+1) - 1)
  rw [N_mul (controlled_M _).reg_one (controlled_C _).reg_one, N_M] at h
  apply M_cancel j
  rw [eq_neg_of_add_eq_zero_right h]
  strip_ring [M_C j]

def psi (h : Scalar) := r*h

namespace Reduced

variable {h u b α : Scalar}

lemma controlled_psi {ℓ : ℕ} (g : Reduced ℓ h u b α) : Controlled (psi h) :=
  Controlled.mul ⟨r_regular, bdd_r⟩ g.ch

lemma D_psi {ℓ : ℕ} (g : Reduced ℓ h u b α) :
    D (psi h) = -(r*u) - C ℓ * F * psi h := by
  rw [psi, D_mul r_regular g.ch.reg_one, D_r, g.dh]
  strip_ring

lemma N_psi {ℓ : ℕ} (g : Reduced ℓ h u b α) :
    N (psi h) = -(r*b) - C ℓ * psi h := by
  rw [psi, N_mul r_regular g.ch.reg_one, N_r, g.nh]
  strip_ring

variable {j : ℕ} (g : Reduced (j+1) h u b α)
include g

/-- Zerilli equation in scaled derivatives, with no division by F. -/
lemma wave :
    N (D (psi h)) - D (psi h) = (potential (j+1) ∘ x) * psi h := by
  have rc := (controlled_C j).reg_one
  rw [g.D_psi, map_sub, map_neg, N_mul r_regular g.cu.reg_one,
    N_mul (rc.mul F_regular) g.controlled_psi.reg_one, N_mul rc F_regular,
    N_r, N_F, N_C, g.N_psi, g.nu, potential_comp]
  strip_ring

lemma outgoing :
    D (D (psi h)) - D (psi h)/2 + C (j+1)*(2*F*D (psi h)) = -(r*α) := by
  have rc := (controlled_C j).reg_one
  rw [g.D_psi, map_sub, map_neg, D_mul r_regular g.cu.reg_one,
    D_mul (rc.mul F_regular) g.controlled_psi.reg_one, D_mul rc F_regular,
    D_r, D_F, D_C, g.D_psi, g.extreme]
  strip_ring

/-- DD component (on unscaled vectors) of the base Hessian of
((L−1)r + 3) ψ. -/
lemma hessian :
    x * (M (j+1) * (D (D (psi h)) - D (psi h)/2) +
      K (j+1)*(2*F*D (psi h))) = -(M (j+1)*α) := by
  rw [← M_C, mul_assoc (M _) (C _), ← mul_add, g.outgoing]
  strip_ring [x_mul_r]

lemma bdd_D : Bdd (D (psi h)) := by
  rw [g.D_psi]
  exact (bdd_r.mul g.cu.bdd).neg.sub
    (((controlled_C _).bdd.mul bdd_F).mul g.controlled_psi.bdd)

lemma bdd_N : Bdd (N (psi h)) := by
  rw [g.N_psi]
  exact (bdd_r.mul g.cb.bdd).neg.sub ((controlled_C _).bdd.mul g.controlled_psi.bdd)

end Reduced

lemma far_M (ℓ : ℕ) : Far 0 (M ℓ) :=
  (Far.const (eig ℓ - 1)).add ((far_x.weaken zero_le_one).const_smul (3:ℝ))

lemma reduced_zero (j : ℕ) {h u b α : Scalar}
    (g : Reduced (j+2) h u b α) : h = 0 ∧ u = 0 ∧ b = 0 := by
  obtain ⟨δ,hδ,hα⟩ := g.far
  have hψ : psi h = 0 := by
    refine Liouville.vanish _ (potential_C1 j) (potential_pos j)
      (g.controlled_psi.reg.of_le (by decide)) g.controlled_psi.bdd g.bdd_D g.bdd_N g.wave
      (sub_pos.mpr (eig_high j)) (show (0:ℝ) ≤ 3 by norm_num) hδ.1 hδ.2 ?_
    have hf : Far δ (-(M (j+2)*α)) := (zero_add δ) ▸ ((far_M _).mul hα).neg
    rw [← g.hessian] at hf
    exact hf
  have hh : h = 0 := by
    rw [← one_mul h, ← x_mul_r, mul_assoc, ← psi, hψ, mul_zero]
  subst h
  exact ⟨rfl, by simpa using g.dh.symm, by simpa using g.nh.symm⟩

/-- All positive-order polar solutions are pure gauge. -/
public theorem high (ℓ : ℕ) (h : 0 < ℓ) : ∀ a : A Scalar,
    a.mirror = a → Solution ℓ a → Estimates ℓ a →
    ∃ z : Z Scalar, z.mirror = z ∧ Primitive ℓ a z := by
  obtain (_ | j) := ℓ
  · omega
  apply reduce_to_ansatz j
  intro v w h' u b ha he
  cases j with
  | zero => exact dipole _ _ _ _ _ ha
  | succ k =>
    obtain ⟨hh,hu,hb⟩ := reduced_zero k (reduced_high k ha he)
    exact reconstruct _ ha.eqn hh hu hb

end Polar

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Modal
