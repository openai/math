module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Glass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.Tactic

/-!
# The flex and coral alternatives, and pentagon parameters

When both residual images fail the bigness test, the curve has a
Galois-stable 3-line or a stable pair of 3-lines. Their coordinates
give `Brief.Flex` or `Brief.Coral`. A 5-line over ℚ(√5) supplies
the pentagon coordinates, including an X₀(5) parameter t with
j t = (t² + 10t + 5)³. For nonzero j, combining the 3- and 5-line
equations leads to Y² = X(X+16)(X+25). The
[finite list of X-coordinates over ℚ(√5)](Sea/Quad.lean) restricts t
and hence j.

For the prior Lean arguments in `OAI.NumberTheory.RankCircuits.XL.EC`,
see `Catch`, `Coral` and `Tide` for the torsion coordinates,
`Jasper` and `Garnet` for the two maps to the curve, and `Shoal`
for the descent.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset

namespace BSD.Modular.Switch

namespace Brief

variable {K L : Type*} [Field K] [Field L]

/-- Coordinate witness for an invariant 3-line. -/
def Flex (E : Brief K) (x : K) : Prop :=
  3*x^4 + 6*E.a*x^2 + 12*E.b*x - E.a^2 = 0

/-- Coordinates for an invariant pair of 3-lines:
s is the sum of the two x-coordinates; d is the product
minus the product for the complementary pair. -/
def Coral (E : Brief K) (s d : K) : Prop :=
  s*d = 4*E.b ∧ 3*d^2 = 3*s^4 + 12*E.a*s^2 + 16*E.a^2

lemma flex_map_iff (E : Brief K) (i : K →+* L) (x : K) :
    (E.map i).Flex (i x) ↔ E.Flex x := by
  unfold Flex
  conv_rhs => rw [← i.injective.eq_iff]
  simp [map_ofNat]


lemma coral_map_iff (E : Brief K) (i : K →+* L) (s d : K) :
    (E.map i).Coral (i s) (i d) ↔ E.Coral s d := by
  unfold Coral
  conv_rhs =>
    arg 1; rw [← i.injective.eq_iff]
  conv_rhs =>
    arg 2; rw [← i.injective.eq_iff]
  simp [map_ofNat]

variable [CharZero K] {E : Brief K}

lemma Pt.flex {P : E.Pt} (n : P ≠ 0) (t : (3:ℕ) • P = 0) :
    E.Flex P.X := by
  have d : P+P = -P := by
    rw [← add_eq_zero_iff_eq_neg]
    rw [show (3:ℕ)=2+1 from rfl,add_smul,two_smul,one_smul] at t
    exact t
  have y : P.Y ≠ 0 := by rw [Ne,Pt.Y_zero_iff,d]; exact neg_ne_zero.mpr n
  have x := (Pt.double y).2.1
  rw [d,Pt.X_neg] at x
  splash [E.b,P.Y,P.X,E.a] using [y,x,Pt.eqn n]

lemma coral_of_flex {x y : K} (a : E.Flex x) (b : E.Flex y) (n : x ≠ y) :
    E.Coral (x+y) (2*x*y-(x+y)^2-2*E.a) := by
  constructor <;> splash [E.b,E.a,x,y] using [a,b,n]

variable {s d : K}

lemma Coral.cube (h : E.Coral s d) :
    (-3*s^2-4*E.a)^3 = E.Δ := by
  splash [E.b,d,s,E.a] using [h]

lemma Coral.root_ne (h : E.Coral s d) : -3*s^2-4*E.a ≠ 0 := by
  intro e
  apply E.Δ_ne
  rw [← h.cube,e]
  simp

lemma Coral.g (h : E.Coral s d) :
    ∃ g, g^3 = E.j ∧ ∃ t, g^2 + 12*g + 144 = t^2 := by
  let c := -3*s^2-4*E.a
  have n : c ≠ 0 := h.root_ne
  refine ⟨(-48*E.a)/c,?_, (36*d)/c,?_⟩
  · rw [div_pow,← E.j_mul]
    rw [show c^3 = E.Δ from h.cube,mul_div_cancel_right₀ _ E.Δ_ne]
  · splash [d,s,E.a] using [n,h.2]

end Brief

namespace Glass

variable {K : Type} [Field K] [CharZero K] (G : Glass K)

/-- Independent torsion points, in particular with disjoint nonzero
multiples up to sign. -/
lemma pair {n : ℕ} (hn : 1 < n) :
    ∃ P Q : G.D.Pt, P ≠ 0 ∧ Q ≠ 0 ∧ n • P = 0 ∧ n • Q = 0 ∧
      ∀ i : ℕ, P ≠ i • Q ∧ P ≠ -(i • Q) := by
  obtain ⟨f,h⟩ := G.full n (by omega)
  have : Fact (1 < n) := ⟨hn⟩
  let x : Fin 2 → ZMod n := fun _ => 1
  let y : Fin 2 → ZMod n := fun i => if i = 0 then 0 else 1
  have t (z : Fin 2 → ZMod n) : n • f z = 0 := by
    have e : n • z = 0 := by ext; simp [nsmul_eq_mul]
    rw [← map_nsmul,e,map_zero]
  refine ⟨f x,f y,?_,?_,t x,t y,fun i => ?_⟩
  · intro e
    have : x = 0 := h (by rw [e,map_zero])
    exact one_ne_zero (α := ZMod n) (congrFun this 0)
  · intro e
    have : y = 0 := h (by rw [e,map_zero])
    exact one_ne_zero (α := ZMod n) (congrFun this 1)
  rw [← map_nsmul,← map_neg]
  constructor <;> intro e <;> simpa [x,y] using congrFun (h e) 0

lemma cube_j : ∃ g, g^3 = G.D.j := by
  obtain ⟨P,Q,p,q,a,b,t⟩ := G.pair (n := 3) (by decide)
  have ne : P.X ≠ Q.X := by
    rw [Ne,Brief.Pt.X_eq p q,not_or]
    simpa using t 1
  obtain ⟨g,e,-⟩ := (Brief.coral_of_flex (Brief.Pt.flex p a) (Brief.Pt.flex q b) ne).g
  exact ⟨g,e⟩

end Glass

/-! ## Pentagon coordinates -/

namespace Brief

variable {K L : Type*} [Field K] [Field L]

/-- Coordinates attached to a five-line.
If P generates the line, s is x(P) + x(2P) and v is
(x(P)-x(2P))². t is a usual parameter on X₀(5). -/
structure Pent (E : Brief K) (t s v : K) : Prop where
  vne : v ≠ 0
  srel : 36*s^2 = v*(t^2+22*t+125)
  arel : -48*E.a = v*(t^2+10*t+5)
  brel : 144*E.b = s*v*(t^2+4*t-1)

variable {E : Brief K}

lemma pent_map_iff (i : K →+* L) (t s v : K) :
    (E.map i).Pent (i t) (i s) (i v) ↔ E.Pent t s v := by
  constructor
  · rintro ⟨n,a,b,c⟩
    refine ⟨by simpa using n, i.injective ?_, i.injective ?_, i.injective ?_⟩
    · simpa [map_ofNat] using a
    · simpa [map_ofNat] using b
    · simpa [map_ofNat] using c
  · rintro ⟨n,a,b,c⟩
    constructor
    · simpa
    · simpa [map_ofNat] using congrArg i a
    · simpa [map_ofNat] using congrArg i b
    · simpa [map_ofNat] using congrArg i c

namespace Pent

variable [CharZero K] {t s v : K}

lemma Δ (h : E.Pent t s v) : E.Δ = v^3*t := by
  splash [E.a,E.b,s,v,t] using [h.arel,h.brel,h.srel]

lemma tne (h : E.Pent t s v) : t ≠ 0 :=
  right_ne_zero_of_mul (h.Δ ▸ E.Δ_ne)

lemma j (h : E.Pent t s v) :
    E.j*t = (t^2+10*t+5)^3 := by
  have e := E.j_mul
  rw [h.Δ,h.arel,mul_pow] at e
  splash [E.j,t,v] using [h.vne,e]

lemma t_eq (h : E.Pent t s v) : t = (3*s^2+4*E.a)/v-10 := by
  splash [E.a,s,v,t] using [h.vne,h.arel,h.srel]

lemma unique (h : E.Pent t s v) {s' v' : K} (h' : E.Pent t s' v')
    (ha : E.a ≠ 0) (hb : E.b ≠ 0) :
    s = s' ∧ v = v' := by
  have u : t^2+10*t+5 ≠ 0 :=
    right_ne_zero_of_mul (h.arel ▸ mul_ne_zero (by norm_num) ha)
  obtain rfl := mul_right_cancel₀ u (h.arel.symm.trans h'.arel)
  have w : t^2+4*t-1 ≠ 0 :=
    right_ne_zero_of_mul (h.brel ▸ mul_ne_zero (by norm_num) hb)
  exact ⟨mul_right_cancel₀ h.vne (mul_right_cancel₀ w (h.brel.symm.trans h'.brel)),rfl⟩

end Pent

/-! ## Tate parameterization -/

end Brief

namespace Tate

variable {K : Type*} [Field K]

def x (r q : K) := (r^2-6*r*q+q^2)/12

def y (r q : K) := -(r^2*q)/2

def a (r q : K) := (r-q)*y r q - 3*x r q ^ 2

def b (r q : K) := y r q ^ 2 - x r q ^ 3 - a r q * x r q

def Fits (E : Brief K) (r q : K) : Prop :=
  E.a = a r q ∧ E.b = b r q

variable [CharZero K] {E : Brief K} {r q : K}

lemma Fits.rotate (h : Fits E r q) : Fits E q (-r) := by
  constructor <;> splash [E.a,E.b,r,q] using [h]

lemma discriminant (r q : K) :
    -16*(4*a r q^3+27*b r q^2) = (r*q)^5 * (q^2-11*r*q-r^2) := by
  splash [r,q]

lemma Fits.ne (h : Fits E r q) : r*q ≠ 0 := by
  have ne := E.Δ_ne
  rw [Brief.Δ,h.1,h.2,discriminant] at ne
  intro e
  simp [e] at ne

omit [CharZero K] in
lemma Fits.eqn (h : Fits E r q) : E.Eqn (x r q) (y r q) := by
  rw [Brief.Eqn,h.1,h.2,b]
  ring

lemma Fits.double (h : Fits E r q) :
    h.eqn.pt + h.eqn.pt = h.rotate.eqn.pt := by
  have ny : h.eqn.pt.Y ≠ 0 := by
    rw [Brief.Eqn.pt_Y]
    splash [r,q] using [h.ne]
  have m : h.eqn.pt.tan = (r-q)/2 := by
    rw [Brief.Pt.tan,Brief.Eqn.pt_X,Brief.Eqn.pt_Y,h.1]
    splash [r,q] using [h.ne]
  obtain ⟨n,u,v⟩ := Brief.Pt.double ny
  apply Brief.Pt.ext n h.rotate.eqn.pt_ne
  · rw [u,m,Brief.Eqn.pt_X,Brief.Eqn.pt_X]
    splash [r,q]
  · rw [v,u,m,Brief.Eqn.pt_X,Brief.Eqn.pt_Y,Brief.Eqn.pt_Y]
    splash [r,q]

lemma Fits.five (h : Fits E r q) : (5:ℕ) • h.eqn.pt = 0 := by
  rw [show (5:ℕ)=(1+1)+(1+1)+1 from rfl]
  simp only [add_smul,one_smul,h.double,h.rotate.double]
  rw [add_eq_zero_iff_eq_neg,Brief.Eqn.neg_pt,Brief.Eqn.pt_eq]
  constructor <;> splash [r,q]

lemma Fits.pent (h : Fits E r q) :
    E.Pent ((q^2-r^2)/(r*q)-11)
      (x r q + x q (-r)) ((x r q - x q (-r))^2) := by
  constructor
  · splash [r,q] using [h.ne]
  · splash [r,q] using [h.ne]
  · rw [h.1]
    splash [r,q] using [h.ne]
  · rw [h.2]
    splash [r,q] using [h.ne]

/-- Parameterizing a curve with a chosen five-point via the Tate form.
Recover parameters using tangent slopes m at P and n at 2P:
with x,x' the coordinates one has 2x+x'=m², x+2x'=n². -/
lemma represent {P : E.Pt} (hP : P ≠ 0) (t : (5:ℕ) • P = 0) :
    ∃ r q, ∃ h : Fits E r q, P = h.eqn.pt := by
  let Q := P+P
  have d : Q+Q = -P := by
    rw [← add_eq_zero_iff_eq_neg]
    rw [show (5:ℕ)=(1+1)+(1+1)+1 from rfl] at t
    simpa only [add_smul,one_smul] using t
  have nQ : Q.Y ≠ 0 := by rw [Ne,Brief.Pt.Y_zero_iff,d]; exact neg_ne_zero.mpr hP
  have nP : P.Y ≠ 0 := by
    rw [Ne,Brief.Pt.Y_zero_iff]
    exact fun e => nQ (by change Q = _ at e; rw [e, Brief.Pt.Y_zero])
  let m := P.tan
  let n := Q.tan
  let r := m+n
  let q := n-m
  obtain ⟨_,px,py⟩ := Brief.Pt.double nP
  obtain ⟨_,qx,qy⟩ := Brief.Pt.double nQ
  rw [d,Brief.Pt.X_neg] at qx qy
  rw [Brief.Pt.Y_neg] at qy
  change Q.X = m^2 - 2*P.X at px
  change Q.Y = m*(P.X-Q.X)-P.Y at py
  change P.X = n^2 - 2*Q.X at qx
  change -P.Y = n*(Q.X-P.X)-Q.Y at qy
  have ex : P.X = x r q := by splash [P.X,Q.X,m,n] using [px,qx]
  have ey : P.Y = y r q := by splash [Q.Y,P.Y,P.X,Q.X,m,n] using [px,qx,py,qy]
  have ea : E.a = a r q := by
    rw [a,← ex,← ey, show r-q = 2*m by splash [m,n]]
    change E.a = 2*P.tan*P.Y-3*P.X^2
    splash [P.X,P.Y,E.a] using [nP]
  have eb : E.b = b r q := by
    rw [b,← ex,← ey,← ea,Brief.Pt.eqn hP]
    ring
  refine ⟨r,q,⟨ea,eb⟩,?_⟩
  apply Brief.Pt.ext hP
  · exact Brief.Eqn.pt_ne _
  · rwa [Brief.Eqn.pt_X]
  · rwa [Brief.Eqn.pt_Y]

end Tate

namespace Brief.Pt

variable {K : Type*} [Field K] [CharZero K] {E : Brief K}

/-- The line on a five-point gives pentagon coordinates. -/
lemma pent {P : E.Pt} (n : P ≠ 0) (t : (5:ℕ) • P = 0) :
    ∃ u, E.Pent u (P.X + (P+P).X) ((P.X - (P+P).X)^2) := by
  obtain ⟨r,q,h,rfl⟩ := Tate.represent n t
  rw [h.double,Eqn.pt_X,Eqn.pt_X]
  exact ⟨_,h.pent⟩

lemma twice_ne {P : E.Pt} (n : P ≠ 0) (t : (5:ℕ) • P = 0) : P+P ≠ 0 := by
  obtain ⟨r,q,h,rfl⟩ := Tate.represent n t
  rw [h.double]
  exact h.rotate.eqn.pt_ne

end Brief.Pt

namespace Glass

variable {K : Type} [Field K] [CharZero K] (G : Glass K)

/-- Two distinct parameters, from independent five-lines. -/
lemma pents :
    ∃ t t' s s' v v', G.D.Pent t s v ∧ G.D.Pent t' s' v' ∧ t ≠ t' := by
  obtain ⟨P,Q,n,m,hp,hq,h⟩ := G.pair (n := 5) (by decide)
  obtain ⟨t,a⟩ := Brief.Pt.pent n hp
  obtain ⟨u,b⟩ := Brief.Pt.pent m hq
  refine ⟨_,_,_,_,_,_,a,b,?_⟩
  rintro rfl
  have pairs := a.unique b (Brief.a_ne G.j_ne) (Brief.b_ne G.j_ne')
  have nx : P.X ≠ Q.X := by rw [Ne,Brief.Pt.X_eq n m,not_or]; simpa using h 1
  have ny : P.X ≠ (Q+Q).X := by
    rw [Ne,Brief.Pt.X_eq n (Brief.Pt.twice_ne m hq),not_or]
    simpa only [two_smul] using h 2
  splash [(P+P).X,P.X,Q.X,(Q+Q).X] using [pairs,nx,ny]

end Glass

/-! ## From flex and pentagon to a point on the split curve -/

namespace Brief

variable {K : Type*} [Field K] [CharZero K] {E : Brief K}

/-- A point on the Sea curve, with a formula to recover t. -/
lemma Flex.sea {x t s v : K} (f : E.Flex x) (p : E.Pent t s v) :
    ∃ X Y : K, Y^2 = X*(X+16)*(X+25) ∧ X+16 ≠ 0 ∧
      t = -(3*X^2 + 148*X + 1600 + (X+12)*Y)/(8*(X+16)) := by
  let u := s - 2*x
  let w := v-u^2
  let a := 2*(3*v+u^2)*u
  let b := 2*(v+3*u^2)
  have C : a*6*s-b*v*(t+11)=3*w^2 := by
    have hu : u = s-2*x := rfl
    splash [E.a,E.b,x,s,u,v,t] using [f,p.arel,p.brel,p.srel,hu]
  have g : (6*s)^2-v*(t+11)^2 = 4*v := by
    splash [s,v,t] using [p.srel]
  have n := p.vne
  have nw : w ≠ 0 := by
    intro e
    have ev : v = u^2 := sub_eq_zero.mp e
    splash [v,s,t,u] using [ev,g,C,n]
  let H := a*(t+11)-b*6*s
  have D : a^2-v*b^2 = -4*w^3 := by splash [v,u]
  have T : a*H+b*(3*w^2) = (-4*w^3)*(t+11) := by
    rw [← C,← D]
    splash [a,b,s,t,v]
  have R : (3*w^2)^2-v*H^2=(-4*w^3)*(4*v) := by
    rw [← C,← D,← g]
    splash [a,b,s,t,v]
  let X := 16*u^2/w
  let Y := 16*v*u*H/w^3
  have ex : X+16 ≠ 0 := by splash [u,v] using [n,nw]
  refine ⟨X,Y,?_,ex,?_⟩
  · splash [H,v,u] using [nw,R]
  · splash [t,H,v,u] using [nw,n,T]


/-! ## Coral route to the same curve (assume cube root of j with square relation) -/

/-- The genus-one quartic maps to Sea; keep some auxiliary coordinates. -/
lemma sea_of_quartic {u y : K}
    (hy : y^2 = u^4+2*u^3-u^2+10*u+25) :
    ∃ x, -(x+4)*u^2-(x+16)*u+x^2/4+3*x-16 = 0 ∧
      (x = 0 ∨ ∃ X Y : K, Y^2 = X*(X+16)*(X+25) ∧ (x-4)^2 = X*x) := by
  let x := -2*(y-u^2-u)-6
  have e : -(x+4)*u^2-(x+16)*u+x^2/4+3*x-16 = 0 := by
    splash [y,u] using [hy]
  refine ⟨x,e,?_⟩
  obtain h|h := eq_or_ne x 0
  · exact .inl h
  right
  -- curve from the quadratic in u
  let z := 2*(x+4)*u+x+16
  have hz : z^2 = x*(x+16)*(x+1) := by
    splash [u,x] using [e]
  -- quotient now by (0,0)
  exact ⟨(x-4)^2/x, z*(1-16/x^2),
    by splash [z,x] using [h,hz],
    (div_mul_cancel₀ _ h).symm⟩

lemma Pent.quartic {t s v g h : K} (p : E.Pent t s v)
    (hg : g^3 = E.j) (hh : g^2+12*g+144 = h^2) (ng : g ≠ 0) (nh : h ≠ 0) :
    ∃ u y, u ≠ 0 ∧ g*u = u^6+10*u^3+5 ∧ y^2 = u^4+2*u^3-u^2+10*u+25 := by
  let u := (t^2+10*t+5)/g
  have e : u^3 = t := by splash [E.j,g,t] using [ng,hg,p.j]
  have nu : u ≠ 0 := by splash [u,t] using [e,p.tne]
  have gu : g*u = u^6+10*u^3+5 := by
    rw [show (6:ℕ)=3*2 from rfl,pow_mul,e]
    exact mul_div_cancel₀ _ ng
  let q := u^4-u^3+2*u^2+u+1
  have fac : (h*u)^2 = q^2*(u^4+2*u^3-u^2+10*u+25) := by
    rw [mul_pow, ← hh]
    splash [g,u] using [gu]
  have nq : q ≠ 0 := by splash [q,h,u] using [nh,nu,fac]
  exact ⟨u,h*u/q,nu,gu,by splash [h,u,q] using [nq,fac]⟩

end Brief

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
