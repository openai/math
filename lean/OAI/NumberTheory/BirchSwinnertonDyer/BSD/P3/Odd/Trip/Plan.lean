module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Backdrop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open P2 P4

structure Couple where
  x : ℝ
  y : ℝ
  ne : x ≠ y

def A : Pole := Pole.atBase (.finite ⟨3,Nat.prime_three⟩)
def B : Pole := Pole.atBase (.finite ⟨2,Nat.prime_two⟩)

def Lit (S : Seam) : Prop :=
  ∀ t, 0 < S t → Common.gaussChar t.g = 1

structure Square extends Couple where
  b : Backdrop
  bf : Backdrop
  bg : Backdrop
  U : Backdrop
  V : Backdrop
  p : ℝ
  t : ℝ
  t' : ℝ
  z : ℝ
  a : ℝ
  a' : ℝ
  γ : ℝ
  u : ℝ
  u' : ℝ
  h : ℝ
  j : ℝ
  k : ℝ
  ℓ : ℝ
  r : ℝ
  m : ℝ
  n : ℝ
  e : ℝ
  i₀ : ℝ
  i₁ : ℝ
  i₂ : ℝ
  S : Seam
  P : Seam
  Q : Seam

structure Square.Moves {I : Type} (v : I → ℝ) (q : I → Square) : Prop where
  b : Controlled v (fun i => (q i).b.pole)
  bf : Controlled v (fun i => (q i).bf.pole)
  bg : Controlled v (fun i => (q i).bg.pole)
  U : Controlled v (fun i => (q i).U.pole)
  V : Controlled v (fun i => (q i).V.pole)
  p : Controlled v (fun i => (q i).p)
  t : Controlled v (fun i => (q i).t)
  t' : Controlled v (fun i => (q i).t')
  z : Controlled v (fun i => (q i).z)
  a : Controlled v (fun i => (q i).a)
  a' : Controlled v (fun i => (q i).a')
  γ : Controlled v (fun i => (q i).γ)
  u : Controlled v (fun i => (q i).u)
  u' : Controlled v (fun i => (q i).u')
  h : Controlled v (fun i => (q i).h)
  j : Controlled v (fun i => (q i).j)
  k : Controlled v (fun i => (q i).k)
  ℓ : Controlled v (fun i => (q i).ℓ)
  r : Controlled v (fun i => (q i).r)
  m : Controlled v (fun i => (q i).m)
  n : Controlled v (fun i => (q i).n)
  e : Controlled v (fun i => (q i).e)
  i₀ : Controlled v (fun i => (q i).i₀)
  i₁ : Controlled v (fun i => (q i).i₁)
  i₂ : Controlled v (fun i => (q i).i₂)
  S : Controlled v (fun i => (q i).S)
  P : Controlled v (fun i => (q i).P)
  Q : Controlled v (fun i => (q i).Q)

structure Pulse extends Couple where
  b : Backdrop
  bg : Backdrop
  F : Backdrop
  V : Backdrop
  p : ℝ
  t : ℝ
  z : ℝ
  a : ℝ
  u : ℝ
  h : ℝ
  n : ℝ
  d : ℝ
  L : ℝ
  i₁ : ℝ
  i₂ : ℝ
  S : Seam
  P : Seam

structure Pulse.Moves {I : Type} (v : I → ℝ) (q : I → Pulse) : Prop where
  b : Controlled v (fun i => (q i).b.pole)
  bg : Controlled v (fun i => (q i).bg.pole)
  F : Controlled v (fun i => (q i).F.pole)
  V : Controlled v (fun i => (q i).V.pole)
  p : Controlled v (fun i => (q i).p)
  t : Controlled v (fun i => (q i).t)
  z : Controlled v (fun i => (q i).z)
  a : Controlled v (fun i => (q i).a)
  u : Controlled v (fun i => (q i).u)
  h : Controlled v (fun i => (q i).h)
  n : Controlled v (fun i => (q i).n)
  d : Controlled v (fun i => (q i).d)
  L : Controlled v (fun i => (q i).L)
  i₁ : Controlled v (fun i => (q i).i₁)
  i₂ : Controlled v (fun i => (q i).i₂)
  S : Controlled v (fun i => (q i).S)
  P : Controlled v (fun i => (q i).P)

open Real

structure Square.Proper (T : Primary) (q : Square) : Prop where
  lit : Lit q.S
  out : Forward (rev q.S) (log q.a) (log q.a)
  outpay : Pays T (rev q.S) false q.U.pole
  bck : Forward q.S (log q.a') (log q.a)
  bpay : Pays T q.S true q.V.pole

  Ps : (q.P-q.S).IsNull
  Qs : (q.Q+q.S).IsNull
  j : q.j = q.γ + q.P.nu + q.Q.nu
  k : q.k = q.S.nu - q.a - q.j - q.γ - q.P.nu
  ℓ : q.ℓ = q.a + q.r - q.Q.mu + q.U.mass - q.S.mu

  width : q.b.mass - q.p = q.a
  bf : q.bf.pole = q.b.pole + q.r • A + q.U.pole + q.V.pole + q.n • A + q.e • A
  bg : q.bg.pole = q.a • B + q.j • B + q.m • A
  h : q.h = q.a + q.r + q.U.mass

  a_pos : 0 < q.a
  a'_pos : 0 < q.a'
  S_nn : 0 ≤ q.S
  P_nn : 0 ≤ q.P
  Q_nn : 0 ≤ q.Q
  γ_nn : 0 ≤ q.γ
  k_nn : 0 ≤ q.k
  ℓ_nn : 0 ≤ q.ℓ
  r_nn : 0 ≤ q.r
  m_nn : 0 ≤ q.m
  n_nn : 0 ≤ q.n
  e_nn : 0 ≤ q.e
  i₀_nn : 0 ≤ q.i₀
  i₁_nn : 0 ≤ q.i₁
  i₂_nn : 0 ≤ q.i₂
  u_nn : 0 ≤ q.u
  left : q.p ≤ q.t
  short : q.t ≤ q.z
  long : q.z ≤ q.t'
  longer : q.u ≤ q.u'
  pad_step : q.i₀ ≤ q.i₂

  guardA : costPin (rev (q.P+q.Q)) ((q.a+q.γ) • A) (q.r • A)
  guardBo : costPin q.S (q.ℓ • A) (q.m • A)
  guardBi : costPin q.S ((q.ℓ+q.i₀) • A) ((q.m+q.i₁) • A)
  guardCo : costPin (rev q.S) (q.m • A) (q.n • A)
  guardCi : costPin (rev q.S) ((q.m+q.i₁) • A) ((q.n+q.i₂) • A)
  guardD : costPin (rev q.P) ((q.a+q.γ) • A) (q.e • A)

  short_guard : costPin (rev q.S) (q.u • Pole.H) ((q.t-q.p) • Pole.H)
  long_guard : costPin (rev q.S) (q.u' • Pole.H) ((q.t'-q.p) • Pole.H)
  return_guard : costPin q.S ((q.z-q.p) • Pole.H) (q.u' • Pole.H)

  wide_in : q.t'-q.p ≤ q.a + q.i₀
  wide_out : q.u' ≤ q.bg.mass + q.i₁
  wide_end : q.z-q.p ≤ q.bf.mass - q.p + q.i₂

structure Pulse.Proper (T : Primary) (q : Pulse) : Prop where
  lit : Lit q.S
  bck : Forward q.S (log q.a) (log q.h)
  bpay : Pays T q.S true q.V.pole

  Ps : (q.P-q.S).IsNull
  h : q.h = q.S.nu
  width : q.b.mass - q.p - q.F.mass = q.t
  fund : q.V.pole + q.n • B ≤ q.F.pole
  bg : q.bg.pole = q.h • B

  a_pos : 0 < q.a
  d_pos : 0 < q.d
  S_nn : 0 ≤ q.S
  P_nn : 0 ≤ q.P
  t_nn : 0 ≤ q.t
  n_nn : 0 ≤ q.n
  i₁_nn : 0 ≤ q.i₁
  i₂_nn : 0 ≤ q.i₂
  reach : q.d ≤ q.h
  read : q.d ≤ q.u
  prefix_size : 3*q.t ≤ q.L
  through : q.L ≤ q.z - (q.p - q.t)
  excess : q.S.mu ≤ q.L

  guardCo : costPin (rev q.S) (q.P.nu • B) (q.n • B)
  guardCi : costPin (rev q.S) ((q.P.nu+q.i₁) • B) ((q.n+q.i₂) • B)
  guardD : costPin (rev q.P) (q.d • Pole.H) (q.t • Pole.H)
  prefix_guard : costPin (rev q.S) (q.d • Pole.H) (q.L • Pole.H)
  return_guard : costPin q.S ((q.z-q.p+2*q.t) • Pole.H) (q.u • Pole.H)

  wide_in : q.u ≤ q.h+q.i₁
  wide_end : q.z ≤ q.b.mass+q.i₂

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
