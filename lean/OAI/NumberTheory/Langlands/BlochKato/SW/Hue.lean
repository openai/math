module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Refrain
public import OAI.NumberTheory.Langlands.BlochKato.SW.Dial
public import OAI.NumberTheory.Langlands.BlochKato.SW.Visor

/-!
# Tuned visor for one badge

Square projection P with physical channel to itself (not necessarily
a projection physically). Put α = glow σ / m. For attenuation
0 < r ≤ 1 with r² = u α², choose t real c satisfying
c + c − c² = r². Use visor (uncolor d, projector p, h=r, t=c p).

Complex operation with j=1−cP:
* first output row, framed: m [α P, α/r j];
* first column of inverse is u/m times the adjoint of
  [α P, α/r j].

The physical wiring and the complex algebra.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

namespace IsProj

variable {n : ℕ}

variable {P : Box n} (h : IsProj P) {c v : ℝ}
include h

lemma yy (e : c + c - c*c = v) :
    (1 - c • P) * (1 - c • P) = 1 - v • P := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul,h.idem,smul_smul,
    ← e,sub_smul,add_smul]
  abel

lemma t_plus (e : c + c - c*c = v) :
    c • P + (c • P) * (1 - c • P) = v • P := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    h.idem,smul_smul, ← e,sub_smul,add_smul]
  abel

lemma gram {u α r : ℝ} (hu : 0 < u) (hr : 0 < r) (e : c + c - c*c = r^2)
    (eqr : r^2 = u * α^2) :
    let X := α • P; let Y := (α/r) • (1 - c • P)
    X*Xᴴ + Y*Yᴴ = u⁻¹ • 1 := by
  have e₁ : α/r*(α/r) = u⁻¹ := by field_simp; linarith
  have e₂ : u⁻¹ * r^2 = α * α := by rw [eqr,inv_mul_cancel_left₀ hu.ne',sq]
  simp only [conjTranspose_smul,star_trivial,h.adj,conjTranspose_sub,
    conjTranspose_one,Matrix.smul_mul, Matrix.mul_smul,h.idem,h.yy e, smul_smul,e₁]
  rw [smul_sub,smul_smul,e₂]
  abel

end IsProj

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B}

namespace Badge
variable (b : Badge H)

/-- Complex coefficient relations. -/
structure Rows (u : ℝ) (D : Duet n) (X : Visor (Sq n) ℂ) : Prop where
  x : b.σ • X.x = (b.m : ℝ) • D.l
  y : b.σ • X.y = (b.m : ℝ) • D.r
  a : b.σ⁻¹ • X.a = (u / b.m) • D.lᴴ
  b' : b.σ⁻¹ • X.b = (u / b.m) • D.rᴴ

variable {b} {P : Box n} {u : ℝ}

private lemma attenuate (hs : H.Sound) (h : 0 < u) (h' : u ≤ b.weight) :
    ∃ r > (0:ℝ), r^2 = u * b.α^2 ∧ ∃ c : ℝ, c + c - c*c = r^2 := by
  have hp : 0 < u * b.α^2 := mul_pos h (sq_pos_of_pos (b.α_pos hs))
  have hl := (mul_le_mul_of_nonneg_right h' (sq_nonneg _)).trans (b.α_sq hs).le
  refine ⟨_, Real.sqrt_pos.2 hp, Real.sq_sqrt hp.le,
    1 - Real.sqrt (1 - u * b.α^2), ?_⟩
  rw [Real.sq_sqrt hp.le]; nlinarith [Real.sq_sqrt (sub_nonneg.mpr hl)]

private lemma align (hs : H.Sound) (hp : IsProj P)
    (hu : 0 < u)
    {r c : ℝ} (hr : 0 < r) (e : r^2 = u * b.α^2) (he : c+c-c*c = r^2)
    (X : Visor (Sq n) ℂ)
    (p : X.p = P) (t : X.t = c • P)
    (d : X.d.val = b.g) (h : X.h.val = r) :
    ∃ D, b.Proper P u D ∧ b.Rows u D X := by
  have hm := b.m_pos hs
  have hg := b.g_pos
  have hσ := b.σ_pos hs
  have ma : (b.m : ℝ) * b.α = b.σ * b.g := by
    rw [α,mul_div_cancel₀ _ hm.ne',mul_comm]
  have ma' : (b.m : ℝ) * (b.α/r) = b.σ * (b.g * r⁻¹) := by rw [div_eq_mul_inv, ← mul_assoc, ma,mul_assoc]
  have inv : b.σ⁻¹ * (b.g⁻¹ * r^2) = (u / b.m) * b.α := by
    rw [e, α]
    field_simp
  have inv' : b.σ⁻¹ * (b.g⁻¹ * r) = (u / b.m) * (b.α/r) := by
    rw [← mul_div_assoc, ← inv,sq]
    field_simp
  have j : X.j = 1 - c • P := by rw [Visor.j,t,p,Matrix.mul_smul,hp.idem]
  refine ⟨⟨_,_⟩, ⟨rfl,hp.gram hu hr he e⟩, ?_⟩
  constructor
  · simp only [Visor.x,d,p,Complex.coe_smul,smul_smul,ma]
  · simp only [Visor.y,j,d,Units.val_inv_eq_inv_val,h, ← Complex.ofReal_inv,
      Complex.coe_smul,smul_smul,ma']
  · simp only [Visor.a,j,t,hp.t_plus he,Units.val_inv_eq_inv_val,d,
      ← Complex.ofReal_inv,Complex.coe_smul,conjTranspose_smul,star_trivial,
      hp.adj,smul_smul,inv]
  · simp only [Visor.b,j,Units.val_inv_eq_inv_val,d,h, ← Complex.ofReal_inv,
      Complex.coe_smul,conjTranspose_smul,star_trivial,conjTranspose_sub,
      conjTranspose_one,hp.adj,smul_smul,inv']

variable (b) {p : Nat.Primes}

abbrev Glass (W : Wave B) (p : Nat.Primes) :=
  ∀ z : W.Ω p, Visor (Sq n) (W.word z)

variable [NeZero n]

structure Bright (w : W.Dot p) (k : Key W p) (u : ℝ) (D : Duet n) (A : Glass W p) : Prop where
  proper : b.Proper k.proj u D
  ink (z) : (A z).d = b.wash z
  op (z) : (A z).p = opPin (k.op z)
  crisp (i) : Crisp (Y:=Visor (Sq n) (B.D.W (W.k i))) (fun z => A ⟨i,z⟩)
  wired : ∃ X, Visor.Wired (W.circuit w) (b.seat.stamp B) (raw B b.right) A X ∧
    b.Rows u D X

variable {b} {w : W.Dot p}

lemma brighten (hs : H.Sound) (hm : B.SW) (unit : W.Unit)
    {k : Key W p} (hw : k.Wired w b.right)
    (hp : IsProj k.proj) (e : b.Present w) (hu : 0 < u) (hl : u ≤ b.weight) :
    ∃ D A, b.Bright w k u D A := by
  obtain ⟨r,hr,re,c,ce⟩ := attenuate hs hu hl
  let X : Visor (Sq n) ℂ := {
    p := k.proj, t := c • k.proj
    d := Units.mk0 b.g (by exact_mod_cast b.g_pos.ne')
    h := Units.mk0 r (by exact_mod_cast hr.ne')
  }
  obtain ⟨D,hd,hX⟩ := align hs hp hu hr re ce X rfl rfl rfl rfl
  let make (i : W.I) (l : B.C.A (W.k i)) (o : Matrix (Fin n) (Fin n) (B.D.W (W.k i))) :
      Visor (Sq n) (B.D.W (W.k i)) := {
    p := opPin o, t := W.pick i c • opPin o,
    d := (b.seat.twist B l)⁻¹, h := (unit i r).unit
  }
  let A : Glass W p := fun z => make z.1 (W.label b.beam z.1 z.2) (k.op z)
  refine ⟨D,A,hd,fun _ => rfl,fun _ => rfl,fun i =>
    ((W.crisp_label b.beam i).pair (hw.crisp i)).comp (fun x => make i x.1 x.2),
    X,⟨hw.channel,?_,?_,?_⟩, hX⟩
  · simpa only [Matrix.smul_mul, Matrix.one_mul] using!
      (W.circuit w).mul (W.round w b.right c) hw.channel
  · change (W.circuit w) _ _ _ ((b.g : ℂ) • _)
    rw [Complex.coe_smul]
    exact e.wash hm
  · change (W.circuit w) _ _ _ ((r : ℂ) • _)
    rw [Complex.coe_smul]
    exact W.round w b.right r

end Badge

end OAI.NumberTheory.Langlands.BlochKato.SW
