module

public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Surface
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Mat

/-!
## Period matrices

A packet is the arithmetic input for a kit. The étale basis has
action `ρ`. Columns of `N` are these vectors in a de Rham basis.
Weights are witnessed by the decomposition `N=diag(π^wt)*U`
for the standard leg uniformizer π.

Drilled periods `P` are an auxiliary basis, expressed in the
étale basis as columns, depending locally constantly on a Galois
parameter and polynomially on an extra variable. At each leg, in the
de Rham basis these columns are polynomials with algebraic coefficients
after centering the extra variable using the leg log; varying the
Galois parameter acts on those coefficients. Leg re-expansion at
all (even negative-frequency) indices is built in. We do not require
the drilled periods to have an intrinsic Galois or Frobenius action.

`Column` supplies material to build a packet for an extension of
the trivial representation by the packet's representation, with a
crystalline-type lift (this means here an extra-variable-independent
period vector with prescribed leg readings).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open Matrix (diagonal fromBlocks)
open scoped Polynomial
open TopologicalSpace

variable {p : ℕ} [Fact p.Prime]

namespace Surface
variable (S : Surface p)

abbrev embed := S.O.subtype
abbrev pi := S.embed S.uniform
abbrev algF := S.embed.comp S.alg
abbrev qp := S.alg.comp (algebraMap ℚ_[p] (QpBar p))
abbrev qpF := S.embed.comp S.qp
abbrev zet := S.qpF.comp (algebraMap ℤ_[p] ℚ_[p])
abbrev change (g : Gp p) := S.alg.comp g.toAlgHom.toRingHom

def center (f : ℤ) : S.O := S.qp ((p : ℚ_[p]) ^ (-f)) * S.log

lemma embed_inj : Function.Injective S.embed := Subtype.val_injective

lemma pi_ne : S.pi ≠ 0 := (map_ne_zero_iff _ S.embed_inj).mpr S.xi_ne
end Surface

structure Packet (S : Surface p) (ι : Type) [Fintype ι] [DecidableEq ι] where
  ρ : Gp p →* Sq ι ℤ_[p]
  continuous : Continuous ρ
  wt : ι → ℤ
  U : Sq ι S.O
  N : Sq ι S.F
  unit_U : IsUnit U
  split : N = diagonal (fun i => S.pi ^ wt i) * U.map S.embed
  gal (g) : N.map (S.gal g).toRingHom = N * (ρ g).map S.zet
  P : Gp p → Sq ι (Polynomial S.C)
  L : ℤ → Sq ι (Polynomial (QpBar p))
  unit_P (g) : IsUnit (P g)
  unit_L (f) : IsUnit (L f)
  smooth : IsLocallyConstant P
  compare (f) (g) : N.map Polynomial.C * (P g).map (rise (S.j f)) =
    ((L f).map (cv (S.change g) (-S.center f))).map (rise S.embed)

variable {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]

open Polynomial (C)

namespace Packet

open ArithmeticGeometry.Langlands

variable (V : Packet S ι)

def Clear := ∃ A : Sq ι S.C, ∀ g, V.P g = A.map C

abbrev Pos := {i // 0 < V.wt i}
abbrev Wide := ι ⊕ V.Pos

lemma unit_N : IsUnit V.N := by
  rw [V.split]
  exact (unit_diag _ (fun _ => isUnit_iff_ne_zero.mpr (zpow_ne_zero _ S.pi_ne))).mul
    (mmap_unit _ V.unit_U)

def tag (l : ℕ) {R : Type*} [CommRing R] : Matrix ι V.Pos R :=
  Matrix.of fun i j => if i = j.val then p ^ l else 0

lemma tag_map (l) {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) :
    (V.tag l).map f = V.tag l := Matrix.ext fun i j => by
  simp only [tag, Matrix.map_apply, Matrix.of_apply]
  split <;> simp

structure Column where
  lev : ℕ
  c : Matrix ι V.Pos S.C
  d : Matrix ι V.Pos S.O
  cocycle : Gp p → Matrix ι V.Pos ℤ_[p]
  continuous : Continuous cocycle
  cocycle_one : cocycle 1 = 0
  cocycle_mul (g h) : cocycle (g * h) = V.ρ g * cocycle h + cocycle g
  /-- The correction d transforms with error the extension cocycle. -/
  gal (g) : (V.ρ g).map S.zet * ((d.map S.embed).map (S.gal g).toRingHom)
    = (cocycle g).map S.zet + d.map S.embed
  direction (f) : V.N * c.map (S.j f) + V.N * d.map S.embed = V.tag lev

namespace Column
variable {V} (b : V.Column)

def rep : Gp p →* Sq V.Wide ℤ_[p] where
  toFun g := fromBlocks (V.ρ g) (b.cocycle g) 0 1
  map_one' := by rw [map_one, b.cocycle_one, Matrix.fromBlocks_one]
  map_mul' g h := by
    simp [b.cocycle_mul, Matrix.fromBlocks_multiply]

def over : Packet S V.Wide where
  ρ := b.rep
  continuous := V.continuous.matrix_fromBlocks b.continuous continuous_const continuous_const
  wt := Sum.elim V.wt (fun _ => 0)
  U := fromBlocks V.U (V.U * b.d) 0 1
  N := fromBlocks V.N (V.N * b.d.map S.embed) 0 1
  unit_U := block_unit V.unit_U isUnit_one _
  split := by
    have e : (fun i : V.Wide => S.pi ^ Sum.elim V.wt (fun _ => 0) i) =
        Sum.elim (fun i => S.pi ^ V.wt i) (fun _ => 1) := by
      funext i; cases i <;> simp
    rw [e, ← Matrix.fromBlocks_diagonal, Matrix.diagonal_one, Matrix.fromBlocks_map, mmap_zero, mmap_one,
      Matrix.fromBlocks_multiply, V.split, Matrix.map_mul, ← Matrix.mul_assoc]
    simp
  gal g := by
    simp only [rep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.fromBlocks_map, mmap_zero, mmap_one,
      Matrix.fromBlocks_multiply, Matrix.map_mul, V.gal]
    rw [Matrix.mul_assoc, b.gal, Matrix.mul_add]
    simp
  P g := fromBlocks (V.P g) (b.c.map C) 0 1
  L f := fromBlocks (V.L f) (V.tag b.lev) 0 1
  unit_P _ := block_unit (V.unit_P _) isUnit_one _
  unit_L _ := block_unit (V.unit_L _) isUnit_one _
  smooth := V.smooth.comp (fun A => fromBlocks A (b.c.map C) 0 1)
  compare f g := by
    simp only [Matrix.fromBlocks_map, mmap_zero, mmap_one, Matrix.fromBlocks_multiply,
      tag_map, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, V.compare]
    rw [mmap_exchange (rise_C _) b.c, ← Matrix.map_mul, ← mmap_add, b.direction, tag_map]

end Column

/-- A scaling family, to accommodate later denominator clearances when
choosing BKF bases. -/
structure Lines where
  col : ℕ → V.Column
  scale (n) : (col n).c = (p:S.C) ^ n • (col 0).c

structure Size where
  n : ℕ
  w : ℕ
  le : n ≤ w
  lower (i) : 0 ≤ V.wt i + (n : ℤ)
  upper (i) : V.wt i + (n : ℤ) ≤ w

structure Tate : Prop where
  ρ (g) : V.ρ g = (cyclo ℚ_[p] p g).val • 1
  wt (i) : V.wt i = 1
  clear : V.Clear

variable {V}

def Tate.size (h : V.Tate) : V.Size :=
  ⟨0, 1, by decide, fun i => by simp [h.wt], fun i => by simp [h.wt]⟩

def Size.over (s : V.Size) (b : V.Column) : b.over.Size :=
  ⟨s.n, s.w, s.le,
    by rintro (i|i); exact s.lower i; change 0 ≤ 0 + (s.n : ℤ); simp,
    by rintro (i|i); exact s.upper i; change 0 + (s.n : ℤ) ≤ s.w; simpa using s.le⟩

end Packet
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
