module

public import OAI.NumberTheory.Langlands.AG.WPCone
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing
public import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame

/-! # WP pivots -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.WP

variable {k : Type} [CommRing k] {X : Space k}
  {I : Type} (w : Weights I) {E : I → QC X} {A B : CommAlgCat.{0} k}
  {x : X A} {y : X B}

/-- A coordinate, locally pure block or U. -/
inductive Pivot (E : I → QC X)
  | u
  | v (i : I) (s : (E i).Sec)

namespace Pivot

def weight : Pivot E → ℕ
  | .u => 1
  | .v i _ => w.b i

def mult : Pivot E → ℕ
  | .u => w.D
  | .v i _ => w.mult i

def coord : Pivot E → Vec E x → A
  | .u, z => z.u
  | .v i s, z => z.v i (s.eval x)

variable (d : Pivot E)

lemma pos : 0 < d.weight w := by
  cases d
  · exact Nat.zero_lt_one
  · exact w.pos _

lemma mult_pos : 0 < d.mult w := by
  cases d
  · exact w.posD
  · exact w.mult_pos _

lemma mult_mul : d.mult w * d.weight w = w.D := by
  cases d
  · exact mul_one _
  · exact w.mult_mul _

lemma coord_map (φ : A ⟶ B) (h : X.map φ x = y) (z : Vec E x) :
    d.coord (z.map φ h) = φ (d.coord z) := by
  cases d with
  | u => rfl
  | v i s => rw [coord,coord, ← s.naturality φ h, Vec.map_v]

lemma coord_scale (z : Vec E x) (c : A) :
    d.coord (z.scale w c) = c ^ d.weight w * d.coord z := by
  cases d with
  | u => rw [weight,pow_one]; rfl
  | v => rfl

def slice : Subsp (cone E) where
  mem p := d.coord p.2 = 1
  map φ p h := (d.coord_map φ rfl p.2).trans (by rw [h]; simp)

variable [Finite I]

lemma regular_of_coord {z : Vec E x} (h : IsUnit (d.coord z)) : z.Regular w := by
  cases d with
  | u => exact Vec.regular_of_u h
  | v i s => exact Vec.regular_of_v i _ h

def power (i : I) (s : (E i).Sec) : (QC.word E (w.power i).val).Sec where
  eval x := WordTensor.power i (s.eval x) (w.mult i)
  naturality {A B x y} φ h := by
    refine (WordTensor.map_power (fun i => (E i).mapL φ h) i (s.eval x) (w.mult i)).trans ?_
    exact congrArg (fun a : (E i).obj y => WordTensor.power (M := fun i => (E i).obj y) i a (w.mult i)) (s.naturality φ h)

/-- Pivot form. -/
def form : Pivot E → (forms w E).Sec
  | .u => QC.Sec.ofHom (U w E)
  | .v i s => (power w i s).map (mono w i)

lemma eval_form (z : Vec E x) :
    z.eval w ((d.form w).eval x) = d.coord z ^ d.mult w := by
  cases d with
  | u =>
    rw [form,QC.Sec.eval_ofHom,Vec.eval_U,mul_one]; rfl
  | v i s => exact z.eval_power w i _

def sec : (line w E).sheaf.Sec :=
  ((d.form w).pull (π w E)).map (q w E)

@[simp] lemma sec_u : (u : Pivot E).sec w = boundary w E := rfl

lemma sec_v (i : I) (s : (E i).Sec) :
    (v i s).sec w = ((power w i s).pull (π w E)).map (edge w E i) := rfl

lemma frame_sec (z : Vec E x) (hz : z.Regular w) :
    (z.frame hz).coeff ((d.sec w).eval (z.pt hz)) = d.coord z ^ d.mult w :=
  d.eval_form w z

/-- Pivot chart. -/
def chart := (d.sec w).away

lemma chart_mem (z : Vec E x) (hz : z.Regular w) :
    (d.chart w).mem (z.pt hz) ↔ IsUnit (d.coord z) := by
  rw [chart,QC.Sec.away_mem_line]
  change (line w E).IsFrame _ ↔ _
  rw [QC.Line.isFrame_iff_coeff (z.frame hz),frame_sec]
  exact isUnit_pow_iff (d.mult_pos w).ne'

lemma slice_le : d.slice ≤ punctured w E :=
  fun _ _ (h : d.coord _ = 1) => d.regular_of_coord w (h.symm ▸ isUnit_one)

def cover : d.slice.space ⟶ (d.chart w).space where
  app p := by
    refine ⟨p.val.2.pt (d.slice_le w p.property), (d.chart_mem w ..).mpr ?_⟩
    exact (show d.coord p.val.2 = 1 from p.property).symm ▸ isUnit_one
  naturality φ p := Subtype.ext (Vec.map_pt φ rfl _).symm

end Pivot
end OAI.NumberTheory.Langlands.AG.WP
