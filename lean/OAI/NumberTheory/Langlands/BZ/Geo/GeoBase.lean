module

public import OAI.NumberTheory.Langlands.BZ.Parabolic
public import OAI.NumberTheory.Langlands.Blocks.Grid
public import OAI.MeasureTheory.Langlands.MatrixGroupMeasurable
public import OAI.NumberTheory.Langlands.SmRep.ExactOp
import OAI.NumberTheory.Langlands.JacquetExact
import OAI.NumberTheory.Langlands.SmRep.Twist

/-!
# Notation and parabolic basics for the geometric lemma
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ.Geo

open Langlands

open Langlands.MGL _root_.Topology

variable (K : Type) [NontriviallyNormedField K] {a b c d n : ℕ}

abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) K
abbrev M (a b : ℕ) := MGL a K × MGL b K
abbrev P (e : a + b = n) := (Blocks.bin a b e).parabolic K
abbrev U (e : a + b = n) := (Blocks.bin a b e).unipotent K

variable {K} (e : a + b = n)

abbrev inc : P K e →ₜ* MGL n K := (P K e).subtypeₜ
abbrev proj : P K e →ₜ* M K a b := projHom a b e

scoped instance [LocalFld K] : SigmaCompactSpace (P K e) :=
  (Blocks.bin a b e).isClosed_parabolic.sigmaCompactSpace

lemma closed_inc : IsClosedEmbedding (inc (K := K) e) :=
  (Blocks.bin a b e).isClosed_parabolic.isClosedEmbedding_subtypeVal

def bl : M K a b →ₜ* P K e :=
  (blockHom a b e).codRestrict _ (block₂_mem_parabolic e)

def up : U K e →ₜ* P K e :=
  (U K e).subtypeₜ.codRestrict _ fun v ↦
    (Blocks.bin a b e).unipotent_le_parabolic v.property

lemma proj_bl (m : M K a b) : proj e (bl e m) = m := proj₂_block₂ e m
lemma proj_up (v : U K e) : proj e (up e v) = 1 :=
  (mem_bin_unipotent_iff_proj₂ e (up e v)).mp v.property

lemma exists_up (q : P K e) (h : proj e q = 1) : ∃ v, up e v = q :=
  ⟨⟨q.1, (mem_bin_unipotent_iff_proj₂ e q).mpr h⟩, rfl⟩

lemma up_normal (q : P K e) (v : U K e) : ∃ w, q * up e v = up e w * q := by
  obtain ⟨w,h⟩ := exists_up e (q * up e v * q⁻¹) (by rw [map_mul, map_mul, proj_up]; simp)
  exact ⟨w, by rw [h]; simp⟩

/-- Multiplicative notation version of the standard matrix parametrization of the radical. -/
def radHom : Multiplicative (Mat K a b) →ₜ* U K e :=
  ⟨(radEquiv (R := K) a b e).toMonoidHom, continuous_radEquiv e⟩

/-- Matrix parametrization of the radical. -/
def rad (z : Mat K a b) : U K e := radHom e (.ofAdd z)

lemma rad_add (y z : Mat K a b) : rad e (y + z) = rad e y * rad e z :=
  map_mul (radHom e) (.ofAdd y) (.ofAdd z)

lemma rad_zero : rad (K := K) e 0 = 1 := map_one (radHom e)

lemma rad_surj : Function.Surjective (rad (K := K) e) := by
  intro v
  obtain ⟨z,h⟩ := (radEquiv a b e).surjective v
  exact ⟨z.toAdd,h⟩

lemma up_bl (q : P K e) : ∃ z, q = up e (rad e z) * bl e (proj e q) := by
  obtain ⟨v,h⟩ := exists_up e (q * (bl e (proj e q))⁻¹) (by rw [map_mul, map_inv, proj_bl]; simp)
  obtain ⟨z,rfl⟩ := rad_surj e v
  exact ⟨z, by rw [h]; simp⟩

lemma bl_up (q : P K e) : ∃ z, q = bl e (proj e q) * up e (rad e z) := by
  obtain ⟨v,h⟩ := exists_up e ((bl e (proj e q))⁻¹ * q) (by rw [map_mul, map_inv, proj_bl]; simp)
  obtain ⟨z,rfl⟩ := rad_surj e v
  exact ⟨z, by rw [h]; simp⟩

section
open Langlands.SmRep
variable [LocalFld K] [IsUltrametricDist K]

/-- Normalized Jacquet module, defined for parabolic representations. -/
def J (π : SmRep (P K e)) : SmRep (M K a b) :=
  (π.coinv (up e) 1 (bl e)).twist deltaHalf⁻¹

lemma exactOp_J : ExactOp (J (K := K) e) := by
  have hn : Normalizes (up (K := K) e) 1 (bl e) := by
    intro m v
    obtain ⟨w,h⟩ := up_normal e (bl e m) v
    exact ⟨w,h,rfl⟩
  exact (exactOp_twist _).comp (exactOp_coinv hn (indCompact_unipotent _))

lemma J_pull (π : SmRep (MGL n K)) :
    J e (π.pull (inc e)) = jacquet a b e π := rfl

end

/-!
For a grid with row totals a, b and column totals c, d, we use a parabolic of
the column Levi, with two independent 2-block factors.
-/

variable (g : Blocks.Grid a b c d)

variable (K) in
abbrev R := (P K g.ac) × (P K g.bd)

/-- Inclusion into column Levi. -/
abbrev incl : R K g →ₜ* M K c d := (inc g.ac).prodMap (inc g.bd)

scoped instance [LocalFld K] : SigmaCompactSpace (P K e) :=
  (Blocks.bin a b e).isClosed_parabolic.sigmaCompactSpace

lemma closed_incl : IsClosedEmbedding (incl (K := K) g) :=
  (closed_inc g.ac).prodMap (closed_inc g.bd)

/-- Reordered projections to first row. -/
def ab : R K g →ₜ* M K g.A g.B :=
  ((ContinuousMonoidHom.fst ..).comp (proj g.ac)).prodMap
    ((ContinuousMonoidHom.fst ..).comp (proj g.bd))

/-- Reordered projections to second row. -/
def cd : R K g →ₜ* M K g.C g.D :=
  ((ContinuousMonoidHom.snd ..).comp (proj g.ac)).prodMap
    ((ContinuousMonoidHom.snd ..).comp (proj g.bd))

/-- Column half moduli. -/
def delta [LocalFld K] : R K g →ₜ* ℂˣ :=
  ((deltaHalf.comp (proj g.ac)).comp (.fst _ _)) *
  ((deltaHalf.comp (proj g.bd)).comp (.snd _ _))

lemma delta_apply [LocalFld K] (r : R K g) : delta g r =
    deltaHalf (proj g.ac r.1) * deltaHalf (proj g.bd r.2) := rfl

lemma row (a b : ℕ) : a + b = a + b := rfl

def w (h : c + d = a + b) : MGL (a+b) K := weyl K (g.perm (row a b) h)

end OAI.NumberTheory.Langlands.BZ.Geo
