module

public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.Probe.Orchid
public import OAI.NumberTheory.Langlands.Cube.Geometry
import OAI.NumberTheory.Langlands.DG.Postnikov
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Probe.Resolved

/-!
# Koszul joints

In one axis, the Koszul ribbon has joint vertices between consecutive
layers. The ribbon works universally for every probe.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration.Hinge

open CategoryTheory.Langlands

open DG Probe _root_.CategoryTheory Limits

variable {D : DGCat.{0}} [Stable D]

public abbrev dim (n : ℕ) : Unit → ℕ := fun _ => n
public abbrev level (x : ℤ) : Unit → ℤ := fun _ => x

public abbrev c (n : ℕ) (x : ℤ) : (shape ℤ (dim n)).Obj :=
  corner (dim n) (level x)

public structure Joint (n : ℕ) (x : ℤ) (D : DGCat.{0}) [Stable D] where
  joint : ℕ → (shape ℤ (dim n)).Obj
  layer : ℕ → (shape ℤ (dim n)).Obj
  zero (X : Diag _ D) : IsZero (X.ob (joint 0))
  tip (X : Diag _ D) : IsZero (X.ob (joint (n+2)))
  ext (X : Diag _ D) (k) : D.triCat.ext (X.ob (joint k)) (X.ob (layer k)) (X.ob (joint (k+1)))
  copies (X : Diag _ D) (k) :
    Copies (Cube.Layer (n+1) k) (show D.triCat from X.ob (c n (x+k))) (X.ob (layer k))



variable {C : Type} [Category C] [Preadditive C] [Linear ℚ C]

private lemma petals_flat (I : Fidx) (x : C) :
    Petals (X := (cpx.ι C).obj x) (cpx.flatIn (fun _ : I => x)) := by
  classical
  refine Petals.matrix_iff.mpr ⟨cpx.flatOut (fun _ : I => x), fun i j => ?_, cpx.flat_total _⟩
  split
  · subst j
    exact cpx.flat_diag _ _
  · exact cpx.flat_off _ (Ne.symm ‹_›)

private def layer {m : ℕ} (X : Cube.Vtx m ⥤ C) (k : ℕ)
    (I : Fidx) (e : I ≃ Cube.Layer m k) :
    cpx.Layer (Cube.tot X) (m - (k : ℤ)) where
  idx := I
  ix i := e i
  inj := Subtype.val_injective.comp e.injective
  ran s := by
    rw [Cube.shift_tot]
    have t := Cube.level_add_codim s
    constructor
    · rintro ⟨i,rfl⟩
      replace t := Cube.level_add_codim (e i).val
      rw [(e i).property] at t
      change (Cube.codim (e i).val : ℤ) = _
      omega
    · intro h
      obtain ⟨i,u⟩ := e.surjective ⟨s,by omega⟩
      exact ⟨i,congrArg Subtype.val u⟩

private lemma cell (n : ℕ) (x : ℤ) (k) (I : Fidx) (e : I ≃ Cube.Layer (n+1) k) :
    (layer (koszul (dim n) (level x) () zero_le_one) k I e).cell =
    fun _ => bundle (dim n) (level (x+k)) := by
  funext i
  change bundle (dim n) (Koszul.level (dim n) (level x) () 1 (e i).val) = _
  congr 1
  rw [Koszul.level_eq, (e i).property]
  funext u
  cases u
  simp [level]


public lemma joint_exists (n : ℕ) (x : ℤ) : Nonempty (Joint n x D) := by
  let Y := koszul (dim n) (level x) () zero_le_one
  let I (k) := Fidx.fin (Fintype.card (Cube.Layer (n+1) k))
  let e (k) : I k ≃ Cube.Layer (n+1) k := (Fintype.equivFin _).symm
  let L (k) := layer Y k (I k) (e k)
  obtain ⟨Z,_,_,z,⟨tip⟩,t,_⟩ := cpx.postnikov (dim n ()+1) L
    (fun s => by rw [Cube.shift_tot]; have := Cube.level_add_codim s; omega)
    (fun s => by rw [Cube.shift_tot]; omega)
  let F := (spec ℤ (dim n)).under (D := D)
  refine ⟨⟨Z,fun k => cpx.flat (L k).cell, fun X => (F X).h.map_isZero z,
    fun X => (kills X _ _ zero_le_one).of_iso ((F X).h.mapIso tip),
    fun X k => ⟨_,_,(F X).exact (t k)⟩,
    fun X k => ?_⟩⟩
  dsimp only [L, Y]
  rw [cell]
  exact (((petals_flat (I k) _).map (F X).h).reindex (e k).symm).copies

end OAI.NumberTheory.Langlands.Calibration.Hinge
