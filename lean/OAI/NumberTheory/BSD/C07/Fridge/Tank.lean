module

public import OAI.NumberTheory.BSD.C07.Fridge.Width
public import OAI.NumberTheory.BSD.C07.Fridge.Spectator
public import OAI.NumberTheory.BSD.C03.Strong.Scalable
public import OAI.NumberTheory.BSD.Cat.Neutral.Basic
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure
import OAI.NumberTheory.BSD.Cat.Neutral.ClosureN
import OAI.NumberTheory.BSD.C03.NaryStrict
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Normalizing spectators in finite fridges
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C07

open ShaFiniteness Stage AC

/-- Data for freezing trials indexed by `α`. -/
structure Tank (A : AC) (α : Type) where
  a : α → ℚ
  fuel : α → A.Bundle
  wid (i) : 0 < a i
  neutral (i) : (fuel i).Neutral
  vol (i) : 0 < (fuel i).rank

variable {A : AC} {α ι κ τ : Type} {I : Finset α}

lemma Vertex.Step.peel {v : Vertex ι I κ} {w : Vertex ι I τ} {f i j}
    (h : v.Step w i f j) : Spectator.Step v.frozen w.frozen i := by
  classical
  rw [← h.erase]
  exact Spectator.step_erase h.frozen

namespace Tank

variable (T : Tank A α)

/-- Scale factor of one frozen trial. -/
def r (i : α) : ℝ := T.a i * (T.fuel i).rank

lemma pos (i) : 0 < T.r i :=
  mul_pos (Rat.cast_pos.mpr (T.wid i)) (T.vol i)

variable [A.Tensor] [A.Scalable]

def scaler (I : Finset α) :=
  A.scaler (∏ i ∈ I, T.r i) (Finset.prod_pos fun i _ => T.pos i)

/-- Spectator at a vertex: a normalizing term and one fuel for each frozen axis. -/
def sp (v : Vertex ι I κ) : A.Bundle :=
  spectator (T.scaler I).V T.fuel v.frozen

lemma neutral_sp [A.Ntensor] (v : Vertex ι I κ) : (T.sp v).Neutral :=
  (T.scaler I).neutral_V.tens (.tensor fun _ => T.neutral _)

lemma rank_sp (v : Vertex ι I κ) :
    (T.sp v).rank = (∏ i ∈ I, T.r i)⁻¹ * ∏ i ∈ v.frozen, (T.fuel i).rank := by
  rw [sp, spectator, Bundle.rank_tens, Bundle.rank_tensor, (T.scaler I).rank_V,
      ← Finset.attach_eq_univ, Finset.prod_attach _ (fun i => (T.fuel i).rank)]

/-- Scale after both slicing and tensoring. -/
def factor (v : Vertex ι I κ) : ℝ :=
  (∏ i ∈ I, T.r i)⁻¹ * ∏ i ∈ v.frozen, T.r i

@[implicit_reducible]
def N [A.Ntensor] (v : Vertex ι I κ) : A.N.Obj :=
  (T.sp v).nobj (T.neutral_sp v)

lemma factor_eq [A.Ntensor] (v : Vertex ι I κ) :
    T.factor v = (T.N v).vol * (1 * ((∏ i ∈ v.frozen, T.a i : ℚ) : ℝ)) := by
  rw [factor, N, Bundle.vol_nobj, T.rank_sp, Rat.cast_prod]
  simp only [r, Finset.prod_mul_distrib]
  ring

omit [A.Tensor] [A.Scalable] in
lemma step {v : Vertex ι I κ} {w : Vertex ι I τ} {i f j} (h : v.Step w i f j) :
    T.factor w = T.factor v * (T.r i)⁻¹ := by
  rw [← div_eq_mul_inv, eq_div_iff (T.pos i).ne', factor, factor, ← h.mul_prod T.r]
  ring

section
omit [A.Tensor] [A.Scalable]
variable (ι)

lemma factor_root (I : Finset α) : T.factor (.root ι I) = 1 := by
  rw [factor, Vertex.frozen_root, inv_mul_cancel₀]
  exact (Finset.prod_pos fun i _ => T.pos i).ne'

lemma factor_one {i} (hi : i ∈ I) : T.factor (.one ι hi) = (T.r i)⁻¹ := by
  rw [T.step (Vertex.step_one ι hi), T.factor_root, one_mul]

lemma factor_pair {i j} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    T.factor (.pair ι hi hj hij) = (T.r i)⁻¹ * (T.r j)⁻¹ := by
  rw [T.step (Vertex.left ι hi hj hij), T.factor_one]

end

section

variable {v : Vertex ι I κ} {w : Vertex ι I τ} {f : κ ↪ τ} {i : α} {j : τ}
variable (h : v.Step w i f j)
variable {X Y X' Y' : A.Bundle}

/-- Edge isomorphism between the vertex spectators over equal bundle values. -/
def edge (e : Y = X) : X ⊗ᵦ T.sp v ≅ᵦ (Y ⊗ᵦ T.sp w) ⊗ᵦ T.fuel i :=
  e.symm ▸ Spectator.edge (T.scaler I).V T.fuel X h.peel

open Obj

lemma edge_nat (e : Y = X) (e' : Y' = X') {a : X ⟶ᵦ X'} {b : Y ⟶ᵦ Y'} (p : a ≍ b) :
    (T.edge h e').hom ∘ᵦ a ⊗ₕᵦ (T.sp v).id =
      (b ⊗ₕᵦ (T.sp w).id) ⊗ₕᵦ (T.fuel i).id ∘ᵦ (T.edge h e).hom := by
  subst Y Y'
  obtain rfl := eq_of_heq p
  apply Bundle.Hom.ext
  let P : (T.sp v).obj ⟶ₒ (T.sp w).obj ⊗ₒ (T.fuel i).obj :=
    (Spectator.peel (T.scaler I).V T.fuel h.peel).obj.hom
  have p₁ : Sq X.obj.id X'.obj.id a.obj a.obj := ⟨rfl⟩
  have p₂ : Sq P P (T.sp v).obj.id ((T.sp w).obj.id ⊗ₕ (T.fuel i).obj.id) :=
    ⟨by rw [id_tens_id]; rfl⟩
  exact ((p₁.tens p₂).vert (Sq.vinv ⟨assoc_nat _ _ _⟩)).w

lemma edge_cut (e : Y = X) {U : X.Cut} {V : Y.Cut} (p : U ≍ V) :
    (T.edge h e).hom.fiber.map ((T.sp v).fiber.tensRight.cut U) =
      (T.fuel i).fiber.tensRight.cut ((T.sp w).fiber.tensRight.cut V) := by
  subst Y
  obtain rfl := eq_of_heq p
  let P : (T.sp v).fiber ≅ₒ (T.sp w).fiber ⊗ₒ (T.fuel i).fiber :=
    (Spectator.peel (T.scaler I).V T.fuel h.peel).fiber
  change ((assoc X.fiber (T.sp w).fiber (T.fuel i).fiber).symm.hom ∘ₒ
    X.fiber.id ⊗ₕ P.hom).map _ = _
  rw [tensRight_cut, tensRight_cut, tensRight_cut, Hom.comp_map, Hom.map_tens,
      Hom.id_map, Hom.map_top, Iso.range_hom, map_assoc_symm_tens_top]

end

lemma exchange (coh : Spectator.Coherence)
    {σ ρ : Type} {v : Vertex ι I κ} {x : Vertex ι I τ} {y : Vertex ι I σ} {z : Vertex ι I ρ}
    {i j fx fy gx gy ix jy jx iy}
    (h : v.Step x i fx ix) (k : x.Step z j gx jx)
    (m : v.Step y j fy jy) (n : y.Step z i gy iy)
    {W X Y Z : A.Bundle}
    (a : X = W) (b : Z = X) (c : Y = W) (d : Z = Y) :
    (Bundle.assoc ..).hom ∘ᵦ
        (T.edge k b).hom ⊗ₕᵦ (T.fuel i).id ∘ᵦ (T.edge h a).hom =
      (Z ⊗ᵦ T.sp z).id ⊗ₕᵦ (Bundle.braid ..).hom ∘ᵦ
        (Bundle.assoc ..).hom ∘ᵦ
        (T.edge n d).hom ⊗ₕᵦ (T.fuel j).id ∘ᵦ (T.edge m c).hom := by
  cases a; cases b; cases c
  exact congrArg Bundle.Iso.hom (Spectator.exchange (T.scaler I).V T.fuel _ coh
    h.peel k.peel m.peel n.peel)

end Tank
end OAI.NumberTheory.BSD.C07
