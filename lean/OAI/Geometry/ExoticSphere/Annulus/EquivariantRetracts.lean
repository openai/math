import OAI.Geometry.ExoticSphere.AnnularWords.AnnulusModel
import OAI.RepresentationTheory.Algebraic.TensorWords

/-!
Equivariant retracts realize highest-weight summands and transport their intertwiners.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.RepresentationTheory.Algebraic
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords
open scoped TensorProduct

namespace Annulus.SimpleObjects

variable {h : PhaseMode}

section
variable {G : Type} [Group G] {O : CoordinateRing G} {U V W T : Type}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]

theorem maps_tensor {ρ : RationalRep O U} {σ : RationalRep O V} {τ : RationalRep O W}
    {χ : RationalRep O T}
    {f : U →ₗ[ℂ] V} {g : W →ₗ[ℂ] T} (hf : ρ.Intertwines σ f) (hg : τ.Intertwines χ g) :
    (ρ.tensor τ).Intertwines (σ.tensor χ) (TensorProduct.map f g) := by
  intro a v
  induction v with
  | tmul x y =>
    simp only [RationalRep.tensor_act, TensorProduct.map_tmul]
    rw [hf a x, hg a y]
  | add _ _ ih jh => rw [map_add,map_add,map_add,map_add,ih,jh]

structure EquivariantRetract (ρ : RationalRep O U) (σ : RationalRep O V) where
  inc : U →ₗ[ℂ] V
  pr : V →ₗ[ℂ] U
  incM : ρ.Intertwines σ inc
  prM : σ.Intertwines ρ pr
  cancel : pr ∘ₗ inc = LinearMap.id

namespace EquivariantRetract
variable {ρ : RationalRep O U} {σ : RationalRep O V} {τ : RationalRep O W} {χ : RationalRep O T}

def refl (ρ : RationalRep O U) : EquivariantRetract ρ ρ where
  inc := LinearMap.id
  pr := LinearMap.id
  incM := ρ.maps_id
  prM := ρ.maps_id
  cancel := rfl

def ofEquiv {e : U ≃ₗ[ℂ] V} (he : ρ.Intertwines σ e.toLinearMap) : EquivariantRetract ρ σ where
  inc := e.toLinearMap
  pr := e.symm.toLinearMap
  incM := he
  prM := he.symm
  cancel := LinearMap.ext (e.symm_apply_apply)

def trans (b : EquivariantRetract ρ σ) (c : EquivariantRetract σ τ) : EquivariantRetract ρ τ where
  inc := c.inc ∘ₗ b.inc
  pr := b.pr ∘ₗ c.pr
  incM := c.incM.comp b.incM
  prM := b.prM.comp c.prM
  cancel := by
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc b.inc,
      c.cancel, LinearMap.id_comp, b.cancel]

def tensor (b : EquivariantRetract ρ σ) (c : EquivariantRetract τ χ) :
    EquivariantRetract (ρ.tensor τ) (σ.tensor χ) where
  inc := TensorProduct.map b.inc c.inc
  pr := TensorProduct.map b.pr c.pr
  incM := maps_tensor b.incM c.incM
  prM := maps_tensor b.prM c.prM
  cancel := by rw [← TensorProduct.map_comp,b.cancel,c.cancel,TensorProduct.map_id]

end EquivariantRetract
end

open OAI.RepresentationTheory.Algebraic.GL2

abbrev WeightLabel (h : PhaseMode) := Label (h = .lifted)

def EquivariantRetract.wordBox {x y x' y' : Word h} (b : EquivariantRetract (word x) (word x'))
    (c : EquivariantRetract (word y) (word y')) :
    EquivariantRetract (word (x.append y)) (word (x'.append y')) :=
  (.trans (.ofEquiv (maps_fuse_word x y).symm)
    (.trans (b.tensor c) (.ofEquiv (maps_fuse_word x' y'))))

theorem simple_equivariantRetract (x : Word h) (s : WeightLabel h)
    (w : s.val.centralWeight = x.weight) (n : s.val.degree ≤ x.n) :
    Nonempty (EquivariantRetract (simple s) (word x)) := by
  obtain ⟨i, j, hi, hj, e⟩ := summand_word x s w n
  exact ⟨⟨i, j, hi, hj, e⟩⟩

theorem some_word (s : WeightLabel h) :
    ∃ x : Word h, Nonempty (EquivariantRetract (simple s) (word x)) := by
  obtain ⟨x, i, j, hi, hj, e⟩ := word_generator s
  exact ⟨x, ⟨i, j, hi, hj, e⟩⟩

theorem word_equiv_of (x y : Word h) (w : x.weight = y.weight) (n : x.n = y.n) :
    ∃ e : Col x ≃ₗ[ℂ] Col y, (word x).Intertwines (word y) e.toLinearMap :=
  exists_equiv _ _ (fun _ _ => by rw [char_word, char_word, w, n])

theorem blank_equiv_unit (h : PhaseMode) :
    ∃ e : Col (Word.nil (h := h)) ≃ₗ[ℂ] ((unit (h = .lifted)).idx → ℂ),
      (word .nil).Intertwines (simple (unit (h = .lifted))) e.toLinearMap := by

  have e : Module.finrank ℂ (Col (Word.nil (h := h))) =
      Module.finrank ℂ ((unit (h = .lifted)).idx → ℂ) := by
    change Module.finrank ℂ ((Fin 0 → BasisIndex) → ℂ) =
        Module.finrank ℂ (Fin 1 → ℂ)
    simp
  refine ⟨LinearEquiv.ofFinrankEq _ _ e, fun g v => ?_⟩
  rw [simple_unit, word_act, act_blank, Matrix.toLin'_one]
  rfl

theorem blank_equivariantRetract (z : Word h) (w : z.weight = 0) :
    Nonempty (EquivariantRetract (word .nil) (word z)) := by
  obtain ⟨_, e⟩ := blank_equiv_unit h
  obtain ⟨b⟩ := simple_equivariantRetract z (unit _) (w.symm) (Nat.zero_le _)
  exact ⟨(EquivariantRetract.ofEquiv e).trans b⟩

theorem word_equivariantRetract (x y : Word h) (w : x.weight = y.weight) (n : x.n ≤ y.n) :
    Nonempty (EquivariantRetract (word x) (word y)) := by
  let k := (y.n - x.n) / 2
  obtain ⟨z, zw, zn⟩ := exists_word_bits (h := h) k k (fun _ => rfl)
  rw [sub_self] at zw
  have m : (x.append z).n = y.n := by
    rw [Word.n_append, zn]
    unfold k
    have := x.parity
    have := y.parity
    omega
  obtain ⟨_, e⟩ := word_equiv_of (x.append z) y (by rw [Word.weight_append, zw, add_zero, w]) m
  obtain ⟨b⟩ := blank_equivariantRetract z zw
  rw [← Word.append_nil x]
  exact ⟨(EquivariantRetract.wordBox (.refl (word x)) b).trans (.ofEquiv e)⟩

end Annulus.SimpleObjects

namespace AnnularWords.Representation
open Annulus.SimpleObjects

variable {h : PhaseMode} {ι : Type*} {w : ι → Word h} {S : Morita.BundledCategory} {cl : ι → S}

def lin (r : Representation w cl) {i j} :
    S.cohomology (cl i) (cl j) →ₗ[ℂ] Col (w i) →ₗ[ℂ] Col (w j) :=
  Matrix.toLin'.toLinearMap.comp r.map

theorem lin_val (r : Representation w cl) {i j} (u : S.cohomology (cl i) (cl j)) :
    r.lin u = Matrix.toLin' (r.map u) := rfl

theorem lin_one (r : Representation w cl) (i) :
    r.lin (S.one (cl i)) = LinearMap.id := by
  rw [lin_val, r.one, Matrix.toLin'_one]

theorem lin_mul (r : Representation w cl) {i j k} (u : S.cohomology (cl j) (cl k))
    (v : S.cohomology (cl i) (cl j)) :
    r.lin (u ⋄ v) = r.lin u ∘ₗ r.lin v := by
  rw [lin_val, r.mul, Matrix.toLin'_mul]
  rfl

theorem lin_maps (r : Representation w cl) {i j} (u : S.cohomology (cl i) (cl j)) :
    (word (w i)).Intertwines (word (w j)) (r.lin u) :=
  (maps_word ..).mpr (r.intertwines u)

theorem lin_ext (r : Representation w cl) {i j} {u v : S.cohomology (cl i) (cl j)}
    (hu : Morita.Homogeneous 0 u) (hv : Morita.Homogeneous 0 v) (e : r.lin u = r.lin v) :
    u = v :=
  r.ext_elem hu hv (Matrix.toLin'.injective e)

theorem lin_full (r : Representation w cl) {i j} {l : Col (w i) →ₗ[ℂ] Col (w j)}
    (hl : (word (w i)).Intertwines (word (w j)) l) :
    ∃ u : S.cohomology (cl i) (cl j), Morita.Homogeneous 0 u ∧ r.lin u = l := by
  obtain ⟨f, rfl⟩ := Matrix.toLin'.surjective l
  obtain ⟨u, hu, e⟩ := (r.range i j f).mp ((maps_word ..).mp hl)
  exact ⟨u, hu, congrArg Matrix.toLin' e⟩

theorem retract_branch (r : Representation w cl) (i j)
    (b : EquivariantRetract (word (w i)) (word (w j))) :
    Nonempty (S.Retract (cl i) (cl j)) := by
  obtain ⟨u, hu, e⟩ := r.lin_full b.incM
  obtain ⟨v, hv, f⟩ := r.lin_full b.prM
  refine ⟨⟨u, v, hu, hv, r.lin_ext (by simpa using hv.mul hu) (S.underlying.one_degree _) ?_⟩⟩
  rw [lin_mul, lin_one, e, f, b.cancel]

theorem retract (r : Representation w cl) (i j)
    (e : (w i).weight = (w j).weight)
    (n : (w i).n ≤ (w j).n) :
    Nonempty (S.Retract (cl i) (cl j)) :=
  r.retract_branch i j (word_equivariantRetract _ _ e n).some

theorem nil_retract {obj : Word h → S}
    (r : Representation id obj) (x) (e : x.weight = 0) :
    Nonempty (S.Retract (obj .nil) (obj x)) :=
  r.retract .nil x (Word.weight_nil.trans e.symm) (Nat.zero_le _)

end AnnularWords.Representation

end

end OAI.Geometry.ExoticSphere
