module

public import OAI.AlgebraicTopology.PathDescent.Subgroup
public import OAI.AlgebraicTopology.PathDescent.Descent

namespace OAI

@[expose] public section

/-!
# Construct local germs making a section when transit simply-connected
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.PathDescent
open Function Set Filter Topology TopologicalSpace unitInterval Transport
open Path.Homotopic.Quotient (refl trans)
universe u v w
variable {X : Type u} {G : X → Type v} {U : Type w} [TopologicalSpace X] {ι : Type*}

structure LocalTrivializations (G : X → Type v) (U : Type w) (O : ι → Set X) where
 isOpen : ∀ i, IsOpen (O i)
 isPathConnected : ∀ i, IsPathConnected (O i)
 cover : ∀ x, ∃ i, x ∈ O i
 branch : ∀ i (x : O i), U ≃ G x.val
 isOpen_agreement : ∀ i j a b, IsOpen {x | ∃ (p : x ∈ O i) (q : x ∈ O j), branch i ⟨x, p⟩ a = branch j ⟨x, q⟩ b}

variable {O : ι → Set X}
namespace LocalTrivializations
variable (D : LocalTrivializations G U O)

def fiberEquiv (x) : U ≃ G x := D.branch _ ⟨x, (D.cover x).choose_spec⟩
def localCoordinates (i) (x : O i) : Equiv.Perm U := (D.fiberEquiv x).trans (D.branch i x).symm
lemma localCoordinates_eq (i) (x : O i) (a : U) : D.branch i x
    (D.localCoordinates i x a) = D.fiberEquiv x a := Equiv.apply_symm_apply ..
lemma agree_along_path (γ : Curve X) {i j a b} (hi : ∀ t, γ t ∈ O i) (hj : ∀ t, γ t ∈ O j) (u v : I)
 (p : D.branch i ⟨γ u, hi u⟩ a = D.branch j ⟨γ u, hj u⟩ b) : D.branch i ⟨γ v, hi v⟩ a = D.branch j ⟨γ v, hj v⟩ b := by
 let U (b : _) := {t : I | D.branch i ⟨γ t, hi t⟩ a = D.branch j ⟨γ t, hj t⟩ b}
 have o (b) : IsOpen (U b) := by
   convert (D.isOpen_agreement i j a b).preimage γ.continuous using 1; ext x; exact ⟨fun p => ⟨_, _, p⟩, fun ⟨_, _, p⟩ => p⟩
 have C : IsClosed (U b) := by
   apply isOpen_compl_iff.mp; apply isOpen_iff_mem_nhds.mpr; intro x h
   obtain ⟨d, e⟩ := (D.branch j ⟨γ x, hj x⟩).surjective (D.branch i ⟨γ x, hi x⟩ a)
   have K : d ≠ b := by rintro rfl; exact h e.symm
   refine mem_of_superset ((o d).mem_nhds (show x ∈ U d from e.symm)) (fun t ht hx => K ((D.branch j ⟨γ t, hj t⟩).injective ((show D.branch i ⟨γ t, hi t⟩ a = D.branch j ⟨γ t, hj t⟩ d from ht).symm.trans (show _ ∈ U b from hx))))
 exact (show v ∈ U b from (IsClopen.eq_univ ⟨C, o b⟩ ⟨u, p⟩).symm ▸ mem_univ v)

def transportData : LocalTransports X ι (Equiv.Perm U) where
 chart := O
 opens := D.isOpen
 cover := D.cover
 read := fun i => coboundary (localCoordinates D i)
 agree i j γ δ h := by
   let p : Curve X := ⟨fun t => (γ t).val, continuous_subtype_val.comp γ.continuous⟩
   have J (t : I) : p t ∈ O j := (show p t = (δ t).val from h t).symm ▸ (δ t).2
   have W (t) : δ t =⟨p t, J t⟩ := Subtype.ext (h _).symm
   ext a : 1
   change ((localCoordinates D i (γ 0)).symm (localCoordinates D i (γ 1) a)) = ((localCoordinates D j (δ 0)).symm (localCoordinates D j (δ 1) a))
   rw [W 0, W 1]
   let d := D.localCoordinates i (γ 1) a; let b := D.localCoordinates j ⟨p 1, J 1⟩ a
   change (D.fiberEquiv (p 0)).symm (D.branch i (γ 0) d) = (D.fiberEquiv (p 0)).symm (D.branch j ⟨p 0, J 0⟩ b)
   exact congrArg _ (D.agree_along_path p (show ∀ t, p t ∈ O i from fun t => (γ t).2) J 1 0 ((D.localCoordinates_eq i (γ 1) a).trans (D.localCoordinates_eq j ⟨p 1, J 1⟩ a).symm))

variable [SimplyConnectedSpace X]
-- `PathClass` has subsingleton instance
def parallelSection (b x : X) := D.transportData.glued.eval (chosenPathClass x b)
lemma parallelSection_self (b) :
    parallelSection D b b = 1 := by unfold parallelSection; rw [Subsingleton.elim (chosenPathClass b b) (refl b), Transport.eval_refl]
lemma parallelSection_on_chart (b : X) (i) (x y : O i) : parallelSection D b x =
    ((D.localCoordinates i x)⁻¹ * D.localCoordinates i y) * parallelSection D b y := by
 let _ : PathConnectedSpace (O i) := isPathConnected_iff_pathConnectedSpace.mp (D.isPathConnected i)
 let P : PathClass x y := chosenPathClass x y
 let Q : PathClass (x : X) y.val := P.map (D.transportData.incl i)
 unfold parallelSection; rw [show chosenPathClass x.val b = trans Q (chosenPathClass y.val b) from Subsingleton.elim .., Transport.eval_trans]; congr 1
 change D.transportData.glued.eval (P.map (D.transportData.incl i)) = _
 exact (congrArg (fun (t : Transport (O i) _) => t.eval P) (D.transportData.glued_patch i)).trans (eval_coboundary (D.localCoordinates i) P)

include D in
theorem exists_section (b : X) (a : G b) : ∃ s : ∀ x, G x, s b = a ∧ ∀ i, ∃ c : U, ∀ x : O i,
      s x.val = D.branch i x c := by
 let z (x : X) := D.parallelSection b x ((D.fiberEquiv b).symm a)
 let s (x : X) := D.fiberEquiv x (z x)
 refine ⟨s,?_,?_⟩
 · dsimp only [s, z]; rw [parallelSection_self]; simp
 intro i; obtain ⟨y⟩ := (D.isPathConnected i).nonempty.to_subtype
 refine ⟨D.localCoordinates i y (z y), fun x =>?_⟩; change D.fiberEquiv x.val (z x.val) = _
 rw [← localCoordinates_eq D i x]; congr 1; change D.localCoordinates i x (D.parallelSection b _ ((D.fiberEquiv b).symm a)) = _; rw [D.parallelSection_on_chart b i x y]; simp [z]
end LocalTrivializations
end AlgebraicTopology.PathDescent

end

end

end OAI
