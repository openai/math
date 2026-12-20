module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Channel
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Nodes
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB

/-!
# Reifying a code as section frames
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier

open Coding

variable {k I : Type} [Field k] [Fintype I] {d : ℕ}
  (U : Panel k d) (q : Setup d)

def spot (i : Coding.Site d) (p : U.D q.h) : Spot k ((U.D q.h).𝒪 p) where
  α := (U.πD q.h).spStalk p
  x := U.F.carrierX q.h p
  t := U.F.axisD (siteMark i).1 q.h p

/-- A code for a sheaf downstairs. -/
def Models (σ : k ≃+* k) (A : Code k d) (M : (U.D q.h).Mod) : Prop :=
  ∃ lift : A.S → M.Sections, ∀ (i : Coding.Site d) (p : U.D q.h),
    p = U.pointD q.h_pos (siteMark i) →
    ∃ C : Channel σ q.l q.P (spot U q i p) (M p) (A.corner i),
      ∀ v, C.read (lift v p ()) = A.ev i v

variable {U q}
  {σ : k ≃+* k} {A : Code k d} {M : (U.D q.h).Mod}

def SpansAt (F : I → M.Sections) (i : Coding.Site d) : Prop :=
  ∀ p : U.D q.h, p = U.pointD q.h_pos (siteMark i) →
    Submodule.span ((U.D q.h).𝒪 p) (Set.range fun j => F j p ()) = ⊤

structure SectionTransition (T : q.Λ → Matrix I I k) (H V : I → M.Sections) : Prop where
  horizontal (i) : SpansAt H (W i)
  vertical (i) : SpansAt V (Y i)
  vanishing (i : Fin d) (a : Fin q.h) (b : Fin q.l) (hab : a.val + b.val < q.h) :
    T (i,a,b) = 0
  expansion (i : Fin d) (p : U.D q.h) (hp : p = U.pointD q.h_pos (.Y,i)) (j) :
    let s := spot U q (Y i) p
    ∃ w : M p, s.t ^ q.l • w = H j p () -
      ∑ a, ∑ b, (s.x ^ a.val * s.t ^ b.val) • ∑ j', s.α (T (i,a,b) j' j) • V j' p ()

lemma Models.sectionTransition (hm : Models U q σ A M) (vb : M.VB)
    {τ : Coding.Tuple k q.Λ} (frames : A.Frames q τ)
    (dim : Module.finrank k τ.V = Fintype.card I) :
    ∃ (T : q.Λ → Matrix I I k) (H V : I → M.Sections),
      SectionTransition T H V ∧ τ.Iso (ofMatrices (fun i => (T i).map σ)) := by
  classical
  obtain ⟨H,V,hH,hV,e,hv⟩ := frames
  obtain ⟨lift,h⟩ := hm
  let B := (Module.finBasisOfFinrankEq k τ.V dim).reindex (Fintype.equivFin I).symm
  let T (a : q.Λ) := (LinearMap.toMatrix B B (τ.op a)).map σ.symm
  have iso : τ.Iso (ofMatrices (fun i => (T i).map σ)) := by
    have he (i) : (T i).map σ = LinearMap.toMatrix B B (τ.op i) := by
      ext; exact σ.apply_symm_apply _
    simp only [he]
    exact ⟨B.equivFun, fun a v => (LinearMap.toMatrix_mulVec_repr B B (τ.op a) v).symm⟩
  have span (F : τ.V →ₗ[k] A.S) (i)
      (hf : Function.Bijective ((A.corner i).square q.P ∘ₗ A.ev i ∘ₗ F)) :
      SpansAt (fun j => lift (F (B j))) i := by
    intro p hp
    have : IsLocalRing ((U.D q.h).𝒪 p) := inferInstanceAs (IsLocalRing ((U.D q.h).Os p))
    have := (vb p).finite
    obtain ⟨C,hC⟩ := h i p hp
    refine C.span ?_ ?_ ?_ _ B _ hf.2 (fun j => hC _)
    · exact (isUnit_map_iff ((U.ι q.h).mapOs p) _).not.mpr (U.F.nonunit_D p)
    · subst p; exact U.nonunit_pointD q.h_pos (siteMark i)
    · exact lt_of_lt_of_le (Nat.mul_pos (by have := q.two_le; omega) (by omega)) q.l_ge
  refine ⟨T, _, _, ⟨fun i => span H _ (hH i), fun i => span V _ (hV i), ?_, ?_⟩, iso⟩
  · intro i a b hab; ext; simp [T,hv i a b hab]
  · intro i p hp j
    obtain ⟨C,hC⟩ := h (Y i) p hp
    apply C.ker
    rw [map_sub, sub_eq_zero, hC, e]
    simp only [map_sum, C.mon, C.scalar, hC, T, Matrix.map_apply,
      RingEquiv.apply_symm_apply, LinearMap.toMatrix_apply]
    simp only [← (A.ev _).map_smul, ← V.map_smul, ← map_sum, B.sum_repr]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier
