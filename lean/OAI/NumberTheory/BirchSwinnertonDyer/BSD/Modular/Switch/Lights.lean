module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Glass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Brief.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Weak
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F.Beacon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Beacon.Weak

/-!
# From beacons to weak modularity
-/

section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common

namespace BSD.Modular.Switch

open GF

section

variable (C : Type*) {L K : Type*} [Field C] [Field L] [Field K] [Algebra C L]
variable (i : K →+* L)

private def constants : Subfield K :=
  (algebraicClosure C L).toSubfield.comap i

private lemma over_constants (x : K) (h : x ∉ constants C i) :
    Transcendental (constants C i) x := by
  intro a
  let f := (i.comp (constants C i).subtype).codRestrict
    (algebraicClosure C L) (fun x => x.property)
  have m : IsAlgebraic (algebraicClosure C L) (i x) :=
    a.ringHom_of_comp_eq f i f.injective rfl
  rw [← mem_algebraicClosure_iff,algebraicClosure.algebraicClosure_eq_bot,
    IntermediateField.mem_bot] at m
  obtain ⟨y,e⟩ := m
  apply h
  change i x ∈ algebraicClosure C L
  rw [← e]
  exact y.property

end

private lemma supply :
    ∃ G : Glass F.cyclo, G.k = constants ℂ F.cyclo.subtype := by
  let : DecidableEq F.cyclo := fun _ _ => Classical.propDecidable _
  obtain ⟨W,_,_,hj,f⟩ := F.full_torsion
  let D := Brief.ofShort W
  have e : D.curve = W := Brief.curve_ofShort _
  refine ⟨⟨_,over_constants _ _,?_,D,?_,?_⟩, rfl⟩
  · intro n hn
    have : NeZero n := ⟨hn.ne'⟩
    exact F.root_cyclo n
  · intro h
    change D.j.val ∈ algebraicClosure ℂ F at h
    have je : D.j = W.j := by
      have H (U V : WeierstrassCurve F.cyclo) [U.IsElliptic] [V.IsElliptic] :
          U = V → U.j = V.j := by rintro rfl; rfl
      rw [← D.curve_j,H _ _ e]
    rw [je,hj,mem_algebraicClosure_iff] at h
    exact F.transcendental_j h
  · intro n hn
    obtain ⟨a,ha⟩ := f n hn
    let b := (D.affineEquiv W e).symm
    exact ⟨b.toAddMonoidHom.comp a,b.injective.comp ha⟩

private lemma point (E : Brief ℚ) (h : E.Lit) :
    ∃ (N : ℕ) (_ : NeZero N) (x y : F),
      x ∉ algebraicClosure ℂ F ∧ (E.cast F).Eqn x y ∧ x.Fixed N ∧ y.Fixed N := by
  obtain ⟨G,k⟩ := supply
  obtain ⟨x,y,n,e⟩ := h G
  rw [k] at n
  obtain ⟨a,_,f⟩ := F.mem_cyclo.mp x.property
  obtain ⟨b,_,g⟩ := F.mem_cyclo.mp y.property
  refine ⟨a*b,inferInstance,x.val,y.val,n,?_,f.mono (dvd_mul_right ..),g.mono (dvd_mul_left ..)⟩
  have u := congrArg F.cyclo.subtype e
  simp only [map_pow,map_add,map_mul,map_ratCast] at u
  simpa [Brief.Eqn,Brief.cast] using u

public theorem Brief.Lit.weak {E : Brief ℚ} (h : E.Lit) : Weak E.ec := by
  obtain ⟨N,_,x,y,hx,e,f,g⟩ := point E h
  apply Beacon.weak E.ec N (E.link _ e.pt)
  · intro p
    obtain ⟨q,rfl⟩ := (E.link (algebraMap ℚ ℂ)).surjective p
    rw [E.map_link]
    intro z
    have a := congrArg Pt.X ((E.link _).injective z)
    rw [Pt.map_X,Eqn.pt_X] at a
    apply hx
    rw [← a]
    exact IntermediateField.algebraMap_mem _ _
  · intro σ s
    rw [E.map_link]
    congr 1
    rw [Pt.map_pt,Eqn.pt_eq]
    exact ⟨f σ s,g σ s⟩

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
