module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.UVDim
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.FullSolution
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.VerschCart
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Vtil
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.VectorPC
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.VerschSpec
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
/-!
# Artin–Schreier sequence on fibres
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp.UVE

variable {k R K T : Type} [CommRing k] [CommRing R] [Field K] [CommRing T]
    {A : AGp (Sp k)} (U : A.UVE)
    (p : ℕ) [Fact p.Prime]

section
variable (h : (p : R) = 0) {s t : k →+* R} (e : (fro p h).comp s = t)

def vtilOver : HomOver A t U.E s where
  pt i := U.vtil p _ (fro_over p i e)
  naturality _ _ _ := U.vtil_natural ..

lemma vtilOver_pt (i : R →+* T) :
    (U.vtilOver p h e).pt i = U.vtil p _ (fro_over p i e) := rfl

lemma p_vtilOver :
    (U.p.atOver s).comp (U.vtilOver p h e) = HomOver.versch A p h e := by
  refine HomOver.ext fun i x => ?_
  rw [HomOver.comp_pt, Hom.atOver_pt, vtilOver_pt, AddMonoidHom.comp_apply,
      p_vtil, HomOver.versch_here, HomOver.versch_pt]

end

variable [VerschDegree]
    (h : (p : K) = 0) {s t : k →+* K} (e : (fro p h).comp s = t)

lemma p_vtilOver_good :
    ((U.p.atOver s).comp (U.vtilOver p h e)).KernelRank (p ^ U.n) ∧
    ((U.p.atOver s).comp (U.vtilOver p h e)).FPSurj := by
  rw [p_vtilOver]
  let b := A.cart (Sp.map s)
  let c := (A.baseChange (Sp.map s)).cart (HomOver.spFro h)
  have := U.abVar.smooth
  obtain ⟨hi,hd⟩ := VerschDegree.degree (U.abVar.of_cart b) c
  rw [← HomOver.versch_toHom e b] at hi hd
  rw [pow_one, U.dim_cart b] at hd
  rw [← hd]
  exact ⟨HomOver.kernelRank_of_isogeny _ _ _ hi, HomOver.fpSurj_of_isogeny _ _ _ hi⟩

private lemma unique_vtilOver (i : K →+* T) (v : Fin U.n → T)
    (hv : U.pc p (fro_char i h) (i.comp s) (U.i _ v) = 0) :
    ∃! x, (U.vtilOver p h e).pt i x = U.i _ v := by
  let := i.toAlgebra
  have hp : p.Prime := Fact.out
  have : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr h
  obtain ⟨hr,hg⟩ := U.p_vtilOver_good p h e
  refine U.unique_solution _ hp.one_lt hr hg ?_ v ((U.pc_i_eq_zero_iff p h s _).mp hv)
  intro D _ _ y w hy
  rw [← U.pc_i_eq_zero_iff, ← hy, vtilOver_pt, pc_vtil]

lemma vtilOver_injective (i : K →+* T) :
    Injective ((U.vtilOver p h e).pt i) := by
  have un := U.unique_vtilOver p h e i 0 (by simp)
  rw [map_zero] at un
  exact (injective_iff_map_eq_zero _).mpr fun _ hx => un.unique hx (map_zero _)

lemma exact_vtilOver (i : K →+* T) :
    Exact ((U.vtilOver p h e).pt i) (U.pc p (fro_char i h) (i.comp s)) := by
  intro z
  constructor
  · intro hz
    obtain ⟨D,_,_,_,y,w,he⟩ := U.exists_ff_split _ (U.p_vtilOver_good p h e).2 i z
    apply (U.vtilOver p h e).range_of_ff (fun i => U.vtilOver_injective p h e i) i z D
    let j := (algebraMap T D).comp i
    have hw : U.pc p (fro_char j h) (j.comp s) (U.i _ w) = 0 := by
      have hpc := U.pc_natural p (fro_char i h) (algebraMap T D)
        (RingHom.comp_assoc s i _).symm z
      rw [he, hz, map_add, vtilOver_pt, pc_vtil, zero_add] at hpc
      exact hpc.trans (funext fun _ => map_zero _)
    obtain ⟨x,hx⟩ := (U.unique_vtilOver p h e j w hw).exists
    exact ⟨y+x, by rw [map_add,he,hx]⟩
  · rintro ⟨y,rfl⟩
    rw [vtilOver_pt,pc_vtil]

end OAI.NumberTheory.Transcendence.AGp.UVE
