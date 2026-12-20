module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Kernel
import OAI.NumberTheory.BSD.RADCOM.EC.H.Exact
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Sigma

/-!
# Cohomology inputs for jet kernels

Implementation via long exact sequence for restriction and for a split sequence.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.AG.Kernel

open Space

private lemma split_koszul {R : Type*} [CommRing R] {u v : R} (h : IsCoprime u v) :
    let f : Matrix (Fin 2) Unit R := .of fun i _ => ![-v,u] i
    let g : Matrix Unit (Fin 2) R := .of fun _ i => ![u,v] i
    Mat.Split f g := by
  obtain ⟨a,b,e⟩ := h
  dsimp
  apply Mat.Split.of_card
  · ext
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · refine ⟨.of fun _ i => ![-b,a] i, ?_⟩
    ext
    simpa [Matrix.mul_apply, Fin.sum_univ_two, add_comm] using e
  · refine ⟨.of fun i _ => ![a,b] i, ?_⟩
    ext
    simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using e
  · simp

private lemma lift_pair
    {A : Type} [CommRing A] {X : Space A} [X.Admissible]
    {L M N : Line X} {u v x : X.Fn}
    (hu : u ∈ L.sects) (hv : v ∈ M.sects) (h : Bpf u v)
    (hac : (N-L-M).Acyclic) (hx : x ∈ N.sects) :
    ∃ a ∈ (N-L).sects, ∃ b ∈ (N-M).sects, x = u*a + v*b := by
  let P := Bundle.lines ![N-L,N-M]
  let f : Matrix (Fin 2) Unit X.Fn := .of fun i _ => ![-v,u] i
  let g : Matrix Unit (Fin 2) X.Fn := .of fun _ i => ![u,v] i
  have hf : f ∈ (N-L-M).bundle.hom P := by
    refine Bundle.mem_lines_right.mpr fun i => ?_
    rw [Line.mem_bundle_hom]
    fin_cases i
    · change -v ∈ (N-L-(N-L-M)).sects
      rw [sub_sub_cancel]
      exact neg_mem hv
    · change u ∈ (N-M-(N-L-M)).sects
      rwa [show N-M-(N-L-M) = L by abel]
  have hg : g ∈ P.hom N.bundle := by
    refine Bundle.mem_lines_left.mpr fun i => ?_
    rw [Line.mem_bundle_hom]
    fin_cases i
    · change u ∈ (N-(N-L)).sects
      rwa [sub_sub_cancel]
    · change v ∈ (N-(N-M)).sects
      rwa [sub_sub_cancel]
  let x' : N.bundle.sects := ⟨.of fun _ _ => x, N.mem_bundle_sects.mpr hx⟩
  have hles := Bundle.les hf hg (split_koszul h.isCoprime)
  obtain ⟨z,hz⟩ := (hles.exact_c 0 (N.bundle.toH0 x')).mp ((hac 1 (by decide)).elim _ _)
  obtain ⟨y,rfl⟩ := P.toH0_bijective.2 z
  rw [Bundle.Hmap_toH0] at hz
  have hy := Bundle.mem_sects_lines.mp y.property
  refine ⟨y.val 0 (), hy 0, y.val 1 (), hy 1, ?_⟩
  have e : x = (g * y.val) () () :=
    congrArg (fun s : N.bundle.sects => s.val () ()) (N.bundle.toH0_bijective.1 hz).symm
  rw [e, Matrix.mul_apply, Fin.sum_univ_two]
  rfl

public theorem divLES : DivLES where
  div {A} _ {X} _ {L M} {u x} hu h hx hz := by
    have hm : u ∈ (M-(M-L)).sects := by rwa [sub_sub_cancel]
    obtain ⟨z,e⟩ := (Line.exact_divisor hm (h.divisor hu) ⟨x,hx⟩).mp (Subtype.ext hz)
    exact ⟨z.val,z.property,congrArg Subtype.val e.symm⟩
  cut {A} _ {X} _ {L M} {u} hu h hac hac' := by
    have hm : u ∈ (M-(M-L)).sects := by rwa [sub_sub_cancel]
    have hd := h.divisor hu
    refine ⟨(hd.chartAffine hu).admissible, ?_, ?_⟩
    · have hles := Line.les hm hd
      intro n hn
      have hsurj : Function.Surjective (M.Hpull (L.V hu).ι n) :=
        fun y => (hles.exact_c n y).mp ((hac' _ n.succ_ne_zero).elim _ _)
      have := hac n hn
      exact hsurj.subsingleton
    · intro y hy
      obtain ⟨z,hz⟩ := Line.Γpull_surjective_of_divisor hm hd (hac' _ (by decide)) ⟨y,hy⟩
      exact ⟨z.val,z.property,congrArg Subtype.val hz⟩
  bpf := lift_pair

end OAI.NumberTheory.BSD.RADCOM.AG.Kernel
