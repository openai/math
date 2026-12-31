module

public import OAI.AlgebraicGeometry.Langlands.Berk.BoxModel
public import OAI.AlgebraicGeometry.Langlands.TateAlg.TateOne

/-! # Box models via Tate algebras -/

@[expose] public section

noncomputable section
open Filter Set Polynomial

namespace OAI.AlgebraicGeometry.Langlands.Berk

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]

theorem tate_disk (d : BLine.Disk K) {a : K} (ha : ‖a‖ = d.r) :
    BoxModel K (algebraMap K (TateAlg Unit K) a * TateAlg.X () +
      algebraMap K _ d.c) d.box := by
  let T : TateAlg Unit K := TateAlg.X ()
  let t := algebraMap K _ a * T + algebraMap K _ d.c
  have hp : 0 < ‖a‖ := ha.symm ▸ d.pos
  have hn := norm_pos_iff.mp hp
  constructor
  · apply RatDense.of_denseRange
    have he : (TateAlg.ofPolynomial : K[X] →ₐ[K] TateAlg Unit K) = aeval T := by ext; simp [T]
    have hT : DenseRange (aeval T : K[X] →ₐ[K] TateAlg Unit K) :=
      he ▸ TateAlg.denseRange_ofPolynomial
    refine hT.mono (range_subset_iff.mpr fun p => ⟨p.comp (C a⁻¹ * (X - C d.c)),?_⟩)
    change aeval t _ = aeval T p
    have e : aeval t (C a⁻¹ * (X - C d.c)) = T := by
      rw [map_mul,aeval_C,map_sub,aeval_X,aeval_C]
      unfold t
      rw [add_sub_cancel_right,← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]
    rw [aeval_comp,e]
  · rw [d.box_set]
    ext u
    change (∃ z : TateAlg Unit K →ₐ[K] K, z t = u) ↔ dist u d.c ≤ d.r
    simp only [t,map_add,map_mul,AlgHom.commutes, Algebra.algebraMap_self_apply]
    rw [dist_eq_norm, ← ha]
    constructor
    · rintro ⟨z,rfl⟩
      rw [add_sub_cancel_right,norm_mul]
      have hle : ‖z T‖ ≤ 1 := ((pt z).le_norm T).trans (by simp [T])
      exact mul_le_of_le_one_right hp.le hle
    · intro hu
      have hle : ‖(u - d.c)/a‖ ≤ 1 := by rw [norm_div]; exact (div_le_one hp).mpr hu
      refine ⟨TateAlg.eval K (fun _ => _) (fun _ => PowerBounded.of_norm_le_one hle),?_⟩
      unfold T
      rw [TateAlg.eval_X,mul_div_cancel₀ _ hn,sub_add_cancel]

variable (K) in
def unitDisk : BLine.Disk K := ⟨0,1,zero_lt_one,1,norm_one⟩

variable (K) in
theorem tate_model : BoxModel K (TateAlg.X (A := K) ()) (unitDisk K).box := by
  simpa [unitDisk] using tate_disk (unitDisk K) (a := 1) norm_one

section Boxes

open Affinoid

variable {b : BLine.Box K} {t : A}

omit [CompleteSpace K] [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
theorem preimage_box (t : A) (b : BLine.Box K) :
    ∃ s u, line K t ⁻¹' b.set = laurent s u := by
  classical
  let a (d : BLine.Disk K) :=
    algebraMap K A d.strict.choose⁻¹ * (t - algebraMap K A d.c)
  refine ⟨{a b.outer},b.holes.image a,?_⟩
  ext x
  have e (d) : x (a d) = line K t x d.c / d.r := by
    unfold a
    rw [map_mul,x.apply_algebraMap K,norm_inv,d.strict.choose_spec, div_eq_inv_mul]
    rfl
  simp [laurent,e, BLine.Box.mem_set,
    div_le_one b.outer.pos, show ∀ d : BLine.Disk K, _ from fun d => (one_le_div d.pos
      (a := line K t x d.c))]

theorem isRegion_preimage (t : A) (b : BLine.Box K) :
    IsRegion K (line K t ⁻¹' b.set) := by
  obtain ⟨_,_,e⟩ := preimage_box t b
  rw [e]; exact isRegion_laurent K _ _

variable {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
  [CompleteSpace B] [Affinoid K B]

theorem BoxModel.restrict (h : BoxModel K t b)
    {d : BLine.Box K} (hd : d.set ⊆ b.set)
    {g : A →ₐ[K] B} (hg : IsDom (line K t ⁻¹' d.set) g) :
    BoxModel K (g t) d where
  dense := by
    obtain ⟨_,_,e⟩ := preimage_box t d
    rw [e] at hg
    rw [show (aeval (g t) : K[X] →ₐ[K] B) = g.comp (aeval t) by ext; simp]
    exact (RatDense.of_laurent hg).comp h.dense (Affinoid.continuous g)
  classic := by
    ext u
    constructor
    · rintro ⟨z,rfl⟩
      have hz := hg.mem (pt z)
      rw [map_pt, mem_preimage, line_pt] at hz
      exact hz
    · intro hu
      have hc : u ∈ BLine.pt ⁻¹' b.set := hd hu
      rw [← h.classic] at hc
      obtain ⟨z,rfl⟩ := hc
      obtain ⟨w,rfl⟩ := hg.surj_pt (x := z) (by rw [mem_preimage,line_pt]; exact hu)
      exact ⟨w,rfl⟩

theorem exists_box_model (b : BLine.Box K) :
    ∃ (A : AffinoidAlg K) (t : A), BoxModel K t b ∧
      ∃ (S : Set (Berk (TateAlg Unit K))) (g : TateAlg Unit K →ₐ[K] A), IsDom S g := by
  obtain ⟨a,ha⟩ := b.outer.strict
  obtain ⟨t,h⟩ : ∃ t : TateAlg Unit K, BoxModel K t b.outer.box :=
    ⟨_, tate_disk b.outer ha⟩
  obtain ⟨A,g,hg⟩ := isRegion_preimage t b
  have hd : b.set ⊆ b.outer.box.set := by rw [b.outer.box_set]; exact fun _ hy => hy.1
  exact ⟨A,g t,h.restrict hd hg,_,g,hg⟩

end Boxes

end OAI.AlgebraicGeometry.Langlands.Berk
