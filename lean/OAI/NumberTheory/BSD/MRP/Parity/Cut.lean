module

public import OAI.NumberTheory.BSD.MRP.Parity.Defs
public import OAI.NumberTheory.BSD.Cat.DiagSigns
public import OAI.NumberTheory.BSD.Cat.Mat.Mask

/-!
# Pencil parity: cut calculations

Both cut operations are gradings. Here we identify them in the `OAI.NumberTheory.ShaFiniteness.Blocks`
calculus and prove exact length accounting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.MRP.Parity
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {C : Stage} {V : C.Obj} {ι S U k : Type}
  [CommRing k] (ρ : (U → k) →+* V.End)
  (q : U → S)

/-! ### Sector decomposition -/

lemma proj_preimage {D : Type} (f : S → D) (I : Set D) :
    proj ρ q (f ⁻¹' I) = proj ρ (f ∘ q) I := rfl

lemma proj_mul (I J : Set S) :
    proj ρ q I * proj ρ q J = proj ρ q (I ∩ J) := by
  rw [proj, proj, ← map_mul, proj]
  congr 1
  funext u
  by_cases hi : q u ∈ I <;> by_cases hj : q u ∈ J <;> simp [hi, hj]

lemma proj_empty : proj ρ q ∅ = 0 := by
  simp only [proj, Set.indicator_empty]
  exact map_zero ρ

lemma proj_univ : proj ρ q Set.univ = 1 := by
  simp only [proj, Set.indicator_univ]
  exact map_one ρ

lemma sum_proj (I : Finset S) :
    ∑ s ∈ I, proj ρ q {s} = proj ρ q I := by
  classical
  simp only [proj, ← map_sum]
  congr 1
  funext u
  simp [Set.indicator_apply]

lemma diag_proj [Finite S] : Diag (fun s => proj ρ q {s}) := by
  let := Fintype.ofFinite S
  refine Diag.of_orth ?_ ?_
  · intro a b h
    have : ({a} : Set S) ∩ {b} = ∅ := by
      ext s
      by_cases ha : s = a <;> simp [ha, h]
    rw [proj_mul, this, proj_empty]
  rw [finsum_eq_sum_of_fintype, sum_proj, Finset.coe_univ, proj_univ]

lemma mask_eq_proj [Finite S] (I : Set S) :
    (diag_proj ρ q).mask I = proj ρ q I := by
  classical
  let := Fintype.ofFinite S
  rw [← I.coe_toFinset, Diag.mask_coe, sum_proj]

section
variable [C.Full] [Fintype S]

/-- Blocks labeled by sectors. -/
def blocks : Blocks V.Cut S := (diag_proj ρ q).blocks

lemma blocks_block (s : S) :
    (blocks ρ q).block s = (proj ρ q {s}).range := rfl

lemma blocks_mask (I : Set S) :
    (blocks ρ q).mask I = (proj ρ q I).range := by
  rw [blocks, Diag.blocks_mask, mask_eq_proj]

lemma blocks_coarsen {D : Type} [Fintype D] (f : S → D) :
    (blocks ρ q).coarsen f = blocks ρ (f ∘ q) :=
  Blocks.ext (funext fun d => (blocks_mask ..).trans (blocks_block ρ (f ∘ q) d).symm)

lemma blocks_split (Q : V.Cut) :
    (blocks ρ q).Split Q ↔ ∀ s, (proj ρ q {s}).Stable Q :=
  (diag_proj ρ q).blocks_split Q
end

attribute [local instance] keyOrder
variable [C.Full]

/-! ### The second grading -/
section
variable [Fintype (Bits ι)] (π : S → Equiv.Perm ι)

lemma sidePiece_eq_inf_grade (d e : Bits ι) (Q : V.Cut) :
    sidePiece ρ q π d e Q =
      (blocks ρ (tau π d ∘ q)).block e ⊓ (blocks ρ (tau π d ∘ q)).grade Q := by
  let hp := diag_proj ρ (tau π d ∘ q)
  rw [blocks, hp.block_inf e (hp.blocks.split_grade Q), hp.proj_map_grade,
    hp.blocks_mask, mask_eq_proj]
  rfl

lemma sideCut_eq_grade (d : Bits ι) (Q : V.Cut) :
    sideCut ρ q π d Q = (blocks ρ (tau π d ∘ q)).grade Q := by
  simp only [sideCut, sidePiece_eq_inf_grade]
  exact (blocks ..).split_grade Q

lemma sidePiece_eq_inf (d e : Bits ι) (Q : V.Cut) :
    sidePiece ρ q π d e Q =
      (blocks ρ (tau π d ∘ q)).block e ⊓ sideCut ρ q π d Q := by
  rw [sideCut_eq_grade, sidePiece_eq_inf_grade]

lemma sum_len_sidePiece (d : Bits ι) (Q : V.Cut) :
    ∑ e, len (sidePiece ρ q π d e Q) = len Q := by
  let b := blocks ρ (tau π d ∘ q)
  simp only [sidePiece_eq_inf_grade]
  rw [← (b.split_grade Q).len_eq, b.len_grade]
end

lemma len_sideCut [Finite ι] (π : S → Equiv.Perm ι) (d : Bits ι) (Q : V.Cut) :
    len (sideCut ρ q π d Q) = len Q := by
  let := Fintype.ofFinite (Bits ι)
  rw [sideCut_eq_grade, Blocks.len_grade]

/-! ### The first grading -/
section
variable [Finite ι] [Fintype (Bits ι)]

lemma headCut_eq_mask (d : Bits ι) :
    headCut V d = (sectors fun _ => V).mask (Set.Iic d) := by
  ext x
  rw [mem_headCut, mem_sectors_mask]
  simp only [Set.mem_Iic, not_le]
  rfl

lemma coordinate_eq_eval (d : Bits ι) (K : (C.copies (Bits ι) V).Cut) :
    coordinate d K =
      (eval (fun _ => V) d).map ((sectors fun _ => V).grade K) := by
  let X := fun _ : Bits ι => V
  have hp : Diag (fun e => maskHom X {e}) :=
    Diag.of_orth (fun _ _ h => (ortho_maskHom X).mul h)
      (by rw [finsum_eq_sum_of_fintype, sum_maskHom_one])
  have h := congrArg (eval X d).map (hp.proj_map_grade d K)
  have hcomp : (eval X d).comp (maskHom X {d}) = eval X d := by
    ext; simp
  rw [← Hom.comp_map, ← Hom.comp_map, hcomp] at h
  rw [coordinate, headCut_eq_mask]
  exact h.symm

lemma pi_coordinate (K : (C.copies (Bits ι) V).Cut) :
    Cut.pi (fun d => coordinate d K) = (sectors fun _ => V).grade K := by
  simp only [coordinate_eq_eval]
  exact ((sectors_split_iff_pi ..).mp ((sectors _).split_grade K)).symm

lemma sum_len_coordinate (K : (C.copies (Bits ι) V).Cut) :
    ∑ d, len (coordinate d K) = len K := by
  rw [← Cut.len_pi, pi_coordinate, Blocks.len_grade]
end

variable [Fintype ι] [Fintype (Bits ι)] (π : S → Equiv.Perm ι)
  (T : U → ι → GLbit k)

omit [C.Full] in
lemma len_start (Q : V.Cut) :
    len (start ρ T Q) = Fintype.card (Bits ι) * len Q := by
  rw [start, Hom.len_map_of_injective (basisEnd_bijective ..).1, Cut.len_pi]
  simp

lemma sum_len_firstCut (Q : V.Cut) :
    ∑ d, len (firstCut ρ T d Q) = Fintype.card (Bits ι) * len Q := by
  simp only [firstCut, sum_len_coordinate, len_start]

lemma sum_len_pencilCut (Q : V.Cut) :
    ∑ d, len (pencilCut ρ q π T d Q) = Fintype.card (Bits ι) * len Q := by
  simp only [pencilCut, len_sideCut, sum_len_firstCut]

end OAI.NumberTheory.BSD.MRP.Parity
