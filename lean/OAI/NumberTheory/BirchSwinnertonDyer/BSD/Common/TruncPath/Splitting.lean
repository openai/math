module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Filtration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Regular

/-!
# Testing by projection along a varying flag

We work entirely in the big cell, using a fixed complement. Projection
is polynomial under a unipotent change of the flag.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

open Filter Topology
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A complement C to F compatible with a decreasing filtration. -/
structure Split (W : ℕ → Submodule ℂ V) (C F : Submodule ℂ V) : Prop where
  disj : Disjoint C F
  covers (i) : W i ≤ (C ⊓ W i) ⊔ (F ⊓ W i)

structure FinFil (W : ℕ → Submodule ℂ V) (n : ℕ) : Prop where
  anti : Antitone W
  zero : W 0 = ⊤
  last : W n = ⊥

namespace Split

variable {W : ℕ → Submodule ℂ V} {C F G : Submodule ℂ V}


lemma extend_cell (U : Submodule ℂ V) (hc : C ≤ U) (h : Disjoint C F) :
    ∃ D, C ≤ D ∧ D ≤ U ∧ Disjoint D F ∧ U ≤ (D ⊓ U) ⊔ (F ⊓ U) := by
  let E := C ⊔ (F ⊓ U)
  have eu : E ≤ U := sup_le hc inf_le_right
  obtain ⟨D,hd⟩ := E.exists_isCompl
  have du : C ⊔ (D ⊓ U) ≤ U := sup_le hc inf_le_right
  refine ⟨_,le_sup_left,du,Submodule.disjoint_def.mpr ?_,?_⟩
  · intro x hx hf
    have he : x ∈ E := Submodule.mem_sup_right ⟨hf,du hx⟩
    obtain ⟨c,hc',d,hdu,rfl⟩ := Submodule.mem_sup.mp hx
    have d0 : d = 0 := Submodule.disjoint_def.mp hd.disjoint d
      ((E.add_mem_iff_right (Submodule.mem_sup_left hc')).mp he) hdu.1
    subst d; rw [add_zero] at hf ⊢; exact Submodule.disjoint_def.mp h _ hc' hf
  · rw [inf_eq_left.mpr du,sup_right_comm]
    change U ≤ E ⊔ (D ⊓ U)
    rw [← sup_inf_assoc_of_le D eu, hd.sup_eq_top, top_inf_eq]


variable {n : ℕ}

lemma exists_split (w : FinFil W n) (F : Submodule ℂ V) :
    ∃ C, Split W C F := by
  suffices ∀ i ≤ n, ∃ C ≤ W i, Disjoint C F ∧
      ∀ j ≥ i, W j ≤ (C ⊓ W j) ⊔ (F ⊓ W j) by
    obtain ⟨C,-,d,h⟩ := this 0 (Nat.zero_le _)
    exact ⟨C,d,fun j => h j (Nat.zero_le _)⟩
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    refine ⟨⊥,bot_le,disjoint_bot_left,fun j hj => (w.anti hj).trans ?_⟩
    rw [w.last]; exact bot_le
  | of_succ i _ ih =>
    obtain ⟨C,hc,d,h⟩ := ih
    obtain ⟨D,hcd,hd,dd,hu⟩ := extend_cell (W i) (hc.trans (w.anti (by omega))) d
    refine ⟨D,hd,dd,fun j hj => ?_⟩
    rcases hj.eq_or_lt with rfl | hj
    · exact hu
    · exact (h j hj).trans (sup_le_sup (inf_le_inf hcd le_rfl) le_rfl)

lemma compl (h : Split W C F) (w : FinFil W n) : IsCompl C F :=
  ⟨h.disj,codisjoint_iff_le_sup.mpr (by simpa [w.zero] using h.covers 0)⟩


open Classical in
/-- Projection onto C along F. -/
def pr (C F : Submodule ℂ V) : Module.End ℂ V :=
  if h : IsCompl C F then C.projection F h else 0

section
variable (h : Split W C F) (w : FinFil W n)
include h w

lemma left {x} (hx : x ∈ C) : pr C F x = x := by
  rw [pr,_root_.dite_eq_left (h.compl w)]
  exact Submodule.projection_apply_left _ ⟨x,hx⟩

lemma right {x} (hx : x ∈ F) : pr C F x = 0 := by
  rw [pr,_root_.dite_eq_left (h.compl w)]
  exact Submodule.projection_apply_right _ ⟨x,hx⟩

lemma mem (x) : pr C F x ∈ C := by
  rw [pr,_root_.dite_eq_left (h.compl w)]
  exact (C.projectionOnto F (h.compl w) x).2

lemma sub (x) : x - pr C F x ∈ F := by
  rw [pr,_root_.dite_eq_left (h.compl w)]
  exact Submodule.sub_projection_mem _ x

lemma preserves {i x} (hx : x ∈ W i) : pr C F x ∈ W i := by
  obtain ⟨c,hc,y,hy,rfl⟩ := Submodule.mem_sup.mp (h.covers i hx)
  rw [map_add,h.left w hc.1,h.right w hy.1,add_zero]
  exact hc.2


lemma vary (g : SameGr W F G) : Split W C G where
  disj := by
    rw [Submodule.disjoint_def]
    intro x hc hg
    have k (i) : x ∈ W i := by
      induction i with
      | zero => rw [w.zero]; trivial
      | succ i hi =>
        obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp
          ((g i).symm ▸ Submodule.mem_sup_left (show x ∈ G ⊓ W i from ⟨hg,hi⟩) :
            x ∈ (F ⊓ W i) ⊔ W (i+1))
        rw [← h.left w hc,← e,map_add,h.right w hy.1,zero_add]
        exact h.preserves w hz
    simpa [w.last] using k n
  covers i := by
    rcases le_total n i with hi | hi
    · refine (w.anti hi).trans ?_
      rw [w.last]; exact bot_le
    induction hi using Nat.decreasingInduction with
    | self => rw [w.last]; exact bot_le
    | of_succ i _ ih =>
      have a := w.anti (Nat.le_succ i)
      have b := ih.trans (sup_le_sup (inf_le_inf le_rfl a) (inf_le_inf le_rfl a))
      refine (h.covers i).trans (sup_le le_sup_left ?_)
      refine (le_sup_left.trans_eq (g i)).trans (sup_le le_sup_right b)


/-- Move the second summand only. -/
def move (C F : Submodule ℂ V) (L : Module.End ℂ V) :=
  pr C F + L * (1 - pr C F)

lemma move_mul (h' : Split W C G) (L : Module.End ℂ V)
    (m : ∀ x ∈ F, L x ∈ G) :
    pr C G * move C F L = pr C F := by
  ext x
  change pr C G (pr C F x + L (x - pr C F x)) = _
  rw [map_add,h'.left w (h.mem w _),h'.right w (m _ (h.sub w _)),add_zero]

omit h in
lemma nil {N : Module.End ℂ V} (r : Raises W N) : N^n = 0 := by
  ext x
  have k (i) : (N^i) x ∈ W i := by
    induction i with
    | zero => rw [w.zero]; trivial
    | succ i hi => rw [pow_succ']; exact r _ _ hi
  simpa [w.last] using k n

lemma move_raises (L : Module.End ℂ V) (r : Raises W (1-L)) :
    Raises W (1 - move C F L) := by
  rw [show 1 - move C F L = (1-L) * (1 - pr C F) by rw [sub_mul,one_mul,move]; abel]
  intro i x hx
  exact r _ _ ((W i).sub_mem hx (h.preserves w hx))


lemma change (h' : Split W C G) (L : Module.End ℂ V)
    (m : ∀ x ∈ F, L x ∈ G) (r : Raises W (1-L)) :
    pr C G = pr C F * ∑ i ∈ Finset.range n, (1 - move C F L)^i := by
  rw [← h.move_mul w h' L m,mul_assoc]
  have k := mul_neg_geom_sum (1 - move C F L) n
  rw [sub_sub_cancel,nil w (h.move_raises w L r),sub_zero] at k
  rw [k,mul_one]

end

variable [FiniteDimensional ℂ V]

lemma reg_change (w : FinFil W n) {I : Type*} {S : Subalgebra ℂ (I → ℂ)}
    {F G : I → Submodule ℂ V} {L : I → Module.End ℂ V}
    (h : ∀ i, Split W C (F i)) (h' : ∀ i, Split W C (G i))
    (m : ∀ i, ∀ x ∈ F i, L i x ∈ G i) (r : ∀ i, Raises W (1-L i))
    (hL : Reg S L) (hp : Reg S (fun i => pr C (F i))) :
    Reg S (fun i => pr C (G i)) := by
  have hm : Reg S (fun i => 1 - move C (F i) (L i)) :=
    (Reg.const _).sub (hp.add (hL.mul ((Reg.const _).sub hp)))
  exact (hp.mul (Reg.sum (s:=Finset.range n) fun j _ => hm.pow j)).congr
    fun i => ((h i).change w (h' i) _ (m i) (r i)).symm


end Split
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
