module
public import OAI.NumberTheory.RankCircuits.HX.Iso
public import OAI.NumberTheory.RankCircuits.Lens.Projector

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open NSA Growth Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj}
  (p : X.End)

/-- Kernel part. -/
def dusk (U : X.Sub) : X.Sub := U ⊓ p.ker

/-- Join the image part from U to the kernel part from V. -/
def gate (U V : X.Sub) : X.Sub := p.image U ⊔ p.dusk V

@[legal] theorem legal_dusk : Legal (@dusk G kx C) := by unfold dusk; legal
@[legal] theorem legal_gate : Legal (@gate G kx C) := by unfold gate; legal

theorem save_dim (U : X.Sub) : (p.image U).dim + (p.dusk U).dim = U.dim := by
  rw [add_comm]
  exact p.dim_inf_ker_add_image U

theorem leak_split_le (q : Y.End) {f : X ⟶ₕ Y}
    (e : f.comp p = q.comp f) (U : X.Sub) (V : Y.Sub) :
    (f.image (p.image U)).leak (q.image V) + (f.image (p.dusk U)).leak (q.dusk V) ≤
      (f.image U).leak V := by
  let Z := U ⊓ f.preimage V
  simp only [leak_image f]
  have l : p.image Z ≤ p.image U ⊓ f.preimage (q.image V) := by
    refine le_inf (p.image_mono inf_le_left) (image_le_iff.mpr fun x hx => ?_)
    rw [mem_preimage,← comp_apply,e,comp_apply]
    exact q.mem_image_of_mem (mem_preimage.mp ((Sub.mem_inf.mp hx).2))
  have d : p.dusk Z ≤ p.dusk U ⊓ f.preimage (q.dusk V) := by
    simp only [dusk, Z, Sub.le_iff,Sub.mem_inf,mem_preimage,mem_ker]
    rintro x ⟨⟨a,b⟩,c⟩
    exact ⟨⟨a,c⟩, b, by rw [← comp_apply,← e,comp_apply,c,apply_zero]⟩
  simp only [Sub.leak, sub_add_sub_comm, save_dim]
  exact sub_le_sub le_rfl ((p.save_dim Z).symm.trans_le
    (add_le_add (Sub.dim_mono l) (Sub.dim_mono d)))

variable {p}
namespace Projector
variable (h : p.Projector)
include h

theorem gate_parts (U V : X.Sub) :
    p.image (p.gate U V) = p.image U ∧ p.dusk (p.gate U V) = p.dusk V := by
  constructor
  · rw [gate,image_sup,h.image_of_le (p.image_le_range _)]
    refine sup_eq_left.mpr (image_le_iff.mpr fun x hx => ?_)
    rw [mem_ker.mp ((Sub.mem_inf.mp hx).2)]
    exact Sub.zero_mem _
  · simp only [dusk,gate]
    apply le_antisymm _ (le_inf le_sup_right inf_le_right)
    simp only [Sub.le_iff,Sub.mem_inf,mem_ker,Sub.mem_sup]
    rintro x ⟨⟨a,ha,b,⟨hb,hb'⟩,rfl⟩,e⟩
    have : a = 0 := by simpa [h.fixed ha,hb'] using e
    exact ⟨by simpa [this],e⟩

theorem gate_dim (U V : X.Sub) :
    (p.gate U V).dim = (p.image U).dim + (p.dusk V).dim := by
  rw [← save_dim p (p.gate ..),(h.gate_parts ..).1,(h.gate_parts ..).2]

theorem gate_self_dim (U : X.Sub) : (p.gate U U).dim = U.dim := by
  rw [h.gate_dim,save_dim]

omit h in
theorem gate_self_leak (U : X.Sub) : (p.gate U U).leak U = (p.image U).leak U := by
  rw [Sub.leak_eq,gate,sup_assoc,sup_eq_right.mpr (show p.dusk U ≤ U from inf_le_left),
    ← Sub.leak_eq]

theorem leak_gate_self (U : X.Sub) : U.leak (p.gate U U) = (p.image U).leak U := by
  rw [← gate_self_leak,Sub.leak,Sub.leak,h.gate_self_dim,inf_comm]

theorem gate_self {U : X.Sub} (a : p.image U ≤ U) : p.gate U U = U :=
  Sub.eq_of_le_of_dim_ge (sup_le a inf_le_left) (h.gate_self_dim U).ge

theorem dusk_le (U : X.Sub) : p.dusk U ≤ (id X - p).image U := by
  rw [dusk,← h.range_compl]
  exact h.compl.inf_range U

theorem gate_flip_leak (U V : X.Sub) :
    ((id X - p).gate U V).leak (p.gate V U) ≤ (p.image U).leak U := by
  rw [gate,gate,sup_comm (p.image _)]
  apply (Sub.leak_sup_le ..).trans
  have d := h.compl.dusk_le V
  rw [sub_sub_cancel] at d
  rw [Sub.leak_eq_zero.mpr d,add_zero,Sub.leak,inf_eq_right.mpr (h.dusk_le U), h.leak]
  linarith [save_dim p U]

end Projector
end OAI.NumberTheory.RankCircuits.HX.Hom
