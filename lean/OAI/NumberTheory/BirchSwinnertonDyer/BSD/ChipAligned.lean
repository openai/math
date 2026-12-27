module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Coordinates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.ChipEll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Path
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Negative

/-!
# Alignment of marks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.Cord
open ExtQ
open scoped TensorProduct ComplexConjugate


open scoped _root_.Matrix
open P4

namespace Coordinates
variable {V : Cord meshQ} {A : Coeff} (f : Coordinates V A)

theorem coord_real (hv : V.Honest) (w : V.space) :
    f.coord (V.real w) = A.conj.castInt ℚ *ᵥ f.coord w := by
  let i := algebraMap ℚ ℂ
  have hc (w) : i ∘ f.coord w = f.send ℂ (emb _ w) := by ext; simp [i]
  have hc' : (A.conj.castInt ℚ).map i = A.conj.castInt ℂ := by ext; simp [i]
  ext j
  apply i.injective
  rw [RingHom.map_mulVec, hc', hc]
  rw [← Function.comp_apply (f := (i : ℚ → ℂ)), hc, ← baseChange_emb, f.send_real hv]

def Aligned (e : (unit meshQ).Ext V) (s : Symbol A) : Prop :=
  ∃ y, Matches e y ∧ f.mark y = s

variable {f} {e e' : (unit meshQ).Ext V} {s t : Symbol A}

theorem Aligned.add (h : f.Aligned e s) (h' : f.Aligned e' t) :
    f.Aligned (e + e') (s + t) := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨y,h',rfl⟩ := h'
  exact ⟨_, h.add h', map_add ..⟩

theorem Aligned.smul (h : f.Aligned e s) (q : ℚ) :
    f.Aligned (q • e) (q • s) := by
  obtain ⟨x,h,rfl⟩ := h
  exact ⟨_, h.smul q, map_smul ..⟩

theorem aligned_zero (hv : V.Negative) :
    f.Aligned 0 s ↔ ∃ w, A.conj.castInt ℚ *ᵥ w = w ∧ Symbol.loop A w = s := by
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨w,hr,rfl⟩ := (matches_zero hv _).mp h
    exact ⟨_, by rw [← f.coord_real hv.toHonest, hr], (f.mark_loop w).symm⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨w,rfl⟩ := f.coord.surjective u
    rw [← f.coord_real hv.toHonest, f.coord.injective.eq_iff] at hu
    exact ⟨_, (matches_zero hv _).mpr ⟨w,hu,rfl⟩, f.mark_loop w⟩

theorem aligned_mark (f : Coordinates V A) (C : V.Chip) :
    f.Aligned C.cls (f.mark C.col) := ⟨_,C.certified,rfl⟩

end Coordinates
end BSD.Plate.Cord

namespace BSD.P6.RegImage
open Common Plate

variable {E : EC ℚ} {n : ℕ} {x : (Cord.unit meshQ).Ext (E.qp.cordOne.twist (↑(n+1 : ℕ)))}
  (hn : 0 < n) (hx : x ∈ reg E (n+1))

include hn hx

theorem chip_of_mem : ∃ C : (E.qp.cordOne.twist (↑(n+1 : ℕ))).Chip, C.cls = x := by
  have hm : 2 ≤ n+1 := by omega
  obtain ⟨U,i,p,h,rfl⟩ := Cord.Ext.exists_seq x
  exact (Cord.SeqQ.exists_chip (i := i ()) (p := p ()) h (E.qp.cordOne_negative _ hm)
    (honest_reg E _ hm (i := i ()) (p := p ()) h hx))

theorem exists_aligned : ∃ s, (E.coordinates n).Aligned x s := by
  obtain ⟨C,rfl⟩ := chip_of_mem hn hx
  exact ⟨_,(E.coordinates n).aligned_mark C⟩

theorem backed_aligned {s} (h : (E.coordinates n).Aligned x s) :
    s.Backed := by
  obtain ⟨c,hc,rfl⟩ := h
  obtain ⟨C,rfl⟩ := chip_of_mem hn hx
  obtain ⟨D,hd,rfl⟩ := C.adjust c hc
  exact (E.coordinates n).backed D (pathed_reg E _ (by omega) D.seq (show D.cls ∈ _ from hd.symm ▸ hx))

end BSD.P6.RegImage

end OAI.NumberTheory.BirchSwinnertonDyer
