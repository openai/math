module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Fill
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.FoldSong

/-!
# Calibration

All tuned scripts chartable at the expected length.
It suffices to realize one script of each possible cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis OrderDual Stage
open scoped Ac

variable {g : ℕ} {Λ : PlaceTower} (M : First.Machine (frame g) Λ)

structure Cal : Prop where
  atSong {V : Type} [AddCommGroup V] [Module ℚ V] {S : Script V} : Tuned g S →
    ∃ a : Chart g (song g S), len M.G (M.gen a.node) = cost g S

lemma calibrate {W : Type} [AddCommGroup W] [Module ℚ W]
    (h : ∀ r : ℝ, 0 ≤ r →
      ∃ (T : Script W) (a : Chart g (song g T)),
        Tuned g T ∧ cost g T = r ∧ len M.G (M.gen a.node) = r) : Cal M := by
  constructor
  intro V _ _ S hs
  obtain ⟨_,a,ht,et,ea⟩ := h _ (price_nonneg hs.small)
  obtain ⟨t,he⟩ := ht.same hs et
  exact ⟨⟨a.label, t.comp a.read, he.comp a.bij⟩,ea⟩

namespace Cal

variable {M}

variable {V : Type} [AddCommGroup V] {S S' D : Script V}
variable (b : Chart g (song g D))

variable [Module ℚ V] (K : Cal M)

def chart (h : Tuned g S) : Chart g (song g S) := (K.atSong h).choose

include K

lemma size (h : Tuned g D) : len M.G (M.gen b.node) = cost g D := by
  obtain ⟨a,e⟩ := K.atSong h
  have hi : (Tune.id (song g D)).Bij :=
    ⟨fun _ _ _ h => h, fun _ x => ⟨x,rfl⟩⟩
  exact (lead_iso_size M b a hi).trans e

end Cal

section
variable {C : Ac.{0}} [Abel C] {X Y : C}

private lemma compl {f : Mor X Y} {s : Mor Y X} (h : s ≫ₐ f = aid Y) :
    IsCompl f.ker s.range := by
  have he (y : El Y) : f (s y) = y := by rw [← Mor.seq_apply,h,Mor.aid_apply]
  constructor
  · rw [disjoint_iff_inf_le]
    rintro _ ⟨hx,y,rfl⟩
    rw [Mor.mem_ker, he] at hx
    rw [Sb.mem_bot,hx]; exact s.map_zero
  · rw [codisjoint_iff_le_sup]
    intro x _
    refine ⟨x - s (f x),?_,_,⟨f x,rfl⟩,sub_add_cancel ..⟩
    rw [Mor.mem_ker,f.map_sub,he,sub_self]

variable [Measured C] [LengthComplete C]

lemma rk_kernel (f : Mor X Y) : rk (toDual f.ker) = rk f.range := by
  rw [rk_toDual,Ranked.dualOffset_eq,rk_bot,Sb.rk_top,zero_add,sub_eq_iff_eq_add',Sb.rk_eq]
  exact ((len C).ker_add_rk f).symm

end

variable {V : Type} [AddCommGroup V] {S S' D : Script V}
variable (b : Chart g (song g D))

variable [Module ℚ V]

lemma rise_section (a : Chart g (song g S)) (h : Tuned g S) (e : S ≤ D) :
    ∃ s, s ≫ₐ lead M a b (rise g e) = aid _ := by
  obtain ⟨t,ht⟩ := h.retract_rise e
  refine ⟨lead M b a t,?_⟩
  rw [← lead_comp,ht,lead_id]

namespace Cal

variable {M} (K : Cal M)
include K

lemma fill_cost (h : Tuned g S) (e : S ≤ D) :
    rk (fill M b S) = cost g S := by
  let a := K.chart h
  obtain ⟨s,hs⟩ := rise_section M b a h e
  have hep : (lead M a b (rise g e)).Epic :=
    Mor.Epic.of_seq (f := s) (by rw [hs]; exact fun x => ⟨x,by simp⟩)
  rw [fill_eq M b a e,rk_kernel,hep.range,Sb.rk_top,K.size a h]

lemma fill_compl (h : Tuned g S) (e : S ≤ D) :
    IsComplemented (fill M b S) := by
  let a := K.chart h
  rw [fill_eq M b a e]
  obtain ⟨_,hs⟩ := rise_section M b a h e
  exact ⟨_,(compl hs).dual⟩

end Cal

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
