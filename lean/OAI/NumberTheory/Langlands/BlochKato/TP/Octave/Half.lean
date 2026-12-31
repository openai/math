module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds

/-! # Doubling a wire width -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {D : Cadre K} {dye : D.Pigment}


namespace Octave

variable {u : Cadre.Chords} (A : Octave D u) (T : TanShift D.E)
variable {i : ℕ} {a p q : Pole K} {v d w c : ℕ →₀ Pole K}

abbrev Warm (d) := ↥(A.cloud T d).tame

namespace Sounds

variable {A T} (h : A.Sounds T)

def up (s : BoxSplit D.b i a p v d w) :
    A.Warm T d →ₗ[T.target.R] A.Warm T v :=
  (A.rise T d v).restrict (fun _ => h.rise_tame s.high s.le)

def down (s : BoxSplit D.b i a p v d w) :
    A.Warm T v →ₗ[T.target.R] A.Warm T d :=
  (A.cut T v d w).restrict (fun _ => h.cut_tame s)

lemma down_pair (s : BoxSplit D.b i a p v d w) (x y) :
    h.down s (h.up s x + h.up s.symm y) = x := by
  refine Subtype.ext ((h.cut_iff s _ _).mpr ?_)
  change A.rise T d v x + A.rise T w v y - _ ∈ _
  exact ⟨_,(add_sub_cancel_left _ _).symm⟩

def sandwich (s : BoxSplit D.b i a p v d w) :
    (A.Warm T d × A.Warm T w) ≃ₗ[T.target.R] A.Warm T v where
  __ := (h.up s).coprod (h.up s.symm)
  invFun y := (h.down s y,h.down s.symm y)
  left_inv := by
    rintro ⟨x,y⟩
    refine Prod.ext (h.down_pair s x y) ?_
    change h.down s.symm (h.up s x + h.up s.symm y) = y
    rw [add_comm]
    exact h.down_pair s.symm y x
  right_inv x := Subtype.ext (h.cut_add s x)

lemma back (s : BoxSplit D.b i a p v d c)
    (t : BoxSplit D.b i q p v w c) (x) :
    h.down s (h.up t (h.down t (h.up s x))) = x := by
  refine Subtype.ext ((h.cut_iff s _ _).mpr ?_)
  rw [← neg_sub]
  exact Submodule.neg_mem _ ((h.cut_iff t _ _).mp rfl)

def swing (s : BoxSplit D.b i a p v d c)
    (t : BoxSplit D.b i q p v w c) :
    A.Warm T d ≃ₗ[T.target.R] A.Warm T w :=
  LinearEquiv.ofLinearMap (h.down t ∘ₗ h.up s) (h.down s ∘ₗ h.up t)
    (LinearMap.ext (h.back t s)) (LinearMap.ext (h.back s t))

private def boolProd (R : Type) [Semiring R] (X : Type) [AddCommMonoid X] [Module R X] :
    (Bool → X) ≃ₗ[R] X × X where
  toFun x := (x false,x true)
  invFun x i := cond i x.2 x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := funext fun | true => rfl | false => rfl
  right_inv _ := rfl

include h in
lemma double (hd : BoxHigh D.b d) (ha : 0 ≤ a)
    (hw : Pole.width a = boxWidth D.b d i) :
    Nonempty ((Bool → A.Warm T d) ≃ₗ[T.target.R] A.Warm T (d + Finsupp.single i a)) := by
  let v := d + Finsupp.single i a
  obtain ⟨p,w,s⟩ := hd.split (i := i) (v := v) ha rfl
  have hp := s.symm.nonneg
  obtain ⟨b,_,u⟩ := hd.split (i := i) (add_nonneg ha hp) rfl
  have hb := u.symm.nonneg
  have ab : a ⊓ b = 0 := le_antisymm ((inf_le_inf_right b (le_add_of_nonneg_right hp)).trans
    u.inf.le) (le_inf ha hb)
  have pb : p ⊓ b = 0 := le_antisymm ((inf_le_inf_right b (le_add_of_nonneg_left ha)).trans
    u.inf.le) (le_inf hp hb)
  have f : BoxSplit D.b i a b v d (v - Finsupp.single i b) := ⟨hd,rfl,rfl,ab,u.width⟩
  have g : BoxSplit D.b i p b v w (v - Finsupp.single i b) :=
    ⟨s.symm.high,s.symm.v_eq,rfl,pb,u.width.trans (hw.symm.trans s.symm.width)⟩
  exact ⟨(boolProd ..).trans (((LinearEquiv.refl ..).prodCongr
    (h.swing f g)).trans (h.sandwich s))⟩

end Sounds
end Octave
end OAI.NumberTheory.Langlands.BlochKato.TP
