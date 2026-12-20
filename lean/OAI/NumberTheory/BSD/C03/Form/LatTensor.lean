module

public import OAI.NumberTheory.BSD.C03.Form.Embed
public import OAI.NumberTheory.BSD.C03.Form.Tensor
public import OAI.NumberTheory.BSD.C03.Place.Defs
import OAI.NumberTheory.BSD.C03.Form.TensorJoin
import OAI.NumberTheory.BSD.C03.Place.Line
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Tensor of lattices

At a monoidal bare place. This applies also to any `Place`.
The valuation obeys a Leibniz rule w.r.t. rank; gap and d1 scale by the
rank of a fixed factor, by preservation of joins and meets.

For tensoring with an unchanged bundle, embedded reduction cuts become
the cylinders; see `embed_cyl`. Likewise the clip to any window is
compatible with tensoring with an unchanged bundle (`cut_tens_zero`).
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.BarePlace
variable {A : AC} [A.Tensor] {v : A.BarePlace} [v.IsMonoidal]

public theorem shift_tens_add (v : A.BarePlace) [v.IsMonoidal]
    {X Y : A.G.Obj} (s t : ℝ) (L : A.Form X) (M : A.Form Y) :
    v.shift (s+t) (L.tens M) = (v.shift s L).tens (v.shift t M) := by
  rw [v.shift_add, v.shift_tens' t, v.shift_tens s]

public theorem Near.tens {X Y : A.G.Obj} {L L' : A.Form X} {M M' : A.Form Y}
    (h : v.Near L L') (k : v.Near M M') :
    v.Near (L.tens M) (L'.tens M') := by
  obtain ⟨a,b,ha,hb⟩ := h
  obtain ⟨c,d,hc,hd⟩ := k
  refine ⟨a+c,b+d,?_,?_⟩
  · rw [v.shift_tens_add]
    exact Form.tens_mono ha hc
  · rw [v.shift_tens_add]
    exact Form.tens_mono hb hd

namespace Lat

variable {B D : A.Bundle} (L L' : v.Lat B) (M M' : v.Lat D)

private theorem near_tens :
    v.Near (L.form.tens M.form) (B ⊗ᵦ D).form := by
  rw [Bundle.tens_form]
  exact L.near.tens M.near

public section

@[expose] def tens : v.Lat (B ⊗ᵦ D) where
  form := L.form.tens M.form
  near := by exact near_tens L M

@[simp] theorem form_tens : (L.tens M).form = L.form.tens M.form := rfl

@[simp] theorem tens_zero_zero :
    (0 : v.Lat B).tens (0 : v.Lat D) = 0 :=
  ext (B.tens_form D).symm

theorem tens_mono {L L' : v.Lat B} {M M' : v.Lat D}
    (h : L ≤ L') (k : M ≤ M') :
    L.tens M ≤ L'.tens M' :=
  Form.tens_mono h k

theorem shift_tens (s t : ℝ) :
    shift (L.tens M) (s+t) = (shift L s).tens (shift M t) :=
  ext <| v.shift_tens_add s t L.form M.form

theorem tens_shift_left (s : ℝ) :
    (shift L s).tens M = shift (L.tens M) s := by
  simpa only [HeckeWeil.AR.shift_zero, add_zero] using (L.shift_tens M s 0).symm

theorem tens_shift_right (t : ℝ) :
    L.tens (shift M t) = shift (L.tens M) t := by
  simpa only [HeckeWeil.AR.shift_zero, zero_add] using (L.shift_tens M 0 t).symm

@[simp] theorem tens_anchor (s t : ℝ) :
    (anchor s : v.Lat B).tens (anchor t : v.Lat D) = anchor (s+t) := by
  rw [anchor, anchor, ← shift_tens, tens_zero_zero, anchor]

@[simp] theorem anchor_tens_zero (s : ℝ) :
    (anchor s : v.Lat B).tens (0 : v.Lat D) = anchor s := by
  rw [anchor, tens_shift_left, tens_zero_zero, anchor]

@[simp] theorem zero_tens_anchor (t : ℝ) :
    (0 : v.Lat B).tens (anchor t : v.Lat D) = anchor t := by
  rw [anchor, tens_shift_right, tens_zero_zero, anchor]

theorem inf_tens :
    (L ⊓ L').tens M = L.tens M ⊓ L'.tens M :=
  ext <| (L.close L').meet_tens _

theorem sup_tens :
    (L ⊔ L').tens M = L.tens M ⊔ L'.tens M :=
  ext <| (L.close L').join_tens _

theorem tens_inf :
    L.tens (M ⊓ M') = L.tens M ⊓ L.tens M' :=
  ext <| (M.close M').tens_meet _

theorem tens_sup :
    L.tens (M ⊔ M') = L.tens M ⊔ L.tens M' :=
  ext <| (M.close M').tens_join _

@[simp] theorem len_tens :
    len (L.tens M) = len L * D.rank + B.rank * len M := by
  rw [len_def, len_def, len_def, form_tens, Form.mass_tens, Bundle.mass_tens]
  unfold Bundle.rank
  ring

@[simp] theorem gap_tens_left :
    gap (L.tens M) (L'.tens M) = gap L L' * D.rank := by
  rw [gap_eq, ← inf_tens, len_tens, len_tens, gap_eq]
  ring

@[simp] theorem gap_tens_right :
    gap (L.tens M) (L.tens M') = B.rank * gap M M' := by
  rw [gap_eq, ← tens_inf, len_tens, len_tens, gap_eq]
  ring

@[simp] theorem d1_tens_left :
    d1 (L.tens M) (L'.tens M) = d1 L L' * D.rank := by
  unfold d1
  rw [gap_tens_left, gap_tens_left, add_mul]

@[simp] theorem d1_tens_right :
    d1 (L.tens M) (L.tens M') = B.rank * d1 M M' := by
  unfold d1
  rw [gap_tens_right, gap_tens_right, mul_add]

theorem Integral.tens {B' D' : A.Bundle} {L : v.Lat B} {L' : v.Lat B'}
    {M : v.Lat D} {M' : v.Lat D'}
    {f : B.fiber ⟶ₒ B'.fiber} {g : D.fiber ⟶ₒ D'.fiber}
    (hf : L.Integral L' f) (hg : M.Integral M' g) :
    (L.tens M).Integral (L'.tens M') (f ⊗ₕ g) :=
  Form.Integral.tens hf hg

end
end Lat

public section

variable (v) (t : ℝ) (B D : A.Bundle)

theorem embed_cyl (X : (v.R t B).Cut) :
    v.embed t (B ⊗ᵦ D) (v.cyl t B D X) = (v.embed t B X).tens 0 := by
  have h₀ := v.embed_nonpos t B X
  have hu : (v.embed t B X).tens (0 : v.Lat D) ≤ 0 :=
    (Lat.tens_mono h₀ le_rfl).trans_eq Lat.tens_zero_zero
  have hl : anchor (-max t 0) ≤ (v.embed t B X).tens (0 : v.Lat D) :=
    (Lat.anchor_tens_zero _).symm.le.trans
      (Lat.tens_mono (v.anchor_le_embed ..) le_rfl)
  refine Eq.trans ?_ (v.embed_cut_of_bounds t _ _ hl hu)
  rw [v.cut_eq_of_nonpos t _ hu, Lat.form_tens, Lat.form_zero,
    Bundle.observe_tens (B := B) (D := D) h₀ le_rfl, observe_embed,
    Bundle.observe_form, cyl, tensRight_cut]
  rfl

theorem embed_cyl' (Y : (v.R t D).Cut) :
    v.embed t (B ⊗ᵦ D) (v.cyl' t B D Y) = (0 : v.Lat B).tens (v.embed t D Y) := by
  have h₀ := v.embed_nonpos t D Y
  have hu : (0 : v.Lat B).tens (v.embed t D Y) ≤ 0 :=
    (Lat.tens_mono le_rfl h₀).trans_eq Lat.tens_zero_zero
  have hl : anchor (-max t 0) ≤ (0 : v.Lat B).tens (v.embed t D Y) :=
    (Lat.zero_tens_anchor _).symm.le.trans
      (Lat.tens_mono le_rfl (v.anchor_le_embed ..))
  refine Eq.trans ?_ (v.embed_cut_of_bounds t _ _ hl hu)
  rw [v.cut_eq_of_nonpos t _ hu, Lat.form_tens, Lat.form_zero,
    Bundle.observe_tens (B := B) (D := D) le_rfl h₀, observe_embed,
    Bundle.observe_form, cyl', tensLeft_cut]
  rfl

theorem cut_tens_zero (L : v.Lat B) :
    v.cut t (B ⊗ᵦ D) (L.tens 0) = v.cyl t B D (v.cut t B L) := by
  rw [← v.embed_inj, embed_cut, embed_cyl, embed_cut, Lat.sup_tens, Lat.inf_tens,
      Lat.tens_zero_zero, Lat.anchor_tens_zero]

theorem cut_zero_tens (M : v.Lat D) :
    v.cut t (B ⊗ᵦ D) ((0 : v.Lat B).tens M) = v.cyl' t B D (v.cut t D M) := by
  rw [← v.embed_inj, embed_cut, embed_cyl', embed_cut, Lat.tens_sup, Lat.tens_inf,
      Lat.tens_zero_zero, Lat.zero_tens_anchor]

theorem tens_embed_le (X : (v.R t B).Cut) (Y : (v.R t D).Cut) :
    (v.embed t B X).tens (v.embed t D Y) ≤
      v.embed t (B ⊗ᵦ D) (v.cyl t B D X ⊓ v.cyl' t B D Y) := by
  rw [embed_inf, embed_cyl, embed_cyl']
  exact le_inf (Lat.tens_mono le_rfl (v.embed_nonpos ..))
    (Lat.tens_mono (v.embed_nonpos ..) le_rfl)

end

end OAI.NumberTheory.BSD.AC.BarePlace
