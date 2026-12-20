module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalSub
public import OAI.NumberTheory.BSD.RADCOM.Cat.StrictZero

/-!
# Full cuts and the torsion interval between two forms

On a bundle B, its cuts on the coherent side with full generic fiber
(`FullCut`) correspond bijectively to bundles A below B
(`W.Below A B`, i.e. inclusion inducing literal generic identity).

The forms between A and B correspond to cuts of a torsion object
`W.band A B`; its charge counts the degree rise.
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) {A B C D : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

/-- Full-rank subobject. -/
structure FullCut (A : W.C.Ob) (U : W.C.Cut) : Prop where
  bundle : W.Bundle A
  le : U ≤ A.full
  eta : W.η.cut U = (W.η.ob A).full

variable {W}

@[wt] theorem Bundle.fullCut (a : W.Bundle A) : W.FullCut A A.full :=
  ⟨a, le_rfl, W.η.cut_fullT _⟩

namespace FullCut

theorem of_le (h : W.FullCut A U) (l : U ≤ V) (v : V ≤ A.full) :
    W.FullCut A V :=
  ⟨h.bundle, v, le_antisymm (W.η.cut_le_fullT v) (h.eta.ge.trans (W.η.cut_mono l))⟩

@[wt] theorem inf (h : W.FullCut A U) (k : W.FullCut A V) :
    W.FullCut A (U ⊓ V) := by
  refine ⟨h.bundle, inf_le_left.trans h.le, ?_⟩
  rw [W.η.cut_infT h.le k.le, h.eta, k.eta, inf_idem]

@[wt] theorem sup (h : W.FullCut A U) (k : W.FullCut A V) :
    W.FullCut A (U ⊔ V) := h.of_le le_sup_left (sup_le h.le k.le)

theorem comap (h : W.FullCut B V) (a : W.Bundle A) (hf : f :ₒ A ⟶ B) :
    W.FullCut A (f.comap V) := by
  have v := h.le
  refine ⟨a, by wt, ?_⟩
  rwₒ [W.η.cut_comapT, h.eta, Arr.comap_full, W.η.src_arr, hf.src]

theorem map (h : W.FullCut A U) (b : W.Bundle B) (hf : f :ₒ A ⟶ B)
    (e : (W.η.arr f).Epi) : W.FullCut B (f.map U) := by
  have u := h.le
  refine ⟨b, by wt, ?_⟩
  rwₒ [W.η.cut_mapT, h.eta, Arr.map_full, e.im, W.η.tgt_arr, hf.tgt]

theorem tor (h : W.FullCut A U) : W.Tor (A.quot U) := by
  rw [Tor, W.r_quot h.le, h.eta, Ob.len_full, W.rk_eta, sub_self]

variable [W.Strict] (h : W.FullCut A U)
include h

theorem eta_sub : W.η.ob (A.sub U) = W.η.ob A := by
  rw [W.η.ob_subT h.le, h.eta, Ob.sub_full]

theorem eta_incl : W.η.arr (A.incl U) = (W.η.ob A).id := by
  rw [W.η.arr_inclT h.le, h.eta, Ob.incl_full]

theorem below : W.Below (A.sub U) A :=
  W.below (h.bundle.sub _) h.bundle (A.incl_on U) (by rw [h.eta_sub, h.eta_incl])

theorem incl : W.incl (A.sub U) A = A.incl U :=
  W.incl_eq (h.bundle.sub _) h.bundle (A.incl_on U) (by rw [h.eta_sub, h.eta_incl])

theorem im_incl : (W.incl (A.sub U) A).im = U := by
  rw [h.incl, Ob.im_incl h.le]

end FullCut

theorem Bundle.fullCut_im (b : W.Bundle B) (t : f.tgt = B) (e : (W.η.arr f).Epi) :
    W.FullCut B f.im :=
  ⟨b, by wt, by rw [W.η.cut_imT, e.im, W.η.tgt_arr, t]⟩

namespace Below

theorem im_le (A B : W.C.Ob) : (W.incl A B).im ≤ B.full := by wt

theorem fullCut (h : W.Below A B) : W.FullCut B (W.incl A B).im :=
  h.right.fullCut_im (by wt) (by rw [h.eta_incl]; exact Ob.epi_id _)

theorem charge_im (h : W.Below A B) : W.charge (W.incl A B).im = W.d A :=
  W.d_im (by wt) h.mono_incl

theorem im_trans (h : W.Below A B) (k : W.Below B C) :
    (W.incl B C).map (W.incl A B).im = (W.incl A C).im := by
  rw [← Arr.im_comp, k.incl_incl h]

theorem comap_im (h : W.Below A B) (k : W.Below B C) :
    (W.incl B C).comap (W.incl A C).im = (W.incl A B).im := by
  rwₒ [← h.im_trans k, k.mono_incl.comap_map]

theorem im_mono (h : W.Below A B) (k : W.Below B C) :
    (W.incl A C).im ≤ (W.incl B C).im := by
  rw [← h.im_trans k]
  exact Arr.map_le_im ..

/-- Criterion for integrality into a smaller target. -/
theorem integral_iff (k : W.Below B C) {p : W.G.Arr} (i : W.Integral A C p) :
    W.Integral A B p ↔ (W.lift A C p).im ≤ (W.incl B C).im := by
  constructor
  · intro h
    rw [← h.incl_lift k]
    exact Arr.im_comp_le_im ..
  · intro le
    obtain ⟨f,on,sq⟩ := (Arr.exists_comp_eq_iff k.mono_incl (by wt)).mpr le
    apply W.integral i.left k.left (i := f) (by wt)
    rwₒ [← i.eta_lift, ← sq, W.η.arr_compT, k.eta_incl, Arr.id_comp]

theorem below_iff (h : W.Below A C) (k : W.Below B C) :
    W.Below A B ↔ (W.incl A C).im ≤ (W.incl B C).im :=
  Iff.trans ⟨Below.toIntegral, Below.mk⟩ (k.integral_iff h.toIntegral)

theorem integral_between (h : W.Below A B) (k : W.Below C D)
    {p : W.G.Arr} (i : W.Integral B D p) :
    W.Integral A C p ↔ (W.lift B D p).map (W.incl A B).im ≤ (W.incl C D).im := by
  rw [k.integral_iff (i.shrink h), ← Arr.im_comp, i.lift_incl h]

variable [W.Strict]

theorem im_inj (h : W.Below A C) (k : W.Below B C) :
    (W.incl A C).im = (W.incl B C).im ↔ A = B :=
  ⟨fun e => ((h.below_iff k).mpr e.le).antisymm ((k.below_iff h).mpr e.ge),
    congrArg (fun P => (W.incl P C).im)⟩

theorem sub_im (h : W.Below A B) : B.sub (W.incl A B).im = A :=
  (h.fullCut.below.im_inj h).mp h.fullCut.im_incl

theorem incl_im (h : W.Below A B) : B.incl (W.incl A B).im = W.incl A B := by
  rw [← h.fullCut.incl, h.sub_im]

end Below

namespace FullCut
variable [W.Strict]

theorem below_iff (h : W.FullCut C U) (k : W.FullCut C V) :
    W.Below (C.sub U) (C.sub V) ↔ U ≤ V := by
  rw [h.below.below_iff k.below, h.im_incl, k.im_incl]

theorem sub_inj (h : W.FullCut C U) (k : W.FullCut C V) :
    C.sub U = C.sub V ↔ U = V := by
  rw [← h.below.im_inj k.below, h.im_incl, k.im_incl]

theorem integral_iff (h : W.FullCut A U) (k : W.FullCut B V)
    {p : W.G.Arr} (i : W.Integral A B p) :
    W.Integral (A.sub U) (B.sub V) p ↔ (W.lift A B p).map U ≤ V := by
  rw [h.below.integral_between k.below i, h.im_incl, k.im_incl]

theorem sub_sub (h : W.FullCut A U) (k : W.FullCut (A.sub U) V) :
    (A.sub U).sub V = A.sub ((A.incl U).map V) := by
  rw [← h.incl]
  conv_rhs =>
    arg 2
    arg 2
    rw [← k.im_incl]
  rw [k.below.im_trans h.below, (k.below.trans h.below).sub_im]

end FullCut

/-! ## Bands -/

variable (W)

@[simp,wt] theorem src_bandProj (A B) : (W.bandProj A B).src = B :=
  B.src_proj _

@[simp,wt] theorem tgt_bandProj (A B) : (W.bandProj A B).tgt = W.band A B :=
  B.tgt_proj _

theorem bandProj_on (A B) : W.bandProj A B :ₒ B ⟶ W.band A B := by wt

@[wt] theorem epi_bandProj (A B) : (W.bandProj A B).Epi := B.epi_proj _

theorem ker_bandProj (A B) : (W.bandProj A B).ker = (W.incl A B).im :=
  Ob.ker_proj (by wt)

@[wt] theorem bandCut_le (A B C) : W.bandCut A B C ≤ (W.band A B).full :=
  by unfold bandCut; wt

@[simp] theorem bandCut_left (A B) : W.bandCut A B A = ⊥ :=
  B.map_proj_self _

namespace Below
variable {W}

theorem shortExact_band (h : W.Below A B) :
    ShortExact (W.incl A B) (W.bandProj A B) :=
  ⟨⟨by wt, (W.ker_bandProj A B).symm⟩, h.mono_incl, W.epi_bandProj A B⟩

@[wt] theorem tor_band (h : W.Below A B) : W.Tor (W.band A B) := h.fullCut.tor

theorem d_band (h : W.Below A B) : W.d (W.band A B) = W.d B - W.d A := by
  rwₒ [band, W.d_quot, h.charge_im]

theorem bandCut_right (h : W.Below A B) :
    W.bandCut A B B = (W.band A B).full := by
  rwₒ [bandCut, W.incl_self h.right, Ob.im_id, Arr.map_full, (W.epi_bandProj A B).im,
    W.tgt_bandProj]

theorem bandCut_mono (h : W.Below C D) (k : W.Below D B) (A) :
    W.bandCut A B C ≤ W.bandCut A B D := Arr.map_mono _ (h.im_mono k)

theorem comap_bandCut (h : W.Below A C) (k : W.Below C B) :
    (W.bandProj A B).comap (W.bandCut A B C) = (W.incl C B).im :=
  Arr.comap_map_of_le ((W.ker_bandProj A B).le.trans (h.im_mono k)) (by wt)

theorem bandCut_le_bandCut (h : W.Below C B) (l : W.Below A D) (k : W.Below D B) :
    W.bandCut A B C ≤ W.bandCut A B D ↔ W.Below C D := by
  rwₒ [h.below_iff k, ← l.comap_bandCut k, ← Arr.map_le_iff_le_comap]
  rfl

theorem charge_bandCut (h : W.Below A C) (k : W.Below C B) :
    W.charge (W.bandCut A B C) = W.d C - W.d A := by
  rwₒ [bandCut, W.charge.map_eq_gap, W.ker_bandProj, Charge.gap,
    inf_eq_right.mpr (h.im_mono k), k.charge_im, (h.trans k).charge_im]

theorem fullCut_band (h : W.Below A B) (U) :
    W.FullCut B ((W.bandProj A B).comap U) := by
  apply h.fullCut.of_le _ (by wt)
  rw [← W.ker_bandProj]; exact Arr.ker_le_comap ..

variable [W.Strict]

theorem bandForm_right (h : W.Below A B) (U) : W.Below (W.bandForm A B U) B :=
  (h.fullCut_band U).below

theorem im_bandForm (h : W.Below A B) (U) :
    (W.incl (W.bandForm A B U) B).im = (W.bandProj A B).comap U :=
  (h.fullCut_band U).im_incl

theorem bandForm_left (h : W.Below A B) (U) : W.Below A (W.bandForm A B U) := by
  rw [h.below_iff (h.bandForm_right U), h.im_bandForm, ← W.ker_bandProj]
  exact Arr.ker_le_comap ..

theorem bandCut_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) :
    W.bandCut A B (W.bandForm A B U) = U := by
  rwₒ [bandCut, h.im_bandForm, (W.epi_bandProj A B).map_comap]

theorem bandForm_bandCut (h : W.Below A C) (k : W.Below C B) :
    W.bandForm A B (W.bandCut A B C) = C := by
  rw [bandForm, h.comap_bandCut k, k.sub_im]

theorem d_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) :
    W.d (W.bandForm A B U) = W.d A + W.charge U := by
  rw [add_comm, ← sub_eq_iff_eq_add, ← (h.bandForm_left U).charge_bandCut (h.bandForm_right U),
    h.bandCut_bandForm u]

theorem bandForm_bot (h : W.Below A B) : W.bandForm A B ⊥ = A := by
  rw [← W.bandCut_left A B, h.left.below.bandForm_bandCut h]

theorem bandForm_full (h : W.Below A B) : W.bandForm A B (W.band A B).full = B := by
  rw [← h.bandCut_right, h.bandForm_bandCut h.right.below]

theorem bandForm_mono (h : W.Below A B) (l : U ≤ V) :
    W.Below (W.bandForm A B U) (W.bandForm A B V) :=
  ((h.fullCut_band U).below_iff (h.fullCut_band V)).mpr (Arr.comap_mono _ l)

end Below
end OAI.NumberTheory.BSD.RADCOM.Coh
