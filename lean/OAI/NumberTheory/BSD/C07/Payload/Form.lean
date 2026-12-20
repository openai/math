module

public import OAI.NumberTheory.BSD.C07.Payload.Calibration
public import OAI.NumberTheory.BSD.C07.Payload.Length
public import OAI.NumberTheory.BSD.C07.Payload.Residual
public import OAI.NumberTheory.BSD.C12.Test.Short
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C12.Test.GenAPI
public import OAI.NumberTheory.BSD.C06.LexCut.ShortHom

/-!
# Basic form laws

* PSD, monotonicity, diagonal via dual length.
* Masked form via cell and clip.
* Pure entries of masked singleton form.
* Portrait: formula, and mixed entry invariance under changes of base (`wt d c`).
* `FormAPI`: Singleton formula on arbitrary studio.
-/

public section
noncomputable section

set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Quaternion
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD

section

variable {C : Stage} {J : Scope} {E : Geo} {F : LexMod (widthChart E J) C}
variable {X Y : F.Cut} {Θ : Width}

theorem LexMod.Cut.dlen_eval_euler [EP.EulerAPI] (X : F.Cut)
    (hf : F.Good Θ) (hx : X.Good Θ) :
    len (toDual (X.eval Θ)) = F.volEuler Θ - X.sub.volEuler Θ := by
  rw [len_toDual, qlen, F.volEuler_eval hf, X.sub.volEuler_eval hx, X.sub_eval_vol]
  rfl

variable [C.Tensor] {k : C.KLin Kalg}

theorem LexMod.Cut.regular_of_good (X : F.Cut) (hl : F.IsLinear k.toScalars)
    (hx : X.Good Θ) : X.sub.Regular k :=
  ⟨hl.cut X, hx.hasGood⟩

namespace Probes.Good

variable [C.TensorFlat] [C.TensorVol]
variable {P : Probes E C} (hp : P.Good k) (hl : F.IsLinear k.toScalars)

include hp hl

/-- Cut derivative via dual length, at a mutually good base. -/
theorem H_diff_diag [API] [EP.EulerAPI] (hf : F.Good Θ) (hx : X.Good Θ)
    {i} (hi : i ∈ J) (hd : i.div = true) :
    (P.H F Θ - P.H X.sub Θ).diag i.qrow =
      len (toDual (X.eval (Θ + i.sq))) - len (toDual (X.eval Θ)) := by
  have s := DiagonalWidthIn.sq hi hd
  rw [X.dlen_eval_euler hf hx, X.dlen_eval_euler (hf.add_diag s) (hx.add_diag s)]
  rw [← one_smul ℝ i.sq,
    hp.api.volEuler_add_smul_sq ⟨hl,hf.hasGood⟩ hf.valid.2 hi hd,
    hp.api.volEuler_add_smul_sq (X.regular_of_good hl hx) hf.valid.2 hi hd, one_mul, one_mul,
    add_sub_add_comm, add_sub_cancel_left]
  rw [QPair.diag, QPair.sub_apply, Quaternion.re_sub]
  rfl

variable [ShortAPI]

theorem H_pos_cut (hf : F.Good Θ) (hx : X.Good Θ) :
    (P.H F Θ - P.H X.sub Θ).Pos :=
  hp.H_pos_diff X.incl X.incl_injective hl hx hf

theorem H_pos_le_cut (hx : X.Good Θ) (hy : Y.Good Θ) (h : X ≤ Y) :
    (P.H Y.sub Θ - P.H X.sub Θ).Pos :=
  hp.H_pos_diff (X.inclusion Y h) (X.inclusion_injective Y h) (hl.cut Y) hx hy

/-- A cut contribution restricted by an idempotent can equivalently be
written as variation of fixed part minus variation of intersection. -/
theorem H_diff_idem [API] {e : F.Hom F} (he : e.Idem)
    (hf : F.Good Θ) (hx : X.Good Θ) (hs : X ≤ e.comap X) (W : Width) :
    P.H F W - P.H (e.comap X).sub W =
      P.H e.fixed.sub W - P.H (X ⊓ e.fixed).sub W := by
  have hker := e.ker.regular_of_good hl (he.good_ker hf)
  have h := hp.H_short he.short_slice hker ⟨hl,hf.hasGood⟩
    (e.fixed.regular_of_good hl (he.good_fixed hf))
  have h' := hp.H_short (he.short_comap X) hker
    ((e.comap X).regular_of_good hl (he.good_comap hf hx hs))
    (LexMod.Cut.regular_of_good _ hl (LexMod.Cut.good_inf_fixed hx he hs))
  rw [h, h', Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]

end Probes.Good
end

theorem EP.entry_add_w_add_w {s b : Scope} {f : EP.Test → EP.Poly} {g : Width → QPair}
    (h : ∀ W, ReadsOn b s f W (g W)) (W : Width) (i j : Axis) (r t : ℚ) :
    (g (W + i.w r + j.w t)).entry i j = (g W).entry i j := by
  rw [Axis.w, Axis.w, ← Rat.cast_smul_eq_qsmul ℝ r, ← Rat.cast_smul_eq_qsmul ℝ t,
    (h _).add_sq_entry_right (h _), (h _).add_sq_entry (h _)]

namespace C07

section

open MeasureTheory

variable [RFClosed] {S : ArithSys} {E : Geo} {G : PhaseGroup}
variable {κ η : Type} [Finite κ] [Finite η]
variable {D : Kit S E G κ} {K : ℝ} {P : Probes E S.A.N}
variable [AmbientAPI]

namespace Studio

variable {Y Z' J : Scope} {W : Studio κ η Y Z' J}
variable {a : κ → ℚ} {c : η → ℚ}

namespace PictureAt

variable {Θ : Width} {X X' : (W.pair D).F.gen.Cut}
variable {U U' : ((W.pair D).board a c).obj.DCut}
variable (h : W.PictureAt D a c Θ X U) (hp : P.Good S.k.N) (s : Set (Z G))

include h

theorem regular : (W.pair D).F.gen.Regular S.k.G :=
  ⟨h.mosaic.valid.linear.gen, h.good_gen.hasGood⟩

theorem regular_through : (W.through D s X).sub.Regular S.k.G :=
  LexMod.Cut.regular_of_good _ h.regular.linear (h.good_through s)

variable [Probes.API]
include hp

theorem form_diag [EP.EulerAPI] {i} (hi : i ∈ J) :
    (W.form D P s X Θ).diag i.qrow =
      W.area D s X (Θ + i.sq) - W.area D s X Θ :=
  hp.gen.H_diff_diag h.regular.linear h.good_gen (h.good_through s)
    hi (h.mosaic.valid.allDiv hi)

variable [Probes.ShortAPI]

theorem form_pos : (W.form D P s X Θ).Pos :=
  hp.gen.H_pos_cut h.regular.linear h.good_gen (h.good_through s)

theorem form_anti (h' : W.PictureAt D a c Θ X' U') (hle : X ≤ X') :
    (W.form D P s X Θ - W.form D P s X' Θ).Pos := by
  rw [form, form, sub_sub_sub_cancel_left]
  exact hp.gen.H_pos_le_cut h.regular.linear (h.good_through s)
    (h'.good_through s) ((W.proj D s).comap_mono hle)

theorem form_clip (Θ' : Width) :
    W.form D P s X Θ' =
      P.gen.H (W.cell D s).sub Θ' - P.gen.H (W.clip D s X).sub Θ' :=
  hp.gen.H_diff_idem h.regular.linear (h.mosaic.idem s) h.good_gen h.good
    (h.preserved s) Θ'

end PictureAt

namespace Valid

variable [MosaicAPI] [CoupledCutsAPI] [LengthAPI] [Probes.API] [EP.EulerAPI]
variable (hw : W.Valid) (hD : D.Valid K) (hp : P.Good S.k.N)
variable {s : Set (Z G)} (hs : MeasurableSet s) (hf : (W.pair D).Fit a c)

include hw hD hp hs hf

theorem form_yy (y : Y) (j τ) {l e} (hl : W.B.band.upper ≤ l)
    (he : e ≤ (W.pair D).cap a c (W.view.e y) j) :
    (W.form D P s ((W.pair D).diag (W.view.e y) j τ l e)
        ((W.pair D).wt a c)).diag y.val.qrow =
      widthMinor a (W.view.e y) * widthMinor c j *
        ∫ z in s, z.freq ∂(D.law.coneMoment W.B l e) := by
  rw [((hw.mosaic hD).picture_diag hf _ _ _ hl he).form_diag hp s
    (hw.parts.left y.property)]
  exact (hw.rates hD hs).incr_y hf y j τ hl he

theorem form_zz (i j τ) {l e} (hl : W.B.band.upper ≤ l)
    (he : e ≤ (W.pair D).cap a c i j) :
    (W.form D P s ((W.pair D).diag i j τ l e)
        ((W.pair D).wt a c)).diag (W.z j).val.qrow =
      widthMinor a i * widthMinor c j * (D.law.coneMoment W.B l e).real s := by
  rw [((hw.mosaic hD).picture_diag hf _ _ _ hl he).form_diag hp s
    (hw.parts.right (W.z j).property)]
  exact (hw.rates hD hs).incr_z hf i j τ hl he

end Valid
end Studio

variable [MosaicAPI] [CoupledCutsAPI]

namespace Portrait.Valid

variable {T : Portrait κ} (ht : T.Valid) (hD : D.Valid K)
variable {d c : ℚ}

include ht hD

theorem regular : (T.pair D).F.gen.Regular S.k.G := by
  obtain ⟨_,hf⟩ := T.exists_fit
  exact (ht.picture hD hf).regular

theorem regular_through (s) : (T.through D s).sub.Regular S.k.G := by
  obtain ⟨_,hf⟩ := T.exists_fit
  exact (ht.picture hD hf).regular_through s

variable [Probes.API] (hp : P.Good S.k.N)
include hp

theorem mix_wt (s) (d c : ℚ) :
    (T.form D P s (wt d c)).entry (vAxis .E) (hAxis .E) =
      (T.form D P s 0).entry (vAxis .E) (hAxis .E) := by
  rw [wt, ← zero_add ((vAxis .E).w d)]
  exact EP.entry_add_w_add_w (g := T.form D P s) (fun W =>
    (hp.gen.api.reads (ht.regular hD) W).sub
      (hp.gen.api.reads (ht.regular_through hD s) W)) ..

theorem form_pos [Probes.ShortAPI] (s) (hf : T.Fit d c) :
    (T.form D P s (wt d c)).Pos :=
  (ht.picture hD hf).form_pos hp s

theorem form_clip [Probes.ShortAPI] (s) (Θ : Width) :
    T.form D P s Θ =
      P.gen.H (T.cell D s).sub Θ - P.gen.H (T.clip D s).sub Θ := by
  obtain ⟨_,hf⟩ := T.exists_fit
  exact (ht.picture hD hf).form_clip hp s Θ

variable [LengthAPI] [EP.EulerAPI]

theorem form_yy {s} (hs : MeasurableSet s) (hf : T.Fit d c) :
    (T.form D P s (wt d c)).diag (vAxis .E).qrow =
      T.factor * ∫ z in s, z.freq ∂(D.law.coneMoment T.B T.l T.e) := by
  have r := ht.studio.form_yy hD hp hs (ht.fit_fill D hf.d_pos hf.c_pos)
    ⟨vAxis .E, by simp⟩ () T.τ ht.slope ((T.pair_cap D d c).symm ▸ hf.cap)
  rw [T.e_studio, widthMinor_fill, widthMinor_subsingleton, mul_one] at r
  rw [← T.pair_wt_fill D d c]
  exact r

theorem form_zz {s} (hs : MeasurableSet s) (hf : T.Fit d c) :
    (T.form D P s (wt d c)).diag (hAxis .E).qrow =
      T.factor * (D.law.coneMoment T.B T.l T.e).real s := by
  have r := ht.studio.form_zz hD hp hs (ht.fit_fill D hf.d_pos hf.c_pos)
    T.i () T.τ ht.slope ((T.pair_cap D d c).symm ▸ hf.cap)
  rw [T.z_studio, widthMinor_fill, widthMinor_subsingleton, mul_one] at r
  rw [← T.pair_wt_fill D d c]
  exact r

end Portrait.Valid

open Portrait in
theorem Kit.Calibrated.mix_wt [Probes.API] {γ} (h : D.Calibrated P γ)
    (hD : D.Valid K) (hp : P.Good S.k.N) {T : Portrait κ} (ht : T.Valid)
    {s} (hs : MeasurableSet s) (d c : ℚ) :
    (T.form D P s (wt d c)).entry (vAxis .E) (hAxis .E) =
      T.factor • ∫ z in s, z.scale γ ∂(D.law.coneMoment T.B T.l T.e) :=
  (ht.mix_wt hD hp s d c).trans (h.mix T ht hs)

end

variable [RFClosed]

/-- Form entries at paired markers are phase moments, for any
single diagonal at fitted widths in the cap regime. -/
class FormAPI : Prop where
  moments {S : ArithSys} {E : Geo} {G : PhaseGroup} {κ η : Type} [Finite κ] [Finite η]
      {Y Z' J : Scope} {W : Studio κ η Y Z' J} {D : Kit S E G κ} {K} {P : Probes E S.A.N} {γ}
      (hw : W.Valid) (hD : D.Valid K) (hp : P.Good S.k.N) (hc : D.Calibrated P γ)
      {s} (hs : MeasurableSet s) {a c} (hf : (W.pair D).Fit a c) (y : Y) (j τ)
      {l e} (hl : W.B.band.upper ≤ l) (he : 0 < e)
      (he' : e ≤ (W.pair D).cap a c (W.view.e y) j) :
    MaskMoments γ (D.law.coneMoment W.B l e) (widthMinor a (W.view.e y) * widthMinor c j)
      s (W.form D P s ((W.pair D).diag (W.view.e y) j τ l e) ((W.pair D).wt a c))
      y.val (W.z j).val

alias Studio.Valid.moments := FormAPI.moments

end C07
end OAI.NumberTheory.BSD
