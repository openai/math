module

public import OAI.NumberTheory.BSD.C11.F.Opt.Calm
public import OAI.NumberTheory.BSD.C11.F.Opt.ColumnRate
import OAI.NumberTheory.BSD.C12.Amp.Rep
import OAI.NumberTheory.BSD.C06.LexCut.Exact
import OAI.NumberTheory.BSD.C11.C.Lift.Propagate

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness Stage AG C11 AuxGeom Pad
open scoped Quaternion AuxFast RealInnerProductSpace

variable {ι : Type} [Fintype ι] {G : Stage} [G.Full] {P : Palette G}
    {F F' : LexMod (powChart (ι × Fin 2)) G}

namespace QChart

variable (D : QChart (ι × Fin 2) P) (A : F.Rep D.domain)

def drift (X : F.Cut) (L : Line (pow (ι × Fin 2)).sp) : QHerm (ι × Fin 2) :=
  (D.wd (A.sec L)).d (X.sec L) - (D.wd A.base).d X.base

def score (X : F.Cut) : Score ι := columnScore (D.drift A X)

lemma drift_bot : D.drift A ⊥ = 0 :=
  funext fun L => sub_eq_zero.mpr ((D.wd (A.sec L)).d_bot.trans (D.wd A.base).d_bot.symm)

/-- Flat invariant cut. -/
structure Still (X : F.Cut) : Prop where
  reg : A.Reg X
  base : (D.wd A.base).d X.base = 0

lemma still_bot : D.Still A ⊥ :=
  ⟨A.reg_bot,(D.wd A.base).d_bot⟩

variable [DecidableEq ι]

/-- Degree in a padded test. -/
abbrev pdg (z : ι → ℍ) (x : Fin 2 → ℝ) (L : Line (pow (ι × Fin 2)).sp) : Degree (F.sec L).Cut :=
  (D.wd (A.sec L)).scalar _ (padded_nonneg z x)

lemma pdg_reg (z : ι → ℍ) (x) (L) (U) : (D.pdg A z x L).reg U ↔ (A.sec L).Reg U :=
  D.reg_wd _ _

lemma pdg_d (z : ι → ℍ) (x) (L) (U) :
    (D.pdg A z x L).d U = ⟪(D.wd (A.sec L)).d U, padded z x⟫ :=
  (D.wd (A.sec L)).d_scalar ..

end QChart

variable {D : QChart (ι × Fin 2) P} {β : Set.Ioc (0 : ℝ) 1}
    {A : F.Rep D.domain} {B : F'.Rep D.domain} {g : F'.Cut → F.Cut}

namespace LexMod.Rep.Interval

variable (i : Interval D A B g)
include i

lemma reg_iff {X} : A.Reg (g X) ↔ B.Reg X :=
  forall_congr' fun U => i.reg U X

lemma d_base {X} (hr : B.Reg X) :
    (D.wd A.base).d (g X).base = (D.wd A.base).d (g ⊥).base + (D.wd B.base).d X.base :=
  i.d _ (hr _)

lemma d_sec {X} (hr : B.Reg X) (L) :
    (D.wd (A.sec L)).d ((g X).sec L) =
    (D.wd (A.sec L)).d ((g ⊥).sec L) + (D.wd (B.sec L)).d (X.sec L) :=
  i.d _ (hr _)

lemma drift {X} (hr : B.Reg X) :
    D.drift A (g X) = D.drift A (g ⊥) + D.drift B X := by
  funext L
  simp only [Pi.add_apply, QChart.drift, i.d_sec hr]
  abel

lemma still {X} (hb : D.Still A (g ⊥)) : D.Still A (g X) ↔ D.Still B X := by
  constructor
  · intro h
    refine ⟨i.reg_iff.mp h.reg, ?_⟩
    simpa only [i.d_base (i.reg_iff.mp h.reg), hb.base, zero_add] using h.base
  · intro h
    exact ⟨i.reg_iff.mpr h.reg,by rw [i.d_base h.reg,hb.base,h.base,add_zero]⟩

end LexMod.Rep.Interval

namespace C11
open LexMod Double

namespace TransverseRep

variable (h : TransverseRep D.win A) (hl : (powChart (ι × Fin 2)).X.HasLines)
include h hl

lemma topRate : ColumnRate (D.drift A ⊤) where
  degree p := by
    have eq : (fun L => (D.drift A ⊤ L).eval p) = A.delta (D.win.probe p) :=
      funext fun L => by
        rw [QChart.drift, QHerm.eval_sub, ← QDegree.d_probe, ← QDegree.d_probe]
        rfl
    rw [eq]
    exact (h.valid p).isDegree hl
  transverse p j w hw hz := by
    rw [QChart.drift, QHerm.eval_sub, sub_eq_zero, ← QDegree.d_probe, ← QDegree.d_probe]
    have ht := h.transverse j w hw p hz 0
    rw [zero_add] at ht
    exact ht

variable [Nonempty ι] [TransverseLift]

lemma diffRate {X Y} (hle : X ≤ Y) (hx : A.Reg X) (hy : A.Reg Y) :
    ColumnRate (D.drift A Y - D.drift A X) := by
  obtain ⟨F',B,g,k,i,rfl,rfl⟩ := h.exists_interval hle hx hy
  rw [i.drift B.reg_top, add_sub_cancel_left]
  exact k.topRate hl

lemma rate {X} (hx : A.Reg X) : ColumnRate (D.drift A X) := by
  simpa only [QChart.drift_bot, sub_zero] using h.diffRate hl bot_le A.reg_bot hx

lemma drift_mono {X Y} (hle : X ≤ Y) (hx : A.Reg X) (hy : A.Reg Y)
    {L} (hg : L.Generated) : D.drift A X L ≤ D.drift A Y L := by
  intro p
  have hnn := ((h.diffRate hl hle hx hy).degree p).nonneg hg
  rwa [Pi.sub_apply, QHerm.eval_sub, sub_nonneg] at hnn

end TransverseRep

structure Serene (β : Set.Ioc (0 : ℝ) 1) (D : QChart (ι × Fin 2) P)
    (A : F.Rep D.domain) : Prop extends Calm β D A where
  liftCuts : CutLifting D A
  reg {X : F.Cut} {L} : (A.sec L).Reg (X.sec L) → A.Reg X
  law {X} : A.Reg X → ColumnLaw (D.drift A X) (D.score A X)
  drift_mono {X Y} (hle : X ≤ Y) (hx : A.Reg X) (hy : A.Reg Y)
      {L} (hg : L.Generated) : D.drift A X L ≤ D.drift A Y L

lemma Calm.serene [Nonempty ι] [TransverseLift]
    [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.CubeAPI] [Curve.TurnAPI]
    (h : Calm β D A) :
    Serene β D A :=
  ⟨h, h.tv.cuts, (fun hr => h.valid.reg_line h.lines _ hr), fun hx => (h.tv.rate h.lines hx).law,
    fun e hx hy => h.tv.drift_mono h.lines e hx hy⟩

omit [Fintype ι] in
lemma Frame2.pure_zero_right (f : Frame2) (M : Double ι) : f.pure M 0 = col f.a M := by
  rw [pure, _root_.map_zero, add_zero]

namespace Serene
open HeckeWeil.AR

variable (h : Serene β D A)
include h

lemma len_sec (X : F.Cut) (L) : len (X.sec L) = len X.base :=
  h.exact.len_sec h.lines X L

lemma still_top : D.Still A ⊤ := ⟨A.reg_top,h.level.neutral.top⟩

lemma probe_pure {X} (hx : D.Still A X) (z) (f : Frame2) (M N) :
    ((D.wd (A.sec (f.pure M N).line)).probe (colProbe f.x z)).d (X.sec _) =
      Score.test z M (D.score A X) := by
  rw [QDegree.d_probe, ← (h.law hx.reg).pure f z M N, QChart.drift, hx.base, sub_zero]

variable [DecidableEq ι]

lemma pdg_pure {X} (hx : A.Reg X) (z) (f : Frame2) (M N) :
    (D.pdg A z f.x (f.pure M N).line).d (X.sec _) =
      (D.pdg A z f.x 0).d X.base + weighted z M (D.score A X) := by
  rw [QChart.pdg_d, QChart.pdg_d, ← (h.law hx).padded f z M N,
    QChart.drift, inner_sub_left, add_sub_cancel]

lemma pdg_still {X} (hx : D.Still A X) (z) (f : Frame2) (M N) :
    (D.pdg A z f.x (f.pure M N).line).d (X.sec _) =
      weighted z M (D.score A X) := by
  rw [h.pdg_pure hx.reg, QChart.pdg_d, hx.base, inner_zero_left, zero_add]

lemma pdg_y {X} (hx : A.Reg X) (z) (f : Frame2) (M) :
    (D.pdg A z f.y (line (col f.a M))).d (X.sec _) = (D.pdg A z f.y 0).d X.base := by
  have e := h.pdg_pure hx z f.swap 0 M
  rwa [Frame2.pure_swap, f.pure_zero_right, _root_.map_zero, LinearMap.zero_apply, add_zero] at e

lemma y_zero {X} (hx : D.Still A X) (z) (f : Frame2) (M) :
    ⟪(D.wd (A.sec (line (col f.a M)))).d (X.sec _), padded z f.y⟫ = 0 := by
  rw [← QChart.pdg_d, h.pdg_y hx.reg, QChart.pdg_d, hx.base, inner_zero_left]

lemma halo_y (z) (f : Frame2) (M) :
    (D.wd (A.sec (line (col f.a M)))).Halo β (padded z f.y) :=
  h.halo (padded_nonneg z f.y) _ (h.y_zero h.still_top z f) M

lemma pd_sum {X} (hx : D.Still A X) (z) (f : Frame2) (M) :
    ⟪(D.wd (A.sec (line (col f.a M)))).d (X.sec _), padded z f.x + padded z f.y⟫ =
      weighted z M (D.score A X) := by
  rw [inner_add_right, h.y_zero hx, add_zero, ← QChart.pdg_d, ← f.pure_zero_right]
  exact h.pdg_still hx z f M 0

lemma weighted_bot (z) (M) : weighted z M (D.score A ⊥) = 0 :=
  (h.pdg_still (D.still_bot A) z .std M 0).symm.trans (Degree.d_bot _)

lemma weighted_mono (z) (u) {X Y} (hx : A.Reg X) (hy : A.Reg Y) (hle : X ≤ Y) :
    weighted z (.of u) (D.score A X) ≤ weighted z (.of u) (D.score A Y) := by
  rw [← (h.law hx).padded .std z _ 0, ← (h.law hy).padded .std z _ 0,
    ← sub_nonneg, ← inner_sub_left]
  refine QHerm.inner_nonneg (sub_nonneg.mpr (h.drift_mono hle hx hy ?_)) (padded_nonneg _ _)
  rw [Frame2.pure_zero_right, col_of]
  exact generated_line_of _

lemma weighted_interval (k : Serene β D B) (i : Rep.Interval D A B g) {X}
    (hx : B.Reg X) (z) (M) :
    weighted z M (D.score A (g X)) =
    weighted z M (D.score A (g ⊥)) + weighted z M (D.score B X) := by
  rw [← (h.law (i.reg_iff.mpr hx)).padded .std z M 0,
    ← (h.law (i.reg_iff.mpr B.reg_bot)).padded .std z M 0, ← (k.law hx).padded .std z M 0,
    i.drift hx, Pi.add_apply, inner_add_left]

end Serene
end C11

/-! ## Bonus calls and generated twists -/
open HeckeWeil.AR

namespace Chart.Family

variable {X : Space} {C : Chart P} {x : VB X → P.Expr}
  {T : ∀ {V W : VB X}, (V ⟶ᵥ W) → (P.obj (x V) ⟶ₒ P.obj (x W))}

private lemma call_eq (h : C.Family x T) {V W} (hc : VB.Covers V W)
    (ht : (C.d (x V)).d ⊤ = (C.d (x W)).d ⊤)
    (hv : total (P.obj (x V)).Cut = total (P.obj (x W)).Cut) :
    (C.d (x V)).call = (C.d (x W)).call := by
  funext t
  have hp := (h.surjGrowth_put t).covers hc
  rw [Degree.put_eq, Degree.put_eq, ht, hv, add_le_add_iff_right, sub_le_sub_iff_right] at hp
  exact le_antisymm ((h.injGrowth_call t).covers hc) hp

end Chart.Family

namespace LexMod.Rep.Valid

variable {S : LexChart} {R : P.Domain} {C : Chart R.palette}
    {T : LexMod S G} {E : T.Rep R} (h : E.Valid C)
include h

private lemma family_bonus (K : T.Cut) (he : K.Exact) (s : ℝ) :
    (C.bonus s).Family (fun V => R.palette.mark (E.on V).expr (K.on V)) (fun f => T.hom f) where
  satMono hf := (h.family.satMono hf).bonus s (K.comap_inj _ _ hf)
  strictEpi hf := (h.family.strictEpi hf).bonus s (K.map_surj he _ _ hf)
  ses he := h.family.ses he
  section_comp he := h.family.section_comp he

lemma bonus_call_eq (hl : S.X.HasLines) (K : T.Cut) (s : ℝ)
    {L M : Line S.X} (hg : (M-L).Generated)
    (ht : (C.d (E.sec L).expr).d ⊤ = (C.d (E.sec M).expr).d ⊤) :
    ((C.d (E.sec L).expr).bonus s (K.sec L)).call =
    ((C.d (E.sec M).expr).bonus s (K.sec M)).call := by
  have hc := hg.covers L.vb
  rw [VB.line_twist, add_sub_cancel] at hc
  apply (h.family_bonus K (h.exact.cut hl K) s).call_eq hc
  · change ((C.d (E.sec L).expr).bonus s (K.sec L)).d ⊤ = ((C.d (E.sec M).expr).bonus s (K.sec M)).d ⊤
    rw [Degree.d_bonus _ _ _ (Degree.reg_top _), Degree.d_bonus _ _ _ (Degree.reg_top _), ht,
      top_inf_eq, top_inf_eq, h.exact.len_sec hl K L, h.exact.len_sec hl K M]
  · exact (h.exact.len_sec hl ⊤ L).trans (h.exact.len_sec hl ⊤ M).symm

end LexMod.Rep.Valid

variable [DecidableEq ι]

namespace QChart

variable (D : QChart (ι × Fin 2) P) (A : F.Rep D.domain)
    (z : ι → ℍ) (K : F.Cut) (s : ℝ)

private abbrev bdg (f : Frame2) (L : Line (pow (ι × Fin 2)).sp) : Degree (F.sec L).Cut :=
  (D.pdg A z f.x L).bonus s (K.sec L)

private lemma reg_bdg (f L) (U) :
    (D.bdg A z K s f L).reg U ↔ (A.sec L).Reg U := Iff.rfl

private def claim (M : Double ι) (t : ℝ) (X : F.Cut) : ℝ :=
  weighted z M (D.score A X) + max s 0 * len (X ⊓ K).base - t * len X.base

end QChart

namespace C11.Serene

open Double
variable (h : Serene β D A) (z : ι → ℍ) (K : F.Cut) (s : ℝ)
    (f : Frame2) (M : Double ι)
include h

private lemma call_aux (N R)
    (hg : ((f.pure M R).line - (f.pure M N).line).Generated) :
    (D.bdg A z K s f (f.pure M N).line).call = (D.bdg A z K s f (f.pure M R).line).call :=
  (h.valid.scalar _ (padded_nonneg z f.x)).bonus_call_eq h.lines K s hg
    ((h.pdg_still h.still_top z f M N).trans (h.pdg_still h.still_top z f M R).symm)

private lemma call_pure (N) :
    (D.bdg A z K s f (f.pure M N).line).call = (D.bdg A z K s f (f.pure M 0).line).call := by
  obtain ⟨R,S,hR,hS,rfl⟩ := N.col_difference f.b
  refine (h.call_aux z K s f M (R-S) R ?_).trans (h.call_aux z K s f M 0 R ?_).symm
  · rwa [Frame2.pure, Frame2.pure, ← map_sub, add_sub_add_left_eq_sub, ← map_sub,
      sub_sub_cancel]
  · rwa [Frame2.pure, Frame2.pure, ← map_sub, add_sub_add_left_eq_sub, ← map_sub, sub_zero]

private lemma obj_pure (N t) {X} (hx : A.Reg X) :
    (D.bdg A z K s f (f.pure M N).line).d (X.sec _) - t * len (X.sec (f.pure M N).line) =
      (D.pdg A z f.x 0).d X.base + D.claim A z K s M t X := by
  rw [QChart.bdg, Degree.d_bonus _ _ _ ((D.pdg_reg ..).mpr (hx.sec _)),
    h.pdg_pure hx, h.len_sec, QChart.claim,
    show X.sec _ ⊓ K.sec _ = (X ⊓ K).sec _ from rfl,
    h.len_sec, add_assoc, add_sub_assoc]

private lemma claim_le (t) {X} (hx : A.Reg X) :
    (D.pdg A z f.x 0).d X.base + D.claim A z K s M t X ≤
      (D.bdg A z K s f (f.pure M 0).line).call t := by
  rw [← h.obj_pure z K s f M 0 t hx]
  exact Degree.le_call _ ((D.reg_bdg ..).mpr (hx.sec _)) t

/-! ## Lifting the weak optimizer -/

private lemma weak_preserves (L t) (i : ι) :
    PreservesDir F L ((D.bdg A z K s f L).weak t) (oneRow i f.b) := by
  intro m p hp
  have hi := (h.tv.ratio i f.b f.coprime_b m hp L).scalar _ (padded_nonneg z f.x)
    (transverse f i z)
  have hb := hi.bonus s (h.liftCuts.preserves K L i f.b f.coprime_b m hp)
  exact hb.preserves_weak t

variable {K}

private lemma weak_shear (hk : D.Still A K) :
    (D.bdg A z K s f (line (col f.a M))).weak =
      (D.bdg A z K s (f.shear 1) (line (col f.a M))).weak := by
  refine (h.halo_y z f M).weak_eq (padded_nonneg z f.x) (padded_pd z f)
    ((D.reg_wd ..).mpr (hk.reg.sec _)) (h.y_zero hk z f M)
    (padded_nonneg z (f.shear 1).x) (padded_pd z (f.shear 1)) ?_ s
  intro B hb he
  rw [Frame2.x_shear, one_smul, padded_slide z _ _ hb he]

private lemma lift_weak (hk : D.Still A K) (t) :
    let L := line (col f.a M)
    ∃ X : F.Cut, X.sec L = (D.bdg A z K s f L).weak t := by
  intro L
  refine h.liftCuts.extend _ _ f.b (f.shear 1).b ?_ (h.weak_preserves z K s f L t) ?_
  · simp only [Frame2.shear_b, one_smul, Pi.sub_apply]
    rw [show f.b 0 * (f.b 1 - f.a 1) - f.b 1 * (f.b 0 - f.a 0) =
      f.a 0 * f.b 1 - f.a 1 * f.b 0 by ring]
    exact Int.isUnit_iff.mpr f.det_unit
  · rw [h.weak_shear z s f M hk]
    exact h.weak_preserves z K s _ _ t

private lemma exists_lift_opt (hk : D.Still A K) (t) :
    ∃ X : F.Cut,
      (D.bdg A z K s f (f.pure M 0).line).Opt t (X.sec _) ∧
      (D.pdg A z f.y (f.pure M 0).line).d (X.sec _) = 0 := by
  rw [Frame2.pure_zero_right]
  obtain ⟨X,hX⟩ := h.lift_weak z s f M hk t
  refine ⟨X,?_⟩
  rw [hX]
  have hy := h.halo_y z f M
  have hp := padded_nonneg z f.x
  have hd := padded_pd z f
  have hr := (D.reg_wd ..).mpr (hk.reg.sec (line (col f.a M)))
  have he := h.y_zero hk z f M
  exact ⟨hy.opt_weak hp hd hr he s t, hy.weak_flat hp hd hr he s t⟩

/-! ## Swapping and flattening -/

private lemma pdg_base_nonpos (W) : (D.pdg A z f.x 0).d W ≤ 0 :=
  (h.level.neutral.scalar (padded_nonneg z f.x)).nonpos W

private lemma exists_swap (hk : D.Still A K) (t) :
    ∃ X, A.Reg X ∧ (D.pdg A z f.y 0).d X.base = 0 ∧
      (D.bdg A z K s f (f.pure M 0).line).call t =
        (D.pdg A z f.x 0).d X.base + D.claim A z K s M t X ∧
      D.claim A z K s M t X ≤
        (D.bdg A z K s f.swap (f.swap.pure M 0).line).call t := by
  obtain ⟨X,ho,hy⟩ := h.exists_lift_opt z s f M hk t
  have hx := h.reg ((D.reg_bdg ..).mp ho.reg)
  rw [Frame2.pure_zero_right,h.pdg_y hx] at hy
  refine ⟨X,hx,hy,ho.eq.symm.trans (h.obj_pure z K s f M 0 t hx),?_⟩
  simpa only [Frame2.x_swap, hy, zero_add] using h.claim_le z K s f.swap M t hx

private lemma le_swap (hk : D.Still A K) (t) :
    (D.bdg A z K s f (f.pure M 0).line).call t ≤
      (D.bdg A z K s f.swap (f.swap.pure M 0).line).call t := by
  obtain ⟨X,-,-,e,l⟩ := h.exists_swap z s f M hk t
  exact e.trans_le ((add_le_of_nonpos_left (h.pdg_base_nonpos z f X.base)).trans l)

lemma base_eq_zero {W}
    (hx : (D.pdg A z f.x 0).d W = 0)
    (hy : (D.pdg A z f.y 0).d W = 0) : (D.wd A.base).d W = 0 := by
  by_contra hn
  have hp := (padded_pd z f).inner_pos (neg_nonneg.mpr (h.level.neutral.nonpos W)) (neg_ne_zero.mpr hn)
  rw [QChart.pdg_d] at hx hy
  rw [inner_neg_right, real_inner_comm, inner_add_right, hx, hy, add_zero, neg_zero] at hp
  exact (lt_irrefl _ hp)

/-- The padded-column objective, on any pair of pure doubled words and
with a bonus at any invariant flat, has an invariant-flat optimizer. -/
lemma exists_pure_opt (hk : D.Still A K) (N t) :
    let L := (f.pure M N).line
    ∃ X, D.Still A X ∧ ((D.pdg A z f.x L).bonus s (K.sec L)).Opt t (X.sec L) := by
  obtain ⟨X,hx,hy,e,l⟩ := h.exists_swap z s f M hk t
  have l' := l.trans (h.le_swap z s f.swap M hk t)
  rw [Frame2.swap_swap,e,le_add_iff_nonneg_left] at l'
  have hz := h.base_eq_zero z f ((h.pdg_base_nonpos z f X.base).antisymm l') hy
  dsimp only
  refine ⟨X,⟨hx,hz⟩,?_⟩
  change (D.bdg A z K s f _).Opt _ _
  apply Degree.Opt.of_ge ((D.reg_bdg ..).mpr (hx.sec _))
  rw [h.obj_pure z K s f M N t hx, h.call_pure z K s f M N, e]

end C11.Serene
end OAI.NumberTheory.BSD
