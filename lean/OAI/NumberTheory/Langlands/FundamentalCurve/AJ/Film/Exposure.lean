module

public import OAI.NumberTheory.Langlands.ShutterProof
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Witness
public import OAI.NumberTheory.Langlands.FundamentalCurve.Porthole
import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.AddressMark
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.WitnessAdd
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.TintPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

import OAI.NumberTheory.Langlands.BaseAmbient

/-!
# The shutter, chamber reductions, and lengths

At a fixed sector V and end date s the interval above the shutter
is read exactly by chamber cuts at width s. Compute quotient degree by
integrating their chamber colengths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ
open _root_.MeasureTheory Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y i : J} {X : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

structure Film (P : T.Port y i) (A : T.Atlas) [A.Valid]
    (V : Profile.Cell T.K) (s : ℝ) (w : NNReal) where
  S : Scene y (T := T) .full .loss
  m : BasedMap S.F P.e.F
  q : Looking A S
  good : S.Good
  wit : S.Witness P.d m
  recv : Receives A S q
  sub : V ≤ P.U
  hs : 0 ≤ s
  hw : (V.layer s).mass = w
  pos : 0 < (w:ℝ)

namespace Film
variable {P : T.Port y i} {A : T.Atlas} [A.Valid]
    {V : Profile.Cell T.K} {s : ℝ} {w : NNReal} (F : Film P A V s w)

abbrev side (P : T.Port y i) : Side y := ⟨i,P.hi⟩
abbrev Z (X) := shade F.S (side P) (V.layer s) X

abbrev lift (d : Sb (F.S.bundle X).obj) : Sb (P.e.F.bundle X).obj :=
  F.m.c.subVia (F.m.ciso X) d

private theorem lift_shade (f : Profile T.K) :
    F.lift (shade F.S (side P) f X) = P.lines.mask f (P.e.F.bundle X) := by
  rw [lift,shade,Bundle.dark,F.m.umbra (Shutter.nonpos _ _ F.good)]
  rw [F.wit.line, witnessLine_nonpos _ ((shutter _ _ _).negative (by simp)), pigment,
    Finset.sum_eq_single (side P)]
  · rw [Shutter.loss]; rfl
  · intro j _ h
    rw [Shutter.zero_loss _ _ h]; exact (P.d.lines _ _).negative_zero
  · simp

private theorem band {d : Sb (F.S.bundle X).obj} (hd : F.Z X ≤ d) :
    Form.eclipse (Tint.bar P.v (-s) 0) ⊤ ≤ F.lift d := by
  have sub : V.layer s ≤ P.U.layer s := Profile.Cell.layer_mono F.sub le_rfl
  refine le_trans ?_ (F.m.c.subVia_mono _ hd)
  rw [Bundle.eclipse_top (P.e.F.bundle X) (Tint.bar_le _ _ _),
    Tint.bar_self _ (neg_nonpos.mpr F.hs), P.lines.negative_box _ _ F.hs]
  change _ ≤ F.lift _
  rw [Z,F.lift_shade]
  exact Bundle.dark_mono _ (P.lines.negative_anti sub) (P.lines.negative_le _)

private theorem pullback {d : Sb (F.S.bundle X).obj} (hd : F.Z X ≤ d) :
    (P.v.proj (-s) 0 _).pull ((P.v.reduce (-s) 0).sub (F.lift d)) =
      (P.v.shift 0).sub (F.lift d) := by
  rw [Tint.pull_reduce, sup_eq_left.mpr (F.band hd)]

private theorem price {d : Sb (F.S.bundle X).obj} (hd : F.Z X ≤ d) :
    P.e.R.deg (P.v.reduce (-s) 0 (F.lift d).quot) = F.S.R.deg d.quot := by
  have ra := P.v.reduce_rightExact (-s) 0
  have sa := (P.v.shift_exact 0).rightExact
  have re := (P.v.proj_epic (-s) 0 _).seq (ra.map_epic (F.lift d).proj_epic)
  have se := sa.map_epic (F.lift d).proj_epic
  have exact_deg {D E : P.e.R.C} {f : Mor D E} (h : f.Epic) :
      P.e.R.deg E = P.e.R.deg D - P.e.R.deg f.ker.obj := by
    rw [P.e.R.deg_exact (show ShortExactA f.ker.incl f from
      ⟨Sb.incl_monic _, Mor.exact_ker _, h⟩), add_sub_cancel_left]
  rw [exact_deg re, Mor.ker_seq, ← ra.sub_eq_ker_proj,F.pullback hd,
    sa.sub_eq_ker_proj, ← exact_deg se,P.v.deg_shift, ← F.m.deg_eq d.quot,
    P.e.R.deg_iso (F.m.quotMapIso d)]
  simp [lift]
  rfl

variable [StageCore]

def face (ζ : P.Pt) (d : Sb (F.S.bundle X).obj) : (P.read ζ s).pred X :=
  ζ.face (-s) 0 (A := P.e.F.bundle X) (F.lift d)

theorem face_sup (ζ) (d e : Sb (F.S.bundle X).obj) :
    F.face ζ (d ⊔ e) = F.face ζ d ⊔ F.face ζ e := by
  unfold face Place.Eval.face lift
  rw [F.m.exactC.subVia_sup, (P.v.reduce_rightExact ..).sub_sup, RawPP.Hom.app_sup]

theorem face_inf (ζ) {d e : Sb (F.S.bundle X).obj} (hd : F.Z X ≤ d) (he : F.Z X ≤ e) :
    F.face ζ (d ⊓ e) = F.face ζ d ⊓ F.face ζ e := by
  unfold face Place.Eval.face
  rw [← RawPP.Hom.app_inf]
  congr 1
  apply (P.v.proj_epic (-s) 0 _).pull_injective
  erw [Mor.pull_inf,F.pullback hd,F.pullback he,F.pullback (le_inf hd he)]
  unfold lift
  rw [F.m.exactC.subVia_inf, (P.v.shift_exact _).sub_inf]

theorem integral {d : Sb (F.S.bundle X).obj} (hd : F.Z X ≤ d) :
    ∫ ζ, gap ⊤ (F.face ζ d) ∂P.law = F.S.R.deg d.quot := by
  rw [← F.price hd, ← Focus.law_len _ (P.v.isLocal_reduce ..)]
  apply integral_congr_ae
  refine Eventually.of_forall fun ζ => ?_
  have cost : rk (F.face ζ d) =
      (P.e.F.bundle X).rank * width (-s) 0 - ζ.trace (F.lift d).quot (0 - -s) :=
    ζ.len_face _ _ _
  have mass : (P.e.F.bundle X).rank = (T.prod J).mass X :=
    WinRead.rank_map_wire P.e.emb _
  dsimp only
  rw [gap,top_inf_eq,((P.line ζ).good _).rk_top,cost,
      mass,width,TraceKit.len_reduce,sub_neg_eq_add,zero_add]
  ring

theorem face_shade [SecondCountableTopology T.K] (f : Profile T.K) (X) :
    ∀ᵐ ζ ∂P.law, F.face ζ (shade F.S (side P) f X) =
      (P.read ζ s).mark (f (P.addr ζ)) X := by
  have h : ∀ᵐ ζ ∂P.law, P.lines.depth ζ f = f (P.addr ζ) :=
    (P.address.depth_ae f).filter_mono (Measure.ae_smul_measure_le _)
  filter_upwards [h] with ζ h
  rw [face,F.lift_shade, ← h]
  exact P.lines.Q_mask P.address ζ _ _ f _

theorem face_sat [B.Valid] [T.Valid] (ζ)
    {x : (F.S.bundle X).Cut} (hx : (F.S.bundle X).Rational x) :
    F.face ζ ((F.S.bundle X).sat x) = (P.read ζ s).sp (F.S.see x) := by
  have h : (P.e.F.bundle X).Rational (P.e.cut (F.S.see x)) := by
    erw [← Bundle.d_ne_bot,P.e.d_cut, ← F.good.degree]
    exact Bundle.d_ne_bot.mpr hx
  unfold face Place.Eval.face lift
  have a : F.m.c.subVia (F.m.ciso X) ((F.S.bundle X).sat x) =
      (P.e.F.bundle X).sat (F.m.cut x) := F.m.sub_sat hx
  erw [a, F.wit.cut,
    ← Specialization.sp_of_sat P.v.canSpec _ _ h]
  rfl

end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
