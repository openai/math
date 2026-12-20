module

public import OAI.NumberTheory.BSD.AG.Unary.MarkDefined
public import OAI.NumberTheory.BSD.AG.Metric.PointAPI
public import OAI.NumberTheory.BSD.C13.Change.Weight
public import OAI.NumberTheory.BSD.C15.Window
public import OAI.NumberTheory.BSD.C15.Correction.Correction
public import OAI.NumberTheory.BSD.C06.Lex.Length
import OAI.NumberTheory.BSD.C15.Independent.DetectionProof
import OAI.NumberTheory.BSD.C15.Independent.Obstruction
import OAI.NumberTheory.BSD.C15.Mixed.Weight
import OAI.NumberTheory.BSD.C15.Mixed.Many
import OAI.NumberTheory.BSD.C14.Dual.BundleTensor
import OAI.NumberTheory.BSD.C14.Dual.Strict
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.C14.Dual.NCylinder
import OAI.NumberTheory.BSD.C14.Dual.Slope

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C15.Independent

open Filter Mixed Horiz Lit AG FMat PK RankCircuits.EC ShaFiniteness Stage Obj HeckeWeil.AR
open scoped ComplexOrder HeckeWeil.AR.DualLen

variable {X : Case} {Sys : ArithSys} (F : Bank X Sys)

private theorem kill_tensor [ManyAPI] [MulAPI] [OKAPI] [TestAPI]
    {ι : Type} [Fintype ι] [Nonempty ι]
    {s : ι → Shape} {r : Shape} (h : Shape.Union s r)
    (B : ∀ i, (F.obj (s i)).DCut)
    (i : ι) {d f t} (hk : (F.gen (s i) (B i)).Kill d f t) :
    (F.gen r ((F.splitManyIso h).fiber.hom.dmap (DCut.tensor B))).Kill d f t := by
  have hfr := hk.sec.mono (h.parts_z.sub i)
  have step := hk.sec.step (h.left i) t
  have hd := (hk.sec.good (h.left i)).qsmul (h.left i).unif_z.2 t
  obtain ⟨_,ok,_⟩ := hk.sec.okAt hk.pos.le
  apply F.kill_gen_of_le (hfr.step h.valid t) hfr hk.pos
  rw [Bank.actPow, ← F.splitMany_dker_mul h i hd ok, Bank.splitManyIso_fiber_hom]
  exact Hom.dmap_mono _ ((DCut.tensor_le_dcyl _ i).trans
    (dcyl_mono _ i (hk.le_dker_gen step)))

variable [EncodeAPI] [stage.GradeAPI] [PureAPI] [MulAPI]

private theorem priced [Correction] [PlainAPI] [LexLength] [C13.CenterLaw] : Priced (kit F) :=
  fun _ _ _ _ _ hs ht same hle _ hd =>
    (F.slopesGE_mono hs.good ht.toValid same hle (F.semi_center hs).slopesGE).le_fee hd


variable [ManyAPI] [OKAPI] [TestAPI]
variable {F} {R : ℝ} {c : Fin X.a → ℚ} {P : Fin X.a → ShaFiniteness.Algebraic X.E}

private theorem sample {N} (hr : 0 ≤ R) (hn : 0 < N)
    (hs : ∀ i, Found F R N i (c i) (P i)) :
    ∃ L : Sample (kit F) R c P, L.N = N := by
  have : Nonempty (Fin X.a) := ⟨⟨0,X.pos⟩⟩
  choose b hb hs using hs
  let m := fun i => (b i).m
  let s := fun i => (b i).shape
  let r := base X c m
  have h : Shape.Union s r :=
    ⟨fun _ => (slot_valid ..).line .., lines_apart X c m, rfl⟩
  let cuts : ∀ i, (F.obj (s i)).DCut := fun i => (b i).cut
  let e := F.splitManyIso h
  let B : (F.obj r).DCut := e.fiber.hom.dmap (DCut.tensor cuts)
  have hz : r.z = markers X := base_z ..
  obtain ⟨T,hT⟩ : ∃ T : Test (S X),
      ∀ d f t, T.Kill d f t ↔ (F.gen r B).Kill d f t := by
    rw [S, ← hz]
    exact ⟨_, fun _ _ _ => Iff.rfl⟩
  have good (i) : (F.obj (s i)).DGood (cuts i) := (hb i).good
  refine ⟨⟨N,hn,m, fun i => (hb i).lo, B, ?_, ?_, ?_, T, ?_, ?_⟩, rfl⟩
  · exact (e.dgood_dmap _).mpr (AC.Bundle.dgood_tensor good)
  · change 0 < len B
    rw [show len B = _ from e.fiber.len_dmap _, DCut.len_tensor]
    exact Finset.prod_pos fun i _ =>
      lt_of_le_of_ne' (DCut.len_nonneg _) (len_eq_zero.not.mpr (hb i).ne)
  · change (F.obj r).fee B ≤ _ * len B
    have rate : 2 * X.a * N * R = ∑ _i : Fin X.a, R * (2*N) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    dsimp only [B]
    rw [rate, e.fee_dmap, e.fiber.len_dmap]
    apply AC.Bundle.fee_tensor_le _ good
    intro i
    exact (hb i).fee.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (hb i).hi) hr)
      (DCut.len_nonneg _))
  · exact fun i k => (hT ..).mpr (kill_tensor F h cuts i (hs i k))
  · intro w d f t hw hf ht
    exact (hT ..).trans (F.kill_gen_iff hw (by rw [hz]; exact hf) ht)

variable [Correction] [PlainAPI] [LexLength] [C13.CenterLaw]
variable [SectionsAPI] [MarkAPI] [ToSAPI] [ToSSupAPI] [ToSDefinedAPI]
variable [Curve.CoordAPI] [Curve.PtAPI]

private theorem no_relation (hr : threshold X ≤ R)
    (hc : ∀ i, R ≤ |(c i : ℝ)|)
    (hs : ∃ᶠ N in atTop, ∀ i, Found F R N i (c i) (P i))
    {v : Fin X.a → ℤ} (h : ∑ i, v i • (P i : Pt) = 0) :
    v = 0 := by
  apply independence (priced F) hr hc _ h
  exact (hs.and_eventually (eventually_gt_atTop 0)).mono
    fun _ hn => sample ((threshold_pos X).le.trans hr) hn.2 hn.1

public theorem assembled : Independence where
  run X := ⟨threshold X, fun _ hr _ _ _ hc _ hs _ => no_relation hr hc hs⟩

end OAI.NumberTheory.BSD.C15.Independent
