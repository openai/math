module

public import OAI.NumberTheory.BSD.C11.C.Gauge.API
public import OAI.NumberTheory.BSD.C11.C.Lift.Matched
public import OAI.NumberTheory.BSD.C11.C.Lift.Interface
public import OAI.NumberTheory.BSD.C11.C.Axis.API
import OAI.NumberTheory.BSD.C11.C.Lift.Ink
import OAI.NumberTheory.BSD.C11.C.Lift.GaugeWalk
import OAI.NumberTheory.BSD.C11.C.Lift.Trivial
import OAI.NumberTheory.BSD.C11.C.GrLim.Cone
import OAI.NumberTheory.BSD.C11.C.Lift.TagPassage
import OAI.NumberTheory.BSD.C11.C.Lift.WinShift

/-!
# Matched lift via transverse recovery
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Filter
open scoped Matrix

namespace OAI.NumberTheory.BSD.C11
open AuxGeom
open scoped AuxFast

section
variable {J : Type} [Fintype J] {C : Stage} [C.Full] {W : C.Obj}
    {G : Gauge W (J × Fin 2)} {D : QColumn (J × Fin 2) W}

lemma primitive (i : J) {w : Fin 2 → ℤ} (hw : Prim w) :
    ∃ u, (oneRow i w) ⬝ᵥ u = 1 := by
  classical
  obtain ⟨a,b,h⟩ := hw
  refine ⟨fun jk => ![a,b] jk.2, ?_⟩
  simp [dotProduct, Fintype.sum_prod_type, oneRow_apply, Fin.sum_univ_two,
    mul_comm _ a, mul_comm _ b, h]

variable (hr : ∀ t i w, Prim w → ∀ z, zᴴ * QCol.ofInt (oneRow i w) = 0 →
  Axis.Recovered G t (oneRow i w) (D.probe z).intRing)
include hr

lemma lift_recovered [TransverseLift] [Nonempty J] :
    ∃ A, TransverseRep D.win A ∧ G.QFramed A D.port D.win := by
  let b := D.port.transport (G.gauge 0)
  have hi z : (D.win.probe z).Isom b.expr D.port.expr (G.gauge 0) := by
    rw [D.probe_win]
    exact Chart.isom_transport ..
  have hl : LiftsAt D.win G.F (taut 0) b := by
    refine ⟨fun i w hw => (hr 0 i w hw 0 (by simp)).unit, ?_⟩
    intro i w hw m s hs z hz
    have hc := (D.integral_port_probe z).mpr ((hr 0 i w hw z hz).ratio (primitive i hw) m hs)
    rw [← RingEquiv.symm_apply_apply (G.gauge 0).conj
      (G.F.ratio s _ (taut 0).vb)]
    exact (hi z).symm_hom.comp (hc.comp (hi z).hom)
  obtain ⟨A,ha,he⟩ := TransverseLift.lift D.chart G.F (taut 0) b hl
  refine ⟨A,ha,Gauge.qFramed_of_span ha ?_ (he.symm ▸ hi)⟩
  intro t i w hw z hz r
  obtain ⟨f,g,e,hf,hg,h1,h2,eq⟩ := (hr t i w hw z hz).step r
  exact ⟨f,g,e,hf,hg,⟨(D.integral_port_probe z).mpr h1,(D.integral_port_probe z).mpr h2⟩,eq⟩

end

namespace Gauge.Ink
variable {ι ℓ : Type} [Fintype ι] {C : Stage} [C.Full] {W : C.Obj}
  {C₀ : ℕ → Stage} {W₀ : ∀ n, (C₀ n).Obj}
  {α : Type} [MeasurableSpace α]

variable {G : Gauge W ι} {g : GrLim W₀ W} {G₀ : ∀ n, Gauge (W₀ n) ι}
    {O : Offset ι ℓ} {e : ℓ → W.End} {D E : QColumn ι W} {x : Label W.Cut α}
    {f : α → QHerm ι} {r : (ι → ℤ) → α → ℝ} {s : ℓ → Set α}
    (h : G.Ink g G₀ O e D E x f r s)
    {w : ι → ℤ} {z : QCol ι}

include h

lemma recovered [GaugeAPI] [AG.Curve.CubeAPI] [Axis.Recovery] [Finite ℓ]
    {k : C.Scalars Kalg} (hg : G.Good k) (hs : D.Scalars k)
    (hw : G.Matches g G₀ O e w) (hm : G.HighMDS w)
    (hv : Vanishes x f (r w) z) (t) :
    Axis.Recovered G t w (D.probe z).intRing := by
  refine Axis.Recovery.recover hg (hs.probe z) ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℤ)).eventually
    (hm.and (h.reassemble hw hv hm))] with n hn
  have hd : Deg (n • θ .id) n := by simpa using (DegWith.standard (n : ℤ) (U := M.pt.range))
  have hmd := hn.1 t _ hd
  exact ⟨hmd.axis_mds,hmd.coeffsIn (h.neutral.probe z) (hn.2 t _ hd)⟩

end Gauge.Ink

section

variable {J : Type} [Fintype J]

private def tint (w : J × Fin 2 → ℤ) (t : J → Tag) : ℝ :=
  ∑ j, (t j).T.quad (fun i => (w (j,i) : ℝ))

private lemma measurable_tint (w : J × Fin 2 → ℤ) : Measurable (tint w) :=
  (continuous_finsetSum _ fun j _ =>
    Herm.continuous_quad (continuous_snd.comp (continuous_apply j)) continuous_const).measurable

open scoped Matrix.Norms.Frobenius in
private lemma transverse_block (j : J) (w : Fin 2 → ℤ) (z : QCol (J × Fin 2))
    (hz : zᴴ * QCol.ofInt (oneRow j w) = 0) :
    (QHerm.ofReal (Herm.outer (fun i => (w i : ℝ)))).eval (z.submatrix (j, ·) id) = 0 := by
  classical
  have h : (z.submatrix (j, ·) id)ᴴ * QCol.ofReal (fun i => (w i : ℝ)) = 0 := by
    rw [← hz]
    ext i k : 1
    simp [Matrix.mul_apply, Fintype.sum_prod_type, QCol.ofReal_apply, QCol.ofInt_apply,
      oneRow_apply]
    norm_cast
  have h' := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at h'
  rw [QHerm.ofReal_outer, QHerm.eval_rankOne, h']
  simp

omit [Fintype J] in
private lemma one_rows (j : J) (w : Fin 2 → ℤ) :
    atRow (oneRow j w) j = w ∧ ∀ i, i ≠ j → atRow (oneRow j w) i = 0 := by
  classical
  constructor
  · ext; simp [atRow,oneRow_apply]
  · intro i hi; ext; simp [atRow,oneRow_apply,hi]

private lemma transverse_one (j : J) (w : Fin 2 → ℤ) (z : QCol (J × Fin 2))
    (hz : zᴴ * QCol.ofInt (oneRow j w) = 0) (i : J) :
    zᴴ * QCol.ofInt (oneRow i (atRow (oneRow j w) i)) = 0 := by
  classical
  by_cases hi : i = j
  · rwa [hi,(one_rows ..).1]
  · rw [(one_rows ..).2 i hi, show QCol.ofInt (oneRow i 0) = 0 by
      ext ⟨a,b⟩ k : 1
      simp [QCol.ofInt_apply,oneRow_apply], Matrix.mul_zero]

end

namespace RawW.Print.Limit

variable
    {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
    [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]
    {B : Stage} [B.Tensor] [B.Full] [B.TensorFlat] [B.TensorVol]
    {R : RawW C} {tr : Transport C B} [tr.Exact] [tr.Monoidal]
    {p : R.Print tr} {hu : tr.Ultra wFilter} {a : ℝ} {β : Set.Ioc (0:ℝ) 1}
    {k₀ : ∀ n, (C n).KLin Kalg} {k : B.KLin Kalg} {garden : R.Garden}
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {G : Gauge (tensor fun _ : J => p.Y) (J × Fin 2)}
    (hp : p.Limit hu a β)
    (hg : garden.Good k₀)
    (hi : p.Interpolates k₀ k garden G)

local notation "D" => p.ctr.col (Word.of _ _ J)
local notation "E" => p.raw.col (Word.of _ _ J)
local notation "O" => Offset.power (Offset.letter R.T) J
local notation "g" => p.grLimWord J
local notation "x" => p.tagWord J

include hp

omit [Nonempty J] in
lemma vanishes (w : J × Fin 2 → ℤ) (z : QCol (J × Fin 2))
    (hz : ∀ i, zᴴ * QCol.ofInt (oneRow i (atRow w i)) = 0) :
    Gauge.Ink.Vanishes x (Tag.charge J) (tint w) z := by
  intro c
  unfold tint
  rw [hp.isTag.integral_charge J c (fun j i => (w (j,i) : ℝ)), QHerm.eval_smul,
    Tag.eval_blocks, Finset.sum_eq_zero, mul_zero]
  intro j _
  exact transverse_block j (atRow w j) z (hz j)

variable [GaugeAPI]

include hg hi

lemma ink : G.Ink g (garden.word J) O (tensorProj J p.color) D E x
    (Tag.charge J) tint (fun l => {b : J → Tag | ∀ i, (b i).T = R.TR (l i)}) where
  exact := hi.good.exact
  diag := hi.diag
  acts := hi.acts
  valid := hi.valid
  neutral := (hp.pale _).neutral
  shift := hp.uncenters J
  cone t w H d A hH hd hA := by
    apply hp.grLimWord_cone (a₀ := fun n => (garden.word J n).code t w H A)
    intro n
    obtain ⟨_,ht⟩ := (hg.word_badge J n).qTrivial
    have hz := (hp.good.stage n).initial_zero (.of _ _ J) (.one _)
    exact ⟨(QDegree.extd_ne_bot _).mp
        ((ht.extd_code hz hH.deg' hd hA t w).symm ▸ WithBot.coe_ne_bot),
      (ht.d_code hz hH.deg' hd hA t w).ge⟩
  meas _ := by
    rw [Set.ofPred_forall]
    exact .iInter fun i => (measurable_snd.comp (measurable_pi_apply i)) (measurableSet_singleton _)
  proj := hp.isTag.color_proj_word J
  meas_r := measurable_tint
  slope l w b hb := by
    simp only [Set.mem_ofPred_eq] at hb
    simp [Offset.power,Offset.letter,tint,hb,atRow,Herm.quad_eq,dotProduct,Matrix.mulVec]

variable [AG.Curve.CubeAPI]

lemma matched_highZero {A} (hf : G.QFramed A (D).port (D).win) :
    (g).HighZero (garden.word J) O E := by
  intro w hw
  have hx := (hp.uncenters J).acts hf
  exact ((hp.ink hg hi).high_zero (hi.matches_dir w hw) hx).mono
    (fun _ hd pos t H hH S hS z hz => hd pos t H hH S hS z (hp.vanishes w z hz))

lemma matched_recovered [Axis.Recovery]
    (hk : tr.Linear (fun n => (k₀ n).toScalars) k.toScalars)
    (t) (i : J) (w) (hw : Prim w) (z : QCol (J × Fin 2))
    (hz : zᴴ * QCol.ofInt (oneRow i w) = 0) :
    Axis.Recovered G t (oneRow i w) ((D).probe z).intRing := by
  obtain ⟨he,hz'⟩ := one_rows i w
  have hm := hi.high (oneRow i w) i (by rwa [he]) hz'
  refine (hp.ink hg hi).recovered hi.good (hp.ctr_scalars hk hg.scalars _)
    (hi.matches_dir _ ?_) hm (hp.vanishes _ z (transverse_one i w z hz)) t
  intro j
  by_cases h : j = i
  · left; rwa [h,he]
  · exact .inr (hz' j h)

end RawW.Print.Limit

public lemma matchedLift [GaugeAPI] [AG.Curve.CubeAPI] [Axis.Recovery] [TransverseLift] :
    RawW.Print.MatchedLift where
  lift hp hg hk hi := lift_recovered (hp.matched_recovered hg hi hk)
  highZero hp hg hi hf := hp.matched_highZero hg hi hf

end OAI.NumberTheory.BSD.C11
