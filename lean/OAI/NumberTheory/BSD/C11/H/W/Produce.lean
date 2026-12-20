module

public import OAI.NumberTheory.BSD.C11.A.Center.Ready
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Static
import OAI.NumberTheory.BSD.C11.A.Slate.Surface
import OAI.NumberTheory.BSD.C11.H.Ultra.Spect
import OAI.NumberTheory.BSD.C11.H.Spect.Grade
import OAI.NumberTheory.BSD.C11.Script.GradeAPI
import OAI.NumberTheory.BSD.C11.GradeColumn.Sheet
import OAI.NumberTheory.BSD.C05.Energy.Limit.EnergyTransfer
import OAI.NumberTheory.BSD.Prob.Energy.Neutral

/-!
# Limits of scripts with Fit and with vanishing energy
-/

set_option autoImplicit false

public section
namespace OAI.NumberTheory.BSD

open HeckeWeil.AR Filter Topology Paints ShaFiniteness ShaFiniteness.Stage
open scoped Matrix.Norms.Frobenius

variable {I : Type} {U : Ultrafilter I} {β : Set.Ioc (0:ℝ) 1} {ι : Type}

namespace C11.Script

variable {C : I → Stage} {B : Stage}
  [∀ i, (C i).Full] [B.Full] [∀ i, (C i).Tensor] [B.Tensor]
  {tr : Transport C B} [tr.Exact] [tr.Monoidal]
  {Y : ∀ i, (C i).Obj} {y : B.Obj}
  {l : tr.Link Y y} {hu : tr.Ultra U}
  {S : ∀ i, Script (Y i) ι} {T : Script y ι}

/-- Existence of script limit from stage covariance
and bounds + EI on every sheet of every word. -/
lemma exists_limit_fit [LimitAPI] [Word.Coherence] [UFree U]
    (hc : ∀ i, (S i).Covariant)
    (hfit : ∀ (w : AirWord Y y ι) (p : Page w.hiObj w.loObj),
      ∃ e, MatrixDegree.Fit (P := qPaint w.axis β) U
        (fun i => (((S i).col (w.hi i)).d (p.hi i)).real β) e) :
    ∃ T, IsLimit l hu S T β := by
  apply exists_limit hc
  intro w p
  obtain ⟨_, h⟩ := hfit w p
  exact ⟨_, (h.isLimit _).qrelax⟩

lemma IsLimit.zero_top (h : IsLimit l hu S T β)
    (hz : ∀ i w s, (((S i).col w).d s).d ⊤ = 0)
    (w : Word y ι) (s : Sheet w.obj) :
    ((T.col w).d s).d ⊤ = 0 := by
  let W := w.air Y
  apply tendsto_nhds_unique (h W (s.page W.hiObj)).rec_top.d
  exact tendsto_const_nhds.congr fun i => (hz i (W.hi i) ((s.page W.hiObj).hi i)).symm

/-- If all sheets have bounds + asymptotic zero-Euler inequality and
vanishing test energies, each resulting limit is pale. -/
lemma IsLimit.pale [B.TensorVol] [LimitAPI]
    (h : IsLimit l hu S T β)
    (hv : ∀ i, (Y i).vol = 1)
    (hfit : ∀ (w : AirWord Y y ι) (p : Page w.hiObj w.loObj),
      MatrixDegree.Fit (P := qPaint w.axis β) U
        (fun i => (((S i).col (w.hi i)).d (p.hi i)).real β) 0)
    (he : ∀ (w : AirWord Y y ι) (p : Page w.hiObj w.loObj)
      (X : (qPaint w.axis β).Swatch), 0 ≤ X →
      Tendsto (fun i => (((((S i).col (w.hi i)).d (p.hi i)).real β).view X).energy) U (𝓝 0)) :
    T.Pale β := by
  have key (w : AirWord Y y ι) (p : Page w.hiObj w.loObj) :
      ((T.col w.lo).d p.lo).Neutral ∧ (((T.col w.lo).d p.lo).real β).EI 0 := by
    let e := ((T.col w.lo).d p.lo).real β
    have lim := (h w p).real
    have hz (X : (qPaint w.axis β).Swatch) (hx : 0 ≤ X) :
        (e.view X).Neutral :=
      (lim.finite_view hx).neutral_iff.mpr (lim.energy_zero hx (he w p _ hx))
    constructor
    · rw [QDegree.neutral_iff_scalar]
      intro A ha
      rw [← QDegree.view_real_rinse _ β ha]
      exact hz _ (QHerm.rinse_nonneg β ha)
    · exact lim.ei (hfit w p) (fun _ hx => lim.keeps_of_zero hx (he w p _ hx))
  intro w
  let W := w.air Y
  refine { neutral := fun s => (key W (s.page W.hiObj)).1
           closed := h.closed w
           ei := fun s => (key W (s.page W.hiObj)).2
           vol := ?_ }
  apply w.obj_vol_one
  exact tendsto_nhds_unique (hu.tendsto_vol l) (by simp [hv])

end C11.Script
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness ShaFiniteness.Stage Paints

variable {β : Set.Ioc (0:ℝ) 1} {a : ℝ}

/-- The unshifted grading keeps top degrees zero. -/
private lemma zero_of_grading {C : Stage} [C.Tensor] [C.Full] [C.TensorFlat] [C.TensorVol]
    {ℓ : Type} {P : Pick C ℓ} (h : P.Good β) {b : Book P.mural}
    {T : Script P.Y (Fin 2)} (hg : P.initial.Grading T b 0)
    (w : Word P.Y (Fin 2)) (s : Sheet w.obj) : ((T.col w).d s).d ⊤ = 0 := by
  let u := w.onLeft P.X
  let t := Sheet.copies u.left.obj s.idx
  apply QHerm.ext_eval
  intro x
  have h' := (hg.col_zero u).probe x
  have e := (h'.sheet t s (.refl _)).d_top
  simpa only [QColumn.d_probe, QDegree.d_probe, Pi.zero_apply, QHerm.eval_zero, zero_mul,
    Finset.sum_const_zero, sub_zero, h.initial_zero u.left t] using e

namespace RawW

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
  [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol] {R : RawW C}
variable {B : Stage} [B.Tensor] [B.Full] [B.TensorFlat] [B.TensorVol]
  {tr : Transport C B} [tr.Exact] [tr.Monoidal]

variable [Word.Coherence]

/-- Stage gradings. Here the choice of book is shared already. -/
private lemma grades (h : R.Good a β) : ∃ g : R.Grades, g.Good := by
  let b (n : ℕ) := (Book.nonempty (R.P n).mural).some
  have mk (n : ℕ) (q : (R.P n).L → QHerm (Fin 2)) :
      ∃ T, (R.P n).initial.Grading T (b n) q :=
    (h.stage n).initial_warps.exists_grading _ (h.stage n).initial_flat q
  choose r hr using fun n => mk n 0
  choose c hc using fun n => mk n (R.P n).shift
  exact ⟨⟨b, r, c⟩, hr, hc,
    fun n => (hr n).warps (h.stage n).initial_warps,
    fun n => (hc n).warps (h.stage n).initial_warps,
    fun n => zero_of_grading (h.stage n) (hr n)⟩

variable [LimitAPI] [ReadyAPI] [DraftAPI]

/-- Take both limits, on one carrier. -/
private lemma make (hu : tr.Ultra wFilter) (h : R.Good a β) :
    ∃ p : R.Print tr, p.Limit hu a β := by
  obtain ⟨g, hg⟩ := grades h
  have hv (n : ℕ) := (h.stage n).vol_Y
  have ha : tr.adm (fun n => (R.P n).Y) :=
    hu.adm ⟨1, .of_forall fun n => by rw [hv, Pi.one_apply, one_mul]⟩
  let l := tr.root ha
  have vr (n : ℕ) := (hg.raw_warps n).toCovariant
  have vc (n : ℕ) := (hg.ctr_warps n).toCovariant
  obtain ⟨r, hr⟩ : ∃ r, Script.IsLimit l hu g.raw r β :=
    Script.exists_limit_fit vr ((h.ready g hg).raw_fit)
  obtain ⟨c, hc⟩ : ∃ c, Script.IsLimit l hu g.ctr c β :=
    Script.exists_limit_fit vc (fun w p => ⟨0, (h.ready g hg).ctr_fit w p⟩)
  refine ⟨⟨g, _, l, r, c⟩, h, hg, hr, hc, hr.covariant vr, hc.covariant vc,
    hr.zero_top hg.raw_zero, hc.pale hv ((h.ready g hg).ctr_fit) ((h.ready g hg).ctr_energy),
    hc.prewarp hg.ctr_warps, fun hs => hc.spect hg.ctr_warps ?_,
    fun hl hk => hr.scalars hl (fun n => (hg.raw n).scalars (hk n)),
    fun hl hk => hc.scalars hl (fun n => (hg.ctr n).scalars (hk n))⟩
  intro n
  exact (hg.ctr n).spect (h.stage n).initial_warps (hs n)
    (fun w s x => by
      rw [Pick.initial, Script.rebase_col, QColumn.d_rebase, QDegree.probe_rebase]
      exact (h.stage n).blue.regularUSC _ _ _)

theorem produce : Produce :=
  ⟨fun hu => fun h => make hu h⟩

end RawW
end OAI.NumberTheory.BSD.C11
