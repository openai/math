module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Return
public import OAI.NumberTheory.Langlands.LMS.Disintegration.JointIntegrate
public import OAI.NumberTheory.Langlands.TestEmbedding
import OAI.NumberTheory.Langlands.TitsMap

/-!
Finite-test analogue of Encore.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open CategoryTheory.Langlands

open Arith Jensen Rack
variable {Ω : Type} {J : JensenTest Ω}

section

lemma joint_pull {C D : Ac} [Tensor C] [Rows C] [Tensor D] [Rows D] {T : LMS D}
    (F : RowFun C D) {g : Gens T Ω} (h : Joint J T g) :
    Joint J (T.pull F) (fun A => g (F.row A)) where
  bounded hx := h.bounded hx
  rank hx := h.rank hx
  test hx := h.test (by
    induction hx with
    | var h => exact .var h
    | const _ => exact .const _
    | act j _ ih => exact .act (F.rowIso j) ih
    | sum a _ _ ih ik => exact .act (F.sumIso a) (.sum (F.same a) ih ik)
    | mul _ _ ih ik => exact .act (F.mulIso _ _) (.mul ih ik)
    | shift k _ ih => exact .shift k ih)

variable [LMS.RevalueAPI.{0}] [LMS.CompletionTheory.{0}] [LMS.HaveSections.{0,0}]
  [EvalSampleKit.{0}]
  [hBF : ∀ (C : Ac.{0}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C], BFSingAPI C]
  [EvalSimplex]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C]
  {R : Arith} {v : R.Place}

theorem gig [PrimitiveWorks.{0,0}] [Finite Ω] (M : Mic v C)
    {t : Finset Ω} (hf : FiniteTest J t)
    {g : Gens v.system Ω}
    (h : ∀ e : v.Eval, Joint J e.system
      (fun A => (fun x z => v.sections.rep (x z) e) '' g A)) :
    Joint J (FB.system C) (printedGens M.emb g) := by
  let s : SampleArray C := fun e => e.sample
  let m e : Gens (s.system e) Ω := fun A =>
    printedGens (M.probe s e)
      (fun A => (fun x z => v.sections.rep (x z) (M.π e)) '' g A) ((s.rows e).row A)
  have hm e : Joint J (s.system e) (m e) := by
    unfold m
    apply joint_pull (s.rows e)
    refine Joint.of_embedding (M.probe s e) (h _) hf (FB.convolution _) ?_
    rintro _ _ ⟨hx⟩
    exact ⟨_, _, hx, .refl _, fun _ => by rw [LMS.act_refl]⟩
  apply s.sections.integrate_joint hm
  rintro _ _ ⟨hx⟩
  exact ⟨_, fun _ => printedGens.put ⟨_,hx,rfl⟩, fun _ => M.rel ..⟩

end

namespace Play

open Geometry.Langlands

open scoped Ac
open LForm BLine Jensen Rack

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [LengthComplete C]
  {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LocalCore D]
    [SemTensor D] [TailTensor D] [LengthComplete D]
  [GenericKit.{0}]
  [LMS.CompletionTheory.{0}] [FBComplement D]
  {P Q R : FG C} {L N : LForm P} {M : LForm Q}

@[expose] section

variable (p : Play C D) (J : JensenTest Ω) (g : Gens (FB.system D) Ω)

def Signal (i : Side) (x : Ω → Cell L) :=
  CellSigned J g i (fun z => p.echo (x z))

def Tab (x : Ω → Cell L) (d : ℝ) :=
  CellPaid J g (fun z => p.echo (x z)) d

def OnStage (x : Ω → Cell L) := ∀ i : Side, p.Signal J g i x

end

variable {p : Play C D} {g : Gens (FB.system D) Ω} {i : Side}
  {x x' : Ω → Cell L} {y : Ω → Cell M} {d d' : ℝ}

namespace Signal

lemma sum (hx : p.Signal J g i x) (hy : p.Signal J g i y) :
    p.Signal J g i (fun z => Cell.sum (x z) (y z)) := by
  unfold Signal at *
  simp only [echo_sum]
  exact ((hx.sum hy).reframe _).rebase _

lemma tensor (hx : p.Signal J g i x) (hy : p.Signal J g i y) :
    p.Signal J g i (fun z => Cell.tensor (x z) (y z)) := by
  unfold Signal at *
  simp only [echo_tensor]
  exact ((hx.tensor hy).reframe _).rebase _

lemma reframe (hx : p.Signal J g i x) (e : IsoA P Q) :
    p.Signal J g i (fun z => Cell.reframe e (x z)) := by
  unfold Signal at *
  simp only [echo_reframe]
  exact (hx.reframe _).rebase _

lemma rebase (hx : p.Signal J g i x) (e : EBT.Same (Finish.mk L) (Finish.mk N)) :
    p.Signal J g i (fun z => EBT.Cell.rebase e (x z)) := by
  unfold Signal at *
  simp only [echo_rebase]
  exact hx.rebase _

lemma project (hx : p.Signal J g .pos x) {f : Mor P Q} (h : f.Epic) :
    p.Signal J g .pos (fun z => Cell.project h (x z)) := by
  unfold Signal at *
  simp only [echo_project]
  exact (hx.project _).rebase _

lemma sup (hx : p.Signal J g .pos x) (hw : p.Signal J g .pos x') :
    p.Signal J g .pos (fun z => x z ⊔ x' z) := by
  unfold Signal at *
  simp only [echo_sup]
  exact hx.sup hw

lemma inf (hx : p.Signal J g .neg x) (hw : p.Signal J g .neg x') :
    p.Signal J g .neg (fun z => x z ⊓ x' z) := by
  unfold Signal at *
  simp only [echo_inf]
  exact hx.inf hw

lemma shift (hx : p.Signal J g i x) {f} (hf : f ∈ J.h) :
    p.Signal J g i (fun z => shift (x z) (f z)) := by
  unfold Signal at *
  simp only [echo_shift]
  exact hx.shift hf

lemma restrict (hx : p.Signal J g .neg x) {f : Mor Q P} (h : f.Monic) :
    p.Signal J g .neg (fun z => Cell.restrict h (x z)) := by
  unfold Signal at *
  simp only [echo_restrict]
  exact (hx.restrict _).rebase _

end Signal

namespace Tab

lemma sum (hx : p.Tab J g x d) (hy : p.Tab J g y d') :
    p.Tab J g (fun z => Cell.sum (x z) (y z)) (d + d') := by
  unfold Tab at *
  simp only [echo_sum]
  exact ((hx.sum hy).reframe _).rebase _

lemma reframe (hx : p.Tab J g x d) (e : IsoA P Q) :
    p.Tab J g (fun z => Cell.reframe e (x z)) d := by
  unfold Tab at *
  simp only [echo_reframe]
  exact (hx.reframe _).rebase _

lemma rebase (hx : p.Tab J g x d) (e : EBT.Same (Finish.mk L) (Finish.mk N)) :
    p.Tab J g (fun z => EBT.Cell.rebase e (x z)) d := by
  unfold Tab at *
  simp only [echo_rebase]
  exact hx.rebase _

lemma project (hx : p.Tab J g x d) {f : Mor P Q} (h : f.Epic) :
    p.Tab J g (fun z => Cell.project h (x z)) d := by
  unfold Tab at *
  simp only [echo_project]
  exact (hx.project _).rebase _

lemma sup (hx : p.Tab J g x d) (hw : p.Tab J g x' d') :
    p.Tab J g (fun z => x z ⊔ x' z) (d + d') := by
  unfold Tab at *
  simp only [echo_sup]
  exact hx.sup hw

lemma inf (hx : p.Tab J g x d) (hw : p.Tab J g x' d') :
    p.Tab J g (fun z => x z ⊓ x' z)
      (d + d' + (J.source (fun z => rk (x z ⊔ x' z)) - rk (x J.center ⊔ x' J.center))) := by
  unfold Tab at *
  simp only [echo_inf]
  simpa only [← echo_sup, rk_echo] using hx.inf hw

lemma shift (hx : p.Tab J g x d) {f} (hf : f ∈ J.h) :
    p.Tab J g (fun z => shift (x z) (f z)) d := by
  unfold Tab at *
  simp only [echo_shift]
  exact hx.shift hf

end Tab

lemma Tab.restrict (hx : p.Tab J g x d) {f : Mor Q P} {k : Mor P R} (s : ShortExactA f k) :
    p.Tab J g (fun z => Cell.restrict s.monic (x z))
      (d + (J.source (fun z => rk (Cell.project s.epic (x z))) -
        rk (Cell.project s.epic (x J.center)))) := by
  unfold Tab at *
  have E (a : Cell L) : rk (Cell.project s.epic a) =
      rk (Cell.project (p.exact_fg s).epic (p.echo a)) := by
    rw [← p.rk_echo, echo_project]
    exact rk_back _ (p.good.form_project p.scale L s.epic)
  simp only [echo_restrict, E]
  exact (hx.restrict (p.exact_fg s)).rebase _

lemma Signal.paid (hx : p.Signal J g .pos x) : p.Tab J g x 0 :=
  CellSigned.paid hx

lemma OnStage.const (a : Cell L) : p.OnStage J g (fun _ => a) :=
  fun _ => CellSigned.const _

lemma Signal.limit [Finite Ω]
    (h : ∀ ε > 0, ∃ w, p.Signal J g i w ∧ ∀ z, rdist (x z) (w z) ≤ ε) :
    p.Signal J g i x := by
  apply cellSigned_of_approx (.of_finite _)
  intro ε he
  obtain ⟨w,k,d⟩ := h _ (half_pos he)
  have gap₁ z : gap (p.echo (x z)) (p.echo (w z)) ≤ ε/2 :=
    (p.gap_echo ..).trans_le ((gap_le_rdist ..).trans (d z))
  have gap₂ z : gap (p.echo (w z)) (p.echo (x z)) ≤ ε/2 :=
    (p.gap_echo ..).trans_le ((gap_le_rdist ..).trans ((rdist_comm ..).trans_le (d z)))
  refine ⟨_,k,(add_le_add ?_ (Mean.le_const _ (.of_finite _) ?_)).trans (add_halves ε).le⟩
  · cases i
    · exact gap₁ _
    · exact gap₂ _
  · cases i
    · exact gap₂
    · exact gap₁

variable [NatTransferWorks.{0,0}]

lemma Signal.rank_le (hx : p.Signal J g .pos x) (h : Joint J (FB.system D) g) :
    rk (x J.center) ≤ J.source (fun z => rk (x z)) := by
  simpa only [rk_echo] using CellSigned.rank_le hx h

lemma Signal.le_rank (hx : p.Signal J g .neg x) (h : Joint J (FB.system D) g) :
    J.source (fun z => rk (x z)) ≤ rk (x J.center) := by
  simpa only [rk_echo] using CellSigned.le_rank hx h

lemma Signal.gap (hx : p.Signal J g .pos x) (hx' : p.Signal J g .neg x')
    (h : Joint J (FB.system D) g) :
    gap (x J.center) (x' J.center) ≤ J.source (fun z => gap (x z) (x' z)) := by
  simpa only [gap_echo] using CellSigned.gap hx hx' h

lemma Signal.order (hx : p.Signal J g .pos x) (hx' : p.Signal J g .neg x')
    (h : Joint J (FB.system D) g) {t : Finset Ω} (hf : FiniteTest J t)
    (ht : ∀ z ∈ t, x z ≤ x' z) :
    x J.center ≤ x' J.center := by
  apply gap_nonpos.mp
  refine (hx.gap hx' h).trans ?_
  rw [hf.mean _ (fun _ => 0) (fun i hi => gap_eq_zero.mpr (ht i hi)), Mean.const]

lemma Tab.rank (hx : p.Tab J g x d) (h : Joint J (FB.system D) g) :
    rk (x J.center) ≤ J.source (fun z => rk (x z)) + d := by
  simpa only [rk_echo] using CellPaid.rank hx h

lemma Signal.onStage (hx : p.Signal J g i x)
    (hr : J.source (fun z => rk (x z)) = rk (x J.center)) :
    p.OnStage J g x :=
  CellSigned.mark hx (by simpa only [rk_echo])

lemma OnStage.restrict (hx : p.OnStage J g x) (h : Joint J (FB.system D) g)
    {j : Mor Q P} {q : Mor P R} (s : ShortExactA j q)
    (proj : ∀ z, Cell.project s.epic (x z) = 0) :
    p.OnStage J g (fun z => Cell.restrict s.monic (x z)) := by
  apply ((hx .neg).restrict s.monic).onStage
  simpa only [Cell.rk_restrict_project s (x _), proj, EBT.Cell.rk_zero, add_zero]
    using le_antisymm ((hx .neg).le_rank h) ((hx .pos).rank_le h)

omit [NatTransferWorks] in
lemma OnStage.gen {A : Row (FB C)} {u : Ω → FB.system C A}
    (hu : (fun z => p.emb (u z)) ∈ g (p.rows.row A)) :
    p.OnStage J g (fun z => A.asCell (u z)) := by
  intro i
  unfold Signal
  simp only [echo_asCell]
  exact ((Mark.asCell (show Mark J _ _ _ from le_marked _ hu)) i).rebase _

variable [BT.AptAPI.{0}]

lemma OnStage.interp [TransferAPI.{0,0}] (hx : p.OnStage J g x) (hx' : p.OnStage J g x')
    {t} (ht : t ∈ J.h) (ht01 : ∀ z, t z ∈ Set.Icc 0 1)
    (hd : J.source (fun z => dist (x z) (x' z) ^ 2) = dist (x J.center) (x' J.center) ^ 2) :
    p.OnStage J g (fun z => interp (x z) (x' z) (t z)) := by
  unfold OnStage Signal
  simp only [echo_interp]
  exact CellMark.interp hx hx' ht ht01 (by simpa only [p.isometry_echo.dist_eq])

lemma OnStage.ray_const [MarkGeoAPI.{0,0}] (hx : p.OnStage J g x) (ξ : Tits (Cell L)) (o : Cell L)
    (h : J.source (fun z => ξ.busemann o (x z)) = ξ.busemann o (x J.center)) (t : ℝ) :
    p.OnStage J g (fun z => ξ.ray (x z) t) := by
  have := BT.cat (Cell L)
  have := BT.cat (Cell (p.form L))
  unfold OnStage Signal
  simp only [← titsMap_ray p.isometry_echo]
  exact CellMark.ray_const hx _ (p.echo o) (by simpa only [titsMap_busemann p.isometry_echo]) t

end Play

variable [LMS.RevalueAPI.{0}] [LMS.CompletionTheory.{0}] [LMS.HaveSections.{0,0}]
  [EvalSampleKit.{0}] [GenericKit.{0}]
  [hBF : ∀ (C : Ac.{0}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C], BFSingAPI C]
  [EvalSimplex] [Serre.Available.{0}] [LocalLimitsKit.{0,0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [LengthComplete C]
  {R : Arith} {v : R.Place}

theorem with_stage [PrimitiveWorks.{0,0}] [Finite Ω] (m : Mic v C)
    (s : Stocked C) {t : Finset Ω} (hf : FiniteTest J t)
    {a : Gens v.system Ω}
    (h : ∀ e : v.Eval, Joint J e.system
      (fun A => (fun x z => v.sections.rep (x z) e) '' a A))
    {P : Prop}
    (k : ∀ {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LocalCore D]
        [SemTensor D] [TailTensor D] [LengthComplete D] [FBComplement D]
        (p : Play C D) {g}, Joint J (FB.system D) g →
        (∀ {A x}, x ∈ a A →
          p.OnStage J g (fun z => (m.rows.row A).asCell (m.emb (x z)))) → P) :
    P := by
  apply with_slot s
  intros D _ _ _ _ _ _ _ _ p
  exact k p (gig (hBF := hBF) (m.play p) hf h)
    (fun hx => Play.OnStage.gen (printedGens.put hx))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
