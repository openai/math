module

public import OAI.NumberTheory.BSD.C11.C.Lift.TagAPI
public import OAI.NumberTheory.BSD.C11.C.Lift.QShift
public import OAI.NumberTheory.BSD.C11.H.W.Limit
import OAI.NumberTheory.BSD.C11.Tag.Passage
import OAI.NumberTheory.BSD.C11.C.Lift.ShiftLim
import OAI.NumberTheory.BSD.C11.C.Lift.BookShift
import OAI.NumberTheory.BSD.C08.Slot.TransferLabel
import OAI.NumberTheory.BSD.C08.Slot.TransferOps
import OAI.NumberTheory.BSD.C06.Split.TransportAction
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.Prob.Label.Stage
import OAI.NumberTheory.BSD.Prob.Label.Ultra
import OAI.NumberTheory.BSD.Prob.Label.UltraRank
import OAI.NumberTheory.BSD.Prob.Label.UltraMass
import OAI.NumberTheory.BSD.Prob.Label.UltraExist
import OAI.NumberTheory.BSD.Prob.Label.UltraJoint

/-!
# Tag passage and uncentering

The letter tag has uniform fourth moment bound; thus also the word tag
and the induced labels on sheets. Along recovered cuts the restricted
mass measures converge weakly. Thus also integrals of the charge
(linear growth); hence the uncentering formula persists in relaxation.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C11.FourthBound

variable {ι X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]

lemma compact_tail [ProperSpace X] {μ : ι → Measure X} [∀ i, IsFiniteMeasure (μ i)]
    (h : FourthBound μ) {ε : ℝ} (he : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ ∀ i, (μ i).real Kᶜ < ε := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨r,hr,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_pow_atTop (show 4 ≠ 0 by decide)).eventually (eventually_gt_atTop (C / ε)))).exists
  refine ⟨Metric.closedBall 0 r, isCompact_closedBall _ _, fun i => ?_⟩
  refine lt_of_le_of_lt (measureReal_mono (s₂ := {x | r^4 ≤ ‖x‖^4}) (fun x hx => ?_)) ?_
  · exact pow_le_pow_left₀ hr.le (le_of_not_ge (by simpa using hx)) _
  · apply lt_of_mul_lt_mul_left _ (pow_nonneg hr.le 4)
    exact (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ (fun x => pow_nonneg (norm_nonneg x) _)) (hC i).1 _
        |>.trans (hC i).2).trans_lt ((div_lt_iff₀ he).mp h)

lemma tight [ProperSpace X] [OpensMeasurableSpace X] {U : Ultrafilter ι}
    {L : ι → Type*} {K : Type*} [∀ i, RankLat (L i)] [RankLat K]
    {cut : (∀ i, L i) → K} {x : ∀ i, Label (L i) X}
    (h : FourthBound (fun i => (x i).mass)) (hc : CutLimit U 1 cut) :
    Label.Tight cut x := by
  refine hc.tight_of_compact (fun ε he => ?_)
  obtain ⟨S,hS,hm⟩ := h.compact_tail he
  exact ⟨S,hS,Eventually.of_forall fun i => by simpa using (hm i).le⟩

lemma tendsto_clm
    [NormedSpace ℝ X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {l : Filter ι} [l.NeBot] {μ : ι → FiniteMeasure X} {ν : FiniteMeasure X}
    (h : FourthBound (fun i => (μ i : Measure X)))
    (hw : Tendsto μ l (𝓝 ν)) (f : X →L[ℝ] Y) :
    Tendsto (fun i => ∫ x, f x ∂(μ i : Measure X)) l (𝓝 (∫ x, f x ∂(ν : Measure X))) := by
  have hv : Integrable f (ν : Measure X) :=
    (f.comp_memLp' (h.memLp_limit hw)).integrable (by norm_num)
  have hm i : Integrable f (μ i : Measure X) :=
    (f.comp_memLp' (h.memLp i)).integrable (by norm_num)
  have hc := FiniteDimensional.complete ℝ Y
  let b := Module.finBasis ℝ Y
  rw [← b.sum_repr (∫ x, f x ∂(ν : Measure X))]
  refine Tendsto.congr (fun i => b.sum_repr _) (tendsto_finsetSum _ fun j _ => ?_)
  apply Tendsto.smul_const
  let g := (b.coord j).toContinuousLinearMap
  change Tendsto (fun i => g _) l (𝓝 (g _))
  simp only [← g.integral_comp_comm hv, ← fun i => g.integral_comp_comm (hm i)]
  exact h.tendsto_linear hw (g.comp f)

end OAI.NumberTheory.BSD.C11.FourthBound

namespace OAI.NumberTheory.BSD.QDegree.IsLimit

open C11

variable {ι : Type*} {U : Ultrafilter ι} {L : ι → Type*} {K : Type*}
    [∀ i, RankLat (L i)] [RankLat K]
    {κ : Type} [Fintype κ] {β β' : Set.Ioc (0:ℝ) 1}
    {R : RLim U 1 L K} {D D' : ∀ i, QDegree κ (L i)} {E E' : QDegree κ K}

lemma central (hc : CutTransfer R.lim)
    {α : Type*} [TopologicalSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
    [MeasurableSpace α] [BorelSpace α] {x : ∀ i, Label (L i) α} {y : Label K α}
    (h : IsLimit R D E β) (hx : Label.RelUltra R.lim x y)
    (hd : ∀ᶠ i in (U : Filter ι), (x i).All (D i).Central) :
    y.All E.Central :=
  hx.all hc h.closed.closed_central fun s _ =>
    h.lim_central (hc.transfer_yes _).symm (hc.transfer_no _).symm (hd.mono fun _ hi => hi s)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {x : ∀ i, Label (L i) X} {y : Label K X} {g : X →L[ℝ] QHerm κ}

lemma uncenters (h : IsLimit R D E β) (h' : IsLimit R D' E' β')
    (hx : Label.RelUltra R.lim x y) (hb : FourthBound (fun i => (x i).mass))
    (hd : ∀ᶠ i in (U : Filter ι), (D i).Uncenters (D' i) (x i) g) :
    E.Uncenters E' y g := by
  have hs : ShiftLim R D D' x y g := by
    refine ⟨hd, fun a ha => ?_⟩
    have ht : Tendsto (fun i => (x i).massOnFin (a i)) U (𝓝 (y.massOnFin (R.lim a))) := by
      simpa using hx.tendsto_massOn R.cutLimit ha
    exact FourthBound.tendsto_clm (μ := fun i => (x i).massOnFin (a i))
      (hb.mono fun i => (x i).massOn_le _) ht g
  refine hs.uncenters h h' (h.central R.cutTransfer hx (hd.mono fun _ hi => hi.central)) ?_
  have ht : Tendsto (fun i => (x i).massFin) U (𝓝 y.massFin) := by
    simpa using hx.tendsto_mass R.cutLimit
  exact (g.comp_memLp' (FourthBound.memLp_limit hb ht)).integrable (by norm_num)

end OAI.NumberTheory.BSD.QDegree.IsLimit

namespace OAI.NumberTheory.BSD

lemma Diag.relUltra_label
    {I J α : Type*} [Fintype J] [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {C : I → Stage} [∀ i, (C i).Full] {B : Stage} [B.Full]
    {X : ∀ i, (C i).Obj} {Y : B.Obj}
    {e : ∀ i, J → (X i).End} {d : J → Y.End}
    {tr : Transport C B} [tr.Exact] (l : tr.Link X Y)
    (he : ∀ i, Diag (e i)) (hd : Diag d) (t : J → α)
    (h : ∀ j, l.relHom l (fun i => e i j) (d j)) :
    Label.RelUltra l.cut (fun i => (he i).label t) (hd.label t) := by
  have hm (a : Set J) : l.relHom l (fun i => (he i).mask a) (hd.mask a) := by
    rw [← a.toFinite.coe_toFinset]
    simp only [mask_coe]
    exact Transport.Link.relHom.sum fun j _ => h j
  have ha (s) (hs : MeasurableSet s) :
      l.cut (fun i => ((he i).label t).ev s) = (hd.label t).ev s := by
    simp_rw [← Label.range_proj, label_proj _ _ hs]
    exact (hm _).range
  exact ⟨fun _ hs => (ha _ hs.measurableSet).le, fun _ hs => (ha _ hs.measurableSet).ge⟩

namespace C11.RawW

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
variable {B : Stage} [B.Tensor] [B.Full]
variable {R : RawW C} {tr : Transport C B} [tr.Exact] (p : R.Print tr)

lemma label_map_T (n : ℕ) :
    (R.label n).map Tag.T = (R.diag_color n).label R.TR := by
  rw [label, Diag.label_map _ _ (show Measurable Tag.T from measurable_snd)]
  exact ((R.P n).mural.diag.label_coarsen (R.P n).color R.TR).symm

lemma Print.tag_map_T (h : Label.RelUltra p.link.cut R.label p.tag) :
    p.tag.map Tag.T = p.diag_color.label R.TR := by
  apply (h.map (show Continuous Tag.T from continuous_snd)).unique p.link.cut_mono
  simp only [label_map_T]
  exact Diag.relUltra_label p.link _ _ _ p.rel_color

lemma Print.color_proj (h : Label.RelUltra p.link.cut R.label p.tag) (j : R.ℓ) :
    p.tag.proj {t : Tag | t.T = R.TR j} = p.color j := by
  have e : (p.tag.map Tag.T).proj {R.TR j} =
      p.tag.proj {t : Tag | t.T = R.TR j} :=
    congrArg Cell.proj (Label.cell_map _ (show Measurable Tag.T from measurable_snd)
      (measurableSet_singleton _))
  have i : R.TR ⁻¹' {R.TR j} = {j} := by ext; simp [R.TR_injective.eq_iff]
  rw [← e, p.tag_map_T h, Diag.label_proj _ _ (measurableSet_singleton _),
    i, Diag.mask_singleton]

variable (hv : ∀ n, (R.P n).X.vol = 1)
include hv

lemma withLaw : RawTagLaw.WithLaw (fun n => (R.P n).p) R.tag (fun n => (R.label n).mass) where
  nonneg n := (R.P n).p_nonneg
  mass n := (R.P n).sum_p.trans (hv n)
  T_fin := ⟨_, Set.finite_range R.TR, fun _ _ => ⟨_, rfl⟩⟩
  law n := by
    simp only [label, Diag.label, Label.blocks_mass, Diag.blocks_block, Mural.range_pin,
      Mural.len_piece, Pick.p]

lemma label_prob (n : ℕ) : IsProbabilityMeasure (R.label n).mass := by
  constructor
  rw [Label.mass_univ]
  have hy : (R.P n).Y.vol = 1 := (R.P n).mural.vol_eq.symm.trans (hv n)
  simp [hy]

variable {a : ℝ} (ht : RawTagLaw wFilter a (fun n => (R.P n).p) R.tag)
include ht

lemma label_fourthBound : FourthBound (fun n => (R.label n).mass) :=
  ht.fourthBound (withLaw hv)

omit ht in
lemma Print.tag_prob (hu : tr.Ultra wFilter) : IsProbabilityMeasure p.tag.mass := by
  constructor
  rw [Label.mass_univ]
  have hy : p.Y.vol = 1 := by
    refine tendsto_nhds_unique (hu.toLimit.tendsto_vol p.link) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    rw [← (R.P n).mural.vol_eq, hv n]
    simp
  simp [hy]

variable (hu : tr.Ultra wFilter)
include hu

lemma Print.tag_relUltra : Label.RelUltra p.link.cut R.label p.tag :=
  have hc := (p.link.rLim hu).cutLimit
  ((label_fourthBound hv ht).tight hc).ultra_spec hc.toCutTransfer

lemma Print.isTag : p.IsTag a := by
  have hr := p.tag_relUltra hv ht hu
  have hm : Tendsto (fun n => (R.label n).massFin) wFilter (𝓝 p.tag.massFin) := by
    simpa using hr.tendsto_mass (p.link.rLim hu).cutLimit
  exact
    { tagLaw := ht.tagLaw (μ := fun n => (R.label n).massFin) (withLaw hv) hm
      prob := p.tag_prob hv hu
      tendsto_mul f g :=
        (FourthBound.tendsto_cross (label_fourthBound hv ht) hm f g).congr fun n =>
          (withLaw hv).integral_real n (fun t => f t * g t)
      color_proj := p.color_proj hr }

end C11.RawW
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD

lemma Label.ev_sheet {D : Stage} [D.Full] {X : D.Obj}
    {α : Type*} [MeasurableSpace α] (x : Label X.Cut α)
    (s : Sheet X) (a : Set α) :
    (x.sheet s).ev a = s.repr.hom.comap (Cut.pi (fun _ : s.idx => x.ev a)) := by
  rw [← ev_pi]
  rw [(x.intertwines_repr s).comap_ev, Hom.ker_eq_bot.mpr s.repr.injective, bot_sup_eq]

variable {I : Type} {C : I → Stage} {D : Stage}
  [∀ i, (C i).Full] [D.Full]
  {P : Transport C D} [P.Exact] {U : Ultrafilter I}
  {X : ∀ i, (C i).Obj} {x : D.Obj} {l : P.Link X x}

lemma Label.RelUltra.page
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {z : ∀ i, Label (X i).Cut α} {z' : Label x.Cut α}
    (h : Label.RelUltra l.cut z z') (p : Page X x) :
    Label.RelUltra (l.page p).cut (fun i => (z i).sheet (p.hi i)) (z'.sheet p.lo) := by
  have e (s) : (l.page p).cut (fun i => ((z i).sheet (p.hi i)).ev s) =
      p.lo.repr.hom.comap (Cut.pi (fun _ : p.idx => l.cut (fun i => (z i).ev s))) := by
    rw [funext (fun i => (z i).ev_sheet (p.hi i) s)]
    have hc := Transport.Link.rel_pi_cut (fun _ : p.idx => l.rel_cut (fun i => (z i).ev s))
    have hr := (l.rel_page_repr p).hom.comap hc
    exact hr
  constructor
  · intro s hs
    rw [e s, z'.ev_sheet p.lo s]
    exact Hom.comap_mono _ (Cut.pi_mono (fun _ => h.closed_le s hs))
  · intro s hs
    rw [e s, z'.ev_sheet p.lo s]
    exact Hom.comap_mono _ (Cut.pi_mono (fun _ => h.open_le s hs))

open C11

omit [D.Full] in
lemma C11.FourthBound.page {α : Type*} [NormedAddCommGroup α] [MeasurableSpace α]
    {z : ∀ i, Label (X i).Cut α} (h : FourthBound (fun i => (z i).mass))
    (p : Page X x) :
    FourthBound (fun i => ((z i).sheet (p.hi i)).mass) := by
  simp only [Label.mass_sheet]
  simpa only [Nat.cast_smul_eq_nsmul] using h.smul (ENNReal.natCast_ne_top (Nat.card p.idx))

lemma C11.FourthBound.label_tensor [∀ i, (C i).Tensor] [∀ i, (C i).TensorVol]
    {α : Type*} [NormedAddCommGroup α] [MeasurableSpace α] [BorelSpace α] [PolishSpace α]
    {z : ∀ i, Label (X i).Cut α} (h : FourthBound (fun i => (z i).mass))
    (hp : ∀ i, IsProbabilityMeasure (z i).mass)
    (J : Type) [Fintype J] :
    FourthBound (fun i => (Label.tensor (fun _ : J => z i)).mass) := by
  refine FourthBound.of_pi fun j => ?_
  simpa only [Label.mass_tensor, (measurePreserving_eval _ j).map_eq] using h

lemma QColumn.IsLimit.uncenters
    {κ : Type} [Fintype κ] {β β' : Set.Ioc (0:ℝ) 1}
    {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α] {g : α →L[ℝ] QHerm κ}
    {hu : P.Ultra U}
    {z : ∀ i, Label (X i).Cut α} {z' : Label x.Cut α}
    {S T : ∀ i, QColumn κ (X i)} {s t : QColumn κ x}
    (hs : IsLimit l hu S s β) (ht : IsLimit l hu T t β')
    (hr : Label.RelUltra l.cut z z') (hb : FourthBound (fun i => (z i).mass))
    (hd : ∀ i, (S i).Uncenters (T i) (z i) g) : s.Uncenters t z' g :=
  fun r => let p := r.page X
           (hs p).uncenters (ht p) (hr.page p) (hb.page p)
             (Eventually.of_forall fun i => hd i _)

variable [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal] [∀ i, (C i).TensorVol] [D.TensorVol]

lemma Label.RelUltra.tensor_repeat
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [PolishSpace α]
    {z : ∀ i, Label (X i).Cut α} {z' : Label x.Cut α}
    (h : Label.RelUltra l.cut z z') (J : Type) [Finite J] :
    Label.RelUltra (Transport.Link.tensor (fun _ : J => l)).cut
      (fun i => Label.tensor (fun _ => z i)) (Label.tensor (fun _ => z')) :=
  Label.relUltra_joint (Transport.Link.cutTransfer _)
    (fun i => Label.compatible_single (fun _ : J => z i))
    (fun j => (Transport.Link.relSlot_single (fun _ : J => l) j).label h)

end OAI.NumberTheory.BSD

public section
namespace OAI.NumberTheory.BSD.C11.RawW.Print.Limit

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
  [∀ n, (C n).TensorVol] [∀ n, (C n).TensorFlat] {R : RawW C}
variable {B : Stage} [B.Tensor] [B.Full] [B.TensorVol] [B.TensorFlat]
  {tr : Transport C B} [tr.Exact] [tr.Monoidal] {hu : tr.Ultra wFilter}
variable {a : ℝ} {β : Set.Ioc (0:ℝ) 1} {p : R.Print tr}
variable (h : p.Limit hu a β)
include h

lemma isTag : p.IsTag a :=
  p.isTag (fun n => (h.good.stage n).vol) h.good.tag hu

lemma uncenters (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    (p.ctr.col (.of _ _ J)).Uncenters (p.raw.col (.of _ _ J))
      (p.tagWord J) (Tag.charge J) :=
  have hv := fun n => (h.good.stage n).vol
  (h.ctr.col_of J).uncenters (h.raw.col_of J)
    ((p.tag_relUltra hv h.good.tag hu).tensor_repeat J)
    ((label_fourthBound hv h.good.tag).label_tensor (label_prob hv) J)
    (fun n => p.gr.uncenters n (h.grades.ctr n) (h.grades.raw n) J)

end OAI.NumberTheory.BSD.C11.RawW.Print.Limit
