module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Gig
import OAI.NumberTheory.Langlands.Jensen.Integrate
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.Stiles

/-!
Encore and Gig after extension of a sample.

Start with an embedding into a scalar model. Extend to an arbitrary local
tensor model preserving length, possibly non-scalar.
In that destination we have derived tests under the ordinary
measurement. As elsewhere in Encore this is via passage even
further, to a slotted model.

Here we use the stronger hypotheses **available** in scalar
tests (e.g. for curves, joint `On` and tameness). This isn't
a standalone `calculus:extensions` criterion.

-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open CategoryTheory.Langlands

open Jensen Rack FB

variable [LMS.CompletionTheory.{0}]

/-- Scalar-source analogue of `Mic`, with prices also in every evaluation. -/
structure Solo
    (C : Ac.{0}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C]
    (D : Ac.{0}) [Abel D] [TauDepth D] [Measured D] [LocalCore D]
    [SemTensor D] [TailTensor D] where
  rows : RowFun (FB C) (FB D)
  wire : (raw C).Hom ((raw D).pull rows)
  emb : (system C).Embedding ((system D).pull rows)
  emb_pt {A} (x : raw C A) : emb (A.point x.val) = (rows.row A).point (wire x).val
  prices (e) {A} (x y : raw C A) :
    (evlen e).bGap (wire x).val (wire y).val = (len C).bGap x.val y.val

namespace Solo

variable
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C]
    {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LocalCore D]
    [SemTensor D] [TailTensor D]
    {G : Ac.{0}} [Abel G] [TauDepth G] [Measured G] [LocalCore G]
    [SemTensor G] [TailTensor G]

@[expose] def ofPlay [Subsingleton (Eval C)] (p : Play C D) : Solo C D where
  rows := p.rows
  wire := p.wire
  emb := p.emb
  emb_pt x := p.emb_pt x.val
  prices e _ x y := by rw [p.bGap_wire, ← len_eq_evlen_single]

variable (m : Solo C D)

@[expose] def play (p : Play D G) : Solo C G where
  rows := m.rows.seq p.rows
  wire := m.wire.transPull p.wire
  emb := m.emb.transPull p.emb
  emb_pt x := by rw [LMS.Embedding.transPull_apply, m.emb_pt, p.emb_pt]; rfl
  prices e _ _ _ := by
    rw [LMS.Hom.transPull_apply, LMS.Hom.transPull_apply, p.bGap_wire, m.prices]

theorem play_emb (p : Play D G) {A} (x : system C A) :
    (m.play p).emb x = p.emb (m.emb x) :=
  m.emb.transPull_apply p.emb x

section Probing

variable (s : SampleArray D)

lemma exists_probe (e) :
    ∃ i : (system C).Embedding ((system (s e).D).pull (m.rows.seq (s.rows e))),
      ∀ {A} (x : raw C A), i (A.point x.val) = s.hom e (m.wire x) := by
  let f := m.wire.transPull (s.hom e)
  have eq (A) (x y : raw C A) :
      gap (rawEmb C x) (rawEmb C y) = gap (f x) (f y) := by
    change gap (A.point x.val) (A.point y.val) = _
    dsimp only [f]
    rw [Row.gap_point, BL.gap_eq_bGap, LMS.Hom.transPull_apply, LMS.Hom.transPull_apply]
    have h := (s e).good.gap_sampleHom e (s e).len_eq (m.wire x) (m.wire y)
    rw [RowFun.row_dim, m.prices] at h
    exact h.symm
  obtain ⟨i, hi⟩ := LMS.Hom.exists_embedding_of_dense
    (rawEmb C).toHom f (completion C).dense (eq _)
  exact ⟨i, fun x => (hi x).trans (LMS.Hom.transPull_apply ..)⟩

def probe (e) : (system C).Embedding ((system (s e).D).pull (m.rows.seq (s.rows e))) :=
  (m.exists_probe s e).choose

open _root_.MeasureTheory Filter

variable [LMS.HaveSections.{0,0}]

set_option backward.isDefEq.respectTransparency.types false in
lemma rel {A} (x : system C A) :
    s.sections.Rel (m.emb x) (fun e => m.probe s e x) := by
  obtain ⟨y, pt, l⟩ := mem_closure_iff_seq_limit.mp ((completion C).dense A x)
  obtain ⟨φ,hφ,a⟩ := s.sections.ae_subseq
    ((m.emb.isometry A).continuous.continuousAt.tendsto.comp l)
  filter_upwards [a] with e h
  apply tendsto_nhds_unique h
  apply (((m.probe s e).isometry A).continuous.continuousAt.tendsto.comp
    (l.comp hφ.tendsto_atTop)).congr
  intro n
  obtain ⟨z,hz⟩ := pt (φ n)
  simp only [Function.comp_apply, ← hz]
  change m.probe s e (A.point z.val) = s.sections.rep (m.emb (A.point z.val)) e
  rw [m.emb_pt z, s.rep_point]
  exact (m.exists_probe s e).choose_spec z

end Probing

variable [LMS.HaveSections.{0,0}] [EvalSampleKit.{0}]
    [hBF : ∀ (C : Ac.{0}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
      [SemTensor C] [TailTensor C], BFSingAPI C]

variable {L : Ac.{0}} [Tensor L] [Rows L] {S : LMS L} {F : RowFun L (FB C)}
    (i : S.Embedding ((system C).pull F))

theorem joint [PrimitiveWorks.{0,0}] {Ω : Type} [Finite Ω] {J : JensenTest Ω}
    {t : Finset Ω} (hf : FiniteTest J t)
    {g} (h : Joint J S g) :
    Joint J (system D) (printedGens (i.transPull m.emb) g) := by
  let s : SampleArray D := fun e => e.sample
  let a e : Gens (s.system e) Ω := fun A =>
    printedGens (i.transPull (m.probe s e)) g ((s.rows e).row A)
  have hg e : Joint J (s.system e) (a e) := by
    unfold a
    apply joint_pull (s.rows e)
    refine Joint.of_embedding (i.transPull (m.probe s e)) h hf (FB.convolution _) ?_
    rintro _ _ ⟨hx⟩
    exact ⟨_, _, hx, .refl _, fun _ => by rw [LMS.act_refl]⟩
  apply s.sections.integrate_joint hg
  rintro _ _ ⟨hx⟩
  exact ⟨_, fun _ => printedGens.put hx, fun _ => m.rel ..⟩

theorem stage [PrimitiveWorks.{0,0}] {Ω : Type} [Finite Ω] {J : JensenTest Ω}
    {t : Finset Ω} (hf : FiniteTest J t)
    {g} (h : Joint J S g) (p : Play D G)
    [LengthComplete D] [LengthComplete G] [GenericKit.{0}] [FBComplement G] :
    ∃ H, Joint J (system G) H ∧
      ∀ A x, x ∈ g A →
        p.OnStage J H (fun z => (m.rows.row (F.row A)).asCell (m.emb (i (x z)))) :=
  ⟨_, (m.play p).joint (hBF := hBF) i hf h,
    fun _ _ hx => Play.OnStage.gen (printedGens.put hx)⟩

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsAlgClosed K] [GraphedAPI]

lemma live {U : Set (BLine K)} (u : IsOpen U) {g} (h : On S U g)
    (b : ∀ ⦃A x⦄, x ∈ g A → TameOn U x) :
    On (system D) U (graphed (i.transPull m.emb) U g) := by
  let s : SampleArray D := fun e => e.sample
  let j e := i.transPull (m.probe s e)
  let a e : Gens (s.system e) K := fun A => graphed (j e) U g ((s.rows e).row A)
  have hg e : On (s.system e) U (a e) :=
    (GraphedAPI.preserve (j e) (FB.convolution _) u h b).pull_rows (s.rows e)
  apply On.of_printedGens _ u
  apply On.of_disintegrated u s.sections.toDisintegration hg
  rintro _ _ ⟨hx⟩
  exact ⟨_, (Spread.of_reg (h.reg hx)).of_le (fun e _ _ => ((j e).dist_map ..).le),
    fun e => (hg e).markOn (mem_graphed (j e) hx), fun _ => m.rel ..⟩

theorem reprise (p : Play D G)
    {V : Set (BLine K)} {g : Set (BLine K) → Gens S K} (h : Stile V g)
    (b : ∀ ⦃U⦄, IsOpen U → U ⊆ V → ∀ ⦃A x⦄, x ∈ g U A → TameOn U x) :
    ∃ H, Stile.Closed V H ∧
      ∀ U A x, x ∈ g U A →
        (fun z => m.emb (i (x z))) ∈ p.cast (H U) (m.rows.row (F.row A)) := by
  let e := i.transPull (m.play p).emb
  have s : Stile V (fun U => graphed e U (g U)) :=
    { anti := fun u a v d => graphed_mono _ d (h.anti u a v d)
      onOpen := fun u a =>
        live (hBF := hBF) (m.play p) _ u (h.onOpen u a) (b u a) }
  obtain ⟨H,l,c⟩ := s.extend
  exact ⟨H,c,fun U _ _ hx => l U _ (mem_graphed e hx)⟩

end Solo

variable
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C]
    {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LocalCore D]
    [SemTensor D] [TailTensor D]
    {G : Ac.{0}} [Abel G] [TauDepth G] [Measured G] [LocalCore G]
    [SemTensor G] [TailTensor G]

open Arith

omit [LMS.CompletionTheory] in
lemma Stocked.of_rows {R : Arith} (r : FullRank R)
    (F : RowFun R.B (FB C)) :
    Stocked C := by
  intro d hd
  obtain ⟨X,rfl⟩ := r d hd
  exact ⟨_, fun e => ((F.row (X.row hd)).eval_dim e).trans (F.row_dim _)⟩

variable [LMS.RevalueAPI.{0}] [LMS.HaveSections.{0,0}] [EvalSampleKit.{0}]
    [hBF : ∀ (C : Ac.{0}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
      [SemTensor C] [TailTensor C], BFSingAPI C]

variable {B : Base} {p : Nat.Primes} {m : Marking B}
    [IsAlgClosed (Tilt p (Cp p))] [GraphedAPI]

theorem Solo.again (s : Solo C D) (q : Play D G)
    (e : (B.prime p).Eval)
    {S : Study (Tilt p (Cp p))} (a : S.Admissible)
    (j : m.JointAt p) (b : m.SoundAt p)
    {F : RowFun B.R.B (FB C)} (i : e.system.Embedding ((system C).pull F)) :
    ∃ H, Stile.Closed S.region H ∧
      ∀ U A x, x ∈ m.expanded p e S U A →
        (fun z => s.emb (i (x z))) ∈ q.cast (H U) (s.rows.row (F.row A)) :=
  s.reprise (hBF := hBF) i q (j.expanded.stile b.expanded a e)
    (fun _ u h => b.expanded.tame _ ⟨a,u,h⟩)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
