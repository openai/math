module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Cast
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Bound
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Batch
public import OAI.NumberTheory.Langlands.ED.FieldPass.Landing
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridgeSplit
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Interior
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Exact
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.PaddingAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Benchmark
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ED.FieldPencil
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Integral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LandingExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-!
# Nesting: from input through flattened observations to stable data

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology

/-! ## A single observation in the outer passage -/

section

variable [Division] {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d] {M : Model q d V} {J : Type} {u : UFrame J}
variable {S T : Arith} [Full S] [Full T] {s : Scalar S} {τ : Scalar T}
variable {v' : Passage u (fun _ => S) T}
variable {Q : S.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}
variable {Q' : T.B} {r' : Label (Q' ⊗ₒ Q') (Rotation V)} {F' : Test Q' d V}
variable {c : Bridge v' (fun _ => Q) Q'}

structure Stage (M : Model q d V) (s : Scalar S) (τ : Scalar T)
    (r : Label (Q ⊗ₒ Q) (Rotation V)) (r' : Label (Q' ⊗ₒ Q') (Rotation V))
    (F : Test Q d V) (F' : Test Q' d V)
    (c : Bridge v' (fun _ => Q) Q') : Prop extends Wall s τ r r' c where
  ready : Ready M s r F
  split : SplitsLater r
  ready' : Ready M τ r' F'
  link {E} : MeasurableSet E → Link s τ r r' c (fun _ => F) F' E

variable {e : J → ℝ} {θ : J → Measure (Pair q d V)} {σ : Selection u (columnsLaw ∘ θ)}
variable {j : d} {t : TimeGroup G} {z : J → TimeGroup G}
variable {A : J → FramedList Q Unit (Columns q d V)}

namespace Stage
variable [Division.Laws] [PencilExtension.{0}] [FrameAPI] [Calibration] [DeviationAPI]
variable {A' : FramedList Q' Unit (Columns q d V)} {a : FieldPass v' (fun n => (A n).A) A'.A}
variable (h : Stage M s τ r r' F F' c)
  (ha : ∀ n, Predicts M s r F (e n) 1 (θ n) j (z n) (A n))
include h ha


omit [Calibration] [DeviationAPI] in
private theorem atBoxes (p : Cast s τ r r' σ c A A' a) :
    AtBoxes σ j z τ r' F' A' := by
  rintro E ⟨C,hc,D,hd,G,hg,rfl⟩
  have he := (hc.1.prod hd).prod hg
  obtain ⟨law,price⟩ := h.toWall.price (p.link hc) (h.link hd) hg
  constructor
  · exact law.congr fun n => by rw [(ha n).law]
  · intro x
    exact (price x).congr fun n => (ha n).price _ _ he

theorem single
    (hs : ∀ᵐ y ∂σ.law, M.Near 0 y)
    (he : Tendsto e u.f (𝓝 0)) (hz : Tendsto z u.f (𝓝 t)) :
    ∃ A' a, Cast s τ r r' σ c A A' a ∧ ∃ ν,
      BoxLimit σ ν ∧ Predicts M τ r' F' 0 1 ν j t A' := by
  have peaks := Narrow.peaks he hz (fun n => (ha n).narrow h.ready h.split)
  have ui (W) : UI (R := fun _ => S) u (fun n => (A n).A W) :=
    -- cf. Arith.Peaks.ui
    ui_iff_deviation.mpr
      ⟨⟨2,(peaks W).rank.eventually (ge_mem_nhds (by norm_num))⟩,
       fun _ e => ⟨_, ((peaks W).dAbs.eventually (ge_mem_nhds e)).mono
         fun _ h => (Bundle.dPlus_le_dAbs ..).trans h⟩,
       fun _ e => ⟨_, ((peaks W).dAbs.eventually (ge_mem_nhds e)).mono
         fun _ h => (Bundle.dNeg_le_dAbs ..).trans h⟩⟩
  let X := fieldLim v' (fun n => (A n).A) ui
  let a : FieldPass v' (fun n => (A n).A) X := fieldPass ..
  have rk : brank (X 0) = 1 :=
    tendsto_nhds_unique (a.bridge 0).tendsto_rank (peaks 0).rank
  have hx : τ.Horizontal X := a.horizontal h.compat
    (fun n => (ha n).valid.horizontal.pencil) zero_lt_one (peaks 0).rank
  obtain ⟨m,p⟩ := h.toWall.cast σ (A := A)
    (fun n => ⟨(ha n).valid,h.scalar,h.edge⟩) (fun n => ((ha n).columns h.ready).symm)
    a hx h.ready'.pos
  have hv := p.good'.toValid
  obtain ⟨K,hK,hF⟩ := h.ready.reference.compact
  refine ⟨_,_,p,_, (h.atBoxes ha p).predicts hK (fun n => (ha n).panel h.ready hF)
    h.ready.good hz hv rk
    (((a.tensor c).bridge 0).neutral (.of_forall fun n => (ha n).neutral))
    (h.ready'.pair hv) (h.ready'.weave_prob hv) (h.ready'.marginals hv).1 ?_⟩
  rw [p.label.law]
  exact hs

end Stage

end

/-! ## Capturing the reference through a diagonal -/

section

variable {J : Type} {u : UFrame J} {S T : Arith} {v' : Passage u (fun _ => S) T}
variable {g : Map S T} (D : Diagonal v' g)
section
variable {Y : Type} [MeasurableSpace Y] {A B : S.B}
variable {m : Label (A ⊗ₒ B) Y}

set_option backward.isDefEq.respectTransparency.types false in
private theorem tensor :
    (D.bridge (A ⊗ₒ B)).via (B' := (g.bundleAF A) ⊗ₒ g.bundleAF B)
       (T.obj.iso (postPairIso g.toTMap (A := A) (B := B) (.refl _) (.refl _))) =
      (D.bridge A).tensor (D.bridge B) := by
  have mul : T.obj.iso (postPairIso g.toTMap (A := A) (B := B) (.refl _) (.refl _)) =
      (g.tc.mul (Bundle.obj A) (Bundle.obj B)).symm := by
    unfold postPairIso
    erw [IsoA.tensor_refl (g.bundleAF A) (g.bundleAF B), IsoA.trans_refl]
    rfl
  erw [D.tensor, Bridge.via_via,mul]
  simp

private theorem post_arrives (h : Integral m) {E} (he : MeasurableSet E) :
    let b := (D.bridge A).tensor (D.bridge B)
    b.Arrives b (fun _ => project m E)
      (project (postPair g.toTMap g.rank_eq (.refl _) (.refl _) m) E) := by
  dsimp only
  erw [postPair,(h.post _ _).project_iso _ he,h.project_post _ _ he,← tensor D]
  let k := D.bridge (A ⊗ₒ B)
  have hk : k.Arrives k (fun _ => project m E) (g.bundleAF.map (project m E)) :=
    D.mor _ _ _
  exact hk.via _ _
end


variable [Division] {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d] {M : Model q d V} {s : Scalar S} {τ : Scalar T}
variable {Q : S.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}
variable {Q' : T.B} {r' : Label (Q' ⊗ₒ Q') (Rotation V)} {F' : Test Q' d V}
variable {c : Bridge v' (fun _ => Q) Q'}

structure Portrait (M : Model q d V) (s : Scalar S) (τ : Scalar T)
    (r : Label (Q ⊗ₒ Q) (Rotation V)) (r' : Label (Q' ⊗ₒ Q') (Rotation V))
    (F : Test Q d V) (F' : Test Q' d V)
    (c : Bridge v' (fun _ => Q) Q') : Prop extends Wall s τ r r' c where
  ready : Ready M s r F
  ready' : Ready M τ r' F'
  field : ∃ a : FieldPass v' (fun _ => F.A) F'.A, ∀ E, MeasurableSet E →
    let b := (a.bridge 0).tensor c
    b.Arrives b (fun _ => project F.m E) (project F'.m E)

omit [BorelSpace V] in
theorem Ready.frame (h : Ready M s r F) : GoodFrame s r F :=
  ⟨h.reference.valid,h.valid,h.edge⟩

omit [BorelSpace V] in
theorem Portrait.stage (h : Portrait M s τ r r' F F' c) (hx : SplitsLater r) :
    Stage M s τ r r' F F' c where
  toWall := h.toWall
  ready := h.ready
  ready' := h.ready'
  split := hx
  link he :=
    ⟨he, fun _ => h.ready.frame, h.ready'.frame,
      h.field.imp fun _ h => h _ he⟩


theorem Ready.portrait [Full S] [Full T] [FrameAPI]
    (h : Ready M s r F) (ht : τ.Valid)
    (eq : scalarPost s g.toTMap = τ)
    (compat : ∀ x, v'.unit.mor v'.unit (fun _ => s x) = τ x) :
    ∃ r' F', Portrait M s τ r r' F F' (D.bridge Q) := by
  subst τ
  have e := FrameAPI.post_edge h.edge g D.strong (.refl _)
  have ref := FrameAPI.post_reference h.valid h.edge h.reference g D.strong (.refl _)
  exact ⟨_,_,{
    scalar := h.valid
    scalar' := ht
    compat := compat
    edge := h.edge
    edge' := e
    arrives := post_arrives D (edge_integral h.edge)
    ready := h
    ready' := {
      valid := ht
      good := h.good
      pos := h.pos.trans_eq (g.rank_eq _).symm
      edge := e
      reference := ref.reference
      firm := ref.firm h.firm
    }
    field := ⟨FieldPass.diagonal D F.A, fun _ => post_arrives D h.frame.integral⟩
  }⟩

end

/-! ## Batching observations -/

section

variable {J : Type} {u : UFrame J} {I : Type} {U : UFrame I}
section
variable {R S T : Arith} {p : Passage U (fun _ => R) S}
variable {v' : Passage u (fun _ => S) T} {w : Passage (u.bind fun _ => U) (fun _ => R) T}
variable (flat : FlatMixing (fun _ => p) v' w) [LiftRules v']

theorem flat_tensor_end {X Y : J → I → R.Bundle} {A B : J → S.Bundle} {A' B' : T.Bundle}
    {a : ∀ n, Bridge p (X n) (A n)} {b : ∀ n, Bridge p (Y n) (B n)}
    {a' : Bridge v' A A'} {b' : Bridge v' B B'}
    {f : ∀ n, Mor ((A n).tensor (B n)).inB ((A n).tensor (B n)).inB}
    {g : Mor (A'.tensor B').inB (A'.tensor B').inB}
    {r : ∀ n i, RelA ((X n i).tensor (Y n i)).gen ((X n i).tensor (Y n i)).gen}
    (h : (a'.tensor b').Arrives (a'.tensor b') f g)
    (l : ∀ n, ((a n).tensor (b n)).Lifts ((a n).tensor (b n)) (r n) (f n)) :
    let e := (flat.bridge a a').tensor (flat.bridge b b')
    e.Lifts e (fun n => r n.1 n.2) g := by
  rw [← flat.tensor]
  dsimp only
  erw [← h.eq_mor]
  exact flat.lifts _ _ _ _ _ l

end

variable [Division] {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d] {M : Model q d V} {R : Arith} [Full R]
variable {S T : Arith} [Full S] [Full T] {L : PrimePlaces R} {m : PrimeMotion L G}
variable {P : I → R.N} {p : Passage U (fun _ => R) S} {v' : Passage u (fun _ => S) T}
variable {w : Passage (u.bind fun _ => U) (fun _ => R) T} {s : Scalar S} {τ : Scalar T}
variable {Q : S.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}
variable {Q' : T.B} {r' : Label (Q' ⊗ₒ Q') (Rotation V)} {F' : Test Q' d V}
variable {b : Bridge p (fun i => R.ofN (P i)) Q} {v : Place R} {c : Bridge v' (fun _ => Q) Q'}
variable {e : J → ℝ} {θ : J → Measure (Pair q d V)} {σ : Selection u (columnsLaw ∘ θ)}
variable {D : J → Rod m P d (Columns q d V)}
variable (flat : FlatMixing (fun _ => p) v' w) [LiftRules v']


section
variable {A' : FramedList Q' Unit (Columns q d V)} {j : d}
variable {O : J → Observe I m} {x : ∀ n, Sight (D n) b (O n) j}
variable {a : FieldPass v' (fun n => (x n).a.A) A'.A}
variable (h : Cast s τ r r' σ c (fun n => (x n).a) A' a)

include h
private def sight :
    Sight (Rod.bind D σ.send) (flat.bridge (fun _ => b) c) (Observe.bind O) j where
  a := A'
  landing := a.flatLanding flat (fun n => (x n).landing)
  lift W E he := by
    exact flat_tensor_end flat (h.label.arrives he W)
      (fun n => (x n).lift W _ (σ.meas he n))


omit [BorelSpace V] in
private theorem same [FrameAPI] {B' : FramedList Q' Unit (Columns q d V)}
    {k} {y : ∀ n, Sight (D n) b (O n) k}
    {b' : FieldPass v' (fun n => (y n).a.A) B'.A}
    (h' : Cast s τ r r' σ c (fun n => (y n).a) B' b')
    (e : ∀ n, (x n).Same (y n)) : (sight flat h).Same (sight flat h') := by
  choose i hi lu using e
  choose u hu using lu
  obtain ⟨k,hk,l⟩ := h.same h' i hi
  refine ⟨k,hk,(fun n => u n.1 n.2),?_⟩
  erw [← l.eq_mor]
  exact flat.lifts _ _ _ _ _ hu
end

variable [Nonempty d] [Division.Laws] [PencilExtension.{0}]
variable [FrameAPI] [Calibration] [DeviationAPI]

theorem Stage.batch (h : Stage M s τ r r' F F' c)
    (hs : ∀ᵐ y ∂σ.law, M.Near 0 y)
    (he : Tendsto e u.f (𝓝 0)) :
    Batch M s τ r r' F F' b (flat.bridge (fun _ => b) c) D e σ := by
  intro O z t hz x hx
  choose A a ha hν using fun j => h.single (A := fun n => (x n j).a) (fun n => hx n j) hs he hz
  choose ν hl hp using hν
  let j₀ : d := Classical.ofNonempty
  let y j := sight (x := fun n => x n j) flat (ha j)
  refine ⟨_,hl j₀,y,fun j => ?_,fun j k => same flat (ha j) (ha k)⟩
  rw [(hl j₀).unique (hl j)]
  exact hp j


theorem Stage.fits [RegularSpace G] [u.CI] (h : Stage M s τ r r' F F' c)
    (fit : ∀ n, Fits M s r F b v (e n) 1 (D n) (θ n))
    (he : Tendsto e u.f (𝓝 0)) :
    ∃ D' : Rod m (fun n : Σ _ : J, I => P n.2) d (Columns q d V), ∃ ν,
      Fits M τ r' F' (flat.bridge (fun _ => b) c) v 0 1 D' ν := by
  obtain ⟨K,_,hK⟩ := h.ready.reference.compact
  have row n : Panel M K (e n) (θ n) := by
    obtain ⟨x,hx,_⟩ := (fit n).pin
    exact (hx Classical.ofNonempty).panel h.ready hK
  obtain ⟨σ,hs⟩ := panel_select h.ready.good he row
  exact ⟨_, (h.batch flat hs he).fits fit⟩

end

/-! ## Nesting produces stable data -/

section

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d] {M : Model q d V} {I : Type} {U : UFrame I}
variable {R : Arith} [Full R] {S : Arith} [Full S] {s : Scalar S}
variable {L : PrimePlaces R} {m : PrimeMotion L G} {ℓ : ℝ} {tape : Tape L ℓ} {l : tape.Label G}
variable {P : I → R.N} {p : Passage U (fun _ => R) S}
variable {Q : S.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}
variable {b : Bridge p (fun i => R.ofN (P i)) Q} {v : Place R}

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] [R.Full] [S.Full] in
theorem root_exists {W : Arith} {i : Map S W} (a : ALim U (fun _ => R) i)
    (b : Bridge a.pass (fun i => R.ofN (P i)) Q) (F : Test Q d V) :
    Nonempty (Root b F) := by
  obtain ⟨X,⟨l⟩⟩ := a.exists_lands F.A
  exact ⟨⟨X,l,fun _ _ => Bridge.exists_lifts_alim ..⟩⟩

variable {J : Type} {u : UFrame J} {T : Arith} [Full T] {τ : Scalar T}
variable {Q' : T.B} {r' : Label (Q' ⊗ₒ Q') (Rotation V)} {F' : Test Q' d V}
variable {v' : Passage u (fun _ => S) T} {w : Passage (u.bind fun _ => U) (fun _ => R) T}
variable {c : Bridge v' (fun _ => Q) Q'}
variable (flat : FlatMixing (fun _ => p) v' w)

namespace Portrait
variable (h : Portrait M s τ r r' F F' c)
include h

omit [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] [BorelSpace V] [R.Full] [S.Full] [T.Full] in
theorem root [LiftRules v'] (hf : Nonempty (Root b F)) :
    Nonempty (Root (flat.bridge (fun _ => b) c) F') := by
  obtain ⟨x⟩ := hf
  obtain ⟨a,ha⟩ := h.field
  refine ⟨⟨_, a.flatLanding flat (fun _ => x.landing), ?_⟩⟩
  intro E he
  obtain ⟨f,hf⟩ := x.lift E he
  exact ⟨_,flat_tensor_end flat (ha E he) (fun _ => hf)⟩

variable [FrameAPI]

omit [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] [BorelSpace V] in
private theorem cell {E} (he : MeasurableSet E) :
    (c.tensor c).Cut (fun _ => r.cell E) (r'.cell E) := by
  rw [← ((edge_integral h.edge).isProject he).range,
    ← ((edge_integral h.edge').isProject he).range, ← (h.arrives he).eq]
  exact ((c.tensor c).GenMor_mor (c.tensor c) _).range

omit [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] [BorelSpace V] [R.Full] in
theorem lift (hr : ClearCutLift b r) : ClearCutLift (flat.bridge (fun _ => b) c) r' := by
  intro E he
  obtain ⟨U,hU,x⟩ := hr E he
  refine ⟨_,fun i => hU i.2,?_⟩
  erw [← flat.tensor]
  exact flat.cut _ _ (fun _ => x) (h.cell he)

variable [Division.Laws] [PencilExtension.{0}]
variable [Calibration] [DeviationAPI] [u.CI] [PaddingAPI] [LiftRules v'] [Nonempty d]

theorem stable (input : Input M s r F b m v)
    (setup : l.RunSetup m) (scope : R.DescentScope)
    (hx : SplitsLater r) (hf : Nonempty (Root b F)) :
    Stable M τ r' F' (flat.bridge (fun _ => b) c) m v := by
  obtain ⟨n,hn⟩ := UFrame.CI.exists_tendsto u
  let e : J → ℝ := fun j => 1 / ((n j : ℝ)+1)
  have he : Tendsto e u.f (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
  have row j : ∃ D : Rod m P d (Columns q d V), ∃ ν, Fits M s r F b v (e j) 1 D ν := by
    obtain ⟨ρ,_,ν,f⟩ := input.fits (e j) (by dsimp [e]; positivity)
    obtain ⟨D,hD⟩ := (PaddingAPI.pad setup h.ready f).1 scope.2.2
    exact ⟨D,ν,hD⟩
  choose D θ fita using row
  exact ⟨h.ready', h.lift flat input.lift, h.root flat hf, (h.stage hx).fits flat fita he⟩

end Portrait

theorem Exact.interior
    [Division.Laws] [PencilExtension.{0}] [ClearSplitAPI] [FrameAPI] [Calibration]
    [DeviationAPI] [PaddingAPI] [RelAPI] (proof : Exact) :
    Interior := by
  constructor
  intro G _ _ _ _ _ V _ _ _ _ _ q d _ _ M I U _ R _ _ L m ℓ tape l s T W _ _ j sT a
    P Q r F b v S _ _ L' m' tape' l' s' ec ec' many sizes _ boost input
  have scope : R.DescentScope := ⟨ec,many,sizes⟩
  obtain ⟨_,_,portrait⟩ := input.toReady.portrait boost.diag boost.runner.right_valid
    (funext boost.scalar) boost.scalar_mor
  exact proof.attains scope (boost.scope scope ec') boost.runner
    (portrait.stable boost.flat input boost.runner.left scope
      (boost.splitsLater scope ec' input.edge) (root_exists a b F))

end

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
