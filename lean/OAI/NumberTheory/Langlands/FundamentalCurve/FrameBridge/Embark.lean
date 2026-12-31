module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Charter
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Bound
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.PaddingAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalAtSlotAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
import OAI.NumberTheory.Langlands.ED.Rect
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Splitting

/-!
# Applying renewal

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology


section

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d] {M : Model q d V} {I : Type} {U : UFrame I}
variable {R : Arith} [Full R] {sR : Scalar R} {L : PrimePlaces R} {m : PrimeMotion L G}
variable {ℓ : ℝ} {tape : Tape L ℓ} {l : tape.Label G} {S : Arith} [Full S] {s : Scalar S}
variable {L' : PrimePlaces S} {m' : PrimeMotion L' G} {tape' : Tape L' ℓ} {l' : tape'.Label G}
variable {P : I → R.N} {p : Passage U (fun _ => R) S} {k : Map R S}
variable {D : Rod m P d (Columns q d V)} {j : d}

section
variable {Q : S.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}
variable {b : Bridge p (fun i => R.ofN (P i)) Q} {v : Place R} {ν : Measure (Pair q d V)}

def rodRaise (M : Model q d V) (D : Rod m P d (Columns q d V))
    (v : Place R) (j : d) : Raise I m false Unit :=
  ⟨D.X j, v, D.shift, rate M j⟩

variable [PencilExtension.{0}] [FrameAPI] [Calibration] [DeviationAPI]

omit [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] in
theorem raise_valid (h : Ready M s r F) (hx : SplitsLater r)
    (fit : Fits M s r F b v 0 1 D ν) (j : d) :
    (rodRaise M D v j).Valid p s where
  zero := show rate M j 0 = 0 by simp [rate,param_zero]
  lands := by
    obtain ⟨a,ha,-⟩ := fit.pin
    refine ⟨_,⟨(a j).landing⟩,(ha j).valid.horizontal,fun W => ?_⟩
    simpa [rodRaise] using ((ha j).narrow h hx).firm W

end

def Boards (p : Passage U (fun _ => R) S) (m : PrimeMotion L G)
    (l : tape.Label G) (l' : tape'.Label G)
    (v : Place R) (c : I → ℝ) (Y : d → I → RelDiagram Unit m.H)
    (X : d → Parade L' ℓ G Unit) : Prop :=
  ∃ x : ∀ j, Seated p m false l l' c (Y j) (X j),
    ∀ j k W V, ((x j).seat W).Carries ((x k).seat V) v


theorem boards
    [PencilExtension.{0}] [FrameAPI] [Calibration] [DeviationAPI] [SeatedAPI]
    [PaddingAPI] [U.CI] [Nonempty d]
    {Q : S.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}
    {b : Bridge p (fun i => R.ofN (P i)) Q} {v : Place R} {ν : Measure (Pair q d V)}
    (runner : ScalarRunner p k l m sR l' m' s) (h : Ready M s r F)
    (hx : SplitsLater r) (fit : Fits M s r F b v 0 1 D ν) :
    ∃ D' : Rod m P d (Columns q d V), ∃ X : d → Parade L' ℓ G Unit,
      Fits M s r F b v 0 1 D' ν ∧ Boards p m l l' v D'.shift D'.X X ∧
      (∀ j, (X j).Valid l' m' s) ∧ ∀ j, (X j).shift = rate M j := by
  obtain ⟨J,X,x,hJ,hX,hc⟩ := SeatedAPI.many runner _ (raise_valid h hx fit)
    v D.shift (fun _ => rfl) (fun _ => rfl)
  obtain ⟨D',he,hy,hf⟩ := (PaddingAPI.pad runner.left h fit).2 J hJ
  refine ⟨D',X,hf,?_, fun j => (hX j).toValid, fun j => (hX j).shift_eq⟩
  rw [he,hy]; exact ⟨x,hc⟩

variable {X : Parade L' ℓ G Unit} {f : Profile G}

set_option backward.isDefEq.respectTransparency.types false in
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype d] [S.Full] in
theorem unary_score (hr : X.shift = rate M j)
    (h : X.Facts l' s) (hf : l'.SlotOK 0 f) (hp : f.mass = 1) :
    (gram (X.slot 0 f) 1 1).re = M.c j * f.moment := by
  let z : Matrix Unit Unit ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun x => x () () * M.c j
      map_add' := fun x y => add_mul _ _ _
      map_smul' := fun x y => mul_assoc _ _ _ }
  have hz (W : Width Unit GaussRat) : z W.complex.val = X.shift W := by
    change W.complex.val () () * _ = _
    rw [complex_param, hr]
    simp [rate]
  rw [h.slot_gram z hz _ hf (by rw [hp]; norm_num), hp]
  simp [z, dir_apply]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype d] in
theorem Relay.balance [AtSlotAPI]
    (rly : Relay l m l' m' s) (setup : l.RunSetup m)
    (D : Rod m P d (Columns q d V)) (v) (hf : Small l l' f) :
    Balanced D v l f := by
  obtain ⟨h,-,hp⟩ := hf
  have fw (w) : l.SlotOK w f :=
    { h with fits := Or.inr <| h.fits.resolve_left (by rw [hp]; norm_num) }
  have facts w := AtSlotAPI.facts setup false (fw w)
  refine ⟨⟨fun i => m.coh_twistMover .., fun i => rly.twist _ _⟩, fun i => rly.reflect _ _,
    fun i => (facts _).mover, fun i X => ?_⟩
  exact ((facts _).rank X).trans (by rw [hp, one_mul])

variable {N : S.N} {b : Cable p P (S.nIncl N)} {v : Place R}
variable {r : Label (S.nIncl N ⊗ₒ S.nIncl N) (Rotation V)} {F : Test (S.nIncl N) d V}
variable {ν : Measure (Pair q d V)} [U.CI] [RelRules p] [LiftRules p]
variable [Division.Laws] [PencilExtension.{0}] [FrameAPI] [Mix.FrameAPI]

theorem ticket_frame
    (h : Ready M s r F)
    (fit : Fits M s r F b v 0 1 D ν)
    (lp : Lit b r) (rt : Nonempty (Root b F)) (setup : l.RunSetup m)
    (facts : X.Facts l' s) (rate : X.shift = rate M j)
    (hf : Small l l' f) (y : Band.Meter N X (Columns q d V) f)
    (ha : GoodFrame s r (Band.frame y))
    (hu : ∃ u : Sight D b (D.test l 0 f) j, u.a = Band.frame y) :
    GoodSlot s r F M.exactSet (mat q f) f.moment j (Band.frame y) := by
  obtain ⟨u,e⟩ := hu
  rw [← e]
  have bg : EdgeBackground b r := fun E he => (lp E he).some.lifts
  apply ticket h setup fit rt bg hf.1 hf.2.2 u
  · rw [e]; exact ha.toValid
  · rw [e]; exact (facts.rank 0 hf.2.1 0).trans hf.2.2
  · rw [e]; exact unary_score rate facts hf.2.1 hf.2.2

variable [AtSlotAPI] [ParadeAPI] [ClearSplitAPI] [SlotAPI] [Nonempty d]


omit [Nonempty d] in
theorem Boards.attains
    {X : d → Parade L' ℓ G Unit}
    (rly : Relay l m l' m' s) (setup : l.RunSetup m) (setup' : l'.RunSetup m')
    (scope : S.DescentScope) (h : Ready M s r F)
    (fit : Fits M s r F b v 0 1 D ν) (lp : Lit b r) (rt : Nonempty (Root b F))
    (bd : Boards p m l l' v D.shift D.X X)
    (hx : ∀ j, (X j).Valid l' m' s) (rates : ∀ j, (X j).shift = rate M j) :
    (m'.heightRep s false).Attains q (Fintype.card d) := by
  obtain ⟨x,hc⟩ := bd
  obtain ⟨a,pin,same⟩ := fit.pin
  have ha j : GoodFrame s r (a j).a := ⟨(pin j).valid,h.valid,h.edge⟩
  have facts j := ParadeAPI.facts setup' h.valid (hx j)
  choose B hr using fun j => Band.ready (a j) (x := x j) fun _ => hc ..
  have meters f (hf : Small l l' f) := Band.meters hr ha same lp h.pos
    (fun j k => hc j k 0 0) (rly.balance setup D v hf) hf.2.1
    fun j => (facts j).horizontal 0 hf.2.1 (by rw [hf.2.2]; norm_num)
  choose y disp hu good sy using meters
  apply assemble scope rly.motion h _ rly.peaks (fun f hf j => Band.frame (y f hf j))
  · intro f hf j
    exact ticket_frame h fit lp rt setup (facts j) (rates j) hf _ (good f hf j) (hu f hf j)
  · exact fun hf => sy _ hf

  · intro f hf z hz j
    exact rly.paths (hx j) (B j) (hr j).valid hf.2.1 hf.2.2 z hz.2.1 hz.2.2
      _ _ (disp _ hf j) (disp _ hz j)

variable [Calibration] [DeviationAPI] [PaddingAPI] [SeatedAPI]

theorem Relay.attains
    (rly : Relay l m l' m' s)
    (runner : ScalarRunner p k l m sR l' m' s)
    (scope : S.DescentScope)
    (h : Stable M s r F b m v) :
    (m'.heightRep s false).Attains q (Fintype.card d) := by
  obtain ⟨D,ν,fit⟩ := h.fits
  obtain ⟨D',X,hf,bd,hx,hr⟩ := boards runner h.toReady
    (h.edge.splitsLater _ (Map.id_strong S) scope) fit
  exact bd.attains rly runner.left runner.right scope h.toReady hf (h.lift.lit h.edge) h.root hx hr

end

theorem Charter.exact
    [Division] [Division.Laws] [PencilExtension.{0}] [FrameAPI] [Calibration] [ClearSplitAPI]
    [SlotAPI] [Mix.FrameAPI] [DeviationAPI] [ParadeAPI] [AtSlotAPI] [SeatedAPI] [PaddingAPI]
    [RelAPI] [Charter] :
    Exact where
  attains scopeR scope runner stable := by
    exact (Charter.relay scopeR scope runner).attains
      (N := stable.edge.neutral.inN) runner scope stable

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
