module

public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Pos.Diag
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.C06.Pair.SourceAPI
public import OAI.NumberTheory.BSD.C06.Pair.Spec
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Spec
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Ambient
public import OAI.NumberTheory.BSD.Central.Arith.Build
public import OAI.NumberTheory.BSD.Central.Arith.Pull

import OAI.NumberTheory.BSD.C03.Slope.HN
import OAI.NumberTheory.BSD.C06.Lex.WidthPush
import OAI.NumberTheory.BSD.C06.PLim.Euler
import OAI.NumberTheory.BSD.C06.Pair.Config
import OAI.NumberTheory.BSD.C06.Pair.Fleet
import OAI.NumberTheory.BSD.C06.Pair.Tests
import OAI.NumberTheory.BSD.C06.Pair.TrialLength
import OAI.NumberTheory.BSD.C06.Poly.Basic
import OAI.NumberTheory.BSD.C06.Poly.EulerMore
import OAI.NumberTheory.BSD.C07.Pair.Mean.Slopes
import OAI.NumberTheory.BSD.C14.Dual.Sat
import OAI.NumberTheory.BSD.C14.Dual.Strict
import OAI.NumberTheory.BSD.Cat.AddEquivalence
import OAI.NumberTheory.BSD.Central.Arith.Diag
import OAI.NumberTheory.BSD.Central.Arith.Trim

noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C06.Pair
open ShaFiniteness Stage AC AG EP
open Filter Topology
open scoped ComplexOrder ENNReal

/-! ## The common extension -/

variable {E : Geo}
variable {S T : ArithSys} {c : Color} {ι : Type}

/-- The desired neutral module in T. -/
def Here [Fintype ι] (E : Geo) (T : ArithSys) (A : Span c ι) : Prop :=
  ∃ N : LexMod (widthChart E A.scope) T.A.N,
    N.IsLinear T.k.N.toScalars ∧ N.GoodPD ∧ Shine A N.volEuler

theorem frame (h : ∀ c n, ∃ A : Span c (Fin (n+1)), Here E T A) :
    Frame.Input E T.rankStage := by
  refine ⟨gleam, gleam_pos, fun c n => ?_⟩
  obtain ⟨A,N,L,G,H⟩ := h c n
  refine ⟨A.edges, by simp [A.card_edges], A.edges_color, A.edges_disjoint, ?_⟩
  rw [A.edges_scope]
  exact ⟨N,L,G,H.diag,H.tests⟩

theorem Here.reflect [Fintype ι] {A : Span c ι} (h : Here E T A) (e : S.Ext T)
    [e.F.C.Full] [e.F.C.EssSurj] : Here E S A := by
  obtain ⟨N,L,G,H⟩ := h
  let l : LexMod.Link e.F.N (N.push e.F.N.inverse) N := {
    app := fun _ => (e.F.N.counitLink _).iso
    naturality := fun _ _ _ => (e.F.N.rel_inverse _).comm
  }
  exact ⟨_, l.reflect_isLinear e.linear.N L, l.reflect_goodPD G,
    l.volEuler_push_eq e.F.N.vol_obj ▸ H⟩

theorem prod_volEuler [EulerAPI] {C : Stage} {J : Scope}
    {F G : LexMod (widthChart E J) C} (h : F.HasGood) (k : G.HasGood) :
    (F.prod G).volEuler = F.volEuler + G.volEuler := by
  apply LexMod.volEuler_eq (F.volEuler_on.add G.volEuler_on)
  filter_upwards [h.eventually_volEuler, k.eventually_volEuler] with W h k
  rw [Poly.add_apply, h, k]
  exact AdditiveInvariant.vol.prod _ _

structure Fleet.Bright [Fintype ι] [DecidableEq ι] (S : ArithSys) {A : Span c ι}
    (f : Fleet E A S.A) (p : Nat.Primes) : Prop where
  sound : f.Sound S.k.G
  shine (x : Double p) : Shining A x.δ (blend (f.poly x.lo) (f.poly x.hi))

section
variable [_root_.OAI.NumberTheory.BSD.AG.EncodeAPI]
  [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI] [_root_.OAI.NumberTheory.BSD.AG.stage.SetupAPI]
  [_root_.OAI.NumberTheory.BSD.AG.stage.PDDAPI] [_root_.OAI.NumberTheory.BSD.LexSiteAPI]
  [_root_.OAI.NumberTheory.BSD.LexCogenAPI] [_root_.OAI.NumberTheory.BSD.EP.EulerAPI]

section
variable [Fintype ι] [DecidableEq ι] {A : Span c ι} {f : Fleet E A S.A}
variable {u : Ultrafilter ℕ} (P : ArithSys.Transport u (fun _ => S) T)

include P

theorem one_limit {δ s : ℕ → ℚ} (x : ∀ n, Single (δ n) (s n))
    (h : f.Sound S.k.G) (fi : Fine u δ) (li : f.Light u x) :
    ∃ N : LexMod (widthChart E A.scope) T.A.N,
      N.IsLinear T.k.N.toScalars ∧ N.GoodPD ∧
      Tendsto (fun n => (2 : ℝ)⁻¹ • f.poly (x n)) u (𝓝 N.volEuler) := by
  obtain ⟨N,L,G,⟨l⟩⟩ := h.limit x fi li P.F P.linear.G
  refine ⟨N,L,G,?_⟩
  obtain ⟨_,d,rfl⟩ := A.dock_nonempty
  rw [← (N.rootLink _).volEuler_push_eq T.A.nG.vol_obj]
  exact (l.tendsto_volEuler_one P.F.limit (Eventually.of_forall fun n => h.dock_good (x n) d)).congr
    (fun n => h.circle_euler (x n))

theorem both_limits (hu : (u : Filter ℕ) ≤ atTop) {p} (h : f.Bright S p) :
    Here E T A := by
  obtain ⟨x,fi,li,li'⟩ := h.sound.select p u hu
  obtain ⟨N,L,G,t⟩ := one_limit P _ h.sound fi li
  obtain ⟨N',L',G',t'⟩ := one_limit P _ h.sound fi li'
  refine ⟨N.prod N', L.prod L', G.prod G', ?_⟩
  rw [prod_volEuler G.hasGood G'.hasGood]
  exact fi.shine (fun n => h.shine (x n)) (t.add t')

end

/-- Choose a common limit system and produce each frame there
independently (in particular, thresholds need not be synchronized
across frames). -/
theorem arrive [ArithSys.Build] [ArithSys.Pull] [S.A.Dense] [S.A.Trimmed]
    (h : ∀ c n, ∃ (A : Span c (Fin (n+1))) (f : Fleet E A S.A) (p : Nat.Primes), f.Bright S p) :
    ∃ T : ArithSys, Nonempty (S.Ext T) ∧ T.A.Dense ∧ T.A.Trimmed ∧ Frame.Input E T.rankStage := by
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let : UFree u := UFree.of_nat hu
  obtain ⟨T,P,-⟩ := ArithSys.exists_limit u (fun _ => S)
  refine ⟨T.trim, ⟨P.diagId.narrow⟩, inferInstance, inferInstance, frame ?_⟩
  intro c n
  obtain ⟨A,_,_,bright⟩ := h c n
  exact ⟨A, (both_limits P hu bright).reflect T.trimExt⟩

end

/-! ## Paying for the conjunctions

Use the mean fee bound on **individual** cone diagonals, then cost
subadditivity for the conjunction across edges. The arithmetic grid
is deep enough in width to apply with the chosen windows, because of
the margin in `Forecast.deep`.
-/

theorem tally_bound {A : AC} {B : A.Bundle} (h : B.SlopesGE 0)
    (X : ι → B.DCut) (J : Finset ι) (hJ : J.Nonempty) :
    (B.cost (J.inf X)).toENNReal ≤ ∑ i ∈ J, (B.cost (X i)).toENNReal := by
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons i J _ _ ih =>
    rw [Finset.inf_cons, Finset.sum_cons]
    have hc := (le_add_of_nonneg_right (h.cost_nonneg _)).trans (B.cost_submod (X i) (J.inf X))
    exact (WithTop.toENNReal_mono hc).trans (WithTop.toENNReal_add_le.trans (add_le_add le_rfl ih))

open C07
variable [RFClosed]
namespace Source
variable [Fintype ι]
variable (D : Source S E c ι)

/-- Cost of the total conjunction. -/
def total (δ) (d : Dock ι) : Fee δ :=
  fun _ x => ((D.board x d.a d.b).obj.cost (D.diags x d.a d.b Finset.univ)).toENNReal

/-- Cost of the single-edge diagonal. -/
def tally (δ) (d : Dock ι) (i : ι) : Fee δ :=
  fun _ x => ((D.board x d.a d.b).obj.cost (D.diag x d.a d.b i)).toENNReal

variable {D} {δ : ℚ}

theorem total_le [SlotAPI] [Nonempty ι] (d : Dock ι) (s) (x : Single δ s) :
    D.total δ d s x ≤ ∑ i, D.tally δ d i s x := by
  dsimp only [total, tally]
  simpa [diags_eq, iInf_subtype, Finset.inf_eq_iInf] using
    tally_bound ((D.board x d.a d.b).slopesGE le_rfl) (D.diag x d.a d.b) Finset.univ Finset.univ_nonempty

variable [BoardAPI] [MeanAPI]
variable (hD : D.Valid) (g : Forecast δ)
include hD

theorem cheap_tally (d : Dock ι) (i) :
    Cheap g (scaled (Fintype.card ι) (D.tally δ d i)) := by
  obtain ⟨K,hK⟩ := hD.packet
  refine cheap_single d i (meanMul auxCurve K) fun σ => ?_
  let x := g.last σ
  let B := D.board x d.a d.b
  have h := d.ready x.small ∅
  have hmean : B.ForMean .full K := ⟨⟨_, hK⟩, (hD.board x h).pd, (hD.board x h).pos, rfl⟩
  have deep : g.stop σ ≤ B.crit (.axis i) i / 4 := by
    rw [le_div_iff₀ (by norm_num), mul_comm, Board.crit, D.span x h]
    exact (g.deep d i σ).le
  have bound := hmean.diag (PktMode.full.column_axis i) i 0 x.slope (g.step_pos σ) (g.step_lt σ).le deep
  refine ⟨fun e => (B.obj.cost (B.diag (.axis i) i 0 x.l e)).toENNReal, fun _ _ => le_rfl, ?_, ?_⟩
  · rw [g.window_eq]
    exact bound.measurable
  · rw [g.window_eq]
    have h' := bound.lintegral_le
    rw [D.span x h, hD.rank x h] at h'
    exact h'

theorem cheap_total [SlotAPI] [Nonempty ι] (d : Dock ι) :
    Cheap g (scaled (Fintype.card ι) (D.total δ d)) :=
  cheap_combined (D.tally δ d) (cheap_tally hD g d) (total_le d)

end Source

/-! ## Bright fleets of matched cones -/

namespace Source
variable [Fintype ι] (A : Span c ι) {δ s : ℚ}

def fleet (D : Source S E c ι) (A : Span c ι) : Fleet E A S.A where
  ambient x := (D.coupled A x).F
  cut x := D.cut A x Finset.univ

variable {D : Source S E c ι} [SourceAPI] (hD : D.Valid)
include hD

omit [SourceAPI] hD in
theorem spin (x : Single δ s) (a b) :
    (x.spin A).wt (A.diag a b) = (D.coupled A x).wt (s • a) ((x.r*s) • b) :=
  D.pulled A x a b

theorem bill (δ : ℚ) (d : Dock ι) :
    (D.fleet A).bill δ d = D.total δ d := by
  funext s x
  have m := (SourceAPI.law hD A x).display (d.ready x.small Finset.univ)
  dsimp only [Fleet.bill, Single.spot, Dock.width, total]
  rw [spin A (D := D)]
  apply congrArg WithTop.toENNReal
  exact Eq.trans (congrArg _ m.dmap.symm) (m.iso.cost_dmap _)

variable [DecidableEq ι]

theorem sliver (x : Single δ s) (f : Focus ι) :
    Sliver A δ f (D.poly A x f.pair) ((D.fleet A).poly x) := by
  have m := SourceAPI.law hD A x
  refine ⟨m.diagLaw _, fun h => m.diff (Finset.subset_univ _) h, fun z hz => ?_⟩
  obtain ⟨u,rfl⟩ : ∃ u : ℤˣ, z = (u : ℤ) := by
    rcases hz with rfl|rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  rw [Focus.mixed, m.real, Poly.zero_apply]

variable [AmbientAPI] [SlotAPI] [BoardAPI] [MeanAPI] [Nonempty ι]

theorem bright (p : Nat.Primes) (g : auxCurve.Good p) (i : p.val % 4 = 3) :
    (D.fleet A).Bright S p where
  sound := {
    linear x := (hD.coupled A x).linear.gen
    lit x _ _ h := by
      have m := (SourceAPI.law hD A x).display h
      refine ⟨A.diag_goodIn .., ?_, ?_⟩
      · rw [spin A (D := D)]
        exact m.ambient.gen
      · rw [spin A (D := D)]
        exact m.good
    law x := (SourceAPI.law hD A x).diagLaw _
    slopes x d := by
      have m := (SourceAPI.law hD A x).display (d.ready x.small Finset.univ)
      rw [Single.spot, Dock.width, spin A (D := D)]
      exact m.iso.slopesGE_iff.mpr ((D.board x _ _).slopesGE le_rfl)
    cheap g d := by
      rw [bill A hD]
      exact cheap_total hD g d
  }
  shine x := by
    refine shining x.lo.small ((SourceAPI.law hD A x.lo).diagLaw _)
      ((SourceAPI.law hD A x.hi).diagLaw _) (fun f => ⟨_, _, sliver A hD _ _, sliver A hD _ _, ?_⟩)
    rintro rfl
    exact SourceAPI.ice hD A p g i _ _ x.cross f

end Source

variable [SourceAPI] [AmbientAPI] [SlotAPI] [BoardAPI] [MeanAPI]
variable [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI] [stage.PDDAPI] [LexSiteAPI] [LexCogenAPI]
variable [EulerAPI] [ArithSys.Build] [ArithSys.Pull]

public theorem paired : Theorem where
  build E S dense trim marked := by
    let p : Nat.Primes := ⟨7, by decide⟩
    have g : auxCurve.Good p := by
      refine ⟨by decide, ?_⟩
      rw [auxCurve_a, auxCurve_b]
      decide
    apply arrive
    intro c n
    obtain ⟨_, -, h⟩ := marked c
    obtain ⟨X, v, μ, t⟩ := h (Fin (n+1))
    let D : Source S E c (Fin (n+1)) := ⟨X, μ⟩
    have hD : D.Valid := ⟨⟨_, v⟩, t⟩
    obtain ⟨A⟩ := Span.exists_span c (Fin (n+1))
    exact ⟨A, D.fleet A, p, Source.bright A hD p g (by decide)⟩

end OAI.NumberTheory.BSD.C06.Pair
