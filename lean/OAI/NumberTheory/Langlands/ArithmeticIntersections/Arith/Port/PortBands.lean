module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Band
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Port.Sender
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithBs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-!
Covering bundles in ultralimits already by pointwise bounded-slope sequences.
-/

@[expose] public section

noncomputable section
open scoped OAI.NumberTheory.Langlands.Ac
open Filter Topology
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Port

variable {I : Type} {U : UFrame I} {R S : Arith}


theorem ui_dom {R' : Arith} [Coherent R] [Coherent R']
    {A : I → R.Bundle} {B : I → R'.Bundle}
    (u : UI U (R := fun _ => R) A)
    (rk : ∀ i, (B i).rank ≤ (A i).rank)
    (esc : ∀ i t, (B i).escape t ≤ (A i).escape t) :
    UI U (R := fun _ => R') B := by
  refine UI.of_escape ?_ fun ε hε => ?_
  · obtain ⟨c,h⟩ := u.rank
    exact ⟨c, h.mono fun i hi => (rk i).trans hi⟩
  · obtain ⟨t,h⟩ := (u.eventually_escape ε hε).exists
    exact ⟨t, h.mono fun i hi => (esc i t).trans hi⟩

private abbrev Ui (U : UFrame I) (A : I → R.Bundle) := UI U (R := fun _ => R) A

private theorem ui_sub [Coherent R] (A B D : I → R.Bundle)
    {f : ∀ i, Mor (A i).obj (B i).obj} {g : ∀ i, Mor (B i).obj (D i).obj}
    (h : ∀ i, ShortExactA (f i) (g i))
    (he : ∀ i t, (B i).degree.profit t = (A i).degree.profit t + (D i).degree.profit t)
    (u : Ui U B) : Ui U A ∧ Ui U D := by
  have r i : (B i).rank = (A i).rank + (D i).rank := by
    simpa only [Bundle.rank_eq_rk] using R.rk_exact (h i)
  have e i t : (B i).escape t = (A i).escape t + (D i).escape t := by
    have d : (B i).deg = (A i).deg + (D i).deg := R.deg_exact (h i)
    unfold Bundle.escape Bundle.dNeg
    simp only [Bundle.dPlus_eq_profit]
    rw [r,d,he,he]
    ring
  constructor
  · refine ui_dom u (fun i => ?_) fun i t => ?_
    · rw [r]; exact le_add_of_nonneg_right (R.rank_nonneg _)
    · rw [e]; exact le_add_of_nonneg_right ((D i).escape_nonneg _)
  · refine ui_dom u (fun i => ?_) fun i t => ?_
    · rw [r]; exact le_add_of_nonneg_left (R.rank_nonneg _)
    · rw [e]; exact le_add_of_nonneg_left ((A i).escape_nonneg _)

private theorem zero_lim {p : Passage U (fun _ => R) S}
    {A : I → R.Bundle} {B : S.Bundle} (b : Bridge p A B)
    {ε : I → ℝ} (he : Tendsto ε U.f (𝓝 0)) (hr : ∀ i, (A i).rank < ε i) :
    IsZeroA B.obj := by
  have h₁ := le_of_tendsto_of_tendsto' b.tendsto_rank he (fun i => (hr i).le)
  rw [Bundle.rank_eq_rk] at h₁
  have := S.rk_eq_zero.mp (h₁.antisymm (S.rk_nonneg _))
  exact S.isZero_bundle_torsion

theorem bs_bridge [Coherent R] {p : Passage U (fun _ => R) S}
    {ε : I → ℝ} (he : Tendsto ε U.f (𝓝 0)) (he₀ : ∀ i, 0 < ε i)
    {A : I → R.Bundle} {B : S.Bundle} (b : Bridge p A B) :
    ∃ A' : I → R.Bundle, (∀ i, (A' i).BoundedSlopes) ∧ Nonempty (Bridge p A' B) := by
  choose d hh hl using fun i => (A i).exists_band (he₀ i)
  obtain ⟨uh,up⟩ := ui_sub (fun i => (d i).high) A (fun i => (d i).piece)
    (fun i => (d i).up) (fun i => (d i).up_profit) b.ui
  obtain ⟨um,ul⟩ := ui_sub (fun i => (d i).mid) _ (fun i => (d i).low)
    (fun i => (d i).down) (fun i => (d i).down_profit) up
  have s := (p.bridge uh).mor_short b (p.bridge up) (.of_forall fun i => (d i).up)
  have t := (p.bridge um).mor_short (p.bridge up) (p.bridge ul) (.of_forall fun i => (d i).down)
  have e := Mor.isIso_iff.mpr ⟨s.exact.monic_iff.mpr
    ((zero_lim (p.bridge uh) he hh).eq_from _), s.epic⟩
  have o := Mor.isIso_iff.mpr ⟨t.monic,
    t.exact.epic_iff.mpr ((zero_lim (p.bridge ul) he hl).eq_to _)⟩
  exact ⟨_, fun i => (d i).bounded, ⟨(p.bridge um).via (o.iso.trans e.iso.symm)⟩⟩

variable [BsClosed R] (p : Passage U (fun _ => R) S)

@[instance_reducible]
def manifest (p : Passage U (fun _ => R) S) : FullSub (Ac.pi fun _ : I => R.Bs) where
  mem A := UI U (R := fun _ => R) (fun i => bsBundle (A i))
  zero := p.closed.zero
  add := p.closed.bip

instance : (manifest p).MulClosed := ⟨p.closed.tensor⟩
instance : (manifest p).UnitClosed := ⟨p.closed.unit⟩

@[instance_reducible]
def here : Sender p (manifest p) where
  via := R.bs.inclT
  ui A := A.2

variable [Coherent R]

theorem diag : HasDiag (manifest p) := fun X => UI.const U (bsBundle X)

theorem here_onto {L : Arith} {s : Map S L} (l : ALim U (fun _ => R) s) [U.CI] :
    (here l.pass).ship.EssSurj := by
  intro B
  obtain ⟨_,⟨b⟩⟩ := l.exists_bridge B
  obtain ⟨g,h⟩ := UFrame.CI.exists_tendsto U
  obtain ⟨ε,_,pos,he⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  obtain ⟨A,hA,⟨a⟩⟩ := bs_bridge (he.comp h) (fun i => pos _) b
  exact ⟨⟨fun i => (A i).inBs (hA i), a.ui⟩, ⟨isoObj a.iso⟩⟩
