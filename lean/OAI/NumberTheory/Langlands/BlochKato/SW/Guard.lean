module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Chisel
public import OAI.NumberTheory.Langlands.Permit
import OAI.NumberTheory.Langlands.BlochKato.PlanRead
import OAI.NumberTheory.Langlands.BlochKato.Script.Chart

/-!
# Prefix guard

The seed and shell give coercivity. Broadcasts are acts with correct
notations, rig budget, price lower bound, and guard.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Analysis.Langlands

open _root_.MeasureTheory Filter Cal Probability.Langlands.Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open EN Lab Assay
open scoped RealInnerProductSpace

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} [Fintype T]
  {r : Roll K} {k : ℕ} {E : Engine (B.C.surface r k)}

/-- An act on tape. -/
abbrev Show (B : Movie K n 1) (E : Engine (B.C.surface r k)) (T : Type) [Fintype T] :=
  Act E.remote (Tape B T k)

variable {A : Show B E T}

def charge (A : Show B E T) (j) :=
  (E.remote.test j).capacity (A.rig j)

structure Broadcast (H : Hall B T) (d : Drum T) (A : Show B E T) : Prop where
  notated : H.Notated A.s
  valid : A.plan.Valid
  passive : ∃ z, A.rig = E.remote.tens z 0
  cost : d.pay n ≤ E.cost A.plan
  charge (j) : charge A j ∈ Set.Icc 0 (block n * H.cap)
  guard (ε : ℝ) : 0 < ε → ε ≤ 1 → E.PrefixBound (WordsLab B k)
    (PinsLab B T k) A.plan (1 + ε^2) ε H.t⁻¹

lemma plan_valid (h : A.Valid) : A.plan.Valid := by
  refine ⟨h.relOnly, fun i _ => h.axisOnly i, ?_, fun i _ => ?_⟩
  · rw [Act.plan_rel]; funext; simp [Script.relOnly]
  · rw [Act.plan_axis]; funext; simp [Script.axisOnly]

namespace Hall.Notated

lemma rel_plan (e : H.Notated A.s) :
    A.plan.rel.rel = H.sound .rel :=
  (Script.rel_relOnly_read A.s).trans e.rel

end Hall.Notated

lemma Hall.Notated.axis_plan (e : H.Notated A.s) (i j p) :
    (A.plan.axis i j).axis i p = H.sound (.axis i p) := by
  rw [Act.plan_axis,Script.axis_axisOnly_read,ite_eq_left rfl,e.axis]

private lemma detect {s : T} (er : (H.seat s).patch = .rel) (el : (H.seat s).low = true)
    (z : Patch.rel.X B.C k) (y : Payload B k)
    (hy : blowUp n (B.Y.O k (Patch.rel.label z)) *ᵥ y ≠ 0) :
    (H.seat s).depth .rel z ≤ H.sound .rel z (y,0) (0,0) := by
  refine (H.head fun _ => Patch.rel.label z).at_le (y,0) (0,0) (H.temps _ z) (c:=(s,false)) ?_
  simp only [Hall.head,Head.feed,mulVec_zero]
  suffices H.sample (s,false) (Patch.rel.label z) *ᵥ y ≠ 0 by
    exact fun e => this (add_right_cancel e)
  simp only [Hall.sample, Bool.false_eq_true, ite_false, Seat.colored,
    Seat.signal, er,Seat.right,el,Bool.not_true,Bool.and_false,blowUp_smul,smul_mulVec]
  intro e
  apply hy
  let u := (H.seat s).twist B (Patch.rel.label z)
  rw [← inv_smul_smul u (_ *ᵥ _), Units.smul_def u,e,smul_zero]

private lemma detect_prefix (seed : H.Seeded) (e : H.Notated A.s)
    (hk : 1 ≤ k) (ε : ℝ) :
    E.PrefixRel B.D n 1 (PinsLab B T k) A.plan (1 + ε^2) H.t⁻¹ hk := by
  obtain ⟨δ,hd,hr,s,er,el,g,i,hg,w,b⟩ := seed
  refine ⟨B.Y,δ,g,hd.le,hr k hk,i,hg, w.trans ?_,?_⟩
  · rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (integral_nonneg hg) hd.le) (le_add_of_nonneg_right (sq_nonneg _))
  · rw [e.rel_plan]
    exact Eventually.of_forall fun z hz y hy => (b k z hz).trans (detect er el z y hy)

set_option backward.isDefEq.lazyProjDelta false in
lemma Stock.guard [Engine.PrefixAPI] {d : Drum T} {f : ∀ k, T → Age (B.C.G k)} {L : ℝ} {ρ : ℕ → ℝ}
    (st : Stock H r (ρ B.d) d f L)
    (e : H.Notated A.s) (hp : A.plan.Valid)
    (hk : 1 ≤ k) (hw : E.Works) (hs : E.SplitOK)
    {q : E.remote.Refs (Voice B k)} (g : E.Grants B.enc ρ L (WordsLab B k) q)
    (rig : A.rig = E.remote.tens q 0)
    (ε : ℝ) (he : 0 < ε) (le : ε ≤ 1) :
    E.PrefixBound (WordsLab B k) (PinsLab B T k) A.plan (1 + ε^2) ε H.t⁻¹ := by
  refine Engine.prefix_bound hk hw hs ?_ (.inl (detect_prefix st.seeded e hk ε))
  refine ⟨posB ε, he, hp, ⟨L, st.positive.le, ?_, q,rig,g.positive,g.shell⟩, ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 1 + ε^2 + ε ≤ 3 by nlinarith)
      (finsum_nonneg fun p => (logPrime_pos p.1).le)) st.positive.le) st.cost
  · rw [e.rel_plan]
    exact Eventually.of_forall fun z => st.sound.veil (k:=k) .rel z
  · intro i j p
    rw [e.axis_plan]
    exact Eventually.of_forall fun z => st.sound.veil (k:=k) (.axis i p) z

end OAI.NumberTheory.Langlands.BlochKato.SW
