module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortBeacon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-! # Bridge for the moment/delay and lane width estimates -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec.Ports
open scoped ENNReal

namespace BSD.P4.Spec
open Depth P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound


open OpenPort

variable (R : Context)

namespace JumpBridge

open DockBridge

lemma moment_eq {X Y : E R} (f : X ⟶ Y) (y x) (p : Polynomial ℝ) :
    moment (f.mat y x) p = (dock R).moment f y x p := by
  rw [moment_eq_sum]
  rfl

omit R in
lemma pace_abs (i : ℤ) : |pace i| = pace i :=
  abs_of_nonneg (ell_nonneg _)

variable {a b : ℝ}

omit R in
abbrev tag (hab : a ≤ b) (c : ℝ) (i : ℤ) : Label :=
  ⟨a,b, Real.exp (c * (1 + pace i)), hab, Real.exp_pos _⟩

lemma tag_cruise (hab : a ≤ b) (c : ℝ) :
    Cruise pace (fun _ => a) (fun _ => b) (tag hab c) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  unfold tag
  dsimp
  growth_bound

lemma tag_regular (hab : a ≤ b) (c : ℝ) :
    Depth.Regular speed (tag hab c) := by
  refine ⟨.const .., .const .., ?_⟩
  simp only [Real.log_exp,pace]
  growth_bound

variable {X Y : ℤ → E R}

abbrev Ticking (a b : ℝ) (f : ∀ i, X i ⟶ Y i) :=
  Ticks speed pace (fun _ => a) (fun _ => b) (fun i => (f i).mat)

abbrev Form (X : ℤ → E R) := Format speed (fun i => (X i).toShape)

lemma ticking_iff (hab : a ≤ b) (f : ∀ i, X i ⟶ Y i) :
    Ticking R a b f ↔
      Form R X ∧ Form R Y ∧ (dock R).Delay a b f := by
  constructor
  · rintro ⟨l,hl,hf⟩
    obtain ⟨c,hc,k⟩ := hl.budget.bound
    simp only [pace_abs] at k
    refine ⟨hf.source,hf.target,c,hc,(weigh_iff _).mpr ?_⟩
    have h := hf.weaken (tag_regular hab c) (fun i =>
      ⟨(hl.a i).ge, (hl.b i).le, (le_abs_self _).trans (k i)⟩)
    have := h.entries.pmweight.tests.reindex
      (fun t : (dock R).Check a b X Y => ⟨⟨t.i,t.x,t.y⟩,t.p,t.bounded⟩)
    simp only [zero_add,moment_eq, abs_of_nonneg (Depth.Entry.param_nonneg ..)] at this
    exact this
  · rintro ⟨hx,hy,c,_,h⟩
    refine ⟨_,tag_cruise hab c,hx,hy,tag_regular ..,of_pmweight ?_⟩
    unfold PMWeight
    simp only [zero_add,moment_eq, abs_of_nonneg (Depth.Entry.param_nonneg ..)]
    have := ((weigh_iff _).mp h).reindex
      (fun t : PMTest (fun _ : MEntry (fun i => (X i).seq) (fun i => (Y i).seq) => a) (fun _ => b) =>
        ⟨t.i.i,t.i.x,t.i.y,t.p,t.ok⟩)
    exact this

open P3

structure ReadyPair (Q : Paired.Pair (E R) ℤ) : Prop where
  nonneg (i) : (Q.R i).toShape.Nonneg
  zero (i : ℤ) : i ≤ 0 → IsZero (Q.R i)
  slender : Slender Ban.rank pace speed (fun i => (Q.R i).seq.base)
  ticks : ∃ b : ℝ, ∀ t : Paired.Tag,
    Ticking R 5 b (fun i => (Q.blocks - Paired.Blocks.basic _).get t i)

lemma jumps_iff (Q : Pair (dock R)) :
    Q.Jumps ↔ ReadyPair R (recover Q) := by
  constructor
  · intro h
    refine ⟨h.nonneg,h.zero,?_,?_⟩
    · simp only [Slender,pace_abs]
      exact h.thin
    · obtain ⟨b,hab,ha,hb,hc,hp⟩ := h.delay
      have hf : Form R Q.R := (slowOver_iff ..).mp h.counts
      refine ⟨b,fun t => (ticking_iff R hab _).mpr ⟨hf, hf.reindex t.dst ?_, ?_⟩⟩
      · cases t <;> simp only [Paired.Tag.dst, speed, Int.cast_add, Int.cast_one] <;> growth_bound
      · cases t <;> simp
        · exact ha
        · exact hb
        · exact hc
        · exact hp
  · intro h
    obtain ⟨b,hb⟩ := h.ticks
    have hab : 5 ≤ b := (hb .p).ab 0
    have d t := ((ticking_iff R hab _).mp (hb t)).2.2
    refine ⟨h.nonneg,h.zero,(slowOver_iff ..).mpr (hb .p).source,
      ?_,b,hab,?_,?_,?_, d .p⟩
    · have := h.slender
      simp only [Slender,pace_abs] at this
      exact this
    · simpa using! d .a
    · simpa using! d .b
    · simpa using! d .c

end JumpBridge

lemma jumps_strict (Q : Pair (dock R)) (h : Q.Jumps) : Fold.Strict Ban.rank (recover Q) := by
  have k := (JumpBridge.jumps_iff R Q).mp h
  obtain ⟨_,ht⟩ := k.ticks
  exact strict_of_ticks k.nonneg k.slender ht

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
