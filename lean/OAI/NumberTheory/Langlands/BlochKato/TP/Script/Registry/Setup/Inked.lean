module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Plan
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scroll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Binomial.RealInk

import OAI.NumberTheory.Langlands.BlochKato.TP.Motion
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Setup.Binomial
import OAI.NumberTheory.Langlands.BlochKato.TP.Binomial.Transfer

/-! # Read marker subsystem from pad formation -/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Setup

open Pad Binomial Spec Spec.Word ED Filter Poles

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]

def inkUp (i : ℕ) : (ℝ × (ℕ →₀ ℝ)) →ₗ[ℝ] Cost P where
  toFun t := inkFee i t.1 t.2
  map_add' x y := by
    apply cost_ext
    · intro j
      simp [inkFee_fst]
    · intro q
      simp [inkFee_snd]
      split <;> simp
  map_smul' r x := by
    apply cost_ext
    · intro j
      simp [inkFee_fst, Finsupp.single_apply, -smul_eq_mul]
    · intro q
      simp [inkFee_snd]

def prices (s : Setup P V) (i : ℕ) : Prices (Cost P) where
  up := inkUp i
  principal a := poi i (s.principal a)
  shift j := mark P (i,j) (1,-1)

variable [Division] [TorsionData] [AddCommGroup V]
  {s : Setup P V}

theorem charged (hs : s.Regulated) {i n : ℕ} (hi : i < n) :
    (s.contact i).Charged (s.prices i) n (fun _ => True) (charge s.h)
      (fun q => q ∈ s.eqnAt n) where
  letter _ _ := ⟨trivial,rfl⟩
  eqn q hq := (s.mem_eqnAt ..).mpr ⟨.binomial hq, s.bin_levels hi hq⟩
  scalar a _ _ r _ := by
    change Pinned _ _ _ (Token.move i ((r : ℝ) • s.principal a))
      ((r : ℝ) • poi i (s.principal a))
    rw [← map_smul, ← hs.offset a r]
    let p := Poles.offset ((r : ℝ) • s.principal a)
    refine ⟨trivial,?_,.move i (-p),trivial,?_,?_⟩
    · simp [charge]
    · simp [charge,p]
    · exact (s.mem_eqnAt ..).mpr ⟨.driver (.inverse _ _), by
        simp [vars_diff, Token.level]; exact hi⟩
  marker j hj r _ := by
    change Pinned _ _ _ (Token.marker i j r) ((r : ℝ) • mark P (i,j) (1,-1))
    rw [← map_smul]
    refine ⟨trivial,?_,.marker i j (-(r : ℝ)),trivial,?_,?_⟩
    · simp [charge, Prod.smul_mk]
    · rw [← map_neg]
      simp [charge, Prod.smul_mk]
    · exact (s.mem_eqnAt ..).mpr ⟨.marker .., by
        simp [vars_diff, Token.level]; exact ⟨hi,hj⟩⟩

public theorem inked (hs : s.Regulated) {A w} (X : Cosmic A w s.script) (i : ℕ) :
    ∃ f : Film → ℝ → X.R,
      (RealInk.mk (fun x c => Stamp X.B X.E c x) (inkFee i)
        (fun a => poi i (s.principal a)) (fun j => mark P (i,j) (1,-1)) f).Realized := by
  let p : Relay (Token P V) X.R (Cost P) :=
    ⟨X.stream, fun _ => True, fun x c => Stamp X.B X.E c x⟩
  have hp : p.Valid (fun _ _ => True) (charge s.h) (fun n q => q ∈ s.eqnAt n) := by
    constructor
    · exact fun hx hy => Stamp.mul hx hy
    · intro t _ _ _ ha ht
      exact ⟨trivial, X.broadcasting.static t, X.broadcasting.fixed t,
        X.broadcasting.mem ha (ht.mono fun _ h => h.2)⟩
    · intro q _ hq
      refine X.broadcasting.eval q (hq.mono fun n h R _ g hg => ?_)
      exact (eval_reletter (fun t : ℕ → Token P V => t n) g q).symm.trans (hg _ h)
  exact Binomial.transfer hp (s.contact i) (s.prices i)
    ((eventually_gt_atTop i).mono fun _ hi => charged hs hi)
