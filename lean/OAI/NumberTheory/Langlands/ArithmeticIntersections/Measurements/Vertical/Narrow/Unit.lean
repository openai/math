module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Buy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.SupplyScalar

/-!
Buying a positive step in the unit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L M : Type}

variable [Finite L]
variable {c : LocalScene p N} {K J H : Kit c.s p N L}
variable {B : Set Var} {P : Policy c L} {e : Equiv.Perm Var} {S : Set (Offer c.s p N L)}
variable {d : Desk c L} {a b r : ℝ}
variable {x y : Probe c.D.data L} {z : State c.D.data L}

omit [Finite L] in
lemma Desk.Tests.after_add_H (hd : d.Tests P B K) (S) :
    (d.after (K.add S)).H = d.H.add
      ((fun a => a.pull d.g) '' ((fun a => a.rename d.e) '' S)) := by
  change d.H.union (d.image (K.add _)) = _
  rw [Desk.image, Kit.rename_add, Kit.pull_add, Kit.union_add]
  exact congrArg (Kit.add · _) hd.sub.union_right

variable [Process] [Helpers]

private lemma price_buy_one [Finite M] {P : Probe c.D.data M} {K : Kit c.s p N M}
    (x : Book N) (b : ℝ) {T} (hk : K.Good) (ht : T.Legal K.osc)
    (low : (total c P K T).price = ⊥) :
    (total c P (K.add {⟨x, b, 1⟩}) T).price = ⊥ := by
  rw [total_add_singleton hk (by exact proper_one) ht, Probe.price_iSup]
  refine bot_unique (iSup_le fun m => ?_)
  rw [Offer.powers_tray]
  let A : Tray c.s p M := Tray.powers b 1 m
  obtain ⟨r, hr⟩ := (Set.finite_range A.score).bddAbove
  have h (i) : Available c P K ⟨x, A.score i - r, A.val i⟩ := by
    rw [show A.val i = 1 from one_pow _]
    exact (Available.one hk).lower (sub_nonpos.mpr (hr ⟨_, rfl⟩))
  refine (Probe.price_mono (total_tray_loss hk ht h)).trans ?_
  simp [low]

omit [Process] [Helpers] [Finite L] in
lemma Desk.Tests.base_step (hd : d.Tests P B K) (x : Book N) (b) (q) :
    (d.after (K.add {Offer.step c.frame x 1 b q})).base =
      total c d.bg (d.H.add {⟨x, (q:ℝ)*b, 1⟩}) d.T := by
  change total c d.bg _ d.T = _
  rw [hd.after_add_H, Set.image_singleton, Set.image_singleton,
    Offer.rename_step, Offer.pull_step]
  rw [show (fun l => MvPolynomial.rename d.e ((1 : Signal p L) l)) ∘ d.g = 1
    from funext fun _ => map_one _, Offer.step, power_one]

omit [Finite L]
lemma buy_step_unit (hk : K.Good) (x : Book N) (b) (q)
    (h : ∀ d : Desk c L, d.Tests P B K → d.base.price = ⊥ ∨ d.base.price = ⊤) :
    Buy P B K {Offer.step c.frame x 1 b q} 0 := by
  have o : K.Open 1 := ⟨0, Kit.live_one.isHere⟩
  refine Buy.of_bound hk (hk.add o.legal_step) (.add (.step x o b q)) fun d hd => ?_
  simp only [EReal.coe_zero, add_zero]
  rw [hd.base_step]
  rcases h d hd with k|k
  · rw [price_buy_one _ _ hd.good hd.legal k]
    exact bot_le
  · rw [k]; exact le_top

lemma no_step_unit (hd : d.Tests P B K) (lo : d.base.price ≠ ⊥) (hi : d.base.price ≠ ⊤)
    (x : Book N) : ¬ Buy P B K {Offer.step c.frame x 1 2 1} 1 := by
  intro h
  have u := h.bound hd
  rw [hd.base_step, NNRat.cast_one, one_mul] at u
  let J := d.H.add {⟨x, 2, 1⟩}
  have g : J.Good := hd.good.add (Kit.legal_singleton.mpr proper_one)
  have s : d.base.price ≤ (total c d.bg J d.T).price := Probe.price_mono total_add
  have k : Available c d.bg J ⟨x, 2, 1⟩ := .of_mem g (.inr rfl)
  have t := total_tray_loss (P := d.bg) (x := x) (A := Tray.one) (d := -2)
    g hd.legal (fun _ => by simpa using k)
  rw [Tray.one_stamp, total_one_pair g hd.legal] at t
  have v := s.trans (Probe.price_mono t)
  rw [Probe.price_shift] at v
  have hb := v.trans (add_le_add_left u _)
  rw [← EReal.coe_toReal hi lo, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hb
  linarith

end Narrow

namespace Narrow.Family.World

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {A : Family p N κ} {u v w : A.World}

variable [Process] [Helpers]

lemma Active.limit (h : w.Active) (x : Book N) (g : w.Read x 1 3) : False := by
  obtain ⟨n, s, i, d, hd, lo, hi⟩ := ((g 2 (by norm_num) 1 1 zero_lt_one).and h).exists
  exact no_step_unit hd lo hi _ (s i)

end Narrow.Family.World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
