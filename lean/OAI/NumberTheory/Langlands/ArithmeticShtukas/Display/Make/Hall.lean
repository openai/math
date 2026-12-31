module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Haze
import OAI.NumberTheory.Langlands.UFrame.Diagonal
import OAI.NumberTheory.Langlands.Wires.Extension

/-!
Restriction to haze; completeness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter bip
open scoped Topology
variable [Serre.Available.{0}] [Brew]

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {I : Type} {U : UFrame I}
local notation "bb" => fun _ : I => B
local notation "E" => U.brew bb
local notation "see" => U.pass bb

variable {X Y : (U.brew fun _ => B).N} {d ε : ℝ}
local notation "K0" => Choir.dewning P a U
local notation "aa" => fun _ : I => a.g.brew (fun _ => B)
local notation "A" => U.brew aa

open Wires.Subsystem

variable (P a U) in
structure Hall where
  law : P.Law
  prep : Preparation P a
  room : (K0).haze.Placement (E).W.rank
  scalars : room.Scalars

namespace Hall

theorem exists_hall [RestrictionKit.{0}] [U.CI] (l : P.Law) (p : Preparation P a)
    (sep : Separable a P) : Nonempty (Hall P a U) := by
  obtain ⟨r⟩ := RestrictionKit.restrict (Choir.enough l sep p) (E).W.rank Choir.rank_dewning
  obtain ⟨s⟩ := RestrictionKit.scalars (K0).central r
  exact ⟨⟨l, p, r, s⟩⟩

variable (M : Hall P a U)
abbrev C : Ac := M.room.toEnv.D
abbrev W : Wires (E).N M.C := M.room.wires
local notation "λ₀" => M.room.mm
local notation "L" => M.room.extn

lemma haze_iff (p : Sb ((A).W.eval d ((K0).F X))) :
    (∃ f : Panel P U X d, f.fog a = p) ↔ ∃ q, (L).sub q = p := M.room.sub_iff _

lemma lift (f : Panel P U X d) : ∃ p, (L).sub p = f.fog a :=
  (M.haze_iff _).mp ⟨f, rfl⟩

lemma has (p : Sb (M.W.eval d X)) : ∃ f : Panel P U X d, f.fog a = (L).sub p :=
  (M.haze_iff _).mpr ⟨p, rfl⟩

lemma has_level [U.CI] (p : Sb (M.W.eval d X)) :
    ∃ f : Panel P U X d, f.Level a ∧ f.fog a = (L).sub p := by
  obtain ⟨f, h⟩ := M.has p
  rw [← h]
  exact f.flatten M.law M.prep

lemma riff (m : Riff P U X Y) :
    ∃ n, (λ₀).app n = (K0).mat m :=
  (M.room.through_iff _).mp ((K0).through m)

variable [ExtensionKit.{0, 0}]

lemma sub_inj : Function.Injective ((L).sub (X := X) (d := d)) :=
  (L).sub_injective M.room.scales one_ne_zero

lemma arr_inj {e} : Function.Injective ((L).arr (X := X) (Y := Y) (d := d) (c := e)) :=
  (L).arr_injective M.room.scales one_ne_zero

lemma sub_rk (p : Sb (M.W.eval d X)) : rk ((L).sub p) = rk p :=
  ((L).sb_sub M.room.scales p).trans (mul_one _)

lemma arr_rk {e} (f : Mor (M.W.eval d X) (M.W.eval e Y)) :
    (len _).rk ((L).arr f) = (len _).rk f :=
  ((L).rk_arr M.room.scales f).trans (mul_one _)

lemma sub_dist (p q : Sb (M.W.eval d X)) : dist ((L).sub p) ((L).sub q) = dist p q := by
  simp only [dist_formula, gap, ← (L).sub_inf, sub_rk]

variable [U.CI]

private lemma limit (p : ℕ → Sb (M.W.eval d X)) (hp : CauchySeq p) :
    ∃ q, Tendsto p atTop (𝓝 q) := by
  let w (i) (f g : Form P (see i X) d) := dist (f.val (dew P a)) (g.val (dew P a))
  have T (f g : Panel P U X d) :
      Tendsto (fun i => w i (f.cell i) (g.cell i)) U.f
        (𝓝 (dist (f.fog a) (g.fog a))) := (K0).value_dist f g
  choose f hf using fun n => M.has (p n)
  have h (ε : ℝ) (he : 0 < ε) :
      ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ᶠ i in U.f, w i ((f m).cell i) ((f n).cell i) < ε := by
    obtain ⟨N, h⟩ := Metric.cauchySeq_iff.mp hp ε he
    exact ⟨N, fun m hm n hn =>
      (T _ _).eventually (gt_mem_nhds (by rw [hf, hf, sub_dist]; exact h m hm n hn))⟩
  obtain ⟨g, hg⟩ := U.cauchy_diagonal zero_lt_one w (fun n => (f n).cell) h
  obtain ⟨q, hq⟩ := M.lift ⟨g⟩
  refine ⟨q, Metric.tendsto_atTop.mpr fun ε he => ?_⟩
  obtain ⟨N, hg⟩ := hg (ε/2) (half_pos he)
  refine ⟨N, fun m hm => ?_⟩
  rw [← M.sub_dist, ← hf, hq]
  exact (le_of_tendsto (T _ _) ((hg m hm).mono fun _ => le_of_lt)).trans_lt (half_lt_self he)

lemma complete : LengthComplete M.C := by
  refine lengthComplete_iff.mpr fun V => Metric.complete_of_cauchySeq_tendsto ?_
  intro p hp
  obtain ⟨d, X, f, h⟩ := M.W.cover V
  obtain ⟨q, hq⟩ := M.limit (f.pull ∘ p) (f.lipschitzWith_pull.uniformContinuous.comp_cauchySeq hp)
  exact ⟨f.push q,
    ((f.continuous_push.tendsto q).comp hq).congr fun n => h.push_pull (p n)⟩

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
