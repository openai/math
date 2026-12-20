module

public import OAI.NumberTheory.BSD.C02.Compare.Header
public import OAI.NumberTheory.BSD.C02.Compare.Steam
public import OAI.NumberTheory.BSD.C02.Angle.Stamp
import OAI.NumberTheory.BSD.C02.Compare.StockProof

/-!
# Songs for comparison

The cost comparison we will prove, and reduction to the level problem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal

open RankCircuits Filter Topology Wisp
open Angle (kappa kappa_pos)

scoped instance (B : Bench) (v l t) : Dry (B.tariff v l t) := ⟨not_false⟩

/-- Prices of songs are observed as a marked bundle's prize. Important
uniformity of `size` across all parameters. We do not impose any bound
on the rents themselves. -/
structure Song (B : Bench) (A : Slot) where
  tone (J k d : ℝ) (l : Gear) (v : B.V) (t : Time) : Tone (B.K v) A
  size : ℝ
  motion : ∀ {J k}, 0 < J → 0 < k → ∀ l v t (P : HeckeWeil.T.Price Arena2 (B.tariff v l t)),
    Tone.Motion P (fun d => tone J k d l v t) size
  bill : ℝ → ℝ

variable {B : Bench} {ι : Type} [Fintype ι] {A : ι → Slot}

def Song.due {D : Slot} (x : Song B D) (J : ℝ) (l : Gear) :=
  (l:ℝ) * x.bill J / B.W / J

namespace Header

variable (h : Header A) (x : ∀ i, Song B (A i)) (S : Stock B)

def hear (J k d : ℝ) (l : Gear) (v : B.V) (q : Raw v) : ℝ :=
  h.prize (S.price v l q) (fun i => (x i).tone J k d l v q.1)

def listened (J k d : ℝ) (l : Gear) (m : S.run.All) : ℝ :=
  S.see (h.hear x S J k d l m.1) m.2

variable {J k d : ℝ} (hJ : 0 < J) (hk : 0 < k) (hd : 0 < d)
include hJ hk hd

theorem hear_bound (l : Gear) (v : B.V) (q : Raw v) :
    |h.hear x S J k d l v q| ≤ h.limit (fun i => (x i).size) :=
  (h.bound (fun i => ((x i).motion hJ hk l v _ _).good d hd)).2

theorem hear_bdd (l : Gear) (v : B.V) : RBdd (h.hear x S J k d l v) :=
  ⟨_, .of_forall fun _ _ => h.hear_bound x S hJ hk hd l v _⟩

theorem tends_listened (l : Gear) (m : S.run.All) :
    Tendsto (h.hear x S J k d l m.1) (S.run.filter m.1 m.2).toFilter
      (𝓝 (h.listened x S J k d l m)) :=
  S.tends_see (h.hear_bdd x S hJ hk hd l m.1) m.2

theorem listened_bdd (l : Gear) : Mean.Bounded (h.listened x S J k d l) :=
  ⟨_, fun m => le_of_tendsto (h.tends_listened x S hJ hk hd l m).abs
    (.of_forall (h.hear_bound x S hJ hk hd l m.1))⟩

omit hd in
theorem listen_antitone (l : Gear) :
    AntitoneOn (fun d => S.run.allMean.avg (h.listened x S J k d l)) (Set.Ioi 0) := by
  intro d hd d' hd' hdd'
  refine S.run.allMean.mono (h.listened_bdd x S hJ hk hd' l) (h.listened_bdd x S hJ hk hd l)
    (fun m => le_of_tendsto_of_tendsto (h.tends_listened x S hJ hk hd' l m)
      (h.tends_listened x S hJ hk hd l m) (.of_forall fun q => ?_))
  exact h.antitone (x := fun d i => (x i).tone J k d l m.1 q.1)
    (fun i => (x i).motion hJ hk _ _ _ (S.price m.1 l q)) hd hd' hdd'

end Header

structure Choir (S : Stock B) where
  sings {D : Slot} : Song B D → Prop
  compare {J : ℝ} (hJ : 2 ≤ J) (l₁ l₂ : Gear) (m : S.run.All)
    {ι : Type} [Fintype ι] {A : ι → Slot}
    (h : Header A) (x : ∀ i, Song B (A i)) (hx : ∀ i, sings (x i)) :
    h.listened x S J 1 1 l₁ m ≤
      S.run.allMean.avg (h.listened x S J (kappa J) (kappa J) l₂) +
        ∑ i, (x i).due J l₂

theorem Header.compare_of_level (S : Stock B) {J : ℝ} (hJ : 2 ≤ J) (l₁ l₂ : Gear)
    (v : B.V) (s : S.run.sample v)
    (h : Header A) (x : ∀ i, Song B (A i))
    (test : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in divF, ∀ m, S.pf.Part v m →
      reading (S.pf.market v m) (h.hear x S J 1 1 l₁ v) n ≤
        B.placeMean.avg (fun w => reading (S.bazaar w) (h.hear x S J (kappa J) 1 l₂ w) n)
          + (∑ i, (x i).due J l₂) + ε) :
    h.listened x S J 1 1 l₁ ⟨v,s⟩ ≤
      S.run.allMean.avg (h.listened x S J (kappa J) (kappa J) l₂) +
        ∑ i, (x i).due J l₂ := by
  have hp : 0 < J := by linarith
  have hk := kappa_pos hp
  have h1 : kappa J ≤ 1 := by
    unfold kappa Angle.eps
    rw [div_le_iff₀ (by norm_num), div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  refine le_trans ?_ (add_le_add (h.listen_antitone x S hp hk l₂ hk (by simp) h1) le_rfl)
  exact S.see_le (h.hear_bdd x S hp one_pos one_pos l₁ v) (h.hear_bdd x S hp hk one_pos l₂)
    s _ test

end OAI.NumberTheory.BSD.C02.Rehearsal
