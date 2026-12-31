module

public import OAI.NumberTheory.Langlands.AbelClimb
public import OAI.NumberTheory.Langlands.CatLimit
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.UFrame.Saturation
import OAI.NumberTheory.Langlands.MorMetric

/-!
# Climb in ranked ultralimits

We want a cocone receiving densely from a given tower. Any finite initial
piece can be sent to a later stage. Encode the unknown cocone by its apex
and a sequence of graph subobjects. The constraints can then use just
lattice operations, push/pull, and lengths; diagonalize.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

open Filter
open scoped Ac RankMetric Topology
open bip

namespace ClimbProof

section Test

variable {C : Ac} [Abel C]

theorem image_graph {X Y : C} (f : Mor X Y) :
    snd.push f.graph = f.range := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, Mor.mem_graph.mp hp⟩
  · rintro ⟨x, rfl⟩
    exact ⟨pair x (f x), by simp⟩

def pre {W X Y : C} (a : Mor W X) (G : Sb (bip X Y)) : Sb (bip W Y) :=
  (bip.map a (aid Y)).pull G

theorem pre_graph {W X Y : C} (a : Mor W X) (f : Mor X Y) :
    pre a f.graph = (a ≫ₐ f).graph := by
  ext
  simp [pre]

/-- Adjacent legs represented by roofs. -/
structure Steps (C : Ac) where
  X : ℕ → C
  R : ℕ → C
  src (n) : Mor (R n) (X n)
  tgt (n) : Mor (R n) (X (n + 1))

variable (s : Steps C)

/-- Bound on length; lower bounds on image lengths. -/
structure Goals where
  cap : ℝ
  stage : ℕ → ℕ
  bar : ℕ → ℝ

variable (d : Goals)

abbrev Graphs (Y : C) := ∀ n, Sb (bip (s.X n) Y)

variable [Measured C]

/-- Nonpositive iff the apex has length ≤ cap, the nth relation is
a graph, legs n and n + 1 match at the roof, and the nth rank constraint
holds. -/
def cost (Y : C) (G : Graphs s Y) (n : ℕ) : ℝ :=
  max (len C Y - d.cap) <|
  max (max ((len C).sbDist (fst.push (G n)) ⊤) ((len C).sbDist (G n ⊓ fst.ker) ⊥)) <|
  max ((len C).sbDist (pre (s.src n) (G n)) (pre (s.tgt n) (G (n + 1))))
    (d.bar n - (len C).sb (snd.push (G (d.stage n))))

theorem cost_test (Y G n) :
    cost s d Y G n ≤ 0 ↔
      len C Y ≤ d.cap ∧
      (G n).IsGraph ∧
      pre (s.src n) (G n) = pre (s.tgt n) (G (n + 1)) ∧
      d.bar n ≤ (len C).sb (snd.push (G (d.stage n))) := by
  simp [cost, ← Sb.dist_eq, Sb.isGraph_iff]

def Good (Y : C) (g : ∀ n, Mor (s.X n) Y) (n : ℕ) : Prop :=
  len C Y ≤ d.cap ∧
  s.src n ≫ₐ g n = s.tgt n ≫ₐ g (n + 1) ∧
  d.bar n ≤ (len C).rk (g (d.stage n))

theorem good_test (Y : C) (g : ∀ n, Mor (s.X n) Y) (n) :
    cost s d Y (fun i => (g i).graph) n ≤ 0 ↔ Good s d Y g n := by
  simp [cost_test, Good, pre_graph, Sb.isGraph_graph, image_graph, Length.rk,
    Mor.graph_injective.eq_iff]

end Test

universe u v
variable {I : Type u} {U : UFrame I}
  {C : I → Ac.{v}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable [Serre.Available.{max u v}]

local notation "P" => U.ranked C
local notation "A" => ULPlan.cat (U.ranked C)

structure RawSteps (U : UFrame I) (C : I → Ac.{v}) [∀ i, Abel (C i)] [∀ i, Measured (C i)] where
  X : ℕ → (U.ranked C).cat
  R : ℕ → (U.ranked C).cat
  src (n i) : Mor ((R n).rep i) ((X n).rep i)
  tgt (n i) : Mor ((R n).rep i) ((X (n + 1)).rep i)

variable (s : RawSteps U C) (d : Goals)

abbrev RawSteps.here (i : I) : Steps (C i) :=
  ⟨fun n => (s.X n).rep i, fun n => (s.R n).rep i, fun n => s.src n i, fun n => s.tgt n i⟩

abbrev RawSteps.lim : Steps A :=
  ⟨s.X, s.R, fun n => (P).map _ _ (s.src n), fun n => (P).map _ _ (s.tgt n)⟩

theorem sub_pre (W X Y : A) (a : ∀ i, Mor (W.rep i) (X.rep i))
    (G : ∀ i, Sb (bip (X.rep i) (Y.rep i))) :
    (P).sub (bip W Y) (fun i => pre (a i) (G i)) =
      pre ((P).map W X a) ((P).sub (bip X Y) G) := by
  unfold pre
  exact ((P).sub_pull (bip W Y) (bip X Y) (fun i => bip.map (a i) (aid (Y.rep i))) G).trans
    (congrArg (fun b => Mor.pull b ((P).sub (bip X Y) G))
      ((P).map_bip_map W X Y Y a (fun i => aid (Y.rep i))))

theorem transfer (Y : A) (G : ∀ i, Graphs (s.here i) (Y.rep i)) (n) :
    Tendsto (fun i => cost (s.here i) d (Y.rep i) (G i) n) U.f
      (𝓝 (cost s.lim d Y (fun j => (P).sub (bip (s.X j) Y) (fun i => G i j)) n)) := by
  have h := U.ranked_transfers C
  refine ((h Y).sub_const d.cap).max ((Tendsto.max ?_ ?_).max (Tendsto.max ?_ ?_))
  · have k := h.sbDist (s.X n) (fun i => fst.push (G i n)) (fun _ => ⊤)
    rw [(P).sub_push (bip (s.X n) Y), (P).sub_top] at k
    exact k
  · have k := h.sbDist (bip (s.X n) Y) (fun i => G i n ⊓ fst.ker) (fun _ => ⊥)
    rw [(P).sub_inf, (P).sub_ker _ (s.X n), (P).sub_bot] at k
    exact k
  · have k := h.sbDist (bip (s.R n) Y)
      (fun i => pre (s.src n i) (G i n))
      (fun i => pre (s.tgt n i) (G i (n + 1)))
    rw [sub_pre (s.R n) (s.X n) Y, sub_pre (s.R n) (s.X (n + 1)) Y] at k
    exact k
  · have k := h.sb Y (fun i => snd.push (G i (d.stage n)))
    rw [(P).sub_push (bip (s.X (d.stage n)) Y)] at k
    exact tendsto_const_nhds.sub k

abbrev Guess (i : I) := Σ Y : C i, Graphs (s.here i) Y

-- Finite feasibility in the limit yields finite approximate feasibility in the factors.
theorem finite_cost
    (feasible : ∀ m : ℕ, ∃ Y g, ∀ n ≤ m, Good s.lim d Y g n)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (b : ℕ) :
    ∀ᶠ i in U.f, ∃ p : Guess s i, ∀ m < b, ∀ n ≤ m,
      cost (s.here i) d p.1 p.2 n < a m := by
  obtain ⟨Y, g, hg⟩ := feasible b
  choose G hG using fun n => (P).sub_surjective (bip (s.X n) Y) (g n).graph
  have raw : ∀ᶠ i in U.f, ∀ m ∈ Set.Iio b, ∀ n ∈ Set.Iic m,
      cost (s.here i) d (Y.rep i) (fun j => G j i) n < a m := by
    refine (eventually_all_finite (Set.finite_Iio b)).mpr fun m hm =>
      (eventually_all_finite (Set.finite_Iic m)).mpr fun n hn => ?_
    have h := transfer s d Y (fun i j => G j i) n
    have e : (fun j => (P).sub (bip (s.X j) Y) (fun i => G j i)) = _ := funext hG
    rw [e] at h
    exact h.eventually (gt_mem_nhds (((good_test ..).mpr
      (hg n ((show n ≤ m from hn).trans (le_of_lt hm)))).trans_lt (ha m)))
  exact raw.mono fun i hi => ⟨⟨_, _⟩, hi⟩

variable [U.CI]

-- Converse via diagonalization, transferring the lengths for each cost separately.
theorem compact
    (feasible : ∀ m : ℕ, ∃ Y g, ∀ n ≤ m, Good s.lim d Y g n) :
    ∃ Y g, ∀ n, Good s.lim d Y g n := by
  obtain ⟨a, -, ha, ha'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let : ∀ i, Nonempty (Guess s i) := fun i => ⟨⟨0, fun _ => ⊥⟩⟩
  obtain ⟨p, hp⟩ := U.saturation_nat
    («P» := fun i m (p : Guess s i) => ∀ n ≤ m, cost (s.here i) d p.1 p.2 n < a m)
    (finite_cost s d feasible a ha)
  have ok : (P).ok (fun i => (p i).1) := by
    rw [U.ranked_ok]
    refine ⟨a 0 + d.cap, (hp 0).mono fun i hi => sub_le_iff_le_add.mp ?_⟩
    exact (le_max_left ..).trans (hi 0 le_rfl).le
  let Y := (P).obj _ ok
  let G : Graphs s.lim Y := fun n => (P).sub (bip (s.X n) Y) fun i => (p i).2 n
  have h (n) : cost s.lim d Y G n ≤ 0 := by
    refine ge_of_tendsto ha' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact le_of_tendsto (transfer s d Y (fun i => (p i).2) n) ((hp m).mono fun _ hi => (hi n hm).le)
  choose g hg using fun n => ((cost_test ..).mp (h n)).2.1.exists_graph
  refine ⟨Y, g, fun n => (good_test ..).mp ?_⟩
  rw [funext hg]
  exact h n

variable (U C)

public theorem _root_.OAI.NumberTheory.Langlands.UFrame.ranked_climb :
    Climb (len (U.ranked C).cat) (fun _ => True) := by
  intro r X _ cap f self comp thick
  -- Encode step arrows by roofs.
  choose R src tgt iso e using fun n => (P).roof (f (Nat.le_succ n))
  let s : RawSteps U C := ⟨X, R, src, tgt⟩
  change ∀ n, (s.lim.src n).IsIso at iso
  change ∀ n, s.lim.src n ≫ₐ f (Nat.le_succ n) = s.lim.tgt n at e

  obtain ⟨a, -, ha, ha'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose b hb using fun n => thick (a n) (ha n)
  let d : Goals := ⟨r, b, fun n => r - a n⟩

  have feas (m : ℕ) : ∃ Y g, ∀ n ≤ m, Good s.lim d Y g n := by
    let k := max (m + 1) ((Finset.range (m + 1)).sup b)
    let g (n : ℕ) : Mor (X n) (X k) := if h : n ≤ k then f h else 0
    refine ⟨X k, g, fun n hn => ⟨cap k, ?_, ?_⟩⟩
    · have h : n + 1 ≤ k := (Nat.succ_le_succ hn).trans (le_max_left ..)
      unfold g
      rw [dite_eq_left ((Nat.le_succ n).trans h), dite_eq_left h, ← e, Mor.seq_assoc, comp]
    · have h : b n ≤ k := (Finset.le_sup (Finset.mem_range.mpr
        (Nat.lt_succ_of_le hn))).trans (le_max_right ..)
      change _ ≤ (len A).rk (g (b n))
      unfold g
      rw [dite_eq_left h]
      exact hb n _ le_rfl _ h

  obtain ⟨Y, g, hg⟩ := compact s d feas
  have dense (ε : ℝ) (hε : ε > 0) : ∃ n, r - ε ≤ (len A).rk (g n) := by
    obtain ⟨m, hm⟩ := (ha'.eventually (gt_mem_nhds hε)).exists
    exact ⟨b m, (sub_le_sub_left hm.le _).trans (hg m).2.2⟩
  refine ⟨Y, g, le_antisymm (hg 0).1 ?_, ?_, dense⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := dense ε hε
    exact sub_le_iff_le_add.mp (hn.trans ((len A).rk_le_tgt _))
  · intro n m h
    induction m, h using Nat.le_induction with
    | base => rw [self, Mor.aid_seq]
    | succ m h ih =>
        have step : f (Nat.le_succ m) ≫ₐ g (m + 1) = g m := by
          apply (iso m).cancel_left.mp
          rw [← Mor.seq_assoc, e]
          exact (hg m).2.1.symm
        rw [← comp n m _ h (Nat.le_succ m), Mor.seq_assoc, step, ih]

end ClimbProof
end OAI.NumberTheory.Langlands
