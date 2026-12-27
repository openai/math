module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.RefinedPort
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RefinedImpl

/-! # Window actions, refined -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Refinement
open P2 Realization SharedCat TowerEnd
open scoped Cut

variable {R : Realization} [R.World] {z : ℝ}

variable {p : Nat.Primes} (M : Refinement R z p p) (n : ℕ)

variable {I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
  {x : ℝ}

local notation "P[" B "]" => R.apply (p.val ^ n) (M.palettePlus n (AxBlock.s B))

theorem windowProof (B : AxBlock (Axis z) I) (i : I) :
    ∃ A, Broadcast ((atlas (RefinedPole p)).rays I Seam) P[B] (R.hub p)
        (M.windowPort p n B i rfl) A ∧ A.TowerStamp n P[B] := by
  exact M.refinedProof n B i

variable (B : AxBlock (Axis z) I)

/-- Window action at one axis of the refined frame. -/
def windowActs (i : I) :
    WindowActions p (TowerEnd ((M.fplus n).mat B) [window p i 1]) :=
  (M.windowProof n B i).choose

lemma windowStamp (i : I) :
    (M.windowActs n B i).TowerStamp n P[B] :=
  (M.windowProof n B i).choose_spec.2

lemma broadcast (i : I) (hi : (B.k i).val = x) :
    Broadcast ((atlas (RefinedPole p)).rays I Seam) P[B] (R.hub p)
      (M.windowPort p n B i hi) (M.windowActs n B i) := by
  subst x
  exact (M.windowProof n B i).choose_spec.1

lemma window_comm {i j : I} (ne : i ≠ j) (k l) :
    Comm ((M.windowActs n B i).eval k) ((M.windowActs n B j).eval l) :=
  (M.broadcast n B i rfl).comm (M.broadcast n B j rfl)
    (M.window_regular₂ p n B p ne 1 1)
    (fun _ _ _ _ => M.fan_commute _ _ n rfl rfl ne) k l

lemma window_fan {i j : I} (ne : i ≠ j) (hj : (B.k j).val = x) {d} (g : R.OSat x d) (k) :
    CommSat ((M.windowActs n B i).eval k) (M.fan g n B j) :=
  (M.broadcast n B i rfl).commSat _ (fun _ _ => M.fan_commute _ _ n rfl hj ne) k

lemma window_pFan (q : Nat.Primes) {i j : I} (ne : i ≠ j)
    (hj : (B.k j).val = x) (f : R.pSmall q x) (k) :
    Comm ((M.windowActs n B i).eval k) ((M.windowPort q n B j hj).pFan f) :=
  (M.broadcast n B i rfl).comm_of_commSat (M.window_regular₂ p n B q ne 1 1) _
    (fun _ _ => M.pFan_commSat q n B ne.symm hj rfl f _) k

variable {B} {C : AxBlock (Axis z) J} {D : AxBlock (Axis z) K}

lemma window_grow (a : I ↪ J) (h : B.Sub a C) (i : I) :
    (M.windowActs n B i).Rel (M.windowActs n C (a i)) ((M.fplus n).grow a h).TowerRel :=
  (M.broadcast n B i rfl).towerRel (M.broadcast n C (a i) (h.ord.eq i))
    (M.sound_grow n a h) (fun _ _ => M.fan_grow _ n a h rfl)

variable (a : I ↪ K) (b : J ↪ K) (h : B.Sub a D) (k : C.Sub b D) (hd : Disjoint B.s C.s)

lemma window_stack_left {t} (hc : Concentrated ((M.fplus n).mat B) t) (j : J) :
    (M.windowActs n C j).Rel (M.windowActs n D (b j))
      (((M.fplus n).stack a b h k hd).left hc).TowerRel :=
  (M.broadcast n C j rfl).towerRel (M.broadcast n D (b j) (k.ord.eq j))
    (M.sound_stack_left n a b h k hd hc)
    (fun _ _ => M.fan_stack_left _ n a b h k hd rfl hc)

lemma window_stack_right {t} (hc : Concentrated ((M.fplus n).mat C) t) (i : I) :
    (M.windowActs n B i).Rel (M.windowActs n D (a i))
      (((M.fplus n).stack a b h k hd).right hc).TowerRel :=
  (M.broadcast n B i rfl).towerRel (M.broadcast n D (a i) (h.ord.eq i))
    (M.sound_stack_right n a b h k hd hc)
    (fun _ _ => M.fan_stack_right _ n a b h k hd rfl hc)

lemma window_agree (B : AxBlock (Axis z) I) (i : I) :
    (R.windowActs p n B.ord i).Rel (M.windowActs n B i)
      (M.agreeTxn n B).TowerRel :=
  (R.broadcast p n B.ord i rfl).towerRel (M.broadcast n B i rfl)
    (M.sound_agree n B) (fun _ _ => M.fan_agree _ n rfl)

lemma window_red {m n : ℕ} (h : m ≤ n) (B : AxBlock (Axis z) I) (i : I) :
    (M.windowActs n B i).Rel (M.windowActs m B i) (M.redTxn h B).TowerRel :=
  (M.broadcast n B i rfl).towerRel (M.broadcast m B i rfl)
    (M.sound_red h B) (fun _ _ => M.fan_red _ h rfl)

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
