module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.OrdinaryBridge


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Realization
open P3 SharedCat TowerEnd

variable (R : Realization) [R.World] (p : Nat.Primes) (n : ℕ)

variable {I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
  {x : ℝ}

local notation "m" => p.val^n
local notation "P[" B "]" => R.apply m (R.paletteMod m (AxBlock.s B))

variable (B : AxBlock ℝ I)

/-- Window action at one axis of the ordinary frame at a p-primary level. -/
def windowActs (i : I) :
    WindowActions p (TowerEnd ((R.framem m).mat B) [window p i 1]) :=
  (R.windowProof p n B i).choose

lemma windowStamp (i : I) :
    (R.windowActs p n B i).TowerStamp n P[B] :=
  (R.windowProof p n B i).choose_spec.2

lemma broadcast (i : I) (hi : B.k i = x) :
    Broadcast ((atlas Pole).rays I Seam) P[B] (R.hub p)
      (R.windowPort p m B i hi) (R.windowActs p n B i) := by
  subst x
  exact (R.windowProof p n B i).choose_spec.1

lemma window_comm {i j : I} (ne : i ≠ j) (k l) :
    Comm ((R.windowActs p n B i).eval k) ((R.windowActs p n B j).eval l) :=
  (R.broadcast p n B i rfl).comm (R.broadcast p n B j rfl)
    (R.window_regular₂ p m B p ne 1 1)
    (fun _ _ _ _ => R.fan_commute _ _ m rfl rfl ne) k l

lemma window_fan {i j : I} (ne : i ≠ j) (hj : B.k j = x) {d} (g : R.OSat x d) (k) :
    CommSat ((R.windowActs p n B i).eval k) (R.fan g m B j) :=
  (R.broadcast p n B i rfl).commSat _ (fun _ _ => R.fan_commute _ _ m rfl hj ne) k

lemma window_pFan (q : Nat.Primes) {i j : I} (ne : i ≠ j)
    (hj : B.k j = x) (f : R.pSmall q x) (k) :
    Comm ((R.windowActs p n B i).eval k) ((R.windowPort q m B j hj).pFan f) :=
  (R.broadcast p n B i rfl).comm_of_commSat (R.window_regular₂ p m B q ne 1 1) _
    (fun _ _ => R.pFan_commSat q m B ne.symm hj rfl f _) k

variable {B} {C : AxBlock ℝ J} {D : AxBlock ℝ K}

lemma window_grow (a : I ↪ J) (h : B.Sub a C) (i : I) :
    (R.windowActs p n B i).Rel (R.windowActs p n C (a i)) ((R.framem m).grow a h).TowerRel :=
  (R.broadcast p n B i rfl).towerRel (R.broadcast p n C (a i) (h.eq i))
    (R.sound_grow m a h) (fun _ _ => R.fan_grow _ m a h rfl)

variable (a : I ↪ K) (b : J ↪ K) (h : B.Sub a D) (k : C.Sub b D) (hd : Disjoint B.s C.s)

lemma window_stack_left {t} (c : Concentrated ((R.framem m).mat B) t) (j : J) :
    (R.windowActs p n C j).Rel (R.windowActs p n D (b j))
      (((R.framem m).stack a b h k hd).left c).TowerRel :=
  (R.broadcast p n C j rfl).towerRel (R.broadcast p n D (b j) (k.eq j))
    (R.sound_stack_left m a b h k hd c)
    (fun _ _ => R.fan_stack_left _ m a b h k hd rfl c)

lemma window_stack_right {t} (c : Concentrated ((R.framem m).mat C) t) (i : I) :
    (R.windowActs p n B i).Rel (R.windowActs p n D (a i))
      (((R.framem m).stack a b h k hd).right c).TowerRel :=
  (R.broadcast p n B i rfl).towerRel (R.broadcast p n D (a i) (h.eq i))
    (R.sound_stack_right m a b h k hd c)
    (fun _ _ => R.fan_stack_right _ m a b h k hd rfl c)

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
