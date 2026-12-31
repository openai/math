module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Canopy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
public import OAI.NumberTheory.Langlands.Signal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs

/-! # Transfer of reduced signal strengths through canopies -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
variable {A B C D : ∀ i, (R i).Bundle} {X Y Z W : S.Bundle}

section
variable {S : Arith} {X X' : S.C} [IsTorsion X] [IsTorsion X']
variable {ι : Type*} {Y Y' : ι → S.C}

lemma signal_sq (s : Finset ι) [∀ i, IsTorsion (Y i)]
    (f : ∀ i, Mor X (Y i)) (g : ∀ i, Mor X' (Y' i))
    {u : Mor X X'} (hu : u.Epic) (v : ∀ i, Mor (Y i) (Y' i))
    (eq : ∀ i ∈ s, u ≫ₐ g i = f i ≫ₐ v i) :
    signal s g ≤ signal s f ∧
      signal s f ≤ signal s g + ∑ i ∈ s, rk (v i).ker := by
  suffices signal s g = signal s (fun i => f i ≫ₐ v i) by
    rw [this]
    exact ⟨signal_seq_le _ _ _ fun _ _ => ⟨_,rfl⟩, signal_le_seq ..⟩
  have h : u.pull (s.inf fun i => (g i).ker) = s.inf fun i => (f i ≫ₐ v i).ker := by
    have e (t : Finset ι) (r : ι → Sb X') : u.pull (t.inf r) = t.inf fun i => u.pull (r i) := by
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert _ _ _ ih => rw [Finset.inf_insert,Finset.inf_insert,Mor.pull_inf,ih]
    rw [e]
    apply Finset.inf_congr rfl
    intro i hi
    rw [← eq i hi,Mor.ker_seq]
  have t := S.deg_pull_of_epic hu ⊤
  rw [Mor.pull_top,S.deg_top,S.deg_top] at t
  rw [signal_eq,signal_eq, ← h,rk_sb,rk_sb,t,S.deg_pull_of_epic hu]
  ring

end

namespace Canopy

variable (a : Canopy p A X) (b : Canopy p B Y) (c : Canopy p C Z) (d : Canopy p D W)
variable {f : ∀ i, Mor (A i).obj (B i).obj} {f' : Mor X.obj Y.obj}
variable {g : ∀ i, Mor (B i).obj (C i).obj} {g' : Mor Y.obj Z.obj}
variable [GoodModelAPI] {v : ∀ i, (R i).Place} {w : S.Place}
variable (e : PlaceBridge p v w)
variable (x y : ℝ)
local notation "D[" i "]" => Place.reduce (v i) x y
local notation "L" => w.reduce x y
include e

omit [GoodModelAPI] in
include a in
lemma tends_deg :
    Tendsto (fun i => (R i).deg (D[i] (A i).obj)) U.f (𝓝 (S.deg (L X.obj))) := by
  simp only [Place.deg_reduce, ← Bundle.rank_eq_rk]
  exact (e.weight.mul_const _).mul a.rank

omit [GoodModelAPI] e in
lemma win_epic :
    ∀ᶠ i in U.f, ((D[i]).map (a.pad i)).Epic :=
  a.onto.mono fun _ h => (Place.reduce_rightExact ..).map_epic h

omit [GoodModelAPI] in
lemma pad_loss :
    Tendsto (fun i => rk ((D[i]).map (a.pad i)).ker) U.f (𝓝 0) := by
  have h := (a.tends_deg e x y).sub (a.over.bare.tends_deg e x y)
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [a.win_epic (v := v) x y] with i hi
  have h := (R i).deg_pull_of_epic hi ⊤
  rw [Mor.pull_top,(R i).deg_top,(R i).deg_top] at h
  rw [h,add_sub_cancel_right]
  rfl

lemma signal_transfer
    {ι : Type*} (s : Finset ι)
    {B : ι → ∀ i, (R i).Bundle} {Y : ι → S.Bundle}
    (b : ∀ j, Canopy p (B j) (Y j))
    (f : ∀ j i, Mor (A i).obj (B j i).obj) (f' : ∀ j, Mor X.obj (Y j).obj)
    (h : ∀ j, a.Drops (b j) (f j) (f' j)) :
    Tendsto (fun i => signal s fun j => (D[i]).map (f j i)) U.f
      (𝓝 (signal s fun j => (L).map (f' j))) := by
  choose z hz he using h
  have step (t : Finset ι) :
      e.win a.over x y (fun i => t.inf fun j => ((D[i]).map (z j i)).ker) =
        t.inf fun j => ((L).map (f' j)).ker := by
    classical
    induction t using Finset.induction_on with
    | empty => simp only [Finset.inf_empty,e.win_top]
    | insert j _ _ ih =>
      simp only [Finset.inf_insert,e.win_inf,ih]
      rw [e.win_ker _ (b j).over, e.mor_reduce,he]
  have t : Tendsto (fun i => signal s fun j => (D[i]).map (z j i)) U.f
      (𝓝 (signal s fun j => (L).map (f' j))) := by
    simp only [signal_eq,rk_sb]
    rw [← step]
    exact (a.over.bare.tends_deg e x y).sub (e.tendsto_deg_win ..)
  have t' := t.add (tendsto_finsetSum s fun j _ => (b j).pad_loss e x y)
  simp only [Finset.sum_const_zero,add_zero] at t'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' t t'
  all_goals
    filter_upwards [a.win_epic (v := v) x y,
      (eventually_all_finset s).mpr (fun j _ => hz j)] with i epi eq
    have h := signal_sq s (fun j => (D[i]).map (f j i)) (fun j => (D[i]).map (z j i))
      epi (fun j => (D[i]).map ((b j).pad i))
      (fun j hj => by rw [← AF.map_seq,eq j hj,AF.map_seq])
  · exact h.1
  · exact h.2

variable {a b}

lemma Drops.loss (h : a.Drops b f f') :
    Tendsto (fun i => (v i).kerDeg x y (f i)) U.f (𝓝 (w.kerDeg x y f')) := by
  have t := (a.tends_deg e x y).sub (a.signal_transfer e x y {()} (fun _ => b)
    (fun _ => f) (fun _ => f') (fun _ => h))
  simp only [signal_eq,rk_sb,Finset.inf_singleton,sub_sub_cancel] at t
  exact t

lemma Drops.vanishes (h : a.Drops b f f') {d}
    (k : ∀ᶠ i in U.f, (v i).VanishesTo (f i) d) : w.VanishesTo f' d := by
  obtain ⟨z,hz,rfl⟩ := h
  intro u t le ht
  rw [← e.mor_reduce, ← e.mor_zero a.over b.over]
  apply e.mor_congr
  filter_upwards [k,hz,a.win_epic (v := v) u t] with i k hz epi
  apply epi.cancel.mp
  rw [← AF.map_seq,hz,AF.map_seq,k le ht,Mor.zero_seq,Mor.seq_zero]

end Canopy
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
