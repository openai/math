module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Join.Finite
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Join.Peak
import OAI.NumberTheory.Langlands.BlochKato.TP.Cell.Axis
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

/-!
# Pressure estimate on all trials

Choose depths uniformly, with small total (use a very negative q depth).
The resulting kernel top cohomology costs no more than that on the row
containing the root, where Pressure applies.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
namespace Join
open DC Function Finset

variable {R : Type} [Ring R]

open scoped ENNReal
variable {E : Point}

private theorem cone_bound {L M : DC E.R} (f : L ⟶d M) (d : ℤ) (v : L.Van (d+1)) :
    E.length (f.fiber.H (d+1)) ≤ E.length (M.H d) :=
  (E.length_equiv (f.cone.shiftH (-1) (d+1) d (by omega))).le.trans
    (E.length_le_of_surjective (f.coneIn.H d)
      (fun _ ↦ (f.exact_coneBd d (d+1) rfl _).mp (v.allEq _ _)))

private theorem axis_bound (C : Cell E.R ℕ) (r : ℕ) (d : ℤ)
    (v : (C.side0 r).total.Van (d+1)) :
    E.length (C.total.H (d+1)) ≤ E.length ((C.side1 r).total.H d) := by
  obtain ⟨f,b,-⟩ := C.exists_axis r
  exact (E.length_le_of_injective (f.H _) (f.quasi_of_bijective b _).1).trans
    (cone_bound _ d v)

variable {U : Type} [Preorder U] {I : Finset ℕ}

private theorem ext {S T : Strip U ℕ}
    (l : ∀ t, S.live t ↔ T.live t)
    (a : ∀ t p q, S.area t p = T.area t q) : S = T := by
  cases S; cases T
  dsimp at l a
  have e := funext (fun t ↦ propext (l t))
  cases e
  congr
  exact funext fun t ↦ funext fun p ↦ a t p p

private theorem top (X : Sys E.R U) (B : Board U I) (S : Strip U ℕ)
    (r : ℕ) (hr : r ∈ I) (d : ℤ) (size : d+1 = I.card)
    (live : ∀ t, (Play I (insert r t) ∧ r ∉ t) ↔ S.live t)
    (a : ∀ t p q, B.area (insert r t) p = S.area t q) :
    E.length (((X.cell B.scene).total).H (d+1)) ≤ E.length (((X.cell S).total).H d) := by
  let S0 : Strip U ℕ := {
    live := fun t ↦ Play I t ∧ r ∉ t
    mid := fun p q h k ↦ ⟨B.scene.mid p.1 q.1 h k, fun e ↦ q.2 (k e)⟩
    area := fun t p ↦ B.area t p.1
    anti := fun p q ↦ B.anti p.1 q.1 }
  let S1 : Strip U ℕ := {
    live := fun t ↦ Play I (insert r t) ∧ r ∉ t
    mid := fun p q h k ↦ ⟨B.scene.mid p.1 q.1
      (insert_subset_insert r h) (insert_subset_insert r k), fun e ↦ q.2 (k e)⟩
    area := fun t p ↦ B.area (insert r t) p.1
    anti := fun p q h ↦ B.anti p.1 q.1 (insert_subset_insert r h) }
  have e : S1 = S := ext live (fun t _ q ↦ a t _ q)
  rw [← e]
  apply axis_bound (X.cell B.scene) r d
  change (X.co S0).Van (d+1)
  apply van_of
  intro x
  funext t p
  have ne : d+1 ≠ t.card := by
    obtain ⟨q,k⟩ := p.down
    have lt : t.card < I.card :=
      card_lt_card ⟨q.sub,fun s ↦ k (s hr)⟩
    omega
  rw [Sys.cell_p,ite_eq_right ne]
  rfl

variable {h : ℝ} {ι : Type} [Fintype ι]
  {N : Net E.R h ι} {P : Sys E.R Area} {L : ι → Sys E.R Area}
  {pay : ∀ i, (L i).Hom P}
  {b : ℕ → ℝ} {m : ℕ → ℝ} {A : Win → ℝ → Prop}
  {d : ℕ} {C : Peak d}

structure Depths (N : Net E.R h ι) (C : Peak d) where
  stair (i : ι) : Stair (N.vault i) C.cap (d+1)

namespace Depths
variable (Z : Depths N C) (W : Trial C b)

def stage (n : ℕ) (i : ι) := (Z.stair i).d n

def Deep (i : ι) : Prop :=
  ∃ low, Lift (N.vault i) C.cap low ∧ ∀ n, low ≤ Z.stage n i

private theorem find (C : Peak d) (g : N.Green b) (q : ι) (goal : ℝ) :
    ∃ Z : Depths N C, (∀ i, i ≠ q → Z.Deep i) ∧ ∀ n, ∑ i, Z.stage n i ≤ goal := by
  classical
  choose low hl using fun i ↦ lift (g.deep i) C.pos
  choose z hz using fun i ↦ Stair.high (g.deep i) C.pos (d+1) (low i)
  let H := ∑ i ∈ univ.erase q, (z i).d 0
  obtain ⟨u,hu⟩ := Stair.low (g.deep q) C.pos (d+1) (goal-H)
  let Z : Depths N C := ⟨Function.update z q u⟩
  have other (i) (ne : i ≠ q) (n) : Z.stage n i = (z i).d n := by simp [stage,Z,ne]
  refine ⟨Z,fun i ne ↦ ⟨_,hl i,fun n ↦ by rw [other i ne]; exact hz i n⟩,fun n ↦ ?_⟩
  have l : Z.stage n q ≤ goal - H := by simpa [stage,Z] using hu n
  have r : ∑ i ∈ univ.erase q, Z.stage n i ≤ H :=
    sum_le_sum (fun i hi ↦ by
      rw [other i (mem_erase.mp hi).1]
      exact (z i).anti (Nat.zero_le n))
  rw [← add_sum_erase _ _ (mem_univ q)]
  exact (add_le_add l r).trans (by rw [sub_add_cancel])

variable (high : 2*C.cap < h)

def kit : Kit N W.plan where
  sh := W.brief high
  depth s := Z.stage (W.rank s)
  safe i := (Z.stair i).safe (F := W.plan) W.bound _ _ W.rank_le (fun _ _ ↦ W.rank_mono)

omit [Fintype ι] in
theorem clears {i} (deep : Z.Deep i) :
    (Z.kit W high).Clears i C.cap := by
  obtain ⟨low,l,a⟩ := deep
  exact ⟨low,l,fun _ _ ↦ a _⟩

private theorem top_kernel (sm : W.star.Short h) :
    E.length ((Z.kit W high).kernel.H (d+1)) ≤
      E.length ((N.collect.ker.cell
        (N.ins W.star W.star.leaves sm (Z.stage (d+1)))).total.H d) := by
  apply top N.collect.ker (Z.kit W high).board
    (N.ins W.star W.star.leaves sm (Z.stage (d+1))) W.r (mem_insert_self ..)
    d (by rw [W.card]; simp)
  · intro t
    change _ ↔ t ⊆ W.star.leaves
    rw [W.leaves]
    refine ⟨fun p i hi ↦ ?_,fun s ↦
      ⟨⟨insert_nonempty ..,insert_subset_insert W.r s⟩,
        fun h ↦ W.ne (s h)⟩⟩
    rcases mem_insert.mp (p.1.sub (mem_insert_of_mem hi)) with rfl|h
    · exact (p.2 hi).elim
    exact h
  · intro t p q
    have a : W.fan (insert W.r t) p = W.star.prune (W.star.leaves \ t) := by
      rw [Trial.fan,dite_eq_left (mem_insert_self ..)]
      refine Fan.eq_of ?_ rfl rfl
      rw [Fan.face_prune sdiff_subset]
      change insert W.r t = W.I \ _
      change t ⊆ W.star.leaves at q
      rw [W.leaves] at q ⊢
      rw [Trial.I, insert_sdiff_of_notMem _ (by simp [W.ne]), Finset.sdiff_sdiff_eq_self q]
    exact congrArg₂ (Net.Key.mk (N := N)) (Subtype.ext a)
      (congrArg Z.stage (by simp [Trial.rank]))


end Depths

open Filter

private theorem uniform_surj (C : Peak d) (press : N.Pressure b m A)
    (high : 2*C.cap < h) :
    ∃ K : ℝ, ∀ Z : Depths N C, (∀ n, ∑ i, Z.stage n i ≤ -K) →
      ∀ W : Trial C b, (Z.kit W high).Covers := by
  choose f hf using press.surj
  let w : ℕ → Win := fun
    | 0 => C.w
    | i+1 => C.hall.win i
  have ev : ∀ᶠ K in atTop, ∀ i ∈ range (d+3), ∀ j ∈ range (d+2),
      f (w i) j ≤ K :=
    (eventually_all_finset ..).mpr fun _ _ ↦ (eventually_all_finset ..).mpr
      fun _ _ ↦ eventually_ge_atTop _
  obtain ⟨K,hK⟩ := ev.exists
  refine ⟨K,?_⟩
  intro Z small W s p
  have size := (card_le_card p.sub).trans W.card.le
  obtain ⟨i,hi,uses⟩ : ∃ i < d+3, ∀ j, (W.fan s p).win j = w i := by
    unfold Trial.fan
    split
    · exact ⟨0,by omega,fun _ ↦ rfl⟩
    · have := Hall.stage_le 0 p
      rw [W.card] at this
      exact ⟨Hall.stage 0 W.I s + 1,by omega, fun _ ↦ rfl⟩
  have k : (W.fan s p).leaves.card < d+2 :=
    lt_of_le_of_lt (card_le_card (erase_subset _ _)) (by rw [W.face]; omega)
  exact hf (w i) _ (W.fan s p) (W.brief high s p) rfl
    (fun j _ ↦ uses j) (fun j hj ↦ W.bandwidth j (p.sub ((W.face _ _).le hj))) _
    ((small _).trans (neg_le_neg (hK i (mem_range.mpr hi) _ (mem_range.mpr k))))

theorem estimate (C : Peak d) (high : 2*C.cap < h)
    (M : N.Model P L pay)
    (p : P.Palm b h) (l : ∀ i, (L i).Palm b h)
    (g : N.Green b) (press : N.Pressure b m A)
    (q : ι)
    (hd : 3 ≤ d) (a : ℝ) (pos : 0 < a) (sm : a ≤ 1) (allow : A C.w a) :
    ∃ δ D : ℝ, 0 < δ ∧ ∀ W : Trial C b, W.γ < δ →
      E.length (P.formal.H d ⧸ ((pay q).formal.H d).range) ≤
        ENNReal.ofReal ((D * W.γ^d + m d * a^2 * W.γ^(d-1)) /
          (W.e^2 * (1-W.γ)^d)) := by
  obtain ⟨K,surj⟩ := uniform_surj C press high
  obtain ⟨J,cost⟩ := press.bound C.w d hd C.mass a pos sm allow
  obtain ⟨Z,deep,s⟩ := Depths.find C g q (min (-K) (-J))
  obtain ⟨δ,D,hδ,t⟩ := cost (Z.stage (d+1)) ((s _).trans (min_le_right ..))
  refine ⟨δ,D,hδ,?_⟩
  intro W tiny
  obtain ⟨spr⟩ := W.spring high
  have v := (Z.kit W high).bound M spr p l g
    (surj Z (fun n ↦ (s n).trans (min_le_left ..)) W) q
    (fun i ne ↦ Z.clears W high (deep i ne)) d _ (by rw [W.card]; simp) rfl
  have sh : W.star.Short h := fun _ _ ↦ C.short C.cap_w high
  apply (v.trans (Z.top_kernel W high sh)).trans
  rw [← W.root]
  apply t W.γ W.gamma_pos tiny W.star sh
  · rw [W.leaves,W.size]
  · exact fun _ _ ↦ rfl
  · exact W.bandwidth _ (mem_insert_self ..)
  · rw [W.leaves]
    exact W.leaf

end Join
end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
