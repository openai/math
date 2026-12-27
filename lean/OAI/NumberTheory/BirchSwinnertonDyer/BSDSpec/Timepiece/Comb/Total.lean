module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Along

/-!
Total projections of a pair and the loss calculus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable [Length.Complete C] {G : Grid (End X)}
variable (P : G.Pair)
attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

lemma total_bool (x : Bool → ℝ) : total x = x false + x true := by
  simp [total_apply, add_comm]

lemma total_ne_zero [Fintype I] [Nonempty I] : (total : Form I) ≠ 0 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  intro h
  simpa [h] using coeff_total i

private lemma proj_total (m : Cell Bool) (t : ℝ) :
    (P.track false).IsTotal (P.track true) (m false) (m true) t
      (P.geo.proj m (high total t)) := by
  constructor
  · intro a b h
    rw [← P.proj_ax, ← P.proj_ax, ← Geometry.proj_inf, ← Geometry.proj_inf,
      inf_eq_right.mpr]
    intro x hx
    change t ≤ total x
    rw [total_bool]
    exact h.trans (add_le_add hx.1 hx.2)
  · intro a b h
    rw [← P.proj_ax, ← P.proj_ax, ← Geometry.proj_compl, ← Geometry.proj_compl,
      ← Geometry.proj_inf]
    exact (P.geo.glass m).mul_of_disjoint (by
      intro _ g k x hx
      have := mem_high.mp (g hx)
      rw [total_bool] at this
      have d : (¬ a ≤ x false) ∧ (¬ b ≤ x true) := k hx
      exact (add_lt_add (not_le.mp d.1) (not_le.mp d.2)).not_ge (h.trans this))

open scoped Topology

private lemma unique_total (m : Cell Bool) (t : ℝ) :
    ∃! z, (P.track false).IsTotal (P.track true) (m false) (m true) t z := by
  let w := P.geo.proj m (high total t)
  have hw : (P.track false).IsTotal (P.track true) (m false) (m true) t w := proj_total P m t
  refine ⟨w, hw, fun z hz => ?_⟩
  by_contra h
  obtain ⟨x,y,k,hx⟩ := Glass.exists_contact_right (P.geo.soft m) (P.geo.clipped m)
    (sub_ne_zero.mpr h) total_ne_zero t
  have localize (s : Zone Bool) (hs : s.carrier ∈ 𝓝 x) :
      z * P.geo.proj m s ≠ w * P.geo.proj m s := by
    apply sub_ne_zero.mp
    have h := k s ⊤ hs univ_mem
    simpa only [Geometry.proj_top, one_mul, Geometry.glass_apply, sub_mul] using h
  rw [total_bool] at hx
  rcases hx.lt_or_gt with lt|gt
  · obtain ⟨a, ha, ha'⟩ := exists_between (show x false < t - x true by linarith)
    let b := t - a
    have hb : x true < b := by dsimp [b]; linarith
    have ab : a+b ≤ t := by dsimp [b]; linarith
    apply localize ((high (ax false) a)ᶜ ⊓ (high (ax true) b)ᶜ)
      (inter_mem (low_mem_nhds (f := ax false) ha) (low_mem_nhds (f := ax true) hb))
    rw [Geometry.proj_inf, Geometry.proj_compl, Geometry.proj_compl,
      P.proj_ax, P.proj_ax, hz.2 a b ab, hw.2 a b ab]
  · obtain ⟨a, ha', ha⟩ := exists_between (show t - x true < x false by linarith)
    let b := t - a
    have hb : b < x true := by dsimp [b]; linarith
    have ab : t ≤ a+b := by dsimp [b]; linarith
    apply localize (high (ax false) a ⊓ high (ax true) b)
      (inter_mem (high_mem_nhds (f := ax false) ha) (high_mem_nhds (f := ax true) hb))
    rw [Geometry.proj_inf, P.proj_ax, P.proj_ax, hz.1 a b ab, hw.1 a b ab]

theorem Grid.hasTotal (G : Grid (End X)) : G.HasTotal :=
  fun P m n t => unique_total P (fun i => if i then n else m) t

lemma Grid.Frame.high_eq (t) : P.high t = P.geo.cut (BSD.P3.Radial.high total t) := by
  rw [Frame.high, Geometry.cut_eq]
  apply congrArg diagonal
  funext m
  have h := unique_total P m t
  rw [Rail.total, _root_.dite_eq_left h.exists]
  exact h.unique h.exists.choose_spec (proj_total P m t)

variable {M N : LM Bool (End X)} {a b : ℝ}

lemma loss_iff : Loss P M b ↔ P.geo.Raises M total (-b) := by
  simp only [Loss, P.high_eq, sub_eq_add_neg, Geometry.Raises]

lemma loss_zero_iff : Loss P M 0 ↔ P.geo.Raises M total 0 := by rw [loss_iff, neg_zero]

@[simp] lemma loss_zero : Loss P 0 b := (loss_iff P).mpr (P.geo.raises_zero)

@[simp] lemma loss_one : Loss P 1 0 := (loss_zero_iff P).mpr P.geo.raises_one

lemma loss_strip (i a b) : Loss P (P.strip i a b) 0 := by
  rw [loss_zero_iff, P.strip_eq]
  apply Geometry.raises_cut

lemma loss_sum {α : Type*} {s : Finset α} {M : α → LM Bool (End X)}
    (h : ∀ i ∈ s, Loss P (M i) b) : Loss P (∑ i ∈ s, M i) b :=
  (loss_iff P).mpr (Geometry.raises_sum (fun i hi => (loss_iff P).mp (h i hi)))

variable {P}

lemma Loss.raises (h : Loss P M b) : P.geo.Raises M total (-b) := (loss_iff P).mp h
lemma Loss.raises_zero (h : Loss P M 0) : P.geo.Raises M total 0 := (loss_zero_iff P).mp h

lemma Loss.mono (h : Loss P M a) (hab : a ≤ b) : Loss P M b :=
  (loss_iff P).mpr (h.raises.mono (neg_le_neg hab))

lemma Loss.neg (h : Loss P M b) : Loss P (-M) b := (loss_iff P).mpr h.raises.neg

lemma Loss.add (h : Loss P M b) (k : Loss P N b) : Loss P (M+N) b :=
  (loss_iff P).mpr (h.raises.add k.raises)

lemma Loss.sub (h : Loss P M b) (k : Loss P N b) : Loss P (M-N) b :=
  (loss_iff P).mpr (h.raises.sub k.raises)

lemma Loss.mul (h : Loss P M a) (k : Loss P N b) : Loss P (M*N) (a+b) := by
  rw [loss_iff, neg_add]
  exact h.raises.mul k.raises

lemma Loss.mul_zero (h : Loss P M b) (k : Loss P N 0) : Loss P (M*N) b := by
  simpa using h.mul k

lemma Loss.zero_mul (h : Loss P M 0) (k : Loss P N b) : Loss P (M*N) b := by
  simpa using h.mul k

lemma Loss.pow (h : Loss P M b) (n : ℕ) : Loss P (M^n) (n*b) := by
  rw [loss_iff, ← mul_neg]
  exact h.raises.pow n

lemma Loss.depth (h : Loss P M b) {u} (hu : P.geo.Depth u a) :
    P.geo.Depth (M.act u) (a-b) := by
  rw [sub_eq_add_neg]
  exact h.raises.depth hu

lemma Grid.Frame.loss_onAxes_iff [Fintype I] (F : G.Frame I) (e : Bool ↪ I)
    (h : (F.along e).Supported M) :
    Loss (F.along e) M b ↔ F.geo.Raises (onAxes e M) total (-b) := by
  rw [loss_iff, F.raises_onAxes_total e h]

/-- The edge in a two-element set. -/
def boolEdge (i : Bool) : Edge Bool := ⟨i, !i, by cases i <;> decide⟩

lemma not_away_bool (i k) : ¬ (boolEdge i).Away k := by
  cases i <;> cases k <;> simp [boolEdge, Edge.Away]

lemma Loss.shape {d i} (h : Loss P M d) (hm : P.strip i a b * M = M) :
    M.Shape (lane P.geo.c (boolEdge i) a b (-d)) := by
  rw [P.strip_eq] at hm
  exact P.geo.shape_lane (boolEdge i) hm (fun k hk => (not_away_bool i k hk).elim) h.raises

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
