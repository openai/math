module

public import OAI.NumberTheory.BSD.C14.Collision.Spec
import OAI.NumberTheory.BSD.C14.Collision.Packing

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

namespace OAI.NumberTheory.BSD.C14.Collision

universe v

variable {σ : Type v} {K : Bank σ} {p : Param} {R : Type} [Fintype R] {m : ℕ}
namespace Problem
open Edge Weights

variable (D : Problem K p R m)

variable (i j : Vertex p) {c d : Weights}

/-- Endpoint separation for acting on selected rows of y. -/
def motion (c : Weights) (y : K.X) : ℝ :=
  dist (D.leaf c y i) (D.leaf c y j)

lemma motion_nonneg (c y) : 0 ≤ D.motion i j c y := dist_nonneg

@[simp] lemma motion_zero (y) : D.motion i j 0 y = 0 := by simp [motion]

lemma motion_le (c y z) :
    D.motion i j c y ≤ D.motion i j c z + 2*dist y z := by
  unfold motion
  refine (dist_triangle4 _ (D.leaf c z i) (D.leaf c z j) _).trans_eq ?_
  rw [D.dist_leaf, D.dist_leaf, dist_comm z]
  ring

section

variable [Nonempty R]

lemma motion_move (c π) :
    D.motion i j (c.move π) (D.k (c.move π)) = D.motion i j c (D.k c) := by
  simp [motion,k_move,leaf_move]

lemma motion_rectangle (nc : D.Near c) (nd : D.Near d)
    (bc : c.budget = 1) (bd : d.budget = 1)
    (s : c.Sep d) {a b : Weights} (ha : a.Part c) (hb : b.Part d) :
    D.motion i j a (D.k c) ≤ D.motion i j (a+b) (D.k (c+d)) + 2*δ p ∧
    D.motion i j (a+b) (D.k (c+d)) ≤
      D.motion i j a (D.k c) + D.motion i j b (D.k d) + 2*δ p := by
  obtain ⟨I,J,hI,hJ,hc,hd,dis⟩ := extend_disjoint s
  have f := nc.surrogate hI hc
  have g := nd.surrogate hJ hd
  have l := f.here.part ha
  have r := g.here.part hb
  let y := cadd (D.k c) (D.k d)
  have close : dist y (D.k (c+d)) ≤ δ p :=
    (f.add g dis).dist_le (by rw [s.budget,bc,bd]; norm_num)
  have py : D.motion i j (a+b) y ^ 2 =
      D.motion i j a (D.k c)^2 + D.motion i j b (D.k d)^2 := by
    rw [motion,D.leaf_add dis l r,D.leaf_add dis l r]
    exact K.dist_sq_add_over (D.patch_disj dis dis) (l.leaf i).over (r.leaf i).over
      (l.leaf j).over (r.leaf j).over (by simp)
  constructor
  · calc
      _ ≤ D.motion i j (a+b) y :=
        le_of_sq_le_sq (py.symm ▸ le_add_of_nonneg_right (sq_nonneg _)) (D.motion_nonneg ..)
      _ ≤ _ := (D.motion_le _ _ _ _ _).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left close (by norm_num)))
  · refine (D.motion_le _ _ _ _ y).trans (add_le_add ?_
      (mul_le_mul_of_nonneg_left ((dist_comm ..).trans_le close) (by norm_num)))
    have u := D.motion_nonneg i j a (D.k c)
    have v := D.motion_nonneg i j b (D.k d)
    refine le_of_sq_le_sq ?_ (add_nonneg u v)
    linear_combination py + 2*mul_nonneg u v

lemma fresh {a : Weights} {S : Finset ℕ} (h : Disjoint a.rows S) :
    ∃ π : Equiv.Perm ℕ, (∀ n ∈ S, π n = n) ∧ (a.move π).Sep a := by
  obtain ⟨π,f,m⟩ := move_rows (S := S) (A := a.rows) a.rows.finite_toSet.infinite_compl
    (fun _ l r => (Finset.disjoint_left.mp h l r).elim)
  refine ⟨π,f, Finset.disjoint_left.mpr fun _ l => ?_⟩
  obtain ⟨_,ha,rfl⟩ := Finset.mem_image.mp l
  exact m ha

lemma motion_part (nc : D.Near c) (bc : c.budget = 1) (hd : d.Part c) :
    D.motion i j d (D.k c) ≤ D.motion i j c (D.k c) + 4*δ p := by
  obtain ⟨e,de,ce⟩ := hd.exists_sep_add
  -- Row-disjoint copies d' and e'.
  obtain ⟨π,pfix,dp⟩ := fresh de
  let d' := d.move π
  have pe : d'.Sep e := by simpa only [move_eq pfix] using de.move π
  obtain ⟨ρ,rfix,er⟩ := fresh (de.add pe).symm
  let e' := e.move ρ
  have fd : d.move ρ = d := move_eq fun _ h => rfix _ (Finset.mem_union_left _ h)
  have fp : d'.move ρ = d' := move_eq fun _ h => rfix _ (Finset.mem_union_right _ h)
  have dr : d.Sep e' := by simpa only [fd] using de.move ρ
  have pr : d'.Sep e' := by simpa only [fp] using pe.move ρ
  -- The cross-arrays are moved copies too.
  have cp : c.move π = d'+e := by rw [ce,add_move,move_eq pfix]
  have cr : c.move ρ = d+e' := by rw [ce,add_move,fd]
  have cpr : (c.move π).move ρ = d'+e' := by rw [cp,add_move,fp]
  have s : c.Sep ((c.move π).move ρ) := by
    rw [cpr,ce]
    exact (dp.add dr.symm).symm.add (pe.add er).symm
  have s' : (c.move ρ).Sep (c.move π) := by
    rw [cr,cp]
    exact (dp.add de.symm).symm.add (pr.add er.symm).symm
  -- Apply the rectangle estimate at the same total array with the same
  -- selected subset, but the two different decompositions.
  have eq : c + (c.move π).move ρ = c.move ρ + c.move π := by
    rw [cpr,cr,cp,ce]; ac_rfl
  have lower := (D.motion_rectangle i j nc ((nc.move π).move ρ)
    bc (by simpa) s hd (b := e') (by rw [cpr]; exact pr.right)).1
  have upper := (D.motion_rectangle i j (nc.move ρ) (nc.move π)
    (by simpa) (by simpa) s' (.refl _) (b := 0)
    ⟨fun h => (Finset.notMem_empty _ h).elim⟩).2
  rw [eq,← cr] at lower
  rw [add_zero,motion_zero,D.motion_move] at upper
  linear_combination lower + upper

end

/-! ## Potential descent -/

open Transcendence.Schanuel.CAT

def jump (c : Weights) : Gate := (D.spin c i)⁻¹ * D.spin c j

lemma jump_add (h : c.Sep d) :
    D.jump i j (c+d) = D.jump i j c * D.jump i j d := by
  have f : D.spin (c+d) i = D.spin d i * D.spin c i := by
    rw [add_comm,D.spin_add h.symm]
  unfold jump
  rw [f,D.spin_add h,mul_inv_rev]
  simp only [mul_assoc]
  rw [(D.spin_commute h.symm i j).inv_left.left_comm]

lemma dist_jump (c y) : dist y (K.act (D.jump i j c) y) = D.motion i j c y := by
  rw [← K.dist_act (D.spin c i),jump,K.act_mul,K.act_act_inv]
  rfl

/-- Invariants to maintain at the remaining positions c. -/
structure Live (c : Weights) (y : K.X) : Prop where
  fin : FinOver K (D.patch Set.univ (↑c.rows)ᶜ) y
  center : len y = 0
  good : ∀ a ∈ c.rows, D.Good (D.x a) (dil (D.N / c.wt a) y)

variable {D} {y : K.X}

lemma Feasible.live (h : D.Feasible c y) : D.Live c y :=
  ⟨h.fin.mono (D.patch_mono le_rfl (Set.empty_subset _)),h.center,h.good⟩

lemma Live.part (h : D.Live c y) (k : d.Part c) : D.Live d y where
  fin := h.fin.mono (D.patch_mono le_rfl (Set.compl_subset_compl.mpr k.rows))
  center := h.center
  good a ha := by rw [← k.agree ha]; exact h.good a (k.rows ha)

lemma Live.step (h : D.Live c y) (s : d.Sep c) :
    D.Live c (chord y (K.act (D.jump i j d) y) halfTime) := by
  have g : (D.jump i j d).On (D.win d.rows d.rows) :=
    (D.spin_on d i).inv.mul (D.spin_on d j)
  constructor
  · exact h.fin.chord (h.fin.act g (D.win_patch (Set.subset_univ _)
      (fun _ ha hb => Finset.disjoint_left.mp s ha hb))) _
  · simp [len_chord,h.center]
  · intro a ha
    rw [dil_chord,← K.act_dil]
    exact D.convex (h.good a ha) (D.act (h.good a ha) _
      ((D.win_disj s.symm s.symm).mono_left (D.x_win ha _))
      (D.win_avoid ..) _ g) _

variable {i j}

lemma Live.solve {a t} (ht : 0 < t) (h : D.Live (oneRow a t) y)
    (ne : i ≠ j) (small : D.motion i j (oneRow a t) y ≤ (1/p.P^5)*t) : Solved D := by
  have ha : a ∈ (oneRow a t).rows := Finset.mem_singleton_self _
  have good := h.good _ ha
  rw [wt_oneRow ht] at good
  obtain ⟨S,s,hy⟩ := h.fin.dil (D.N / t)
  have scale := (div_pos D.Npos ht).le
  refine ⟨_,_,D.x_z a a, ?_,?_,
    S, Finset.disjoint_coe.mp ((D.patch_avoid _ _).mono_left s), ?_,
    _, good, by simp [len_dil scale,h.center], hy, i,j,ne,?_⟩
  · rw [← D.win_x]; exact D.win_avoid ..
  · rw [← D.win_z]; exact D.win_avoid ..
  · rw [← D.win_z]
    refine Finset.disjoint_coe.mp (((D.win_vs_patch ?_ ?_).symm).mono_left s)
    · simp
    · simp
  · rw [motion, leaf, leaf, spin_one, spin_one] at small
    rw [K.act_dil,K.act_dil,dist_dil scale]
    refine (mul_le_mul_of_nonneg_left small scale).trans ?_
    money only [D.Nle,D.Npos,ht]

variable (D i j)

/-- Squared distances from a fixed anchor are bounded uniformly in the
subset of positions jumped. This potential drops by a quarter of the
jump displacement squared when we pass to the midpoint. -/
def Potential (x : K.X) (c : Weights) (y : K.X) (b : ℝ) : Prop :=
  ∀ {d : Weights}, d.Part c → dist x (K.act (D.jump i j d) y) ^ 2 ≤ b

variable {D i j} {x : K.X} {b : ℝ}

lemma Potential.step (h : D.Potential i j x (c+d) y b) (s : c.Sep d) :
    D.Potential i j x d (chord y (K.act (D.jump i j c) y) halfTime)
      (b - D.motion i j c y ^ 2 / 4) := by
  intro e k
  have t := s.symm.sub k
  have l : (e+c).Part (c+d) :=
    ⟨fun h => (Finset.mem_union.mp h).elim
      (fun a => ((k.trans s.right).agree a).trans (t.left.agree a).symm)
      (fun a => (s.left.agree a).trans (t.right.agree a).symm)⟩
  rw [K.act_chord]
  refine (cn _ _ _ _).trans ?_
  rw [coe_halfTime, K.dist_act, D.dist_jump, ← K.act_mul, ← D.jump_add i j t]
  linear_combination (h (k.trans s.right))/2 + (h l)/2

@[money_unfold] def burn (p : Param) : ℝ := (1 / p.P^5)^2 / 4

/-- A strict potential shortfall forces a single-position collision. -/
lemma descent (ne : i ≠ j) (live : D.Live c y) (pot : D.Potential i j x c y b)
    (lt : b < burn p * c.budget) : Solved D := by
  induction size : c.rows.card using Nat.strong_induction_on generalizing c y b with
  | h _ ih =>
    rcases Finset.eq_empty_or_nonempty c.rows with e | ⟨a,ha⟩
    · rw [Weights.eq_zero e,budget_zero,mul_zero] at lt
      exact (lt.not_ge ((sq_nonneg _).trans (pot (.refl _)))).elim
    have split : ∃ t d, 0 < t ∧ (oneRow a t).Sep d ∧ c = oneRow a t + d := by
      obtain ⟨_,s,h⟩ := (one_part ha).exists_sep_add
      exact ⟨_,_,c.pos ha,s,h⟩
    obtain ⟨t,d,ht,s,rfl⟩ := split
    rcases le_total (D.motion i j (oneRow a t) y) ((1/p.P^5)*t) with small|large
    · exact Live.solve ht (live.part s.left) ne small
    rw [rows_add,Finset.card_union_of_disjoint s, rows_oneRow, Finset.card_singleton] at size
    refine ih _ ?_ ((live.part s.right).step i j s) (pot.step s) ?_ rfl
    · omega
    · have sq := pow_le_pow_left₀ (mul_nonneg (by money only) ht.le) large 2
      rw [s.budget,budget_oneRow ht] at lt
      unfold burn at lt ⊢
      linear_combination lt + sq / 4

end Problem

open Problem ShaFiniteness.Edge

public theorem collision : Target.{v} := by
  intro σ K p R _ _ m D
  obtain ⟨c,bc,nc⟩ := D.exists_near
  obtain ⟨i,j,ne,hit⟩ := D.full_collision nc bc
  change D.motion i j c (D.k c) ≤ _ at hit
  obtain ⟨y,(h : D.Feasible c y),hy⟩ :=
    Metric.mem_closure_iff.mp (D.k_mem c) _ (δ_pos p)
  refine descent ne h.live (x := y) (b := (3/p.P^6)^2) ?_ ?_
  · intro d s
    rw [D.dist_jump]
    refine pow_le_pow_left₀ (D.motion_nonneg ..)
      ((D.motion_le i j d y (D.k c)).trans ?_) 2
    rw [dist_comm]
    have overhead : 2/p.P^6 + 6*δ p ≤ 3/p.P^6 := by money only
    linear_combination (D.motion_part i j nc bc s) + hit + 2*hy.le + overhead
  · rw [bc,mul_one]
    money only

public theorem collision_filled : Theorem := ⟨collision⟩

end OAI.NumberTheory.BSD.C14.Collision
