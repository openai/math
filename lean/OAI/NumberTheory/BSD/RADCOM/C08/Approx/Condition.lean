module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Finset
open scoped Classical

variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {G : Web I t.d}

namespace Input
variable (E : Input t R)

def condition (s : I → ℕ) (F : Finset (I × I)) (l : I × I → L) : Cut R :=
  F.inf fun e ↦ im (E.p (s e.1) (s e.2) (l e))

def score (s : I → ℕ) (F : Finset (I × I)) (l : I × I → L) :=
  (2 * size L)^#F * mass (E.condition s F l)

variable [LinearOrder I] [Fintype I]

structure Peak (G : Web I t.d) (s : I → ℕ) where
  inj : Function.Injective s
  F : Finset (I × I)
  l : I × I → L
  sub : F ⊆ G.edges
  max (F') (l') : F' ⊆ G.edges → E.score s F' l' ≤ E.score s F l

variable [Nonempty L] {s : I → ℕ}

lemma peak (G : Web I t.d) (inj : Function.Injective s) : Nonempty (E.Peak G s) := by
  let pool := G.edges.powerset ×ˢ (univ : Finset (I × I → L))
  have mem F l : (F,l) ∈ pool ↔ F ⊆ G.edges := by simp [pool]
  have ne : pool.Nonempty := ⟨_, (mem _ Classical.ofNonempty).mpr (empty_subset _)⟩
  obtain ⟨⟨F,l⟩,h,hmax⟩ := exists_max_image pool (fun a ↦ E.score s a.1 a.2) ne
  exact ⟨⟨inj,F,l,(mem ..).mp h,fun F' l' h' ↦ hmax (F',l') ((mem ..).mpr h')⟩⟩

namespace Peak
variable {E} (P : E.Peak G s)

def U : Cut R := E.condition s P.F P.l

def pin (e : I × I) := E.p (s e.1) (s e.2) (P.l e)

omit [Nonempty L] in
lemma mem {x : R} : x ∈ P.U ↔ ∀ e ∈ P.F, P.pin e * x = x := by
  rw [U, condition, Cut.mem_inf_finset]
  exact forall₂_congr fun e _ ↦ mem_im_idem ((E.meas ..).idem _)

omit [Nonempty L] in
lemma pos : 0 < mass P.U := by
  have h := P.max ∅ P.l (empty_subset _)
  simp only [score, condition, card_empty, pow_zero, inf_empty, mass_top, mul_one] at h
  exact pos_of_mul_pos_right (zero_lt_one.trans_le h)
    (pow_nonneg (mul_nonneg (by norm_num) (size.nn _)) _)

omit [Nonempty L] in
lemma loc [Nonempty I] : P.U.Local (Set.range s) :=
  Cut.local_inf_finset (Set.range_nonempty s) fun _ _ ↦
    (E.on (Set.mem_range_self _) (Set.mem_range_self _) _).im

lemma loss (F : Finset (I × I)) (sub : F ⊆ G.edges) (k : ℕ)
    (count : #P.F ≤ #F + k) :
    mass (E.condition s F P.l) ≤ (2 * size L)^k * mass P.U := by
  have hb : 1 ≤ 2 * size L := by linarith only [size.one_le L]
  refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_one.trans_le hb) #F)
  rw [← mul_assoc, ← pow_add]
  exact (P.max F P.l sub).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb count) (mass_nn P.U))

variable [Nonempty I]

/-- Local tests remain small on peak cut. -/
lemma control {f : R} (r : Finset ℕ) (small : #r ≤ 4)
    (loc : On ↑r f) (low : rk f ≤ t.β) :
    out f P.U ≤ t.a * mass P.U := by
  obtain ⟨gone,count,away⟩ := G.remove P.inj r
  let F := P.F \ gone
  have sub : F ⊆ P.F := sdiff_subset
  let V := E.condition s F P.l
  have le : P.U ≤ V := Finset.inf_mono sub
  have vl : V.Local (↑r : Set ℕ)ᶜ := by
    apply Cut.local_inf_finset (Set.Finite.infinite_compl r.finite_toSet).nonempty
    intro e he
    have d := away e (P.sub (sub he)) (mem_sdiff.mp he).2
    exact ((E.loc ..).mono (Set.subset_compl_iff_disjoint_right.mpr d)).im
  have few : #P.F ≤ #F + 8*t.d := calc
    #P.F ≤ #F + #gone := by
      rw [show #F + #gone = _ from card_sdiff_add_card P.F gone]
      exact card_le_card subset_union_left
    _ ≤ _ := Nat.add_le_add le_rfl (count.trans (by
      simpa [← mul_assoc] using Nat.mul_le_mul_right (2*t.d) small))
  have loss := P.loss F (sub.trans P.sub) _ few
  refine (out.mono _ le).trans ?_
  rw [out.local_mul vl loc disjoint_compl_right]
  refine (mul_le_mul low loss (mass_nn _) t.hβ.le).trans ?_
  rw [← mul_assoc, mul_comm t.β]
  exact mul_le_mul_of_nonneg_right t.localize P.pos.le

lemma four {f : R} (x y z w : ℕ) (low : rk f ≤ t.β)
    (loc : ∀ r : Set ℕ, x ∈ r → y ∈ r → z ∈ r → w ∈ r → On r f) :
    out f P.U ≤ t.a * mass P.U := by
  refine P.control {x,y,z,w} ?_ (loc _ (by simp) (by simp) (by simp) (by simp)) low
  exact (card_insert_le ..).trans (Nat.succ_le_succ
    ((card_insert_le ..).trans (Nat.succ_le_succ (card_le_two ..))))

lemma edge_comm {x y z w} (xy : x ≠ y) (zw : z ≠ w)
    (no : ¬(x = w ∧ y = z)) (a b) :
    out (cm (E.p x y a) (E.p z w b)) P.U ≤ t.a * mass P.U :=
  P.four x y z w ((E.pair xy zw no a b).trans t.base)
    fun _ hx hy hz hw ↦ (E.on hx hy a).cm (E.on hz hw b)

lemma leakage {x y} (xy : x ≠ y)
    (no : ∀ e ∈ G.edges, ¬(s e.1 = y ∧ s e.2 = x)) (a) :
    leak (E.p x y a) P.U ≤ t.e * mass P.U := by
  let p := E.p x y a
  let c e := cm (P.pin e) p
  obtain ⟨gone,count,away⟩ := G.remove P.inj {x,y}
  let F := gone ∩ P.F
  let V := P.U ⊓ F.inf (fun e ↦ ker (c e))
  have maps : Cut.map p V ≤ P.U := by
    intro _ hw
    obtain ⟨w,hv,rfl⟩ := Cut.mem_map.mp hw
    refine P.mem.mpr fun e he ↦ ?_
    obtain ⟨hu,hk⟩ := Cut.mem_inf.mp hv
    have eq : c e * w = 0 := by
      by_cases h : e ∈ gone
      · exact mem_ker.mp (Cut.mem_inf_finset.mp hk _ (mem_inter.mpr ⟨h,he⟩))
      have hc : Commute (P.pin e) p := (E.loc ..).comm (E.loc ..)
        (by simpa only [Web.ends, coe_insert, coe_singleton] using away e (P.sub he) h)
      rw [show c e = 0 from cm_zero hc, zero_mul]
    rw [show c e = P.pin e * p - p * P.pin e from rfl, sub_mul, mul_assoc,
      mul_assoc, P.mem.mp hu e he] at eq
    exact sub_eq_zero.mp eq
  have count' : #F ≤ 4*t.d := (card_le_card inter_subset_left).trans (count.trans (by
    simpa [← mul_assoc] using Nat.mul_le_mul_right (2*t.d) (show #{x,y} ≤ 2 from card_le_two)))
  refine (leak.bound maps inf_le_left).trans ?_
  refine (sub_le_iff_le_add'.mpr (Cut.mass_inf_kers P.U F c)).trans ?_
  refine (sum_le_card_nsmul _ _ (t.a * mass P.U) ?_).trans ?_
  · intro e he
    have he' := P.sub (mem_inter.mp he).2
    have hlt := (G.edge.mp he').1
    exact P.edge_comm (P.inj.ne hlt.ne) xy (no e he') _ _
  · rw [nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (show (#F : ℝ) ≤ 4*t.d by exact_mod_cast count') t.ha.le).trans
        t.many)
      P.pos.le

lemma complete : G.edges ⊆ P.F := by
  intro e he
  by_contra miss
  let p := E.p (s e.1) (s e.2)
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun a ↦ out (p a) P.U) univ_nonempty
  have large : mass P.U ≤ size L * out (p a) P.U :=
    (mass_le_sum_out (E.meas ..) P.U).trans (size.sum_le fun i ↦ ha i (mem_univ _))
  let V := Cut.map (p a) P.U ⊓ P.U
  have hlt := (G.edge.mp he).1
  have gap : out (p a) P.U - mass V ≤ t.e * mass P.U :=
    P.leakage (P.inj.ne hlt.ne) (fun e' he' ⟨hx,hy⟩ ↦ by
      have h' := (G.edge.mp he').1
      rw [P.inj hx,P.inj hy] at h'
      exact lt_asymm hlt h') a
  have hsize := size.pos L
  have hb := mul_pos (by norm_num : (0:ℝ) < 2) hsize
  have big : mass P.U < 2 * size L * mass V := by
    linarith only [large, mul_le_mul_of_nonneg_left gap hsize.le,
      mul_le_mul_of_nonneg_right t.condition P.pos.le, P.pos]
  let F := insert e P.F
  let l e' := if e' = e then a else P.l e'
  have sub : V ≤ E.condition s F l := by
    refine Finset.le_inf (fun e' he' ↦ ?_)
    rcases mem_insert.mp he' with heq|hold
    · subst e'
      rw [show l e = a from ite_eq_left rfl]
      exact inf_le_left.trans (Cut.map_le_im ..)
    · rw [show l e' = P.l e' from ite_eq_right (fun (h : e' = e) ↦ miss (h ▸ hold))]
      exact inf_le_right.trans (Finset.inf_le hold)
  have hmax := P.max F l (insert_subset he P.sub)
  rw [score, score, show #F = #P.F + 1 from card_insert_of_notMem miss,
    pow_succ, mul_assoc] at hmax
  exact (not_le.mpr big) ((mul_le_mul_of_nonneg_left (mass_mono sub) hb.le).trans
    (le_of_mul_le_mul_left hmax (pow_pos hb _)))

def arena : Arena E G where
  label i j := if i = j then 1 else E.k (P.l (i,j))
  self _ := ite_eq_left rfl

variable {x y : ℕ}

lemma bad_bound (h : Away (Set.range s) x y) {i j} (arc : G.Arc i j) {a c b}
    (bad : ¬ P.arena.test i j a c b) :
    out (E.p (s i) x a * E.p x y c * E.p (s j) y b) P.U ≤ t.a * mass P.U := by
  unfold Arena.test at bad
  push Not at bad
  have ix : s i ≠ x := fun he ↦ h.left ⟨i,he⟩
  have iy : s i ≠ y := fun he ↦ h.right ⟨i,he⟩
  have jy : s j ≠ y := fun he ↦ h.right ⟨j,he⟩
  rcases arc.1.eq_or_lt with rfl|hlt
  · rw [P.arena.self, one_mul] at bad
    have small := (E.tests ix h.ne iy).2.2.2 a c b (by linarith only [bad,g.hδ])
    exact P.four (s i) x y y (small.trans t.base)
      (fun _ hi hx hy _ ↦ ((E.on hi hx _).mul (E.on hx hy _)).mul (E.on hi hy _))
  · have he := P.complete (G.edge (e := (i,j)) |>.mpr ⟨hlt,arc.2⟩)
    rw [show P.arena.label i j = E.k (P.l (i,j)) from ite_eq_right hlt.ne] at bad
    have small := E.square ix h.ne iy (P.inj.ne hlt.ne) jy bad
    have bnd := P.four (s i) x y (s j) small
      (fun _ hi hx hy hj ↦ (((E.on hi hx _).mul (E.on hx hy _)).mul (E.on hj hy _)).mul
        (E.on hi hj _))
    refine le_trans (le_of_eq (out.congr ?_)) bnd
    intro w hw
    have hp : E.p (s i) (s j) (P.l (i,j)) * w = w := P.mem.mp hw (i,j) he
    rw [mul_assoc _ (E.p (s i) (s j) _), hp]

lemma cost_bound (h : Away (Set.range s) x y) (i) :
    P.arena.cost s x y P.U i ≤ (1 + t.z * t.ξ / 2) * mass P.U := by
  have ix : s i ≠ x := fun he ↦ h.left ⟨i,he⟩
  have iy : s i ≠ y := fun he ↦ h.right ⟨i,he⟩
  refine P.arena.feasible (P.leakage ix (fun e _ he ↦ h.left ⟨e.1,he.1⟩)) (fun c ↦ ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right t.one P.pos.le)
  cases c with
  | fork => exact P.edge_comm ix iy (fun he ↦ iy he.1) _ _
  | chain => exact P.edge_comm ix h.ne (fun he ↦ iy he.1) _ _
  | join => exact P.edge_comm iy h.ne (fun he ↦ iy he.1) _ _
  | bad o =>
    simp only [Arena.penalty]
    split
    · exact (out.le_rk ..).trans (by
        rw [Lab.rk_zero]
        exact mul_nonneg t.ha.le P.pos.le)
    · next bad => exact P.bad_bound h (G.nbr_arc i o) bad

end Peak

lemma feasible [Nonempty I] (G : Web I t.d) (inj : Function.Injective s)
    {x y} (h : Away (Set.range s) x y) :
    ∃ (W : Arena E G) (U : Cut R), U.Local ({x,y}ᶜ) ∧ 0 < mass U ∧
      size (Sel L t.d) * W.mean s x y U ≤ (1 + t.z * t.ξ / 2) * mass U := by
  obtain ⟨P⟩ := E.peak G inj
  refine ⟨P.arena, P.U, P.loc.mono (Set.subset_compl_iff_disjoint_right.mpr h.disj.symm),
    P.pos, ?_⟩
  rw [P.arena.cost_mean]
  exact expect_le univ_nonempty fun i _ ↦ P.cost_bound h i

end Input
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
