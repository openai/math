module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Palette


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
open _root_.CategoryTheory CategoryTheory P2 Probe

/-- Division of the weight budget t. -/
structure Plan (α β t : ℝ) where
  n : ℕ
  hn : 1 < (n : ℝ)
  a : ℝ
  b : ℝ
  apos : 0 < a
  bpos : 0 < b
  total : a+b = 1 - 1/(n-1)
  ha : α ≤ a*t
  hb : β ≤ b*t

variable {α β t : ℝ}

theorem plan (hα : 0 ≤ α) (hβ : 0 ≤ β) (ht : α+β < t) :
    Nonempty (Plan α β t) := by
  have ht0 := (add_nonneg hα hβ).trans_lt ht
  let d := (α+β)/t
  have hd : 0 < 1-d := sub_pos.mpr ((div_lt_one ht0).mpr ht)
  obtain ⟨n,hn⟩ := exists_nat_gt (1+1/(1-d))
  have g : 1 < (n:ℝ) := by linarith [one_div_pos.mpr hd]
  have k : 1/((n:ℝ)-1) < 1-d := by
    rw [div_lt_iff₀ (sub_pos.mpr g), mul_comm, ← div_lt_iff₀ hd]
    linarith
  let e := (1-1/((n:ℝ)-1)-d)/2
  have he : 0 < e := by dsimp [e]; linarith
  refine ⟨n,g,α/t+e,β/t+e,by positivity,by positivity,?_,?_,?_⟩
  · dsimp [e,d]; ring
  · exact (div_le_iff₀ ht0).mp (le_add_of_nonneg_right he.le)
  · exact (div_le_iff₀ ht0).mp (le_add_of_nonneg_right he.le)

namespace Plan

variable (p : Plan α β t)

instance : NeZero p.n := ⟨by have := p.hn; intro h; norm_num [h] at this⟩

abbrev Side := Fin p.n
abbrev Both := p.Side ⊕ p.Side

def u : ℝ := 1/p.n

theorem pos : 0 < p.u := one_div_pos.mpr (zero_lt_one.trans p.hn)
theorem lt : p.u < 1 := (div_lt_one (zero_lt_one.trans p.hn)).mpr p.hn

theorem total_lt : p.a + p.b < 1 := by
  rw [p.total]
  exact sub_lt_self _ (one_div_pos.mpr (sub_pos.mpr p.hn))

theorem alt : p.a < 1 := by linarith [p.total_lt,p.bpos]

theorem blt : p.b < 1 := by linarith [p.total_lt,p.apos]

structure Lights (A : Finset ℝ) where
  i : ℝ
  inactive : i ∉ A
  c : p.Both → Compass
  apart : ∀ ⦃j k⦄, j ≠ k → ∀ a, (c j).left a = 0 ∨ (c k).left a = 0

theorem lights (A) : Nonempty (p.Lights A) := by
  obtain ⟨i,hi⟩ := A.exists_notMem
  obtain ⟨f,h⟩ := Countable.exists_injective_nat p.Both
  let e := Infinite.natEmbedding Nat.Primes
  let v : p.Both → Place ℚ := fun j => .finite (ratPlace (e (f j)))
  have hv : Function.Injective v :=
    fun _ _ g => h (e.injective (congrArg FPlace.p (Place.finite.inj g)))
  exact ⟨i,hi, fun j => .atBase (v := v j) (w := .infinite ratInf) (by simp [v]),
    fun _ _ g => Compass.atBase_either (hv.ne g)⟩

variable {A : Finset ℝ}

theorem sum_u : ∑ _j : p.Side, p.u = 1 := by
  simp [u,Side]

/-- Depth schedule leaving one index out. -/
def schedule (z : ℝ) (i j : p.Side) := if j = i then 0 else p.u * (1-z)

theorem nn {z} (h : z < 1) (i j) : 0 ≤ p.schedule z i j := by
  unfold schedule; split
  · exact le_rfl
  · exact mul_nonneg p.pos.le (sub_nonneg.mpr h.le)

theorem total_schedule (z i) :
    ∑ j, p.schedule z i j = ((p.n:ℝ)-1) * p.u * (1-z) := by
  have e (j) : p.schedule z i j = p.u*(1-z) - (if j = i then p.u*(1-z) else 0) := by
    rw [schedule]; split <;> simp
  simp [e,Finset.sum_sub_distrib,Side]
  ring

namespace Lights
variable {p} (l : p.Lights A) (R : Realization)

def left : Palette R A p.Side :=
  ⟨l.i,l.inactive,l.c ∘ Sum.inl,fun _ _ g => l.apart (Sum.inl_injective.ne g),
    fun _ => p.u,fun _ => p.pos.le,p.sum_u⟩

def right : Palette R A p.Side :=
  ⟨l.i,l.inactive,l.c ∘ Sum.inr,fun _ _ g => l.apart (Sum.inr_injective.ne g),
    fun _ => p.u,fun _ => p.pos.le,p.sum_u⟩

def both (i j : p.Side) : Palette R A p.Both :=
  ⟨l.i,l.inactive,l.c,l.apart,Sum.elim (p.schedule p.b i) (p.schedule p.a j), by
      rintro (k|k)
      · exact p.nn p.blt _ _
      · exact p.nn p.alt _ _, by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, total_schedule]
      rw [← mul_add, show 1-p.b+(1-p.a) = 2-(p.a+p.b) by ring, p.total]
      have := sub_pos.mpr p.hn
      have posn := zero_lt_one.trans p.hn
      unfold u
      field_simp; ring⟩

variable {R} [R.World] {U : R.sat.C} {N : Target R U} {x y : L R U}

theorem side_pass (q : Palette R A p.Both) (pnt : p.Both) {z r} (i k : p.Side)
    (hx : through .base (cls x))
    (h : k ≠ i → through ((q.desk pnt).high .base p.u) (cls x))
    (hy : Pass A N r (cls y)) (e : q.w pnt = p.schedule z i k)
    (hp : 0 < z) (hl : z < 1) (hz : r ≤ z*t) :
    Pass A N t (q.proj pnt (cls (x*y))) := by
  rw [schedule] at e
  split at e
  · rw [q.proj_eq_zero pnt (hx.mul hy.fit) e]
    exact .zero
  · rename_i g
    refine q.tooth pnt ?_ ?_ p.lt (h g) hy ?_ <;> rw [e]
    · exact mul_pos p.pos (sub_pos.mpr hl)
    · exact mul_lt_of_lt_one_right p.pos (sub_lt_self _ hp)
    · rwa [mul_div_cancel_left₀ _ p.pos.ne', sub_sub_cancel]

include l in
theorem multiply (hx : Pass A N α (cls x)) (hy : Pass A N β (cls y)) :
    Pass A N t (cls (x*y)) := by
  refine Pass.of_loc ((((l.left R).loc_split hx).and ((l.right R).loc_split hy)).mono ?_)
  rintro V a ⟨⟨xs,xe,h⟩,ys,ye,g⟩
  rw [res_cls,pull_mul,← xe,← ye,Finset.sum_mul,map_sum]
  refine Pass.sum _ (fun i => ?_)
  rw [Finset.mul_sum,map_sum]
  refine Pass.sum _ (fun j => ?_)
  let q := l.both R i j
  rw [← q.sum ((h i).1.fit.mul (g j).1.fit)]
  refine Pass.sum _ ?_
  rintro (k|k)
  · exact side_pass q (.inl k) i k (h i).1.fit ((h i).2 k) (g j).1 rfl p.bpos p.blt p.hb
  · rw [mul_comm]
    exact side_pass q (.inr k) j k (g j).1.fit ((g j).2 k) (h i).1 rfl p.apos p.alt p.ha

end Lights
end Plan

variable {R : Realization} [R.World] {A : Finset ℝ} {U : R.sat.C} {N : Target R U}

theorem Pass.mul {x y : L R U} (hx : Pass A N α (cls x)) (hy : Pass A N β (cls y))
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    Pass A N (α+β) (cls (x*y)) := by
  refine closed (fun t ht => ?_)
  obtain ⟨p⟩ := plan hα hβ ht
  obtain ⟨l⟩ := p.lights A
  exact l.multiply hx hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
