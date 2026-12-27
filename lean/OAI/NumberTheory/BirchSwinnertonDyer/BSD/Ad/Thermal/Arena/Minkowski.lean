module
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Submod

/-!
# Exact segment addition

Sweep functional convexity implies monotonicity for convex hulls. Also it is
Minkowski subadditive, with equality if either summand is a segment, by
submodularity. See `phi_segment` for the equality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Arena
open scoped Pointwise

variable (T : Arena) {A B : Finset Point}

theorem phi_add_le (ha : A.Nonempty) (hb : B.Nonempty) :
    T.phi (A+B) ≤ T.phi A + T.phi B := by
  simpa only [one_mul] using T.phi_combine A B (ha.add hb) zero_lt_one zero_lt_one
    (by
      intro p hp
      obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hp
      exact ⟨u,hu,v,hv,by simp⟩)

@[simp] theorem phi_zero : T.phi 0 = 0 := T.phi_single 0

private theorem sing_add (p q : Point) : ({p} : Finset Point) + {q} = {p+q} := by
  ext; simp

theorem phi_shift (ha : A.Nonempty) (p) : T.phi (A + {p}) = T.phi A + p.2 := by
  have u := T.phi_add_le ha (Finset.singleton_nonempty p)
  have l := T.phi_add_le (ha.add (Finset.singleton_nonempty p)) (Finset.singleton_nonempty (-p))
  rw [add_assoc,sing_add,add_neg_cancel,show ({0} : Finset Point) = 0 from rfl,
      add_zero,phi_single,Prod.snd_neg] at l
  rw [phi_single] at u
  linarith

private theorem phi_smul_le (ha : A.Nonempty) {r : ℝ} (hr : 0 < r) :
    T.phi (r • A) ≤ r * T.phi A := by
  simpa only [phi_zero,mul_zero,add_zero] using T.phi_combine A 0
    (ha.smul_finset (a:=r)) hr zero_lt_one (by
      intro p hp
      obtain ⟨u,hu,rfl⟩ := Finset.mem_smul_finset.mp hp
      exact ⟨u,hu,0,by simp,by simp⟩)

theorem phi_smul (ha : A.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    T.phi (r • A) = r * T.phi A := by
  rcases hr.eq_or_lt with e|pos
  · subst r
    rw [Finset.zero_smul_finset ha,phi_zero,zero_mul]
  have := T.phi_smul_le (ha.smul_finset (a:=r)) (inv_pos.mpr pos)
  rw [smul_smul,inv_mul_cancel₀ pos.ne',one_smul,le_inv_mul_iff₀ pos] at this
  exact le_antisymm (T.phi_smul_le ha pos) this

private theorem hull_convex (B) : Convex ℝ {p | T.phi (insert p B) ≤ T.phi B} := by
  rw [convex_iff_pairwise_pos]
  intro p hp q hq _ a b ha hb e
  refine (T.phi_combine (insert p B) (insert q B) (by simp) ha hb ?_).trans ?_
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨p,by simp,q,by simp,by simp⟩
    refine ⟨x,by simp [hx],x,by simp [hx],?_⟩
    rw [← add_smul,← add_mul,e,one_smul,one_mul]
    exact ⟨rfl,le_rfl⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left hp ha.le)
    (mul_le_mul_of_nonneg_left hq hb.le)).trans ?_
  rw [← add_mul,e,one_mul]

private theorem hull_insert {p} (hp : p ∈ convexHull ℝ (B : Set Point)) :
    T.phi (insert p B) ≤ T.phi B :=
  convexHull_min (fun x hx => (show T.phi (insert x B) ≤ T.phi B by
    rw [Finset.insert_eq_of_mem hx])) (T.hull_convex B) hp

theorem phi_hull (ha : A.Nonempty)
    (h : (A : Set Point) ⊆ convexHull ℝ (B : Set Point)) :
    T.phi A ≤ T.phi B := by
  apply (T.phi_mono ha (Finset.subset_union_left (s₂:=B))).trans
  clear ha
  induction A using Finset.induction_on with
  | empty => rw [Finset.empty_union]
  | @insert p A _ ih =>
    rw [Finset.insert_union]
    refine (T.hull_insert (convexHull_mono Finset.subset_union_right
      (h (Finset.mem_insert_self ..)))).trans (ih ?_)
    exact fun x hx => h (Finset.mem_insert_of_mem hx)

private theorem elongate (ha : A.Nonempty) (v : Point) (n : ℕ) :
    T.phi (A + {0,n • v}) ≤
      T.phi A + n * (T.phi (A + {0,v}) - T.phi A) := by
  induction n with
  | zero =>
    rw [zero_smul,Finset.insert_eq_of_mem (by simp),show ({0} : Finset Point) = 0 from rfl]
    simp
  | succ n ih =>
    let C := A + {0,n • v}
    let D := (A + {0,v}) + {n • v}
    have ic : A + {n • v} ⊆ C := by
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
      exact Finset.add_mem_add ha (Finset.mem_insert_of_mem hb)
    have iD : A + {n • v} ⊆ D := by
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
      exact Finset.add_mem_add (Finset.mem_add.mpr ⟨_,ha,0,by simp,add_zero _⟩) hb
    have sub := T.phi_submod ic iD (ha.add (Finset.singleton_nonempty _))
    refine (T.phi_mono (B:=C ∪ D) (ha.add (by simp)) ?_).trans ?_
    · intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hb
      apply Finset.mem_union.mpr
      rcases hb with rfl|rfl
      · exact .inl (Finset.add_mem_add ha (by simp))
      · rw [succ_nsmul', ← add_assoc]
        exact .inr (Finset.add_mem_add (Finset.add_mem_add ha (by simp)) (by simp))
    push_cast
    linarith [T.phi_shift ha (n • v),
      T.phi_shift (ha.add (by simp : ({0,v} : Finset Point).Nonempty)) (n • v)]

private theorem segment_zero (ha : A.Nonempty) (v : Point) :
    T.phi (A + {0,v}) = T.phi A + T.phi {0,v} := by
  apply le_antisymm (T.phi_add_le ha (by simp))
  by_contra! bad
  obtain ⟨p,hp⟩ := ha
  obtain ⟨n,hn⟩ := exists_nat_gt
    ((T.phi A - p.2) / (T.phi A + T.phi {0,v} - T.phi (A + {0,v})))
  rw [div_lt_iff₀ (sub_pos.mpr bad)] at hn
  have mono : ({0,n • v} : Finset Point) + {p} ⊆ A + {0,n • v} := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
    rw [Finset.mem_singleton.mp hb,add_comm a p]
    exact Finset.add_mem_add hp ha
  have low := (T.phi_mono ((show ({0,n • v} : Finset Point).Nonempty by simp).add
    (Finset.singleton_nonempty p)) mono).trans (T.elongate ⟨_,hp⟩ v n)
  rw [T.phi_shift (by simp),
    show ({0,n • v} : Finset Point) = (n : ℝ) • ({0,v} : Finset Point) by
      rw [Finset.smul_finset_insert,smul_zero,Finset.smul_finset_singleton,Nat.cast_smul_eq_nsmul],
    T.phi_smul (by simp) (by positivity)] at low
  linarith

theorem phi_segment (ha : A.Nonempty) (p q : Point) :
    T.phi (A + {p,q}) = T.phi A + T.phi {p,q} := by
  have e : ({0,q-p} : Finset Point) + {p} = {p,q} := by
    rw [Finset.insert_eq,Finset.union_add,sing_add,sing_add,sub_add_cancel,zero_add]
    simp
  rw [← e,← add_assoc,T.phi_shift (ha.add (by simp)),T.phi_shift (by simp),
    T.segment_zero ha,add_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Arena
