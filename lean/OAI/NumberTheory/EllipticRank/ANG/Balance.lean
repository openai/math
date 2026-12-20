module

public import OAI.NumberTheory.EllipticRank.ANG.Polyhedron

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι]

variable {x y z : Sector ι}

private def bad (x y z : Sector ι) (a b c : Face ι) : Set (Mom ι × ℝ) :=
  {s | ∃ p ∈ x.cone, ∃ q ∈ y.cone, p+q-s.1 ∈ z.cone ∧
    a p + b q - c (p+q-s.1) ≤ s.2}

private lemma bad_poly (a b c : Face ι) : PolyCone (bad x y z a b c) := by
  let l := ContinuousLinearMap.fst ℝ (Mom ι × ℝ) (Mom ι × Mom ι)
  let r := ContinuousLinearMap.snd ℝ (Mom ι × ℝ) (Mom ι × Mom ι)
  let p := (ContinuousLinearMap.fst ℝ _ _).comp r
  let q := (ContinuousLinearMap.snd ℝ _ _).comp r
  let t := p + q - (ContinuousLinearMap.fst ℝ _ _).comp l
  let h := (ContinuousLinearMap.snd ℝ _ _).comp l
  convert ((((PolyCone.sector x).preimage p).inter
    (((PolyCone.sector y).preimage q).inter
      (((PolyCone.sector z).preimage t).inter (.half (a.comp p + b.comp q - c.comp t - h))))).proj) using 1
  ext
  simp [bad,l,r,p,q,t,h,exists_and_left]

/-- Forward price certificate. -/
theorem balance {a b c : Face ι}
    (h : ∀ p ∈ x.cone, ∀ q ∈ y.cone, p+q ∈ z.cone → (p+q) none = 1 →
      c (p+q) ≤ a p + b q) :
    ∃ f : Face ι, (∀ s ∈ x, f (dir s) ≤ a (dir s)) ∧
      (∀ s ∈ y, f (dir s) ≤ b (dir s)) ∧
      (∀ s ∈ z, c (dir s) ≤ f (dir s)) := by
  have out : ((0 : Mom ι),-1) ∉ bad x y z a b c := by
    rintro ⟨p,hp,q,hq,r,e⟩
    simp only [sub_zero] at r e
    have p0 := Sector.nonneg hp
    have q0 := Sector.nonneg hq
    rcases eq_or_lt_of_le (add_nonneg p0 q0) with w|w
    · obtain rfl := Sector.eq_zero hp (by linarith)
      obtain rfl := Sector.eq_zero hq (by linarith)
      norm_num at e
    · have v := inv_pos.mpr w
      have g := h _ (Sector.smul v.le hp) _ (Sector.smul v.le hq)
        (by rw [← smul_add]; exact Sector.smul v.le r)
        (by rw [← smul_add]; simpa using inv_mul_cancel₀ w.ne')
      rw [← smul_add,map_smul,map_smul,map_smul,← smul_add] at g
      have := le_of_mul_le_mul_left g v
      linarith only [this,e]
  obtain ⟨T,m⟩ := bad_poly (x := x) (y := y) (z := z) a b c
  rw [m] at out
  push Not at out
  obtain ⟨g,hg,pos⟩ := out
  let f := (g (0,-1))⁻¹ • g.comp (ContinuousLinearMap.inl ℝ (Mom ι) ℝ)
  have low (t : Mom ι) (r) (w : (t,r) ∈ bad x y z a b c) : f t ≤ r := by
    have j := (m _).mp w _ hg
    rw [show (t,r) = (t,0) - r • ((0 : Mom ι),-1) by ext <;> simp,
      map_sub,map_smul,smul_eq_mul,mul_comm] at j
    exact (inv_mul_le_iff₀ pos).mpr (sub_nonpos.mp j)
  refine ⟨f, fun s m => low _ _ ⟨_,(Sector.dir_mem_cone _).mpr m,
    0,y.zero_mem_cone,by simp,by simp⟩,
    fun s m => low _ _ ⟨0,x.zero_mem_cone,_,(Sector.dir_mem_cone _).mpr m,by simp,by simp⟩,
    fun s m => ?_⟩
  simpa using low (-(dir s)) (-(c (dir s)))
    ⟨0,x.zero_mem_cone,0,y.zero_mem_cone, by simpa, by simp⟩

theorem across (dis : Disjoint (x : Set (Slope ι)) (y : Set (Slope ι))) (a b : Face ι) :
    ∃ f : Face ι, (∀ s ∈ x, f (dir s) ≤ a (dir s)) ∧ (∀ s ∈ y, b (dir s) ≤ f (dir s)) := by
  obtain ⟨f,h,_,j⟩ := balance (a := a) (b := a) (c := b) (x := x) (y := x) (z := y)
    (fun p hp q hq r e => by
      have pos := e.symm ▸ zero_lt_one (α := ℝ)
      exact (Set.disjoint_left.mp dis
        ((Sector.cone_iff pos).mp (Sector.add hp hq))
        ((Sector.cone_iff pos).mp r)).elim)
  exact ⟨_,h,j⟩

end OAI.NumberTheory.EllipticRank.ANG
