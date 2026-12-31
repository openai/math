module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Frame
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Extend
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Cross
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Avoid

/-! # Pole pairs over patches of constants -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

open RatFunc Filter

namespace Frame
variable {L : Type} [Field L] (f g : Frame L)

def pole (c : L) := (f.x - C c)⁻¹

def loc (c : L) := f.a + c*f.b

lemma pole_eq (c : L) : f.pole c = C f.b / r (f.loc c) := by
  rw [pole,x,div_sub' (hc := (map_ne_zero _).mpr f.ne),inv_div]
  simp [r,loc,sub_sub,mul_comm]

def gap (c d : L) := f.loc c - g.loc d
def left (c d : L) := g.b / f.gap g c d
def right (c d : L) := f.b / f.gap g c d

lemma relation {c d} (ne : f.gap g c d ≠ 0) :
    f.pole c * g.pole d =
      C (f.left g c d)*f.pole c + C (-(f.right g c d))*g.pole d := by
  rw [pole_eq,pole_eq,left,right,map_neg,map_div₀,map_div₀]
  field_simp [(map_ne_zero C).mpr ne,r_ne]
  rw [gap,← r_sub]
  ring

lemma vanish {p : Place (RatFunc L) L} (h : p.Retract) (k : X ∉ p.dom)
    (c : L) : f.pole c ∈ p.dom ∧ p (f.pole c) = 0 := by
  have ne : r (f.loc c) ∉ p.dom := fun m => k (by
    simpa [r,algebraMap_eq_C] using p.dom.add_mem m (h (f.loc c)).1)
  obtain ⟨m,e⟩ := p.outside ne
  rw [pole_eq,div_eq_mul_inv]
  have a : C f.b ∈ p.dom := (h _).1
  exact ⟨mul_mem a m, by rw [p.mul a m,e,mul_zero]⟩

lemma separate {R : Subring L} (P : Pool R) {v : ValuationSubring L}
    (h : R ≤ v.toSubring) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      f.gap g (P i) (P j) ≠ 0 ∧
      f.left g (P i) (P j) ∈ v.toSubring ∧ f.right g (P i) (P j) ∈ v.toSubring := by
  filter_upwards [P.affine h (f.a - g.a) f.b] with i hi
  filter_upwards [P.affine h (g.a - f.loc (P i)) g.b] with j hj
  let d := f.gap g (P i) (P j)
  have lg : v.valuation g.b ≤ v.valuation d := by
    unfold d gap
    rw [v.valuation.map_sub_swap]
    simpa [loc, sub_eq_add_neg,add_right_comm g.a] using hj
  have lf : v.valuation f.b ≤ v.valuation d := by
    apply hi.trans
    rw [show f.a - g.a + P i * f.b = d + P j * g.b by unfold d gap loc; ring]
    refine (v.valuation.map_add _ _).trans (max_le le_rfl ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (v_le.mp (h (P.mem j)))).trans lg
  have pos : 0 < v.valuation d :=
    (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr f.ne)).trans_le lf
  rw [left,right,v_le,v_le,map_div₀,map_div₀]
  exact ⟨(map_ne_zero _).mp pos.ne', (div_le_one₀ pos).mpr lg, (div_le_one₀ pos).mpr lf⟩

variable {I : Type} (F : I → Frame L) {R : Subring L}

def poles (c : L) := Set.range (fun i => (F i).pole c)

lemma cross [Finite I] (P : Pool R) {v : ValuationSubring L} (h : R ≤ v.toSubring) :
    ∃ A ≤ v.toSubring, FG R A ∧ ∃ c ∈ R, ∃ d ∈ R,
      Cross (A.map C) (poles F c) (poles F d) := by
  obtain ⟨i,m⟩ := (eventually_all.mpr (fun t : I × I => separate (F t.1) (F t.2) P h)).exists
  obtain ⟨j,k⟩ := (eventually_all.mpr m).exists
  let a (t : I × I) := (F t.1).left (F t.2) (P i) (P j)
  let b (t : I × I) := (F t.1).right (F t.2) (P i) (P j)
  let s := Set.range a ∪ Set.range b
  refine ⟨adj R s,adj_le h ?_,⟨s,(Set.finite_range _).union (Set.finite_range _),rfl⟩,
    _,P.mem i,_,P.mem j,?_⟩
  · rintro _ (⟨t,rfl⟩ | ⟨t,rfl⟩)
    · exact (k t).2.1
    · exact (k t).2.2
  · rintro _ ⟨u,rfl⟩ _ ⟨w,rfl⟩
    exact ⟨_, ⟨_,adj_gens (.inl ⟨(u,w),rfl⟩),rfl⟩,
      _,⟨_,neg_mem (adj_gens (.inr ⟨(u,w),rfl⟩)),rfl⟩,
      relation _ _ (k (u,w)).1⟩

lemma meet [IsAlgClosed L] {c d} (h : Cross (R.map C) (poles F c) (poles F d)) :
    adj (R.map C) (poles F c) ⊓ adj (R.map C) (poles F d) ≤ R.map C := by
  intro y hy
  have bdd (p : Place (RatFunc L) L) (hp : p.Retract) : y ∈ p.dom := by
    let v := p.vpre ⊤
    have m : R.map C ≤ v.toSubring := by
      rintro _ ⟨a,_,rfl⟩
      exact ⟨(hp a).1,trivial⟩
    obtain k | k := h.either m
    · exact (k hy.1).1
    · exact (k hy.2).1
  obtain ⟨a,rfl⟩ := Place.of_bounded bdd
  obtain ⟨p,hp,k⟩ := Place.escape (transcendental_X (K := L))
  have e : adj (R.map C) (poles F c) ≤ p.pre R := by
    apply adj_le
    · rintro _ ⟨b,m,rfl⟩
      exact ⟨(hp b).1,(hp b).2.symm ▸ m⟩
    · rintro _ ⟨t,rfl⟩
      obtain ⟨m,g⟩ := (F t).vanish hp k c
      exact ⟨m,g.symm ▸ R.zero_mem⟩
  exact ⟨a,by rw [← (hp a).2]; exact (e hy.1).2,rfl⟩

end Frame
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

