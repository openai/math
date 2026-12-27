module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Depth

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I J : Type*}

/-- A label with tame geometric budget and prescribed log delays.
There are no bounds on delays here; they will typically be linear
in geometric parameter `v`, or at least polynomial in the ordinary
parameter. -/
structure Cruise (v low high : I → ℝ) (l : I → Label) : Prop where
  a : ∀ i, (l i).a = low i
  b : ∀ i, (l i).b = high i
  budget : ExpLin v fun i => (l i).K

variable {u v v' a b a' b' : I → ℝ} {l m : I → Label}
namespace Cruise

lemma const (v : I → ℝ) (l : Label) :
    Cruise v (fun _ => l.a) (fun _ => l.b) (fun _ => l) :=
  ⟨fun _ => rfl, fun _ => rfl, .const ..⟩

lemma basic (v : I → ℝ) :
    Cruise v (fun _ => 0) (fun _ => 0) (fun _ => .basic) := const v .basic

lemma ab (h : Cruise v a b l) (i : I) : a i ≤ b i := by
  rw [← h.a, ← h.b]; exact (l i).ab

lemma reindex (h : Cruise v a b l) (f : J → I) :
    Cruise (fun j => v (f j)) (fun j => a (f j)) (fun j => b (f j)) (fun j => l (f j)) :=
  ⟨fun _ => h.a _, fun _ => h.b _, h.budget.comp f⟩

lemma mono (h : Cruise v a b l) (hv : Lin v' v) : Cruise v' a b l :=
  ⟨h.a, h.b, h.budget.mono hv⟩

lemma congr (h : Cruise v a b l)
    (ha : ∀ i, a i = a' i) (hb : ∀ i, b i = b' i) :
    Cruise v a' b' l :=
  funext ha ▸ funext hb ▸ h

lemma hull (h : Cruise v a b l) (k : Cruise v a' b' m) :
    Cruise v (fun i => min (a i) (a' i)) (fun i => max (b i) (b' i))
      (fun i => l i ⊔ m i) :=
  ⟨fun i => by simp [h.a, k.a],
   fun i => by simp [h.b, k.b], h.budget.max k.budget⟩

lemma sup (h : Cruise v a b l) (k : Cruise v a b m) :
    Cruise v a b (fun i => l i ⊔ m i) :=
  (h.hull k).congr (fun _ => min_self _) (fun _ => max_self _)

lemma mul (h : Cruise v a b l) (k : Cruise v a' b' m)
    (ha : ExpLin v fun i => Real.exp (-a i)) :
    Cruise v (fun i => a i + a' i) (fun i => b i + b' i)
      (fun i => l i * m i) :=
  ⟨fun i => by simp [h.a, k.a],
   fun i => by simp [h.b, k.b], by
     simp only [Label.mul_K, h.a]
     exact h.budget.max (ha.mul k.budget)⟩

lemma widen (h : Cruise v a b l) (hr : Regular u l)
    (ha : Poly u a') (hb : Poly u b')
    (ha' : ∀ i, a' i ≤ a i) (hb' : ∀ i, b i ≤ b' i) :
    ∃ m, Cruise v a' b' m ∧ Regular u m ∧ ∀ i, l i ≤ m i := by
  let m i : Label := ⟨a' i, b' i, (l i).K, (ha' i).trans ((h.ab i).trans (hb' i)), (l i).pos⟩
  refine ⟨m, ⟨fun _ => rfl, fun _ => rfl, h.budget⟩, ⟨ha, hb, hr.logK⟩, ?_⟩
  intro i
  exact ⟨(ha' i).trans (h.a i).ge, (h.b i).le.trans (hb' i), le_rfl⟩

lemma exists_regular (v : I → ℝ)
    (ha : Poly u a) (hb : Poly u b) (hab : ∀ i, a i ≤ b i) :
    ∃ l, Cruise v a b l ∧ Regular u l :=
  ⟨fun i => ⟨_,_,_,hab i,one_pos⟩,
   ⟨fun _ => rfl, fun _ => rfl, .const ..⟩, ⟨ha, hb, .const u (Real.log 1)⟩⟩

/-- The standard geometric envelope at a given constant. -/
def envelope (v : I → ℝ) (hab : ∀ i, a i ≤ b i) (c : ℝ) (i : I) : Label :=
  ⟨a i, b i, Real.exp (c * (1 + |v i|)), hab i, Real.exp_pos _⟩

lemma envelope_cruise (v : I → ℝ) (hab : ∀ i, a i ≤ b i) (c : ℝ) :
    Cruise v a b (envelope v hab c) :=
  ⟨fun _ => rfl, fun _ => rfl,
    (((Lin.const _ 1).add (Lin.refl v).abs).const_mul c).exp⟩

lemma envelope_regular (ha : Poly u a) (hb : Poly u b)
    (hv : Poly u v) (hab : ∀ i, a i ≤ b i) (c : ℝ) :
    Regular u (envelope v hab c) := by
  refine ⟨ha,hb,?_⟩
  simp only [envelope, Real.log_exp]
  exact (Poly.const _ c).mul ((Poly.const _ 1).add hv.abs)

lemma le_envelope (h : Cruise v a b l) :
    ∃ c, 0 ≤ c ∧ ∀ i, l i ≤ envelope v h.ab c i := by
  obtain ⟨c,hc,hK⟩ := h.budget.bound
  exact ⟨c,hc,fun i => ⟨(h.a i).ge, (h.b i).le, (le_abs_self _).trans (hK i)⟩⟩

/-- Choose larger labels constant across fibers, assuming regularity
and budget with the pulled-back ordinary and geometric parameters,
respectively. Doesn't assume a comparison between parameters. -/
lemma descend (f : J → I) {l : J → Label}
    (h : Cruise (fun j => v (f j)) (fun j => a (f j)) (fun j => b (f j)) l)
    (hr : Regular (fun j => u (f j)) l)
    (ha : Poly u a) (hb : Poly u b) (hab : ∀ i, a i ≤ b i) :
    ∃ m, Cruise v a b m ∧ Regular u m ∧ ∀ j, l j ≤ m (f j) := by
  obtain ⟨c,hc,hK⟩ := h.budget.bound
  obtain ⟨P,hP⟩ := hr.logK
  let k (i : I) := min (c * (1 + |v i|)) (P |u i|)
  have hk : Poly u k :=
    ((Poly.refl _).abs.growth P).of_le' fun i => by
      dsimp [k]
      rw [abs_of_nonneg (le_min (by positivity) (P.nonneg _))]
      exact min_le_right ..
  refine ⟨fun i => ⟨_,_,Real.exp (k i),hab i,Real.exp_pos _⟩,
    ⟨fun _ => rfl, fun _ => rfl, ?_⟩,
    ⟨ha, hb, hk.congr fun i => (Real.log_exp _).symm⟩,
    fun j => ⟨(h.a j).ge, (h.b j).le, ?_⟩⟩
  · refine (envelope_cruise v hab c).budget.of_le' fun i => ?_
    simp only [envelope, Real.abs_exp]
    exact Real.exp_le_exp.mpr (min_le_left ..)
  · exact (Real.log_le_iff_le_exp (l j).pos).mp (le_min
      ((Real.log_le_iff_le_exp (l j).pos).mpr ((le_abs_self _).trans (hK j)))
      ((le_abs_self _).trans (hP j)))

/-- Arbitrary chains (no regularity conclusion here; for that see
`Regular.chain` which assumes ordinary polynomial length). -/
lemma chain {n : I → ℕ} {a b : ∀ i, Fin (n i) → ℝ} {l : ∀ i, Fin (n i) → Label}
    (h : Cruise (fun p : Σ i, Fin (n i) => v p.1) (fun p => a p.1 p.2)
      (fun p => b p.1 p.2) (fun p => l p.1 p.2))
    (hpref : ExpLin (fun p : Σ i, Fin (n i) => v p.1)
      (fun p => Real.exp (-(∑ j ∈ Finset.univ.filter (· < p.2), a p.1 j)))) :
    Cruise v (fun i => ∑ j, a i j) (fun i => ∑ j, b i j)
      (fun i => Label.chain (l i)) := by
  constructor
  · intro i
    rw [Label.chain_a]
    exact Finset.sum_congr rfl fun j _ => h.a ⟨i,j⟩
  · intro i
    rw [Label.chain_b]
    exact Finset.sum_congr rfl fun j _ => h.b ⟨i,j⟩
  obtain ⟨c,hc,hK⟩ := (hpref.mul h.budget).bound
  refine ((((Lin.const _ 1).add (Lin.refl v).abs).const_mul c).exp).of_le' fun i => ?_
  rw [abs_of_pos (Label.pos _)]
  simp only [Label.chain]
  split
  · refine Finset.sup'_le _ _ fun k _ => ?_
    simp only [show ∀ j, (l i j).a = a i j from fun j => h.a ⟨i,j⟩]
    exact (le_abs_self _).trans (hK ⟨i,k⟩)
  · exact Real.one_le_exp (by positivity)

lemma glue (p : I → Prop)
    (h : Cruise (fun i : {i // p i} => v i) (fun i => a i) (fun i => b i) (fun i => l i))
    (h' : Cruise (fun i : {i // ¬ p i} => v i) (fun i => a i) (fun i => b i) (fun i => l i)) :
    Cruise v a b l := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · by_cases hi : p i
    · exact h.a ⟨i,hi⟩
    · exact h'.a ⟨i,hi⟩
  · by_cases hi : p i
    · exact h.b ⟨i,hi⟩
    · exact h'.b ⟨i,hi⟩
  · obtain ⟨c,hc,hK⟩ := h.budget
    obtain ⟨d,_,hK'⟩ := h'.budget
    refine ⟨max c d, hc.trans (le_max_left ..), fun i => ?_⟩
    by_cases hi : p i
    · exact (hK ⟨i,hi⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    · exact (hK' ⟨i,hi⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

lemma empty [IsEmpty I] : Cruise v a b l :=
  ⟨isEmptyElim,isEmptyElim,0,le_rfl,isEmptyElim⟩

end Cruise
end BSD.Depth

namespace BSD.Bound

variable {I : Type*} {u f : I → ℝ}

lemma ExpLin.poly_ell (h : ExpLin (fun i => Bound.ell (u i)) f) : Poly u f := by
  obtain ⟨c,_,h⟩ := h.bound
  obtain ⟨n,hn⟩ := exists_nat_gt c
  refine ((Poly.const u (Real.exp c)).mul
    (((Poly.const u 1).add (Poly.refl u).abs).pow n)).of_le' fun i => (h i).trans ?_
  rw [abs_of_nonneg (ell_nonneg _), mul_add, mul_one,
    ← exp_ell, ← Real.exp_nat_mul, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn.le (ell_nonneg _)))

lemma Poly.expLin_ell (h : Poly u f) : ExpLin (fun i => ell (u i)) f := by
  obtain ⟨P,h⟩ := h
  have h₀ : ExpLin (fun i => ell (u i)) u := Lin.refl _
  exact (h₀.abs.growth P).of_le' h

end BSD.Bound

namespace BSD.Depth.Cruise
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

lemma budget_poly {I : Type*} {u a b : I → ℝ} {l : I → Label}
    (h : Cruise (fun i => ell (u i)) a b l) :
    Poly u (fun i => (l i).K) :=
  h.budget.poly_ell

end BSD.Depth.Cruise

end OAI.NumberTheory.BirchSwinnertonDyer
