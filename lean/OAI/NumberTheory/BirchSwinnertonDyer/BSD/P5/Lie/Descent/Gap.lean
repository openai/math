module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Ops

/-!

# The one-digit gap

Suppose vectors in S give chart inputs x with the property that imposing
x=0 mod depth 1 already forces zero. If S has entropy nearly d log p, any
scalar matrix M for which Mx is also in a chart must be integral. Otherwise
a primitive row obtained by rescaling would already vanish modulo depth 1,
so S cannot fill the space.

We count the positive cost of the row constraint on the whole chart, by
testing on one coordinate, rather than deleting the coordinate.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real Filter
open scoped ENNReal

variable {r : Realization} {p : Nat.Primes} {j k : Type}

def Ordinary (M : Matrix k j (r.F p)) :=
  ∀ a b, ∃ x : ℚ_[p], M a b = algebraMap _ _ x

lemma scalar_integral (x : ℚ_[p]) (h : ‖x‖ ≤ 1) :
    algebraMap _ (r.F p) x ∈ r.fi p :=
  (r.scalarF p ⟨x,h⟩).property

lemma scalar_small (x : ℚ_[p]) (h : ‖x‖ < 1) :
    ∃ y : r.F p, y ∈ r.fi p ∧ p.val • y = algebraMap _ _ x := by
  obtain ⟨z,hz⟩ := (PadicInt.norm_lt_one_iff_dvd (p := p.val) ⟨x,h.le⟩).mp h
  refine ⟨_,(r.scalarF p z).property,?_⟩
  have hze := congrArg (fun z : ℤ_[p] => (z:ℚ_[p])) hz
  change x = _ at hze
  rw [PadicInt.coe_mul,PadicInt.coe_natCast] at hze
  rw [r.scalarF_val, hze,map_mul,map_natCast,nsmul_eq_mul]

variable [Fintype j] [Fintype k]

lemma primitive_row {M : Matrix k j (r.F p)} (ho : Ordinary M)
    {a : k} {b : j} (bad : M a b ∉ r.fi p) :
    ∃ (l : Matrix Unit k (r.F p)) (u : Matrix Unit j (r.F p)) (i : Matrix j Unit (r.F p)),
      (r.lie p).FI l ∧ (r.lie p).FI u ∧ (r.lie p).FI i ∧
      (p.val • l) * M = u ∧ u * i = 1 := by
  classical
  choose x hx using ho a
  have big : 1 < ‖x b‖ := lt_of_not_ge (fun h => bad (hx b ▸ scalar_integral _ h))
  obtain ⟨d,_,mx⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) ⟨b,Finset.mem_univ b⟩
  have dg := big.trans_le (mx b (Finset.mem_univ _))
  have dp : 0 < ‖x d‖ := zero_lt_one.trans dg
  obtain ⟨y,yi,py⟩ := scalar_small (r := r) (x d)⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ dg)
  refine ⟨Matrix.of (fun _ c => if c = a then y else 0),
    Matrix.of (fun _ c => algebraMap _ _ ((x d)⁻¹ * x c)),
    Matrix.of (fun c _ => if c = d then 1 else 0), ?_,?_,?_,?_,?_⟩
  · intro _ c; rw [Matrix.of_apply]; split
    · exact yi
    · exact (r.fi p).zero_mem
  · intro _ c
    refine scalar_integral _ ?_
    rw [norm_mul,norm_inv]
    exact (inv_mul_le_one₀ dp).mpr (mx c (Finset.mem_univ _))
  · intro c _; rw [Matrix.of_apply]; split
    · exact (r.fi p).one_mem
    · exact (r.fi p).zero_mem
  · ext _ c
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [Matrix.smul_apply,Matrix.of_apply,_root_.ite_eq_left rfl,py,hx,← map_mul,Matrix.of_apply]
    · intro i _ h; simp [h]
    · simp
  · ext _ _
    simp [Matrix.mul_apply]
    rw [← map_mul,inv_mul_cancel₀ (norm_pos_iff.mp dp),map_one]

structure Test {X : r.sat.RAb} (S : X.Part) (x : X ⟶ A r p j) : Prop where
  chart : S ≤ (depth r p j 0).preimage x
  free : S ⊓ (depth r p j 1).preimage x ≤ 0

variable {X : r.sat.RAb} {S : X.Part} {x : X ⟶ A r p j}

lemma gap_cost (t : Test S x)
    {u : Matrix Unit j (r.F p)} {i : Matrix j Unit (r.F p)}
    (hu : (r.lie p).FI u) (hi : (r.lie p).FI i) (eq : u * i = 1)
    (vanish : S ≤ (depth r p Unit 1).preimage (x ≫ vfin u)) :
    ENNReal.ofReal (log p.val) + h S 0 ≤
      ENNReal.ofReal (Fintype.card j * log p.val) := by
  let C := depth r p j 0
  let K := (depth r p Unit 1).preimage (vfin u)
  have e : h C (depth r p j 1) = h C (C ⊓ K) + h (C ⊓ K) (depth r p j 1) :=
    h_trans_group ((add_le_add le_rfl inf_le_left).trans_eq (depth_group ..).add_self)
      ((depth_group ..).inf ((depth_group ..).preimage _))
      (le_inf (depth_anti (by decide)) (fun _ _ => vfin_depth (m := u) hu))
  have est : h (depth r p Unit 0) (depth r p Unit 1) + h S 0 ≤ h C (depth r p j 1) := by
    rw [e,h_inf_self]
    apply add_le_add
    · unfold K
      rw [← h_image]
      refine h_mono_left ?_ _
      intro U z hz
      rw [← id_apply z, ← vfin_one, ← eq, vfin_mul, comp_apply]
      exact Part.mem_image _ (vfin_depth hi hz)
    · refine (h_anti_right _ t.free).trans ?_
      rw [h_inf_self,← h_image]
      exact h_mono_left (le_inf (Part.image_le_iff_le_preimage.mpr t.chart)
        (Part.image_le_iff_le_preimage.mpr vanish)) _
  simpa [C,h_depth] using est

lemma scalar_gap (t : Test S x)
    (large : ENNReal.ofReal (Fintype.card j * log p.val) <
      ENNReal.ofReal (log p.val) + h S 0)
    {M : Matrix k j (r.F p)} (ho : Ordinary M)
    (fits : S ≤ (depth r p k 0).preimage (x ≫ vfin M)) :
    (r.lie p).FI M := by
  intro a b
  by_contra bad
  obtain ⟨l,u,i,li,ui,ii,eq,inv⟩ := primitive_row ho bad
  refine large.not_ge (gap_cost t ui ii inv ?_)
  rw [← eq,vfin_mul,← Category.assoc,map_nsmul]
  intro U z hz
  rw [Part.preimage_apply,comp_apply,nsmul_apply]
  simpa using (depth_add 1 0).mpr (vfin_depth (m := l) li (fits hz))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
