module
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Wave
public import Mathlib.Analysis.Matrix.Normed

/-!
# Gauge matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}

open Common S Matrix IsUltrametricDist
open scoped Fast Matrix.Norms.Elementwise

variable {V : CRep ℚ_[p] (Gp p)} {c : Coord V}

section
variable {R : Type} [NormedRing R] {ι : Type} [Fintype ι]

lemma vec_bound [IsUltrametricDist R] (M : Matrix ι ι R) (x : ι → R) :
    ‖M *ᵥ x‖ ≤ ‖M‖ * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
      (norm_mul_le ..).trans <| mul_le_mul (norm_entry_le_entrywise_sup_norm _)
        (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)

namespace Fast

scoped instance [IsUltrametricDist R] : IsUltrametricDist (Matrix ι ι R) :=
  inferInstanceAs (IsUltrametricDist (ι → ι → R))

scoped instance [DecidableEq ι] [IsUltrametricDist R] : NormedRing (Matrix ι ι R) where
  norm_mul_le M N := (Matrix.norm_le_iff (by positivity)).mpr fun i j =>
    norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ =>
      (norm_mul_le ..).trans <| mul_le_mul (norm_entry_le_entrywise_sup_norm _)
        (norm_entry_le_entrywise_sup_norm _) (norm_nonneg _) (norm_nonneg _)
  dist_eq := SeminormedAddGroup.dist_eq

end Fast

open scoped Fast

lemma norm_mOne [NormOneClass R] [DecidableEq ι] : ‖(1 : Matrix ι ι R)‖ ≤ 1 :=
  (Matrix.norm_le_iff zero_le_one).mpr fun i j => by
    classical
    by_cases h : i=j <;> simp [Matrix.one_apply,h]

variable {R' : Type} [NormedRing R']

lemma norm_map_le (M : Matrix ι ι R) (f : R → R') (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    ‖M.map f‖ ≤ ‖M‖ :=
  (Matrix.norm_le_iff (norm_nonneg _)).mpr fun _ _ =>
    (hf _).trans (norm_entry_le_entrywise_sup_norm _)

lemma norm_map_bound (M : Matrix ι ι R) (f : R → R') {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ x, ‖f x‖ ≤ b * ‖x‖) : ‖M.map f‖ ≤ b * ‖M‖ :=
  (Matrix.norm_le_iff (by positivity)).mpr fun _ _ =>
    (hf _).trans (mul_le_mul_of_nonneg_left (norm_entry_le_entrywise_sup_norm _) hb)

end

lemma gal_one (x : c.D J) : c.gal 1 x=x := Subtype.ext (c.diag_one _)

lemma gal_mul (g h) (x : c.D J) : c.gal (g*h) x=c.gal g (c.gal h x) :=
  Subtype.ext (c.diag_mul ..)

lemma gal_fixed {g} (hg : g ∈ H' p) (x : c.D J) : c.gal g x = x :=
  Subtype.ext ((c.mem_D _).mp x.property g hg)

lemma commuting (g h) (x : c.D J) : c.gal g (c.gal h x)=c.gal h (c.gal g x) := by
  have t : (h*g)⁻¹ * (g*h) ∈ H' p := by
    apply sub_H' p
    rw [mem_H,map_mul,map_mul (chiQp p) g,mul_comm (chiQp p g),← map_mul,← map_mul,
      inv_mul_cancel,map_one]
  rw [← gal_mul,← gal_mul, ← mul_inv_cancel_left (h*g) (g*h), gal_mul,gal_fixed t]

namespace Gauge

variable (u : Gauge c J)

def A (g : Gp p) : Matrix c.ι c.ι (S p J) :=
  Matrix.of fun i j => u.read (c.gal g (u.v j)) i

lemma A_fix (g i j) : Fixed (u.A g i j) := u.fixed_read _ _

lemma res_A (e : I ≤ J) (g) : (u.A g).map (S.res e) = (u.res e).A g := by
  ext i j : 1
  change S.res e (u.read _ _) = _
  rw [res_read,c.res_gal,res_v]; rfl

lemma read_v (i j) : u.read (u.v j) i = (1 : Matrix c.ι c.ι (S p J)) i j := by
  apply Subtype.ext
  rw [coe_read]
  change (u.N*u.M) i j=_
  rw [u.NM,Matrix.one_apply,Matrix.one_apply]; split <;> rfl

lemma read_sum (x : c.D J) (r : c.ι → S p J) (y : c.ι → c.D J)
    (h : x.val = ∑ j, (r j).val • (y j).val) (i) :
    u.read x i = ∑ j, u.read (y j) i * r j := by
  apply Subtype.ext
  rw [coe_read,h,mulVec_sum,Finset.sum_apply]
  simp [mulVec_smul,coe_read,mul_comm]

lemma law (g) (x : c.D J) :
    u.read (c.gal g x) = u.A g *ᵥ (fun i => gal g (u.read x i)) := by
  apply funext
  apply u.read_sum _ _ (fun j => c.gal g (u.v j))
  change c.diag g x.val=_
  nth_rw 1 [← u.reconstruction x]
  refine (map_sum (AddMonoidHom.mk' _ (c.diag_add g)) _ _).trans
    (Finset.sum_congr rfl (fun _ _ => c.diag_smulB ..))

lemma pair_apply (g h i j) :
    (u.A g * (u.A h).map (gal g)) i j =
      u.read (c.gal g (c.gal h (u.v j))) i := by
  rw [law]; rfl

lemma pair (g h) :
    u.A g * (u.A h).map (gal g) = u.A h * (u.A g).map (gal h) := by
  ext i j : 1
  rw [pair_apply,pair_apply,commuting]

lemma A_H {g} (hg : g ∈ H' p) : u.A g=1 := by
  ext i j : 1
  rw [A,of_apply,gal_fixed hg,read_v]

lemma continuous_A [IsModuleTopology ℚ_[p] V] : Continuous u.A := by
  have e (j) : Continuous fun g => c.gal g (u.v j) :=
    Continuous.subtype_mk (c.continuous_diag'.comp (continuous_id.prodMk continuous_const)) _
  apply continuous_matrix
  intro i j
  change Continuous fun g => u.read (c.gal g (u.v j)) i
  exact (continuous_apply i).comp (u.read.cont.comp (e j))

open Filter Topology

lemma deep [IsModuleTopology ℚ_[p] V] : ∃ s : Step p, ‖u.A s.σ - 1‖ ≤ 1/64 := by
  let Z := {g | 1/64 ≤ ‖u.A g - 1‖}
  have z : (cycExp p '' Z)ᶜ ∈ 𝓝 0 :=
    ((continuous_cycExp p).isClosedMap _ (isClosed_le continuous_const
      (u.continuous_A.sub continuous_const).norm)).isOpen_compl.mem_nhds
      (by rintro ⟨g,hg,e⟩; norm_num [u.A_H ((cycExp_zero_iff p g).mp e)] at hg)
  have t : Tendsto (fun n : ℕ => (p.val : ℤ_[p])^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (Ready.p1 p))
  obtain ⟨n,hn,hz⟩ := ((eventually_gt_atTop 0).and (t.eventually z)).exists
  obtain ⟨s,rfl⟩ := Step.exists_step p n hn
  refine ⟨s, le_of_not_gt fun h => hz ⟨s.σ,h.le,?_⟩⟩
  rw [Step.σ,cycExp_gamma_pow,Step.m,Nat.cast_pow]

variable {b : ℝ}

lemma small_iff (hb : 0 ≤ b) : u.Small b ↔ ‖u.M‖ ≤ b ∧ ‖u.N‖ ≤ b := by
  simp [Matrix.norm_le_iff hb,Small]

lemma norm_pi_val (z : c.ι → S p J) : ‖(fun i => (z i).val)‖ = ‖z‖ := rfl

lemma read_bound (hs : u.Small b) (hb : 0 ≤ b) (x) :
    ‖u.read x‖ ≤ b*‖x‖ :=
  (vec_bound u.N x.val).trans (mul_le_mul_of_nonneg_right ((u.small_iff hb).mp hs).2 (norm_nonneg _))

lemma of_read_bound (hs : u.Small b) (hb : 0 ≤ b) (x) :
    ‖x‖ ≤ b*‖u.read x‖ := by
  change ‖x.val‖ ≤ _
  conv_lhs => rw [← u.MNv x.val]
  exact (vec_bound u.M _).trans (mul_le_mul_of_nonneg_right ((u.small_iff hb).mp hs).1 (norm_nonneg _))

variable (H : (Matrix c.ι c.ι (S p J))ˣ)

def rotate (hH : ∀ i j, Fixed (H.val i j)) : Gauge c J where
  M := u.M * H.val.map (S p J).val
  N := (H⁻¹).val.map (S p J).val * u.N
  MN := by rw [mul_assoc,← mul_assoc _ _ u.N,← Matrix.map_mul,Units.mul_inv,Matrix.map_one,one_mul,u.MN] <;> simp
  NM := by rw [mul_assoc,← mul_assoc u.N,u.NM,one_mul,← Matrix.map_mul,Units.inv_mul,Matrix.map_one] <;> simp
  inv j := (u.invariant_iff (fun i => (H.val i j).val)).mpr (fun i g h => congrArg Subtype.val (hH i j g h))

variable (hH : ∀ i j, Fixed (H.val i j))

lemma rw_v (i j) : u.read ((u.rotate H hH).v j) i = H.val i j :=
  Subtype.ext (congrFun (u.NMv (fun k => (H.val k j).val)) i)

lemma rw_read (x) :
    u.read x = H.val *ᵥ (u.rotate H hH).read x := by
  funext i
  rw [u.read_sum _ _ _ ((u.rotate H hH).reconstruction x).symm]
  simp [rw_v,mulVec,dotProduct]

lemma rotate_A (g) :
    u.A g * H.val.map (gal g) = H.val * (u.rotate H hH).A g := by
  ext i j : 1
  have e := congrFun (u.rw_read H hH (c.gal g ((u.rotate H hH).v j))) i
  rw [law] at e
  simp_rw [rw_v] at e
  exact e

end Gauge

lemma norm_diff_le {X : Type*} [SeminormedAddCommGroup X] [IsUltrametricDist X] (x y : X) :
    ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by simpa [sub_eq_add_neg] using norm_add_le_max x (-y)

lemma tiny {a b r : ℝ} (b0 : 0 ≤ b) (hr : r < 1)
    (h : a ≤ max b (r*a)) : a ≤ b :=
  le_of_not_gt fun gt =>
    (max_lt gt (mul_lt_of_lt_one_left (b0.trans_lt gt) hr)).not_ge h

lemma unit_small {R : Type*} [NormedRing R] [IsUltrametricDist R]
    (h : ‖(1 : R)‖ ≤ 1) (u : Rˣ) (hu : ‖1-u.val‖ < 1) :
    ‖u.val‖ ≤ 1 ∧ ‖(u⁻¹).val‖ ≤ 1 := by
  constructor
  · rw [← sub_sub_cancel 1 u.val]; exact (norm_diff_le ..).trans (max_le h hu.le)
  · apply tiny zero_le_one hu
    have z := norm_mul_le (1-u.val) (u⁻¹).val
    rw [sub_mul,one_mul,Units.mul_inv] at z
    calc ‖(u⁻¹).val‖ = ‖1+((u⁻¹).val-1)‖ := by rw [add_sub_cancel]
         _ ≤ _ := (norm_add_le_max ..).trans (max_le_max h z)

lemma Gauge.small_rotate (u : Gauge c J) {b : ℝ} (hb : 0 ≤ b) (hs : u.Small b)
    (H : (Matrix c.ι c.ι (S p J))ˣ) (hH) (h : ‖1-H.val‖ < 1) :
    (u.rotate H hH).Small b := by
  obtain ⟨hM,hN⟩ := (u.small_iff hb).mp hs
  obtain ⟨h₁,h₂⟩ := unit_small norm_mOne H h
  rw [(u.rotate H hH).small_iff hb]
  exact ⟨(norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
    ((norm_map_le _ _ (fun _ => le_rfl)).trans h₁)).trans hM),
    (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((norm_map_le _ _ (fun _ => le_rfl)).trans h₂)).trans hN)⟩

end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
