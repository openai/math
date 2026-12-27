module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.AnnPos
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskSoft

/-!
# Soft norm on the annulus
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Filter Set Common

variable {q : Nat.Primes}

namespace Soft

open AnnPos

variable (t : Thickness q)

/-- Weight of X for the softer norm. -/
def weight : ℝ := max ‖(DiskPos.X : DiskPos q)‖ (Real.sqrt ‖t.c‖)

lemma weight_pos : 0 < weight t :=
  (Real.sqrt_pos.mpr (norm_pos_iff.mpr t.ne)).trans_le (le_max_right _ _)

lemma weight_lt : weight t < 1 :=
  max_lt ((disk_lt _).mpr (DiskPos.center_zero.mp DiskPos.center_X))
    ((Real.sqrt_lt (norm_nonneg _) zero_le_one).mpr (by rw [one_pow]; exact t.small))

lemma weight_disk : ‖(DiskPos.X : DiskPos q)‖ ≤ weight t := le_max_left ..

lemma weight_t : ‖t.scalar‖ ≤ weight t * weight t := by
  rw [Thickness.scalar,disk_const,t.norm_val]
  exact (Real.mul_self_sqrt (norm_nonneg _)).symm.trans_le
    (mul_self_le_mul_self (Real.sqrt_nonneg _) (le_max_right _ _))

private def wt (z : AnnPos t) := max ‖(coords t z).1‖ (‖(coords t z).2‖ * weight t)

private lemma wt_nonneg (z : AnnPos t) : 0 ≤ wt t z :=
  (norm_nonneg _).trans (le_max_left ..)

private lemma wt_add (x y) : wt t (x+y) ≤ max (wt t x) (wt t y) := by
  rw [wt,map_add]
  apply max_le
  · exact NA.add ((le_max_left ..).trans (le_max_left ..)) ((le_max_left ..).trans (le_max_right ..))
  · rw [Prod.snd_add]
    refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max ..) (weight_pos _).le).trans ?_
    rw [max_mul_of_nonneg _ _ (weight_pos _).le]
    exact max_le_max (le_max_right ..) (le_max_right ..)

private lemma wt_mul (x y) : wt t (x*y) ≤ wt t x * wt t y := by
  obtain ⟨a,b,rfl⟩ := x.exists_pair
  obtain ⟨c,d,rfl⟩ := y.exists_pair
  let r := weight t
  have hr : 0 < r := weight_pos _
  let A := max ‖a‖ (‖b‖ * r)
  let C := max ‖c‖ (‖d‖ * r)
  have ha : ‖a‖ ≤ A := le_max_left ..
  have hb : ‖b‖ * r ≤ A := le_max_right ..
  have hc : ‖c‖ ≤ C := le_max_left ..
  have hd : ‖d‖ * r ≤ C := le_max_right ..
  have hA := (norm_nonneg _).trans ha
  have bd := mul_le_mul hb hd (by positivity) hA
  simp only [wt,pair_mul,coords_pair]
  apply max_le
  · apply NA.sub ((norm_mul_le ..).trans (mul_le_mul ha hc (norm_nonneg _) hA))
    refine (norm_mul_le ..).trans ?_
    refine (mul_le_mul (norm_mul_le ..) (weight_t t) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm]
    exact bd
  · change _ * r ≤ A * C
    rw [← le_div_iff₀ hr]
    apply NA.add
    · apply NA.add
      · refine (norm_mul_le ..).trans ?_
        rw [le_div_iff₀ hr,mul_assoc]
        exact mul_le_mul ha hd (by positivity) hA
      · refine (norm_mul_le ..).trans ?_
        rw [le_div_iff₀ hr,mul_right_comm]
        exact mul_le_mul hb hc (by positivity) hA
    · refine (norm_mul_le ..).trans ?_
      refine (mul_le_mul (norm_mul_le ..) (weight_disk t) (norm_nonneg _) (by positivity)).trans ?_
      rw [le_div_iff₀ hr, mul_assoc _ (weight t) r,mul_mul_mul_comm]
      exact bd

@[no_expose]
def wtNorm : RingNorm (AnnPos t) where
  toFun := wt t
  map_zero' := by simp [wt]
  add_le' x y := (wt_add ..).trans (max_le (le_add_of_nonneg_right (wt_nonneg ..))
    (le_add_of_nonneg_left (wt_nonneg ..)))
  neg' x := by simp [wt]
  mul_le' := wt_mul t
  eq_zero_of_map_eq_zero' x e := by
    apply (coords t).injective
    rw [map_zero]
    have h := max_le_iff.mp e.le
    exact Prod.ext (norm_le_zero_iff.mp h.1) (norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_left h.2 (weight_pos _)))

scoped instance : NormedCommRing (AnnPos t) where
  __ := (wtNorm t).toNormedRing
  __ : CommRing (AnnPos t) := inferInstance

scoped instance : IsUltrametricDist (AnnPos t) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (wt_add t)

lemma ann_norm (z : AnnPos t) :
    ‖z‖ = max ‖(coords t z).1‖ (‖(coords t z).2‖ * weight t) := by rfl

lemma norm_pair (a b) : ‖pair t a b‖ = max ‖a‖ (‖b‖ * weight t) := by
  rw [ann_norm,coords_pair]

lemma ann_disk (x : DiskPos q) : ‖algebraMap _ (AnnPos t) x‖ = ‖x‖ := by
  rw [← pair_zero,norm_pair,norm_zero,zero_mul,max_eq_left (norm_nonneg _)]

lemma ann_const (x : ballCp q) : ‖algebraMap _ (AnnPos t) x‖ = ‖x‖ := by
  rw [const,ann_disk,disk_const]

lemma ann_bound (x : AnnPos t) : ‖x‖ ≤ 1 := by
  rw [ann_norm]
  exact max_le (disk_bound _)
    ((mul_le_of_le_one_left (weight_pos _).le (disk_bound _)).trans (weight_lt _).le)

lemma ann_lt (x : AnnPos t) :
    ‖x‖ < 1 ↔ x ∈ IsLocalRing.maximalIdeal _ := by
  obtain ⟨a,b,rfl⟩ := x.exists_pair
  rw [norm_pair,max_lt_iff, ← center_zero, center_pair,DiskPos.center_zero, ← disk_lt]
  exact and_iff_left (((mul_le_of_le_one_left (weight_pos _).le (disk_bound b))).trans_lt (weight_lt _))

lemma inducing : IsUniformInducing (coords t) := by
  have l (x : AnnPos t) : ‖x‖ ≤ ‖coords t x‖ := by
    rw [ann_norm,Prod.norm_def]
    exact max_le_max le_rfl (mul_le_of_le_one_right (norm_nonneg _) (weight_lt _).le)
  have u (x : AnnPos t) : ‖coords t x‖ ≤ (weight t)⁻¹ * ‖x‖ := by
    rw [← div_eq_inv_mul,le_div_iff₀ (weight_pos _),ann_norm,Prod.norm_def,
      max_mul_of_nonneg _ _ (weight_pos _).le]
    exact max_le_max (mul_le_of_le_one_right (norm_nonneg _) (weight_lt _).le) le_rfl
  have a : AntilipschitzWith 1 (coords t) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm,← map_sub,NNReal.coe_one,one_mul]
    exact l _
  have b : LipschitzWith ⟨(weight t)⁻¹, by exact inv_nonneg.mpr (weight_pos _).le⟩ (coords t) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y; rw [← map_sub]; exact u _
  exact a.isUniformInducing b.uniformContinuous

private def ring (I : Island q) (hi : t.val ∈ I.T) : Subring (AnnPos t) where
  carrier := {z | (coords t z).1 ∈ I.D ∧ (coords t z).2 ∈ I.D}
  zero_mem' := by simp
  one_mem' := by rw [_root_.Set.mem_ofPred, ← map_one (algebraMap (DiskPos q) (AnnPos t)), coords_disk]; simp
  add_mem' hx hy := by
    rw [_root_.Set.mem_ofPred,map_add]; exact ⟨add_mem hx.1 hy.1,add_mem hx.2 hy.2⟩
  neg_mem' hx := by rw [_root_.Set.mem_ofPred,map_neg]; exact ⟨neg_mem hx.1,neg_mem hx.2⟩
  mul_mem' {x y} hx hy := by
    rw [_root_.Set.mem_ofPred, ← pair_coords x, ← pair_coords y, pair_mul, coords_pair]
    exact ⟨sub_mem (mul_mem hx.1 hy.1) (mul_mem (mul_mem hx.2 hy.2) (I.D_constant hi)),
      add_mem (add_mem (mul_mem hx.1 hy.2) (mul_mem hx.2 hy.1))
        (mul_mem (mul_mem hx.2 hy.2) I.D_X)⟩

@[no_expose]
def piece (I : Island q) : Subring (AnnPos t) := by
  classical
  exact if h : t.val ∈ I.T then ring t I h else ⊥

variable {t} {I : Island q}

lemma mem_piece (hi : t.val ∈ I.T) {z} :
    z ∈ piece t I ↔ (coords t z).1 ∈ I.D ∧ (coords t z).2 ∈ I.D := by
  rw [piece,_root_.dite_eq_left hi]; rfl

lemma pair_piece (hi : t.val ∈ I.T) {a b} (ha : a ∈ I.D) (hb : b ∈ I.D) :
    pair t a b ∈ piece t I := by
  rw [mem_piece hi,coords_pair]; exact ⟨ha,hb⟩

lemma disk_piece (hi : t.val ∈ I.T) {a} (ha : a ∈ I.D) :
    algebraMap _ _ a ∈ piece t I := by
  rw [mem_piece hi,coords_disk]; exact ⟨ha,I.D.zero_mem⟩

lemma const_piece (hi : t.val ∈ I.T) {a} (ha : a ∈ I.T) :
    algebraMap _ _ a ∈ piece t I :=
  disk_piece hi (I.D_constant ha)

lemma X_piece (hi : t.val ∈ I.T) : X t ∈ piece t I := by rw [mem_piece hi,coords_X]; simp

lemma Y_piece (hi : t.val ∈ I.T) : Y t ∈ piece t I :=
  sub_mem (disk_piece hi I.D_X) (X_piece hi)

lemma piece_complete (hi : t.val ∈ I.T) : IsComplete (piece t I : Set (AnnPos t)) := by
  apply (inducing t).isComplete_iff.mp
  have e : (coords t) '' (piece t I : Set (AnnPos t)) =
      (I.D : Set (DiskPos q)) ×ˢ (I.D : Set (DiskPos q)) := by
    ext ⟨a,b⟩
    constructor
    · rintro ⟨z,hz,he⟩
      rw [← he]
      exact (mem_piece hi).mp hz
    · exact fun h => ⟨_,pair_piece hi h.1 h.2,coords_pair t a b⟩
  rw [e]
  intro F h g
  obtain ⟨a,ha,ht⟩ := disk_complete I _ (h.map uniformContinuous_fst)
    (le_principal_iff.mpr <| mem_map.mpr (mem_of_superset (le_principal_iff.mp g) (fun _ hx => hx.1)))
  obtain ⟨b,hb,hu⟩ := disk_complete I _ (h.map uniformContinuous_snd)
    (le_principal_iff.mpr <| mem_map.mpr (mem_of_superset (le_principal_iff.mp g) (fun _ hx => hx.2)))
  exact ⟨(a,b),⟨ha,hb⟩, tendsto_id'.mp (Tendsto.prodMk_nhds ht hu)⟩

lemma eventually_piece (z : AnnPos t) :
    ∀ᶠ I in atTop, z ∈ piece t I := by
  obtain ⟨a,b,rfl⟩ := z.exists_pair
  filter_upwards [Island.eventually_mem t.val, Island.eventually_D a, Island.eventually_D b]
    with I h ha hb
  exact pair_piece h ha hb

variable (t)

def ann : Soft q (AnnPos t) where
  bound := ann_bound t
  lt := ann_lt t
  blocks := Filter.map (piece t) atTop
  complete := eventually_map.mpr <| (Island.eventually_mem t.val).mono fun _ h => piece_complete h
  mem x := eventually_map.mpr (eventually_piece x)
  coeff f := eventually_map.mpr <| ((Island.eventually_mem t.val).and (Island.eventually_D f)).mono
    fun I h i => const_piece h.1 (I.mem_D.mp h.2 i)

lemma ann_responsive : Responsive q (AnnPos t) := (ann t).responsive

end Soft
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
