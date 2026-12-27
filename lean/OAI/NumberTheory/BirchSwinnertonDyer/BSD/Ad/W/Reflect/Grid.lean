module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Feed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Torus

/-!
# Dyadic grids on the square torus

Holes of radius c/2ᵏ at all 2ᵏ-torsion points, with 0<c<1/64.
Compatible with doubling and regular for large k. Tend through sampling filter
in the iterated limit (first k→∞, then c→0).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate


namespace W
namespace Reflect
open RS.Torus

private lemma card_aux (n : ℕ) (hn : n ≠ 0) :
    {x : UnitAddCircle | n • x = 0}.encard = n := by
  refine (AddCircle.card_torsion_le_of_isSMulRegular _ _ hn
    (nsmul_right_injective hn)).antisymm ?_
  have : NeZero n := ⟨hn⟩
  let f (i : ZMod n) : {x : UnitAddCircle // n • x = 0} :=
    ⟨i.toAddCircle, by rw [← map_nsmul]; simp [nsmul_eq_mul]⟩
  rw [show (n : ℕ∞) = ENat.card (ZMod n) by simp]
  exact ENat.card_le_card_of_injective (f := f) fun _ _ h =>
    ZMod.toAddCircle_injective n (congrArg Subtype.val h)

def nodes (k : ℕ) : AddSubgroup Torus := (nsmulAddMonoidHom (2^k)).ker

lemma mem_nodes {k x} : x ∈ nodes k ↔ (2^k : ℕ) • x = 0 := Iff.rfl

lemma card_nodes (k) : ENat.card (nodes k) = (((2^k)^2 : ℕ) : ℕ∞) := by
  let s := {x : UnitAddCircle | (2^k : ℕ) • x = 0}
  change (nodes k : Set Torus).encard = _
  have e : (nodes k : Set Torus) = s ×ˢ s := by
    ext x
    change ((2^k:ℕ) • x = 0) ↔ _
    exact Prod.ext_iff
  rw [e, encard_prod, card_aux _ (by positivity), sq,Nat.cast_mul]

instance (k : ℕ) : Fintype (nodes k) :=
  haveI : Finite (nodes k) := ENat.card_lt_top.mp (by rw [card_nodes]; exact _root_.ENat.natCast_lt_top _)
  Fintype.ofFinite _

lemma card_nodes' (k) : Fintype.card (nodes k) = (2^k)^2 :=
  Nat.cast_injective (R := ℕ∞) (ENat.card_eq_coe_fintype_card.symm.trans (card_nodes k))

/-- Doubling on torus. -/
def dbl (x : Torus) := x+x

lemma hol_dbl : HolOn dbl univ := by
  intro x _
  obtain ⟨z,rfl⟩ := surjective_proj x
  rw [← (ét_proj z).holAt_comp_iff]
  exact ((ét_proj _).holAt.comp (holAt_id.fun_add holAt_id)).congr
    (Eventually.of_forall fun _ => proj_add ..)

lemma dbl_node {x k} : dbl x ∈ nodes k ↔ x ∈ nodes (k+1) := by
  rw [mem_nodes,mem_nodes,pow_succ,mul_smul,two_smul ℕ]; rfl

def down (k) : nodes (k+1) →+ nodes k where
  toFun i := ⟨dbl i,dbl_node.mpr i.2⟩
  map_zero' := Subtype.ext (add_zero 0)
  map_add' _ _ := Subtype.ext (add_add_add_comm ..)

lemma down_surj (k) : Function.Surjective (down k) := by
  rintro ⟨x,hx⟩
  obtain ⟨z,rfl⟩ := surjective_proj x
  have e : dbl (proj (z/2)) = proj z := by simp [dbl, ← proj_add]
  exact ⟨⟨_,dbl_node.mp (e.symm ▸ hx)⟩,Subtype.ext e⟩

lemma down_mult (k) (f : nodes k → ℝ) :
    ∑ i, f (down k i) = 4 * ∑ j, f j := by
  have h (j) : ∑ i, f (down k i + j) = ∑ i, f (down k i) := by
    obtain ⟨i,rfl⟩ := down_surj k j
    simp_rw [← map_add]
    exact Equiv.sum_comp (Equiv.addRight i) (f ∘ down k)
  have h' (i) : ∑ j, f (down k i + j) = ∑ j, f j :=
    Equiv.sum_comp (Equiv.addLeft (down k i)) f
  have hh : ∑ j, ∑ i, f (down k i + j) = ∑ i, ∑ j, f (down k i + j) :=
    Finset.sum_comm
  simp_rw [h,h', Finset.sum_const, Finset.card_univ, card_nodes', nsmul_eq_mul] at hh
  push_cast at hh
  apply mul_left_cancel₀ (show ((2:ℝ)^k)^2 ≠ 0 by positivity)
  rw [hh,pow_succ]
  ring

/-- Mesh step. -/
def step (k : ℕ) : ℝ := (2 ^ k)⁻¹

lemma step_pos (k) : 0 < step k := by unfold step; positivity

lemma step_le (k) : step k ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma n_proj_step (k) (z : ℂ) :
    (2^k : ℕ) • proj (step k * z) = proj z := by
  change _ • projHom _ = projHom _
  rw [← map_nsmul,nsmul_eq_mul,step]
  congr 1
  push_cast
  field_simp

lemma exists_lift (x : Torus) :
    ∃ z, proj z = x ∧ ‖z‖ ≤ 2 * ‖x‖ ∧ ‖z‖ ≤ 1 := by
  obtain ⟨z,⟨⟨_,_⟩,_,_⟩,rfl⟩ :=
    (proj_bij (-(1/2)) (-(1/2))).surjOn (mem_univ x)
  have hr : |z.re| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hi : |z.im| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [norm_proj hr hi,two_mul]
  exact ⟨_,rfl,h.trans (add_le_add (le_max_left ..) (le_max_right ..)), by linarith⟩

lemma cover (k) (x : Torus) :
    ∃ i : nodes k, dist x i ≤ step k := by
  obtain ⟨z,e,-,hz⟩ := exists_lift ((2^k : ℕ) • x)
  refine ⟨⟨x - proj (step k*z),by rw [mem_nodes,smul_sub,n_proj_step,e,sub_self]⟩, ?_⟩
  change dist _ (_ - _) ≤ _
  rw [dist_eq_norm_sub,sub_sub_cancel]
  refine (norm_proj_le _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (step_pos k).le]
  exact mul_le_of_le_one_right (step_pos k).le hz

section

variable (a k : ℕ)

def thickness : ℕ → ℝ := fun a => step a / 64 / Real.exp 2

lemma thick_pos : 0 < thickness a := by
  have := step_pos a; unfold thickness; positivity

def rad : ℝ := step k * thickness a

lemma rad_pos : 0 < rad a k := mul_pos (step_pos _) (thick_pos _)

def tile (i : nodes k) : Chart Torus :=
  (Patch.affine 0 (rad a k) (by exact_mod_cast (rad_pos a k).ne')).trans (chart i)

lemma tile_eq (i) (z) : tile a k i z = (i : Torus) + proj (rad a k * z) := by simp [tile]

lemma thickwise {z : ℂ} (hz : ‖z‖ ≤ Real.exp 2) :
    ‖thickness a * z‖ ≤ step a / 64 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (thick_pos _).le]
  exact (mul_le_mul_of_nonneg_left hz (thick_pos _).le).trans
    (div_mul_cancel₀ _ (Real.exp_pos _).ne').le

lemma tile_bound {z : ℂ} (hz : ‖z‖ ≤ Real.exp 2) :
    ‖rad a k * z‖ ≤ step k * (step a / 64) := by
  rw [rad,Complex.ofReal_mul,mul_assoc,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (step_pos _).le]
  exact mul_le_mul_of_nonneg_left (thickwise _ hz) (step_pos _).le

lemma tile_domain (i) : closedBall 0 (Real.exp 2) ⊆ (tile a k i).source := by
  simp only [tile,Patch.trans_source,Patch.affine_source,chart_source,univ_inter]
  intro z hz
  rw [mem_preimage,Patch.affine_apply,zero_add]
  refine ball_subset_box (mem_ball_zero_iff.mpr ((tile_bound _ _
    (mem_closedBall_zero_iff.mp hz)).trans_lt ?_))
  exact (mul_le_of_le_one_left (by have := step_pos a; positivity) (step_le _)).trans_lt
    (by linarith [step_le a])

lemma tile_disjoint {i j} (hij : i ≠ j) :
    Disjoint ((tile a k i) '' closedBall 0 (Real.exp 2))
      ((tile a k j) '' closedBall 0 (Real.exp 2)) := by
  rw [disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
  simp only [tile_eq, rad, Complex.ofReal_mul, mul_assoc] at e
  have e' := congrArg ((2^k : ℕ) • ·) e
  simp only [smul_add,n_proj_step,mem_nodes.mp i.2,mem_nodes.mp j.2,zero_add] at e'
  have h {v : ℂ} (hv : v ∈ closedBall 0 (Real.exp 2)) :=
    box_subset (ball_subset_box (mem_ball_zero_iff.mpr ((thickwise a
      (mem_closedBall_zero_iff.mp hv)).trans_lt (by linarith [step_le a]))))
  rw [(proj_bij ..).injOn (h hw) (h hz) e'] at e
  exact hij (Subtype.ext (add_right_cancel e.symm))

lemma unit_sub : closedBall (0:ℂ) 1 ⊆ closedBall 0 (Real.exp 2) :=
  closedBall_subset_closedBall (Real.one_le_exp (by norm_num))

def grid : Config Torus (nodes k) where
  hole i := ⟨tile a k i, unit_sub.trans (tile_domain ..)⟩
  disjoint _ _ h := (tile_disjoint a k h).mono (image_mono unit_sub) (image_mono unit_sub)

def tray : Sample Torus := ⟨_,grid a k⟩

lemma tray_center : (tray a k).center = (fun i : nodes k => (i : Torus)) := by
  funext i
  change tile _ _ _ 0 = _
  simp [tile_eq]

lemma inner (i : nodes k) :
    closedBall (i : Torus) (rad a k/2) ⊆ ((grid a k).hole i).disk := by
  intro x hx
  rw [mem_closedBall,dist_eq_norm_sub] at hx
  obtain ⟨z,e,hz,-⟩ := exists_lift (x - (i : Torus))
  refine ⟨z / rad a k,?_,?_⟩
  · rw [mem_closedBall_zero_iff, norm_div,Complex.norm_real,
      Real.norm_of_nonneg (rad_pos _ _).le, div_le_one (rad_pos _ _)]
    linarith
  · change tile _ _ _ _ = _
    rw [tile_eq,mul_div_cancel₀ _ (by exact_mod_cast (rad_pos a k).ne'),e,
      add_sub_cancel]

lemma dbl_offset (z) :
    dbl (proj (rad a (k+1)*z)) = proj (rad a k*z) := by
  rw [dbl,← proj_add]
  congr 1
  unfold rad step
  push_cast
  rw [pow_succ,mul_inv]
  ring

lemma dbl_hole (i : nodes (k+1)) (z) :
    dbl (((grid a (k+1)).hole i).map z) = ((grid a k).hole (down k i)).map z := by
  change dbl (tile _ _ _ _) = tile _ _ _ _
  rw [tile_eq,tile_eq,← dbl_offset a k,dbl,add_add_add_comm]
  rfl

lemma dbl_free : MapsTo dbl (grid a (k+1)).free (grid a k).free := by
  intro x hx
  rw [Config.mem_free] at hx ⊢
  rintro i ⟨z,hz,e⟩
  change tile _ _ _ _ = _ at e
  rw [tile_eq,← dbl_offset] at e
  let y := x - proj (rad a (k+1)*z)
  have hy : dbl y = (i : Torus) := by
    unfold dbl at e
    unfold dbl y
    rw [sub_add_sub_comm, ← e, add_sub_cancel_right]
  refine hx ⟨y,dbl_node.mp (by rw [hy];exact i.2)⟩ ⟨z,hz,?_⟩
  change tile _ _ _ _ = _
  rw [tile_eq]; exact sub_add_cancel ..

lemma cost_dbl {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
    (f : Torus → X) :
    (tray a (k+1)).cost (f ∘ dbl) = 4 * (tray a k).cost f := by
  rw [Sample.cost,Sample.cost,tray_center,tray_center]
  exact j_cover (grid a _) (grid a k) dbl (down k) 4 hol_dbl (dbl_free ..)
    ⟨_,zero_lt_one,fun i z _ => dbl_hole ..⟩ (down_mult k) (fun i => f i)

lemma radius (i : (tray a k).ι) (z) (hz : ‖z‖ ≤ Real.exp 2) :
    dist (((tray a k).H.hole i).map z) ((tray a k).center i) ≤ step k * (step a / 64) := by
  rw [tray_center]
  change dist (tile _ _ _ _) _ ≤ _
  rw [tile_eq,dist_eq_norm_sub,add_sub_cancel_left]
  exact (norm_proj_le _).trans (tile_bound _ _ hz)

lemma shape {h : ℝ} (hp : 0 < h) (hl : h < 1) (hsmall : h^9 ≤ thickness a/2)
    (he : step k = h^4) :
    Shape (tray a k) h := by
  have hle : step k ≤ h^3 := he.trans_le
    (pow_le_pow_of_le_one hp.le hl.le (by decide))
  refine ⟨hp,hl,?_,⟨tile_domain a k,fun _ _ => tile_disjoint a k⟩,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := cover k x
    rw [tray_center]
    exact ⟨i,hi.trans hle⟩
  · exact fun i z hz => (radius a k i z hz).trans
      ((mul_le_of_le_one_right (step_pos k).le (by linarith [step_le a])).trans hle)
  · intro i
    rw [tray_center]
    refine (closedBall_subset_closedBall ?_).trans (inner a k i)
    rw [rad,he,mul_div_assoc,show 13=4+9 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_left hsmall (by positivity)

lemma cheap :
    Nat.card (tray a k).ι * (step k * (step a / 64))^2 = (step a / 64)^2 := by
  change (Nat.card (nodes k) : ℝ) * (_ * _)^2 = _
  rw [Nat.card_eq_fintype_card,card_nodes',step]
  push_cast
  field_simp

end

lemma step_lim : Tendsto step atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).inv_tendsto_atTop

abbrev iter : Filter (ℕ × ℕ) := atTop.curry atTop

lemma tray_feed : Tendsto (fun i => tray i.1 i.2) iter (feed Torus) := by
  refine feed_basis.tendsto_right_iff.mpr fun ε hε => eventually_curry_iff.mpr ?_
  have ta : Tendsto (fun a => (step a / 64)^2) atTop (𝓝 0) := by
    simpa using (step_lim.div_const 64).pow 2
  filter_upwards [ta.eventually (ge_mem_nhds hε)] with a ha
  have th : Tendsto (fun k => √√(step k)) atTop (𝓝 0) := by
    simpa using step_lim.sqrt.sqrt
  have hin : 0^(9:ℕ) < thickness a / 2 := by simpa using half_pos (thick_pos a)
  filter_upwards [th.eventually (ge_mem_nhds hε), th.eventually (gt_mem_nhds zero_lt_one),
    (th.pow 9).eventually (ge_mem_nhds hin)] with k hk hl hs
  have := step_pos k
  exact ⟨⟨_,hk,shape a k (by positivity) hl hs (by
    rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt this.le])⟩,
    _,(cheap a k).trans_le ha,radius a k⟩

abbrev tri : Filter ((ℕ × ℕ) × ℕ) := iter.curry atTop

lemma tri_base : Tendsto Prod.fst tri iter :=
  tendsto_def.2 fun _ h => eventually_curry_iff.mpr
    (Eventually.mono h fun _ hx => Eventually.of_forall fun _ => hx)

lemma tri_final : Tendsto (fun i => (i.1.1, i.1.2+i.2)) tri iter := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s h
  rw [eventually_curry_iff,eventually_curry_iff]
  filter_upwards [eventually_curry_iff.mp h] with a ha
  exact Eventually.of_forall fun k =>
    (tendsto_atTop_mono (g:=fun n => k+n) (fun _ => Nat.le_add_left ..) tendsto_id).eventually ha

instance : tri.NeBot := by
  refine ⟨fun h => ?_⟩
  have : ∀ᶠ _ in tri, False := by simp [h]
  rw [eventually_curry_iff,eventually_curry_iff] at this
  obtain ⟨_,h⟩ := this.exists
  obtain ⟨_,h⟩ := h.exists
  exact h.exists.choose_spec

end Reflect
end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
