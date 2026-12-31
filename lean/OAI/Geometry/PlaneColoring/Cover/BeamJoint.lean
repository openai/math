module

public import OAI.Geometry.PlaneColoring.Cover.BeamSigns

/-!
# Two unit steps with reciprocal line coordinates
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

private abbrev Param := ℝ × ℝ

private theorem joint_root {p : Param} {D w : ℂ} {Q : Param → ℂ} {C : Param → ℝ}
    {F : Param × ℂ → ℝ} (cq : ContinuousAt Q p) (cc : ContinuousAt C p)
    (cf : Continuous F) (hq : Q p ≠ 0)
    (hd : ⟪D,Q p⟫_ℝ = 0) (hg : ⟪w,Q p⟫_ℝ = C p)
    (hf : ∀ t : ℝ, F (p,w+t • D) = 2*t)
    {P : Param × ℂ → Prop} (hp : ∀ᶠ z in 𝓝 (p,w), P z) :
    ∀ᶠ s in 𝓝 p, ∃ z, P (s,z) ∧ F (s,z) = 0 ∧ ⟪z,Q s⟫_ℝ = C s := by
  let L := fun t : ℝ => w + t • D
  let W := fun b : Param × ℝ => L b.2 +
    ((C b.1 - ⟪L b.2,Q b.1⟫_ℝ) / ⟪Q b.1, Q b.1⟫_ℝ) • Q b.1
  have hqq : ⟪Q p,Q p⟫_ℝ ≠ 0 := by rwa [Ne,inner_self_eq_zero]
  have hw (t) : W (p,t) = L t := by
    simp only [W,L,inner_add_left,real_inner_smul_left,hg,hd,mul_zero,add_zero,sub_self,zero_div,zero_smul]
  have cw (t : ℝ) : ContinuousAt W (p,t) := by
    have cq' : ContinuousAt (fun b => Q b.1) (p,t) :=
      cq.comp continuous_fst.continuousAt
    have cc' : ContinuousAt (fun b => C b.1) (p,t) :=
      cc.comp continuous_fst.continuousAt
    have cl : ContinuousAt (fun b => L b.2) (p,t) := by fun_prop
    exact cl.add (((cc'.sub (cl.inner cq')).div (cq'.inner cq') hqq).smul cq')
  have ht : Tendsto (fun b => (b.1, W b)) (𝓝 (p,0)) (𝓝 (p,w)) := by
    simpa [ContinuousAt,hw,L] using continuous_fst.continuousAt.prodMk_nhds (cw 0)
  have he := ht.eventually hp
  rw [nhds_prod_eq] at he
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp he
  obtain ⟨⟨l,r⟩,⟨hl,hr⟩,hi⟩ := (nhds_basis_Ioo _).mem_iff.mp hV
  let M := fun (t : ℝ) s => F (s,W (s,t))
  have cm (t) : Tendsto (M t) (𝓝 p) (𝓝 (2*t)) := by
    have he : F (p,W (p,t)) = 2*t := by rw [hw]; exact hf _
    rw [← he]
    exact cf.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds
      ((cw t).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)))
  filter_upwards [hU,(cm l).eventually (gt_mem_nhds (by linarith : 2*l < 0)),
    (cm r).eventually (lt_mem_nhds (by linarith : 0 < 2*r)),
    (cq.inner cq).eventually (eventually_ne_nhds hqq)]
    with s hs (hl' : M l s < 0) (hr' : 0 < M r s) hs'
  have csm : Continuous (fun t => M t s) := by
    dsimp only [M,W]
    fun_prop
  obtain ⟨t,ht,e⟩ := intermediate_value_Ioo (hl.trans hr).le csm.continuousOn
    (show (0:ℝ) ∈ Ioo (M l s) (M r s) from ⟨hl',hr'⟩)
  refine ⟨W (s,t), h (a := (s,t)) ⟨hs,hi ht⟩, e, ?_⟩
  dsimp only [W]
  rw [inner_add_left,real_inner_smul_left,div_mul_cancel₀ _ hs']
  ring

variable {D u v w : ℂ} {A : ℝ}

private def equation (D u : ℂ) (t : ℝ) (w : ℂ) : ℝ :=
  2*⟪D,w-u⟫_ℝ + t*‖w-u‖^2

private lemma equation_dist (hd : dist x y = 1) (he : equation (y-x) u t w = 0) :
    dist (y + t • w) (x + t • u) = 1 := by
  rw [dist_comm,dist_eq_norm] at hd
  rw [dist_eq_norm, show y + t • w - (x + t • u) = y-x + t • (w-u) by rw [smul_sub]; abel,
    ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real, hd, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold equation at he
  linear_combination t * he

private lemma equation_transfer {c : ℝ}
    (hu : equation D u t w = 0) (hd : ⟪D,u⟫_ℝ-⟪D,v⟫_ℝ = t*c)
    (hq : ⟪w,u-v⟫_ℝ = (‖u‖^2-‖v‖^2)/2-c) :
    equation D v t w = 0 := by
  rw [inner_sub_right] at hq
  rw [equation,inner_sub_right,norm_sub_sq_real] at hu ⊢
  linear_combination hu + 2*hd + 2*t*hq

/-- Lines from x, directions u and v. In reciprocal coordinates we
match r ↦ A*r+B. Writing t = 1/r makes the two points x+t•u and
x+t•(v/(A+B*t)). They have a common unit neighbor y+t•w', controlling
w' near a freely chosen w in a prescribed affine line. -/
theorem joint_unit (hd : dist x y = 1)
    (hA : A ≠ 0) (hv : ⟪y-x,v⟫_ℝ = A*⟪y-x,u⟫_ℝ)
    (hu : ⟪y-x,u⟫_ℝ ≠ 0) (hw : ⟪y-x,w⟫_ℝ = ⟪y-x,u⟫_ℝ)
    (hne : u ≠ A⁻¹ • v)
    {P : ℝ → ℂ → Prop} (hp : ∀ᶠ z : ℝ × ℂ in 𝓝 (0,w), P z.1 z.2) :
    ∃ B₀, ∀ᶠ B in 𝓝 B₀, ∀ᶠ t in 𝓝 (0:ℝ), ∃ w',
      P t w' ∧ dist (y+t • w') (x+t • u) = 1 ∧
        dist (y+t • w') (x+(t/(A+B*t)) • v) = 1 := by
  let D := y-x
  let a := ⟪D,u⟫_ℝ
  change a ≠ 0 at hu
  let v₀ := A⁻¹ • v
  let B₀ := ((‖u‖^2-‖v₀‖^2)/2 - ⟪w,u-v₀⟫_ℝ)*A/a
  refine ⟨B₀, ?_⟩
  let p : Param := (B₀, 0)
  let L := fun s : Param => A+s.1*s.2
  have hl : L p = A := by simp [L,p]
  have hln : L p ≠ 0 := hl.symm ▸ hA
  have cl : ContinuousAt L p := by fun_prop
  let V := fun s => (L s)⁻¹ • v
  have cv : ContinuousAt V p := (cl.inv₀ hln).smul continuousAt_const
  have hvp : V p = v₀ := by simp [V,hl,v₀]
  let Q := fun s => u - V s
  let C := fun s => (‖u‖^2-‖V s‖^2)/2-s.1*a/L s
  let F := fun z : Param × ℂ => equation D u z.1.2 z.2
  have cq : ContinuousAt Q p := continuousAt_const.sub cv
  have cc : ContinuousAt C p :=
    (((continuousAt_const.sub (cv.norm.pow 2)).div_const _).sub
      ((continuous_fst.continuousAt.mul continuousAt_const).div cl hln))
  have cf : Continuous F := by unfold F equation; fun_prop
  have hq : Q p ≠ 0 := sub_ne_zero.mpr (by rw [hvp]; exact hne)
  have hdq : ⟪D,Q p⟫_ℝ = 0 := by
    unfold Q D
    rw [hvp,inner_sub_right]
    unfold v₀
    rw [real_inner_smul_right,hv,← mul_assoc,inv_mul_cancel₀ hA,one_mul,sub_self]
  have hg : ⟪w,Q p⟫_ℝ = C p := by
    unfold Q C
    rw [hvp,hl,show p.1 = B₀ from rfl]
    unfold B₀
    rw [div_mul_cancel₀ _ hu,mul_div_cancel_right₀ _ hA]
    ring
  have hf (t : ℝ) : F (p,w+t • D) = 2*t := by
    dsimp only [F,p,equation,D]
    rw [inner_sub_right,inner_add_right,hw,real_inner_smul_right,real_inner_self_eq_norm_sq,
      ← dist_eq_norm,dist_comm y,hd]
    ring
  have hp' : ∀ᶠ z : Param × ℂ in 𝓝 (p,w), P z.1.2 z.2 :=
    ((continuous_fst.snd.prodMk continuous_snd).continuousAt (x := (p,w))).eventually hp
  have he := (joint_root cq cc cf hq hdq hg hf hp').and
    (cl.eventually (eventually_ne_nhds hln))
  rw [nhds_prod_eq] at he
  filter_upwards [he.curry] with B hB
  filter_upwards [hB] with t ht
  obtain ⟨⟨w',hp',hF,hC⟩,hn⟩ := ht
  refine ⟨_, hp', equation_dist hd hF, ?_⟩
  rw [div_eq_mul_inv,mul_smul]
  change dist _ (x+t • V (B,t)) = 1
  refine equation_dist hd (equation_transfer hF ?_ hC)
  unfold V
  rw [real_inner_smul_right, hv]
  change a - (A+B*t)⁻¹*(A*a) = t*(B*a/(A+B*t))
  change A+B*t ≠ 0 at hn
  field_simp
  ring

end OAI.Geometry.PlaneColoring.Cover
