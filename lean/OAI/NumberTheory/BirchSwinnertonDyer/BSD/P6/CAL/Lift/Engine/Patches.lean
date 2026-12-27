module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Ticket

/-!
# Estimates on patches and the summed jet
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

theorem wire_det (M : Wire) : M.val.det ≠ 0 := by
  obtain ⟨k,h⟩ := M.property.2
  omega

def weight (M : Wire) : ℝ := (bill M)⁻¹

theorem weight_pos (M) : 0 < weight M := inv_pos.mpr (bill_pos _)
theorem weight_sum : Summable weight := bill_sum.subtype _

variable {ι : Type*}

structure Playing (v : ι → ℍ) (w : ι → ℝ) : Prop where
  rad : Poly (fun p : Wire × ι => Q p.1 (v p.2)) (fun p => radius (v p.2))
  cost : Poly (fun p : Wire × ι => Q p.1 (v p.2)) (fun p => w p.2)

variable {v : ι → ℍ} {w : ι → ℝ}

namespace Playing

theorem compact {K : Set ℍ} (h : IsCompact K) :
    Playing (fun i : K => i.val) (fun _ => 1) := by
  obtain ⟨C,b⟩ := h.exists_bound_of_continuousOn rad_cont.continuousOn
  exact ⟨(Poly.const _ C).of_le' (fun p => b _ p.2.2), Poly.const ..⟩

theorem strip (γ : SL(2,ℤ)) {a : ℝ} (ha : 0 < a) :
    Playing (fun i : verticalStrip 32 a => γ • i.val) (fun i => i.val.im) := by
  let Z := Wire × verticalStrip 32 a
  let v (p : Z) := p.2.val
  let size (p : Z) := Q p.1 (γ • v p)

  have i : Poly size (fun p => (v p).im) := by
    refine ((Poly.const _ margin).mul (Poly.refl _)).of_le' (fun p => ?_)
    rw [abs_of_pos (v p).im_pos]
    exact high_roll _ γ (wire_det _)
  have r : Poly size (fun p => radius (v p)) := by
    refine (((Poly.const _ 32).add i).add (Poly.const _ a⁻¹)).of_le' (fun p => ?_)
    rw [abs_of_nonneg (rad_nn _),radius]
    refine add_le_add ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
      (inv_anti₀ ha p.2.2.2)
    rw [coe_im,abs_of_pos (v p).im_pos]
    exact add_le_add p.2.2.1 le_rfl
  exact ⟨r.trans ((rad_sl γ).comp v), i⟩

theorem bill_bound (h : Playing v w) :
    Poly (fun p : Wire × ι => Q p.1 (v p.2)) (fun p => bill p.1) :=
  bill_poly h.rad (Poly.refl _)

theorem heat (h : Playing v w) (j : Part) {c : ℝ} (hc : 0 < c) :
    ∃ P : Growth, ∀ (M : Wire) i (t : ℝ), 0 < t →
      (1+t) * (|w i| * (‖coeff M (v i) t j‖ * Real.exp (-c*(Q M (v i)*t)))) ≤
      weight M * P t⁻¹ := by
  let Z := (Wire × ι) × Ioi (0 : ℝ)
  let A (p : Z) : Mat := p.1.1
  let B (p : Z) := v p.1.2
  let q (p : Z) := Q (A p) (B p)
  let t (p : Z) := p.2.val
  let x p := q p * t p
  let y p := (t p)⁻¹
  let u p := x p + y p
  have tp p : 0 < t p := p.2.2
  have xt p : t p ≤ x p :=
    le_mul_of_one_le_left (tp p).le (Q_ge_one _ p.1.1.property.2)
  have xp p := (tp p).le.trans (xt p)
  have yp p : 0 ≤ y p := inv_nonneg.mpr (tp p).le
  have px : Poly u x := (Poly.refl u).of_le' (fun p => by
    rw [abs_of_nonneg (xp _)]
    exact le_add_of_nonneg_right (yp _))
  have py : Poly u y := (Poly.refl u).of_le' (fun p => by
    rw [abs_of_nonneg (yp _)]
    exact le_add_of_nonneg_left (xp _))

  have pq : Poly u q :=
    (px.mul py).congr (fun p => mul_inv_cancel_right₀ (tp p).ne' _)
  have pt : Poly u t := px.of_le' (fun p => by rw [abs_of_pos (tp _)]; exact xt p)
  have r : Poly u (fun p => radius (B p)) := pq.trans (h.rad.comp Prod.fst)
  have b := bill_poly (M := A) r pq
  have d := (coeff_powder (M := A) r pq pt j).poly
  have a : Poly u (fun p => w p.1.2) := pq.trans (h.cost.comp Prod.fst)
  have k := ((b.mul ((Poly.const _ 1).add pt)).mul a.abs).mul d
  obtain ⟨P,H⟩ := cooling xp yp k hc
  refine ⟨P,fun M i z hz => ?_⟩
  let p : Z := ((M,i),⟨z,hz⟩)
  specialize H p
  rw [abs_of_nonneg (yp p)] at H
  rw [weight, le_inv_mul_iff₀ (bill_pos _)]
  simp only [← mul_assoc]
  rw [mul_assoc (-c)]
  exact (le_abs_self _).trans H

theorem pointwise (h : Playing v w) (j : Part) :
    ∃ P : Growth, ∀ (M : Wire) i z,
      ‖(w i : ℂ) * atom j M (v i) z‖ ≤ weight M * P z.im⁻¹ := by
  obtain ⟨P,p⟩ := h.heat j (show 0 < 2*π by positivity)
  refine ⟨P,fun M i z =>
    (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ 1+z.im by linarith [z.im_pos])).trans ?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,atom_norm,neg_mul 2]
  exact p M i _ z.im_pos

end Playing

def choir (j : Part) (v z : ℍ) := ∑' M : Wire, atom j M v z

theorem choir_sum (j : Part) (v z : ℍ) :
    HasSum (fun M : Wire => atom j M v z) (choir j v z) :=
  ((atom_sum v z j).subtype _).hasSum

theorem choir_invariant (γ : SL(2,ℤ)) (hg : γ ∈ grp) (v z : ℍ) :
    choir .tone (γ • v) z = choir .tone v z := by
  unfold choir
  rw [← (rollWire hg).tsum_eq]
  exact tsum_congr (fun M => atom_roll ..)

theorem local_atom {K} (hk : IsCompact K) (j : Part) (a : ℝ) (ha : 0 < a) :
    ∃ b : Wire → ℝ, Summable b ∧ ∀ M : Wire, ∀ v ∈ K, ∀ z : ℍ, a ≤ z.im →
      ‖atom j M v z‖ ≤ b M := by
  obtain ⟨P,p⟩ := (Playing.compact hk).pointwise j
  refine ⟨_,weight_sum.mul_right (P a⁻¹), fun M v hv z hz => ?_⟩
  specialize p M ⟨v,hv⟩ z
  rw [Complex.ofReal_one,one_mul] at p
  exact p.trans (mul_le_mul_of_nonneg_left (P.mono (inv_anti₀ ha hz)) (weight_pos M).le)

variable (v₀ z₀ : ℍ)

theorem choir_approx_v {K} (hk : IsCompact K) (j : Part) :
    TendstoUniformlyOn
      (fun s : Finset Wire => fun v => ∑ M ∈ s, atom j M v z₀)
      (fun v => choir j v z₀) atTop K := by
  obtain ⟨_,b,p⟩ := local_atom hk j _ z₀.im_pos
  exact tendstoUniformlyOn_tsum b (fun M v hv => p M v hv z₀ le_rfl)

theorem choir_approx_z (j : Part) {a} (ha : 0 < a) :
    TendstoUniformlyOn
      (fun s : Finset Wire => fun z => ∑ M ∈ s, atom j M v₀ z)
      (choir j v₀) atTop {z | a ≤ z.im} := by
  obtain ⟨_,b,p⟩ := local_atom (K := {v₀}) isCompact_singleton j a ha
  exact tendstoUniformlyOn_tsum b (fun M => p M v₀ rfl)

theorem choir_v :
    Writes (fun x => choir .tone x z₀) v₀ (choir .vD v₀ z₀) (choir .vB v₀ z₀) := by
  obtain ⟨_,c,n⟩ := exists_compact_mem_nhds v₀
  refine Writes.limit (d := fun x => choir .vD x z₀) (b := fun x => choir .vB x z₀) n ?_
    (choir_approx_v z₀ c .tone) (choir_approx_v z₀ c .vD) (choir_approx_v z₀ c .vB)
  intro s x hx
  exact Writes.sum (F := fun M : Wire => fun y => atom .tone M y z₀) (fun M _ => atom_v ..)

theorem choir_vv :
    Writes (fun x => choir .vD x z₀) v₀ (choir .vDD v₀ z₀) (choir .vBD v₀ z₀) := by
  obtain ⟨_,c,n⟩ := exists_compact_mem_nhds v₀
  refine Writes.limit (d := fun x => choir .vDD x z₀) (b := fun x => choir .vBD x z₀) n ?_
    (choir_approx_v z₀ c .vD) (choir_approx_v z₀ c .vDD) (choir_approx_v z₀ c .vBD)
  intro s x hx
  exact Writes.sum (F := fun M : Wire => fun y => atom .vD M y z₀) (fun M _ => atom_vv ..)

theorem im_near : ∃ a, 0 < a ∧ {z : ℍ | a ≤ z.im} ∈ 𝓝 z₀ := by
  obtain ⟨a,ha,k⟩ := exists_between z₀.im_pos
  exact ⟨a,ha,continuous_im.continuousAt.eventually (le_mem_nhds k)⟩

theorem choir_ct (j) : Continuous (choir j v₀) := by
  refine continuous_iff_continuousAt.mpr (fun z => ?_)
  obtain ⟨a,ha,h⟩ := im_near z
  refine ((choir_approx_z v₀ j ha).continuousOn ?_).continuousAt h
  apply Eventually.frequently
  exact Eventually.of_forall (fun s =>
    (continuous_finsetSum s (fun M _ => atom_ct M v₀ j)).continuousOn)

private theorem choir_draw {r d b : Part}
    (h : ∀ (M : Wire) z,
      Writes (atom r M v₀) z (atom d M v₀ z) (atom b M v₀ z)) :
    Drawn (choir r v₀) (choir d v₀) (choir b v₀) := by
  refine ⟨fun z => ?_, choir_ct .., choir_ct ..⟩
  obtain ⟨a,ha,e⟩ := im_near z
  refine Writes.limit e ?_ (choir_approx_z v₀ r ha)
    (choir_approx_z v₀ d ha) (choir_approx_z v₀ b ha)
  exact fun s x _ => Writes.sum (fun M _ => h M x)

theorem choir_z : Drawn (choir .tone v₀) (choir .zD v₀) (choir .zB v₀) :=
  choir_draw v₀ (fun _ _ => atom_z ..)

theorem choir_low : Low (choir .zD v₀) (fun z => (v₀.im : ℂ)^2 * choir .vBD v₀ z) := by
  have k : Drawn (choir .zD v₀) (choir .zDD v₀) (choir .zBD v₀) :=
    choir_draw v₀ (fun _ _ => atom_zz ..)
  refine k.draws.adjust (fun z => ?_)
  rw [eq_div_iff (pow_ne_zero _ (im_c_ne _)), mul_comm]
  unfold choir
  dsimp only
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr (fun _ => (atom_lap ..).symm)

theorem Playing.soft (h : Playing v w) (j : Part) :
    Soft (fun i z => w i * choir j (v i) z) := by
  obtain ⟨P,p⟩ := h.pointwise j
  have k : Poly (fun a : ι × ℍ => radius a.2)
      (fun a => (∑' M, weight M) * P a.2.im⁻¹) :=
    (Poly.const _ _).mul ((Controlled.poly_inv_im.comp Prod.snd).growth P)
  refine ⟨fun i => continuous_const.mul (choir_ct ..), k.of_le' ?_⟩
  rintro ⟨i,z⟩
  rw [abs_norm]
  exact ((choir_sum j (v i) z).mul_left _).norm_le_of_bounded
    (weight_sum.hasSum.mul_right _) (fun M => p M i z)

theorem choir_reply (m : ℕ) (j : Part) {t : ℝ} (ht : 0 < t) :
    HasSum (fun M : Wire => if M.val.det = m then reply j M v₀ t else 0)
      (band t (fun z => echo m z * choir j v₀ z)) := by
  have : Countable Mat := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  let c := Real.exp (-2*π*(-((m : ℝ) * t)))
  obtain ⟨b,s,h⟩ := local_atom (K := {v₀}) isCompact_singleton j t ht
  simp only [← reply_band _ _ _ _ ht,band]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun M _ => c * b M) ?_ ?_
    (Eventually.of_forall (fun _ _ => s.mul_left _)) intervalIntegrable_const ?_
  · intro M
    exact (((echo_cont m).mul (atom_ct M v₀ j)).comp
      (continuous_pt ht)).aestronglyMeasurable
  · intro M
    refine Eventually.of_forall (fun x _ => ?_)
    have e : ‖echo m (pt x t)‖ = c := by
      rw [echo_beat,norm_beat]
      simp [c,pt_im _ ht]
    rw [norm_mul, e]
    exact mul_le_mul_of_nonneg_left (h M v₀ rfl _ (pt_im x ht).ge)
      (Real.exp_pos _).le
  · exact Eventually.of_forall (fun _ _ => (choir_sum j v₀ _).mul_left _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
