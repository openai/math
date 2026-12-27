module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Forms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Area

/-!
Cut interface, basis and orientation.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate Matrix Module Function Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace BSD.P6.Esis

open MeasureTheory
open scoped ComplexConjugate

def pages (t : ℕ) : List (Plane t) :=
  (1,0) :: (Complex.I,0) ::
    ((List.ofFn (fun i : Fin t => (0,Pi.single i 1,0))) ++
     List.ofFn (fun i : Fin t => (0,0,Pi.single i 1)))

variable {D t : ℕ} {X : Type} [TopologicalSpace X] {B : Scene X}

namespace Leaves

def desk (t) : Basis (Fin (2+(t+t))) ℝ (Plane t) :=
  Axis.prodBasis Complex.basisOneI (Axis.prodBasis (Pi.basisFun ℝ _) (Pi.basisFun ℝ _))

lemma desk_pages (t) : List.ofFn (desk t) = pages t := by
  rw [desk, Axis.ofFn_prodBasis, Axis.ofFn_prodBasis]
  simp [pages, List.ofFn_succ, Function.comp_def]

lemma desk_haar (t) : (desk t).addHaar = volume := by
  have hc : Complex.basisOneI.addHaar = volume :=
    Complex.orthonormalBasisOneI.addHaar_eq_volume
  have hp : (Pi.basisFun ℝ (Fin t)).addHaar = volume := by
    rw [← addHaarMeasure_eq_volume_pi, ← Basis.parallelepiped_basisFun, Basis.addHaar_def]
  unfold desk Axis.prodBasis
  rw [Basis.addHaar_reindex, Basis.prod_addHaar, Basis.addHaar_reindex,
      Basis.prod_addHaar, hc, hp]
  rfl

variable {E : Type} [AddCommGroup E] [Module ℝ E]

lemma slide (v : E) (xs ys : List E) (a : Blade E) :
    Blade.eval (v :: (xs ++ ys)) a =
      ((-1:ℝ)^xs.length) • Blade.eval (xs ++ (v::ys)) a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, List.cons_append, Blade.eval_cons, Blade.eval_cons,
      Blade.cut_swap, map_neg, ← Blade.eval_cons, ih, List.length_cons,
      pow_succ, mul_neg_one, neg_smul, Blade.eval_cons]

lemma shuffle (J : Turn E) (xs : List E) (a : Blade E) :
    Blade.eval (J.pairs xs) a = ((-1:ℝ)^(xs.length*(xs.length+1)/2)) •
      Blade.eval (xs.map J.i ++ xs) a := by
  induction xs generalizing a with
  | nil => simp [Turn.pairs]
  | cons x xs ih =>
    change Blade.eval (x :: J.i x :: J.pairs xs) a = _
    rw [Blade.eval_cons, Blade.eval_cons, ih,
        ← Blade.eval_cons, ← Blade.eval_cons, ← List.cons_append,
        slide x (J.i x :: xs.map J.i) xs, smul_smul, ← pow_add]
    have e (n : ℕ) : (n+1)*(n+1+1)/2 = n*(n+1)/2 + (n+1) := by
      rw [show (n+1)*(n+1+1) = n*(n+1) + 2*(n+1) from by ring]; omega
    simp [e]

def middle (t : ℕ) : Plane t := (Complex.I,0)
lemma middle_high (t) : 0 < (middle t).1.im := by simp [middle]

abbrev turn (t) := Turn.std (HolPlane t)

def tangent (t) : Plane t →ₗ[ℝ] HolPlane t :=
  (flat t).D (Room (HolPlane t)) toHol (middle t)

lemma tangent_apply (v : Plane t) (w : HolPlane t)
    (h : ∀ s : ℝ, toHol (middle t + s • v) = toHol (middle t) + s • w) :
    tangent t v = w := by
  have h₁ := (toHol_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (((hasDerivAt_id' _).smul_const v).const_add (middle t))
  rw [Function.comp_def, funext h, zero_smul, add_zero, one_smul] at h₁
  rw [tangent, Stage.D_room]
  apply h₁.unique
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (toHol (middle t)))

lemma tangent_base (t) (a : ℂ) : tangent t (a,0) = (a,0) :=
  tangent_apply _ _ (by intro; simp [toHol, middle])

def unitLeaf (i : Fin t) : HolPlane t :=
  (0,Pi.single i 1)

lemma tangent_a (i : Fin t) :
    tangent t (0,Pi.single i 1,0) = (turn t).i (unitLeaf i) := by
  change _ = Complex.I • unitLeaf i
  refine tangent_apply _ _ ?_
  intro
  simp [toHol,middle,unitLeaf]
  funext j
  simp [Pi.single_apply]
  split <;> simp

lemma tangent_b (i : Fin t) :
    tangent t (0,0,Pi.single i 1) = unitLeaf i := by
  refine tangent_apply _ _ ?_
  intro
  simp [toHol,middle,unitLeaf]
  funext j
  simp [Pi.single_apply]
  split <;> simp

def block (t) : List (HolPlane t) := List.ofFn unitLeaf

lemma desk_map (t) :
    (List.ofFn (desk t)).map (tangent t) =
      (1,0) :: (turn t).i (1,0) :: ((block t).map (turn t).i ++ block t) := by
  have e : (turn t).i (1,0) = (Complex.I,0) := by
    change Complex.I • ((1,0) : HolPlane t) = _
    simp
  simp [desk_pages, pages, block, e, Function.comp_def, tangent_base, tangent_a, tangent_b]

def parity (t : ℕ) := (-1:ℝ)^(t*(t+1)/2)

lemma abs_parity (t : ℕ) : |parity t| = 1 := by simp [parity,abs_pow]

open scoped ComplexOrder

lemma eval_parity {a : Blade (HolPlane t)} (ha : (turn t).axis.Pos a) :
    0 ≤ parity t • Blade.eval (List.ofFn (desk t)) (Blade.pull (tangent t) a) := by
  have h := (turn t).axis_nonneg_iff.mp ha.nonneg ((1,0)::block t)
  have e : ((1,0)::block t).length = finrank ℝ (HolPlane t) / 2 := by
    simp [HolPlane, block, Module.finrank_pi_fintype]
  rw [Blade.eval_pull, desk_map]
  specialize h e
  change 0 ≤ Blade.eval ((1,0) :: (turn t).i (1,0) :: (turn t).pairs (block t)) a at h
  rw [Blade.eval_cons, Blade.eval_cons, shuffle, show (block t).length = t by simp [block]] at h
  rw [Blade.eval_cons, Blade.eval_cons]
  exact h

abbrev orient (t) := Axis.ofBasis (desk t)

lemma tangent_signed (t) : (orient t).Signed (turn t).axis (tangent t) (parity t) := by
  have hb := (toHol_iso (middle_high t)).bijective
  obtain ⟨s,h⟩ := (orient t).exists_signed (turn t).axis (f := tangent t) hb
  refine ⟨hb, abs_parity _, fun {a} ha => ?_⟩
  have f := Axis.frame_ofBasis (desk t)
  have hp := (h.pos ha).eval f
  rw [LinearMap.map_smul_of_tower] at hp
  rw [f.pos_iff, LinearMap.map_smul_of_tower]
  refine lt_of_le_of_ne (eval_parity ha) (Ne.symm <| smul_ne_zero ?_ ?_)
  · unfold parity; simp
  · intro e
    rw [e,smul_zero] at hp
    exact lt_irrefl _ hp

lemma ch_signed (b : Book D t B) (M : Label D) (x : Plane t) (hx : 0 < x.1.im) :
    (orient t).room.SignedAt B.orientation (b.ch M) x (parity t) := by
  have hm : (orient t).room.SignedAt (Salon (HolPlane t)).orientation
      toHol (middle t) (parity t) :=
    ⟨(toHol_iso (middle_high t)).smooth, tangent_signed t⟩
  have hc : IsPreconnected {x : Plane t | 0 < x.1.im} :=
    (convex_halfSpace_gt
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ (Fiber t))).isLinear 0).isPreconnected
  have h := hm.propagate hc (middle_high t) (fun _ hy => ⟨_,toHol_iso hy⟩) x hx
  obtain ⟨_,g⟩ := b.iso M (toHol x) hx
  have k := h.trans g.preservesAt
  rw [mul_one] at k
  exact k.congr ((near_high hx).mono fun _ hy => congrArg _ (ofHol_toHol hy))

open Sector

variable (b : Book D t B) {M : Label D} {x : Plane t}

def domain (t : ℕ) : Set (Plane t) := {x | 0 < x.1.im}

lemma domain_open : IsOpen (domain t) :=
  isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)

def shade (H : ℝ) (x : Plane t) : ℝ := screen H x.1 * Screen.fn x.2

lemma shade_smooth (H : ℝ) : ContDiff ℝ ∞ (shade (t := t) H) :=
  ((screen_smooth H).comp contDiff_fst).mul (Screen.smooth.comp contDiff_snd)

lemma shade_nonneg (H : ℝ) (x : Plane t) : 0 ≤ shade H x :=
  mul_nonneg (screen_nonneg ..) (Screen.nonneg _)

lemma shade_supp (H : ℝ) :
    tsupport (shade (t := t) H) ⊆ tsupport (screen H) ×ˢ tsupport Screen.fn := by
  apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro x h
  change _ * _ ≠ 0 at h
  exact ⟨subset_closure (left_ne_zero_of_mul h), subset_closure (right_ne_zero_of_mul h)⟩

lemma shade_inside (H : ℝ) :
    tsupport (shade (t := t) H) ⊆ domain t :=
  fun _ hx => pos (screen_supp H (shade_supp H hx).1)

lemma shade_compact (H : ℝ) :
    HasCompactSupport (shade (t := t) H) :=
  (IsCompact.prod (screen_compact H) Screen.compact).of_isClosed_subset
    (isClosed_tsupport _) (shade_supp H)

abbrev Above (q : X) :=
  {z : Label D × Plane t // z.2 ∈ domain t ∧ b.ch z.1 z.2 = q}

def fan (M : Label D) (hx : x ∈ domain t) (p : Mob × FCoord t ℤ) :
    Above b (b.ch M x) :=
  ⟨(tag p.1 M, addL p.2 (move p.1 x)),
    move_pos p.1 hx,
    (b.periodic _ _ _ (move_pos _ hx)).trans (b.switch _ _ _ hx)⟩

lemma fan_bijective (hD : 4 ≤ D) (M) (hx : x ∈ domain t) :
    Bijective (fan b M hx) := by
  constructor
  · rintro ⟨g,n⟩ ⟨h,k⟩ e
    replace e := congrArg Subtype.val e
    have he : tag g M = tag h M := congrArg Prod.fst e
    have hz : (move g x).1 = (move h x).1 := congrArg (fun z => z.2.1) e
    have hm : tag (h⁻¹*g) M = M := by rw [tag_mul, he, ← tag_mul]; simp
    have hh : (move (h⁻¹*g) x).1 = x.1 := by
      rw [move_mul _ _ hx]
      change mz (h⁻¹).val (move g x).1 = _
      rw [hz]
      exact mz_inv_mz h hx
    have hg : h = g := inv_mul_eq_one.mp (free hD hx hh hm)
    subst h
    have en : (move g x).2 + latt n = (move g x).2 + latt k :=
      congrArg (fun z => z.2.2) e
    rw [latt_injective (add_left_cancel en)]
  · rintro ⟨⟨N,y⟩,hy,e⟩
    change b.ch N y = b.ch M x at e
    obtain ⟨g,n,rfl,rfl⟩ := b.trans' hx hy e.symm
    exact ⟨(g,n),rfl⟩

private lemma sum_prod {A P : Type} {f : A × P → ℝ} (hf : 0 ≤ f)
    {g : A → ℝ} {s} (h : ∀ a, HasSum (fun p => f (a,p)) (g a))
    (H : HasSum g s) : HasSum f s := by
  have e : g = fun a => ∑' p, f (a,p) := funext fun a => (h a).tsum_eq.symm
  subst g
  have hsum := (summable_prod_of_nonneg hf).mpr ⟨fun a => (h a).summable, H.summable⟩
  rw [← H.tsum_eq, ← hsum.tsum_prod]; exact hsum.hasSum

def High (S : Set X) (H : ℝ) : Prop :=
  ∀ M x, 0 < x.1.im → b.ch M x ∈ S → x.1.im ≤ H

lemma screen_one {S : Set X} {H} (hb : High b S H) (hx : 0 < x.1.im) (hS : b.ch M x ∈ S) :
    HasSum (fun γ : Mob => screen H (mz γ.val x.1)) 1 := by
  refine screen_sum H hx fun γ => hb (tag γ M) (move γ x) (move_pos γ hx) ?_
  rwa [b.switch _ _ _ hx]

lemma shade_one (hD : 4 ≤ D) {S : Set X} {H} (hb : High b S H) (q) (hq : q ∈ S) :
    HasSum (fun z : Above b q => shade H z.val.2) 1 := by
  obtain ⟨M,x,hx,rfl⟩ := b.onto q
  let e := Equiv.ofBijective _ (fan_bijective b hD M hx)
  refine e.hasSum_iff.mp (sum_prod (fun _ => shade_nonneg ..) ?_ (screen_one b hb hx hq))
  intro g
  simpa only [mul_one] using! (Screen.sum (move g x).2).mul_left (screen H (mz g.val x.1))

def amount (H : ℝ) (M : Label D) (α : B.Form) :=
  ∫ x, shade H x * Blade.eval (List.ofFn (desk t)) (b.pull M α x) ∂(desk t).addHaar

lemma amount_eq (H : ℝ) (M : Label D) (α : B.Form) (j : ℂ → ℂ)
    (hj : ∀ x : Plane t, 0 < x.1.im → Blade.eval (pages t) (b.pull M α x) = j x.1) :
    amount b H M α = ∫ z, screen H z * j z := by
  rw [amount, desk_pages, desk_haar]
  calc
    _ = ∫ x : Plane t, screen H x.1 * j x.1 * Screen.fn x.2 := by
      congr 1
      funext x
      rw [shade, Complex.ofReal_mul]
      by_cases h : screen H x.1 = 0
      · simp [h]
      rw [hj x (pos (screen_supp H (subset_closure h)))]
      ring
    _ = _ := by
      rw [Measure.volume_eq_prod, integral_prod_mul (fun z => screen H z * j z)
        (fun v : Fiber t => (Screen.fn v : ℂ)), integral_complex_ofReal, Screen.integral_fn]
      simp

variable [NeZero D]

lemma amount_sum (hD : 4 ≤ D) {S : Set X} {H} (hb : High b S H)
    (α : B.Form) (ha : ∀ x, B.Good α x) (hs : ∀ x ∉ S, α x = 0) :
    B.integral α = parity t * ∑ M, amount b H M α := by
  rw [← Complex.real_smul]
  exact B.orientation.integral_area_room (desk t) domain_open b.ch (fun _ => shade H)
    (ch_signed b) (fun _ => shade_smooth H) (fun _ => shade_compact H)
    (fun _ => shade_inside H) ha
    (fun q hq => shade_one b hD hb q (by by_contra nh; exact hq (hs _ nh)))

end Leaves

open Leaves Sector

namespace Sector

def dome (z : ℂ) := roof z / ray z

variable {z : ℂ}

lemma dome_nonneg (z) : 0 ≤ dome z :=
  div_nonneg (roof_nonneg _) (tsum_nonneg fun _ => roof_nonneg _)

lemma dome_sum (hz : 0 < z.im) : HasSum (fun γ : Mob => dome (mz γ.val z)) 1 := by
  simpa [dome,ray_mz hz,(ray_pos hz).ne'] using (ray_sum hz).div_const (ray z)

lemma dome_le (hz : 0 < z.im) : dome z ≤ 1 := by
  simpa [(dome_sum hz).tsum_eq] using
    (dome_sum hz).summable.le_tsum 1 (fun _ _ => dome_nonneg _)

lemma dome_cont (hz : 0 < z.im) : ContinuousAt dome z :=
  roof_smooth.continuous.continuousAt.div (ray_smooth hz).continuousAt (ray_pos hz).ne'

lemma dome_zero (hz : z ∉ wide) : dome z = 0 := by
  rw [dome,image_eq_zero_of_notMem_tsupport (fun h => hz (roof_supp h)),zero_div]

end Sector

theorem Book.cut [NeZero D] (b : Book D t B) (hD : 4 ≤ D) (α : B.Form)
    (h : ∀ x, B.Good α x) (hc : IsCompact (B.supp α))
    (j : Label D → ℂ → ℂ)
    (hj : ∀ M (x : Plane t), 0 < x.1.im → Blade.eval (pages t) (b.pull M α x) = j M x.1) :
    B.integral α = (-1)^(t*(t+1)/2) * ∑ M, ∫ z in wide, dome z * j M z := by
  obtain ⟨H,hb⟩ := b.height hc
  rw [amount_sum b hD hb α h (fun _ => B.eq_zero_of_notMem_supp), parity]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [amount_eq _ _ _ _ _ (hj M), ← integral_indicator wide_open.measurableSet]
  congr 1
  funext z
  rw [screen, ← dome]
  by_cases hz : z ∈ wide
  · rw [indicator_of_mem hz]
    by_cases hy : z.im ≤ H
    · rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    have hzero : b.pull M α (z,0) = 0 :=
      (b.pull_eq_zero M (pos hz)).mpr
        (B.eq_zero_of_notMem_supp fun hm => hy (hb M _ (pos hz) hm))
    rw [show j M z = 0 by simpa [hzero] using (hj M (z,0) (pos hz)).symm]
    simp
  · simp [dome_zero hz, hz]

end BSD.P6.Esis

end
end OAI.NumberTheory.BirchSwinnertonDyer
