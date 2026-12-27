module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Forms
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
## Signed blades

Linear algebra of the hyperoctahedral sign component through degree t.
A signed blade in this range must have degree t and be purely vertical
(or be zero). Determined by the values obtained inserting a repeated
vector of two coordinates (one insertion in each row). Indeed the resulting
binary form is the diagonal of a symmetric t-linear form; we use the
iterated-derivative polarization identity. The shear coinvariant criterion
uses rank-nullity, after bounding the fixed space by binary-form evaluations.

-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate Matrix Module Function Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace BSD.P6.Esis

namespace Pennant
open Edge

variable {t : ℕ} {u : Blade (Plane t)}

def Sings (u : Blade (Plane t)) : Prop :=
  ∀ g : Signed t, Blade.pull g.page.toLinearMap u = (Signed.sign g : ℤ) • u


lemma multilinear_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : MultilinearMap ℝ (fun _ : Fin t => E) ℂ) :
    Continuous f := by
  let b := finBasis ℝ E
  have e : (f : _ → _) = fun x =>
      ∑ s : Fin t → Fin (finrank ℝ E), (∏ i, b.coord (s i) (x i)) • f (fun i => b (s i)) := by
    funext x
    have h := f.map_sum (α := fun _ => Fin (finrank ℝ E))
      (fun i j => b.repr (x i) j • b j)
    simp only [b.sum_repr, MultilinearMap.map_smul_univ] at h
    exact h
  rw [e]
  fun_prop

lemma Sings.alt (h : Sings u) (g : Signed t) {n} (x : Fin n → Plane t) :
    Blade.alt n u (fun i => g.page (x i)) = Signed.sign g • Blade.alt n u x := by
  change Blade.alt n u (g.page.toLinearMap ∘ x) = _
  rw [← Blade.alt_pull, h, Blade.alt_apply, Blade.alt_apply, map_zsmul]
  rfl

/-- Put a vector in a single row. -/
def stamp (i : Fin t) : (ℝ × ℝ) →ₗ[ℝ] Plane t where
  toFun v := (0, Pi.single i v.1, Pi.single i v.2)
  map_add' _ _ := by simp [Pi.single_add]
  map_smul' _ _ := by simp [← Pi.single_smul]

lemma stamp_apply (i : Fin t) (v) : stamp i v = (0, Pi.single i v.1, Pi.single i v.2) := rfl

private def slot (x : Plane t) : Option (Fin t) → Plane t
  | none => (x.1, 0)
  | some i => stamp i (x.2.1 i, x.2.2 i)

private lemma sum_slot (x : Plane t) : ∑ i, slot x i = x := by
  rw [Fintype.sum_option]
  ext <;> simp [slot, stamp_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

private lemma flip_slot (x : Plane t) {j : Option (Fin t)} {i} (h : j ≠ some i) :
    (Signed.flip i).page (slot x j) = slot x j := by
  cases j with
  | none => simp [slot, Signed.page_apply]
  | some j =>
    simp at h
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
    all_goals
      by_cases hk : k = i
      · simp [slot, stamp_apply, hk, Ne.symm h]
      · simp [hk]

private lemma rows_hit (h : Sings u) {n} (x : Fin n → Plane t)
    (r : Fin n → Option (Fin t))
    (hne : Blade.alt n u (fun i => slot (x i) (r i)) ≠ 0) :
    ∃ σ : Fin t → Fin n, Injective σ ∧ ∀ i, r (σ i) = some i := by
  have hit (j) : ∃ i, r i = some j := by
    by_contra! hc
    have e := h.alt (Signed.flip j) (fun i => slot (x i) (r i))
    simp [flip_slot _ (hc _)] at e
    exact hne (by linear_combination e/2)
  choose σ hσ using hit
  exact ⟨σ, fun _ _ he => Option.some_inj.mp (by rw [← hσ, ← hσ, he]), hσ⟩

private lemma stamped (h : Sings u) {n : ℤ} (hd : Blade.Deg n u) (hne : u ≠ 0) :
    t ≤ n ∧ (n = t → ∃ v : Fin t → ℝ × ℝ,
      Blade.alt t u (fun i => stamp i (v i)) ≠ 0) := by
  have hn : 0 ≤ n := le_of_not_gt fun hlt => hne <|
    hd.eq.symm.trans (Blade.total.nonneg hlt u)
  lift n to ℕ using hn
  have ht : Blade.part n u ≠ Blade.part n 0 := by rw [map_zero, hd.eq]; exact hne
  rw [Ne, Blade.part_eq_iff] at ht
  push Not at ht
  obtain ⟨x,hx⟩ := ht
  rw [show Blade.alt n 0 x = 0 by simp [Blade.alt_apply]] at hx
  have e : Blade.alt n u x =
      ∑ r : Fin n → Option (Fin t), Blade.alt n u (fun i => slot (x i) (r i)) := by
    simpa only [sum_slot] using!
      (Blade.alt n u).toMultilinearMap.map_sum (α := fun _ => Option (Fin t))
        (fun i => slot (x i))
  rw [e] at hx
  obtain ⟨r,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨σ,hσ,he⟩ := rows_hit h x r hr
  have hle := Fintype.card_le_of_injective σ hσ
  simp only [Fintype.card_fin] at hle
  refine ⟨by omega, fun heq => ?_⟩
  obtain rfl : n = t := by omega
  let p := Equiv.ofBijective σ
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσ,rfl⟩)
  refine ⟨fun i => ((x (σ i)).2.1 i,(x (σ i)).2.2 i), ?_⟩
  have e' : (fun i => slot (x i) (r i)) ∘ p =
      (fun i => stamp i ((x (σ i)).2.1 i,(x (σ i)).2.2 i)) := by
    funext i
    change slot (x (σ i)) (r (σ i)) = _
    rw [he]; rfl
  rw [← e', AlternatingMap.map_perm]
  exact fun hzero => hr (MulAction.injective _ (hzero.trans (smul_zero _).symm))

lemma Sings.zero_of_low (h : Sings u) {n : ℤ} (hd : Blade.Deg n u) (hn : n < t) :
    u = 0 :=
  not_ne_iff.mp fun hne => hn.not_ge (stamped h hd hne).1

lemma Sings.cut_zero (h : Sings u) (hd : Blade.Deg t u) (v : ℂ) :
    Blade.cut (v,0) u = 0 := by
  have hc : Sings (Blade.cut (v,0) u) := by
    intro g
    have w : g.page.toLinearMap (v,0) = (v,0) := by simp [Signed.page_apply]
    simpa only [w,h g,map_zsmul] using (Blade.cut_pull (v,0) g.page.toLinearMap u).symm
  refine hc.zero_of_low (n := t-1) ?_ (by omega)
  rw [Blade.deg_iff, ← Blade.cut_part, hd.eq]

def cloth (u : Blade (Plane t)) : (ℝ × ℝ) [×t]→L[ℝ] ℂ :=
  let f := (Blade.alt t u).toMultilinearMap.compLinearMap stamp
  ⟨f, multilinear_continuous f⟩

lemma cloth_apply (u : Blade (Plane t)) (v) :
    cloth u v = Blade.alt t u (fun i => stamp i (v i)) := rfl

lemma Sings.perm (h : Sings u) (v) (p : Equiv.Perm (Fin t)) :
    cloth u (v ∘ p) = cloth u v := by
  let g : Signed t := ⟨p, fun _ => 1⟩
  have stamp_perm (i : Fin t) (x) : g.page (stamp (p i) x) = stamp i x := by
    refine Prod.ext rfl (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
      <;> simp [stamp_apply, g, Pi.single_apply]
  have e := h.alt g ((fun i => stamp i (v i)) ∘ p)
  rw [AlternatingMap.map_perm] at e
  have w : Signed.sign g * p.sign = 1 := by
    simp [Signed.sign_apply,g]
  rw [smul_smul,w,one_smul] at e
  simpa only [cloth_apply, Function.comp_apply, stamp_perm] using e

/-- The binary form encoded by a signed blade. -/
def dye (v : ℝ × ℝ) : Blade (Plane t) →ₗ[ℂ] ℂ :=
  Blade.eval (List.ofFn (fun i => stamp i v))

lemma dye_apply (v) (u : Blade (Plane t)) :
    dye v u = Blade.alt t u (fun i => stamp i v) :=
  (Blade.alt_apply ..).symm

lemma dye_cloth (v) (u : Blade (Plane t)) :
    dye v u = cloth u (fun _ => v) :=
  dye_apply v u

lemma dye_smul (a : ℝ) (v) (u : Blade (Plane t)) :
    dye (a • v) u = (a ^ t) • dye v u := by
  rw [dye_cloth, dye_cloth]
  simpa using! (cloth u).toMultilinearMap.map_smul_univ (fun _ => a) (fun _ => v)

lemma Sings.zero_of_dye (h : Sings u) (hd : Blade.Deg t u) (hz : ∀ v, dye v u = 0) :
    u = 0 := by
  by_contra hne
  obtain ⟨v,hv⟩ := (stamped h hd hne).2 rfl
  rw [← cloth_apply] at hv
  have hp := (cloth u).iteratedFDeriv_comp_diagonal 0 v
  have z : (fun x => cloth u (fun _ => x)) = (0 : ℝ × ℝ → ℂ) :=
    funext fun x => (dye_cloth _ _).symm.trans (hz x)
  have k (p : Equiv.Perm (Fin t)) : cloth u (fun i => v (p i)) = cloth u v :=
    h.perm v p
  rw [z] at hp
  simp [k, hv] at hp

lemma dye_analytic (u : Blade (Plane t)) (x) :
    AnalyticAt ℝ (fun v => dye v u) x := by
  simp only [dye_cloth]
  let f : ℝ × ℝ →L[ℝ] (Fin t → ℝ × ℝ) :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ _)
  exact (cloth u).analyticAt.comp (f.analyticAt _)

/-- A real-analytic function invariant by a nontrivial shear factors through one coordinate.
Use the accumulation of the lines b = n*c*a. -/
private lemma shear_invariant {c : ℝ} (hc : c ≠ 0)
    (f : ℝ × ℝ → ℂ) (hf : ∀ x, AnalyticAt ℝ f x)
    (h : ∀ a b, f (a,b+c*a) = f (a,b)) (a b : ℝ) : f (a,b) = f (a,0) := by
  obtain rfl | hb := eq_or_ne b 0
  · rfl
  have e (a : ℝ) (n : ℕ) : f (a,n*(c*a)) = f (a,0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h, ih]
  have g (b) : AnalyticOnNhd ℝ (fun x => f (x,b)) univ :=
    fun _ _ => (hf _).comp (analyticAt_id.prod analyticAt_const)
  let seq (n : ℕ) := b / c / n
  have hs : Tendsto seq atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn using
      div_ne_zero (div_ne_zero hb hc) (by positivity)
  refine congrFun ((g b).eq_of_frequently_eq (z₀ := 0) (g 0) ?_) a
  intro pne
  obtain ⟨n,hn,hne⟩ := ((eventually_gt_atTop 0).and (hs.eventually pne)).exists
  have w := e (seq n) n
  rw [show (n:ℝ) * (c * seq n) = b by unfold seq; field_simp] at w
  exact hne w

lemma dye_invariant {c : ℝ} (hc : c ≠ 0)
    (h : ∀ a b, dye (a,b+c*a) u = dye (a,b) u) (a b : ℝ) :
    dye (a,b) u = (a^t) • dye (1,0) u :=
  (shear_invariant hc _ (dye_analytic u) h a b).trans (by rw [← dye_smul]; simp)

lemma Sings.zero_of_shears (h : Sings u) (hd : Blade.Deg t u)
    (ht : t ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (hu : ∀ a b, dye (a,b+c*a) u = dye (a,b) u)
    (hl : ∀ a b, dye (a+c*b,b) u = dye (a,b) u) :
    u = 0 := by
  have z := hl 0 1
  rw [dye_invariant hc hu, dye_invariant hc hu 0] at z
  simp [ht,hc] at z
  refine h.zero_of_dye hd ?_
  rintro ⟨a,b⟩
  rw [dye_invariant hc hu, z, smul_zero]

private lemma coinvariant {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (S R : E →ₗ[ℂ] E) (q : E →ₗ[ℂ] ℂ)
    (h : ∀ v, q (S v) = 0)
    (k : ∀ v, S v = 0 → q (R v) = 0 → v = 0) :
    LinearMap.range S = LinearMap.ker q := by
  let f : LinearMap.ker S →ₗ[ℂ] LinearMap.range q :=
    q.rangeRestrict.comp (R.comp (LinearMap.ker S).subtype)
  have hi : Injective f := (injective_iff_map_eq_zero f).mpr fun v e =>
    Subtype.ext (k v v.2 (congrArg Subtype.val e))
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨v,rfl⟩
    exact h v
  · have := S.finrank_range_add_finrank_ker
    have := q.finrank_range_add_finrank_ker
    have := LinearMap.finrank_le_finrank_of_injective hi
    omega

def flags (t : ℕ) : Submodule ℂ (Blade (Plane t)) where
  carrier := {u | Blade.Deg t u ∧ Sings u}
  add_mem' := fun hu hv => ⟨hu.1.add hv.1, fun g => by rw [map_add,hu.2,hv.2,smul_add]⟩
  zero_mem' := ⟨Blade.total.deg_zero _, fun _ => by simp⟩
  smul_mem' := fun c _ hu => ⟨hu.1.smul c, fun g => by rw [map_smul,hu.2,smul_comm]⟩

variable (L : Plane t →ₗ[ℝ] Plane t)
variable (hL : ∀ (g : Signed t) x, L (g.page x) = g.page (L x))

lemma dye_pull {v v'} (h : ∀ i, L (stamp i v) = stamp i v') :
    dye v (Blade.pull L u) = dye v' u := by
  rw [dye_apply, dye_apply, Blade.alt_pull]
  simp [Function.comp_def,h]

include hL

lemma Sings.pull (h : Sings u) : Sings (Blade.pull L u) := by
  intro g
  have e : L ∘ₗ g.page.toLinearMap = g.page.toLinearMap ∘ₗ L := LinearMap.ext (hL g)
  rw [Blade.pull_pull, e, ← Blade.pull_pull, h, map_zsmul]

def pullFlags (hL : ∀ (g : Signed t) x, L (g.page x) = g.page (L x)) :
    flags t →ₗ[ℂ] flags t :=
  (Blade.pull L).toLinearMap.restrict (fun _ hu => ⟨Blade.deg_pull L hu.1, hu.2.pull L hL⟩)

/-- The signed shear obstruction lives entirely at the b-axis. -/
lemma Sings.coinvariant (h : Sings u) (hd : Blade.Deg t u)
    {c : ℝ} (hc : c ≠ 0)
    (hS : ∀ a b i, L (stamp i (a,b)) = stamp i (a,b+c*a))
    (hp : dye (0,1) u = 0) :
    ∃ v, Blade.Deg t v ∧ Sings v ∧ Blade.pull L v - v = u := by
  let R : Plane t →ₗ[ℝ] Plane t :=
    { toFun := fun x => (x.1,x.2.2,x.2.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let S := pullFlags L hL - LinearMap.id
  let q := (dye (0,1)).comp (flags t).subtype
  have e : LinearMap.range S = LinearMap.ker q := by
    apply Pennant.coinvariant _ (pullFlags R (by intros; rfl))
    · intro v
      change dye (0,1) (Blade.pull L v - (v : Blade (Plane t))) = 0
      rw [map_sub, dye_pull L (hS 0 1), mul_zero, add_zero, sub_self]
    · intro v hv hq
      have fix : Blade.pull L v = (v : Blade (Plane t)) := sub_eq_zero.mp (congrArg Subtype.val hv)
      change dye (0,1) (Blade.pull R v) = 0 at hq
      rw [dye_pull R (v' := (1,0)) (by intros; rfl)] at hq
      apply Subtype.ext
      apply v.2.2.zero_of_dye v.2.1
      rintro ⟨a,b⟩
      have hp (a b) : dye (a,b+c*a) (v : Blade (Plane t)) = dye (a,b) (v : Blade (Plane t)) := by
        rw [← dye_pull L (hS a b),fix]
      rw [dye_invariant hc hp, hq, smul_zero]
  obtain ⟨v,hv⟩ := e.ge (show ⟨u,hd,h⟩ ∈ LinearMap.ker q from hp)
  exact ⟨v,v.2.1,v.2.2,congrArg Subtype.val hv⟩

omit hL

lemma Sings.pull_vertical (h : Sings u) (hd : Blade.Deg (t+1) u)
    (hL : ∀ x, (L x).1 = 0) : Blade.pull L u = 0 := by
  have he : Blade.Deg (↑(t+1 : ℕ)) u := by simpa using hd
  rw [← (Blade.deg_pull L he).eq]
  suffices Blade.part (↑(t+1 : ℕ)) (Blade.pull L u) = Blade.part (↑(t+1 : ℕ)) 0 from
    this.trans (map_zero _)
  rw [Blade.part_eq_iff]
  intro v
  rw [Blade.alt_pull, Blade.alt_apply (a := 0), map_zero]
  let g : Signed t := ⟨1,fun _ => -1⟩
  let x := L ∘ v
  have hg (i) : g.page (x i) = (-1 : ℝ) • x i := by
    ext <;> simp [x,g,hL]
  have e := h.alt g x
  simp only [hg] at e
  rw [AlternatingMap.map_smul_univ] at e
  change _ = (Signed.sign g : ℤ) • (_ : ℂ) at e
  simp [Signed.sign_apply,g,pow_succ,Complex.real_smul] at e
  have z : (-1)^t * Blade.alt (t+1) u x = 0 := by linear_combination -e/2
  simpa using z

end Pennant
end BSD.P6.Esis

end
end OAI.NumberTheory.BirchSwinnertonDyer
