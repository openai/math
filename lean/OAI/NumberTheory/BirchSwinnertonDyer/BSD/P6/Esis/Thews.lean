module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Wave.Crest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Down
import Mathlib.Analysis.Complex.Liouville

/-!
# Theta units on the torus

Stencil formula (product indexed by nonzero points killed by c),
norm relation for isogenies, and logarithmic vertical derivative.

First, in 'Bracer', isogeny norm of an abscissa difference.
Compare divisors by local analytic factorization, to find that
the norm takes the difference to an analogous difference up to
a scalar (which will cancel when taking ratios).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSD.P6.Esis.Y.Bracer

open Filter _root_.Topology Topology Edge

variable (N : Tor →+ Tor)

private abbrev Fiber (x : Tor) := {y : Tor // N y = x}

@[expose] public def divProd (x : Tor) (f : Tor → ℂ) :=
  ∏ᶠ y : {y : Tor // N y = x}, f y

public lemma translate (x t : Tor) (f : Tor → ℂ) :
    divProd N (x + N t) f = divProd N x (fun y => f (y+t)) := by
  let e : Fiber N x ≃ Fiber N (x + N t) :=
    { toFun y := ⟨y + t, by rw [map_add,y.property]⟩
      invFun y := ⟨y - t, by rw [map_sub,y.property,add_sub_cancel_right]⟩
      left_inv y := Subtype.ext (add_sub_cancel_right ..)
      right_inv y := Subtype.ext (sub_add_cancel ..) }
  exact (finprod_comp_equiv e (f := fun y => f y)).symm

private lemma lift_ord {p y : Tor} (h : ord (N p) (N y) = 0) : ord p y = 0 := by
  obtain ⟨a,b,c⟩ := ord_eq_zero.mp h
  exact ord_eq_zero.mpr ⟨fun h => a (by rw [h,map_zero]),
    fun h => b (by rw [h]), fun h => c (by rw [h,map_neg])⟩

open scoped Classical

private lemma ord_pow {p : Tor} (hp : p+p ≠ 0) (x : Tor) (v : ℂ) :
    v ^ ord p x =
      (if x = 0 then v ^ (-2 : ℤ) else 1) *
      (if x = p then v else 1) *
      (if x = -p then v else 1) := by
  have hp' : p ≠ -p := fun e => hp (eq_neg_iff_add_eq_zero.mp e)
  have hp0 : p ≠ 0 := fun e => hp (by rw [e,zero_add])
  by_cases e : x = 0
  · simp [ord,e,hp0.symm, (neg_ne_zero.mpr hp0).symm]
  by_cases f : x = p
  · subst x; simp [ord,hp0,hp']
  simp [ord,e,f]

private lemma product_ord {p : Tor} (hp : N p + N p ≠ 0)
    (x : Tor) [Fintype (Fiber N x)] (v : ℂ) :
    ∏ y : Fiber N x, v ^ ord p y = v ^ ord (N p) x := by
  have h (q : Tor) (b : ℂ) :
      (∏ y : Fiber N x, if y.val = q then b else 1) = if x = N q then b else 1 := by
    split_ifs with e
    · let y : Fiber N x := ⟨q,e.symm⟩
      rw [Fintype.prod_eq_single y, _root_.ite_eq_left rfl]
      exact fun z hz => _root_.ite_eq_right (fun a => hz (Subtype.ext a))
    · exact Finset.prod_eq_one fun y _ =>
        _root_.ite_eq_right (fun a : y.val = q => e (a ▸ y.property.symm))
  have hp' : p+p ≠ 0 := by intro e; exact hp (by rw [← map_add,e,map_zero])
  simp_rw [ord_pow hp',ord_pow hp,Finset.prod_mul_distrib,h,map_zero,map_neg]

variable {z z' : ℂ} {p : Tor}

/-- Local analytic factorization with exponent determined by ord. -/
private def Factored (p : Tor) (z : ℂ) (f : Tor → ℂ) : Prop :=
  ∀ x, ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
    ∀ᶠ w in 𝓝 (0 : ℂ), ord p (x + per z w) = 0 →
      f (x + per z w) = g w * w ^ ord p x

private lemma divProd_factored (hk : ∀ x, Finite (Fiber N x))
    {b : ℂ} (hb : b ≠ 0) (he' : ∀ w, N (per z w) = per z' (b*w))
    {f} (hp : N p + N p ≠ 0) (h : Factored p z f) :
    Factored (N p) z' (fun x => divProd N x f) := by
  intro x
  let c := b⁻¹
  have nc : c ≠ 0 := inv_ne_zero hb
  choose g ga gn he using h
  let := Fintype.ofFinite (Fiber N x)
  refine ⟨fun w => (∏ y : Fiber N x, g y (c*w)) * c ^ ord (N p) x,
    (Finset.analyticAt_fun_prod _ ?_).mul analyticAt_const,
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) (zpow_ne_zero _ nc),?_⟩
  · intro y _
    exact (show AnalyticAt ℂ (g y) (c * 0) by rw [mul_zero]; exact ga y).comp (by fun_prop)
  · intro y _; simpa using gn y
  have ct : Tendsto (c * ·) (𝓝 (0:ℂ)) (𝓝 0) := by
    simpa using tendsto_const_nhds (x := c) |>.mul (continuous_id.tendsto (0 : ℂ))
  filter_upwards [eventually_all.mpr (fun y : Fiber N x => ct.eventually (he y))]
    with w hw hw'
  have e : N (per z (c*w)) = per z' w := by rw [he', mul_inv_cancel_left₀ hb]
  rw [← e,translate, divProd,
    finprod_eq_prod_of_fintype,mul_assoc, ← mul_zpow, ← product_ord N hp x,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun y _ => hw y (lift_ord N (by rw [map_add,y.property,e]; exact hw'))

private lemma constant (hz : 0 < z.im) (F : Tor → ℂ)
    (h : ∀ x, AnalyticAt ℂ (fun w => F (x + per z w)) 0) (x y) : F x = F y := by
  have hf : Differentiable ℂ (fun w => F (per z w)) := by
    intro a
    apply AnalyticAt.differentiableAt
    have ha : AnalyticAt ℂ (fun w => F (per z a + per z w)) (-a + a) := by rw [neg_add_cancel]; apply h
    simpa [Function.comp_def] using ha.comp (analyticAt_const.add analyticAt_id)
  have c : Continuous F := by
    apply (isOpenMap_proj.isQuotientMap continuous_proj proj_surjective).continuous_iff.mpr
    simpa [Function.comp_def,per_coord hz] using hf.continuous.comp (coord z).continuous
  obtain ⟨a,rfl⟩ := proj_surjective x
  obtain ⟨b,rfl⟩ := proj_surjective y
  rw [← per_coord hz, ← per_coord hz b]
  exact hf.apply_eq_apply_of_bounded
    ((isCompact_range c).isBounded.subset (Set.range_comp_subset_range ..)) _ _

private lemma avoid (hz : 0 < z.im) (p x : Tor) :
    ∀ᶠ w in 𝓝 (0:ℂ), w ≠ 0 → ord p (x + per z w) = 0 := by
  have ht : Tendsto (fun w => x + per z w) (𝓝 (0:ℂ)) (𝓝 x) := by
    have c : Continuous (per z) := continuous_proj.comp (pair z).continuous
    simpa using tendsto_const_nhds (x := x) |>.add (c.tendsto 0)
  have h (y) : ∀ᶠ w in 𝓝 (0:ℂ), w ≠ 0 → x + per z w ≠ y := by
    rcases eq_or_ne x y with rfl | h
    · obtain ⟨s,hs,hi⟩ := per_inj hz 0
      filter_upwards [hs] with w hw hn e
      exact hn (hi hw (mem_of_mem_nhds hs) (add_left_cancel (a := x) (by simpa using e)))
    exact (ht.eventually (eventually_ne_nhds h)).mono (fun _ h _ => h)
  filter_upwards [h 0,h p,h (-p)] with w a b c hw
  exact ord_eq_zero.mpr ⟨a hw,b hw,c hw⟩

private lemma proportional (hz : 0 < z.im) {f g : Tor → ℂ}
    (hf : Factored p z f) (hg : Factored p z g) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x, ord p x = 0 → f x = c * g x := by
  choose a ha na e using hf
  choose b hb nb d using hg
  let F (x) := a x 0 / b x 0
  have va x (h : ord p x = 0) : f x = a x 0 := by
    simpa [h] using (e x).self_of_nhds (by simpa)
  have vb x (h : ord p x = 0) : g x = b x 0 := by
    simpa [h] using (d x).self_of_nhds (by simpa)
  have hF (x) : AnalyticAt ℂ (fun w => F (x + per z w)) 0 := by
    apply ((ha x).div (hb x) (nb x)).congr
    filter_upwards [e x,d x, avoid hz p x] with w he hd hw
    rcases eq_or_ne w 0 with rfl|n
    · simp [F]
    specialize hw n
    change a x w / b x w = a _ _ / b _ _
    rw [← va _ hw, ← vb _ hw, he hw,hd hw,
      mul_div_mul_right _ _ (zpow_ne_zero _ n)]
  exact ⟨F 0,div_ne_zero (na _) (nb _),fun x h => by
    rw [constant hz F hF 0 x, va x h,vb x h]
    exact (div_mul_cancel₀ _ (nb x)).symm⟩

@[expose] public section

/-- Difference of abscissas, second argument is the fixed shift. -/
def w (z : ℂ) (p x : Tor) := Wave.tx z x - Wave.tx z p

lemma w_ne (hz : 0 < z.im) (hp : p ≠ 0) {x} (hx : ord p x = 0) :
    w z p x ≠ 0 := by
  obtain ⟨a,r,s⟩ := ord_eq_zero.mp hx
  simpa [w,sub_eq_zero,Wave.tx_fiber hz a hp] using And.intro r s

private lemma w_factored (hz : 0 < z.im) (hp : p+p ≠ 0) :
    Factored p z (w z p) := by
  intro x
  obtain ⟨g,ga,gn,e⟩ := Wave.factor hz hp x
  have a : AnalyticAt ℂ (fun t : ℂ => (z,t)) 0 := analyticAt_const.prod analyticAt_id
  refine ⟨_,ga.comp_of_eq a rfl,gn,?_⟩
  filter_upwards [a.continuousAt.eventually e] with t h hx
  exact h (ord_eq_zero.mp hx).1

private lemma frame_factored (hz : 0 < z.im) {V : ℂ → Tor → ℂ} (h : Frame p V) :
    Factored p z (V z) := by
  intro x
  obtain ⟨a,rfl⟩ := proj_surjective x
  obtain ⟨g,ga,gn,he⟩ := h z hz a
  refine ⟨fun w => g (z,w),ga.comp (by fun_prop),gn,?_⟩
  have c : Tendsto (fun w => (z,a + pair z w)) (𝓝 0) (𝓝 (z,a)) := by
    simpa using tendsto_const_nhds (x := z) |>.prodMk_nhds
      (tendsto_const_nhds (x := a) |>.add ((pair z).continuous.tendsto 0))
  filter_upwards [c.eventually he] with w hw hw'
  have := hw (by rw [map_add]; exact (ord_eq_zero.mp hw').1)
  simpa [per,coord_pair hz] using this

lemma frame_compare (hz : 0 < z.im) {V : ℂ → Tor → ℂ}
    (hp : p+p ≠ 0) (h : Frame p V) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x, ord p x = 0 → V z x = c * w z p x :=
  proportional hz (frame_factored hz h) (w_factored hz hp)

lemma w_norm (hz : 0 < z.im) (hz' : 0 < z'.im)
    (hk : ∀ x, Finite {y // N y = x})
    {b : ℂ} (hb : b ≠ 0) (he : ∀ t, N (per z t) = per z' (b*t))
    (hp : N p + N p ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x, ord (N p) x = 0 →
      divProd N x (w z p) = c * w z' (N p) x := by
  have hp' : p+p ≠ 0 := by intro e; exact hp (by rw [← map_add,e,map_zero])
  exact proportional hz' (divProd_factored N hk hb he hp (w_factored hz hp')) (w_factored hz' hp)

/-- Stencil factor. -/
def sprig (z : ℂ) (p x : Tor) :=
  w z p (x+p) / w z p (x+(p+p))

lemma sprig_norm (hz : 0 < z.im) (hz' : 0 < z'.im)
    (hk : ∀ x, Finite {y // N y = x})
    {b : ℂ} (hb : b ≠ 0) (he : ∀ t, N (per z t) = per z' (b*t))
    (hp : N p + N p ≠ 0) {x}
    (h₁ : ord (N p) (x+N p) = 0) (h₂ : ord (N p) (x+(N p+N p)) = 0) :
    divProd N x (sprig z p) = sprig z' (N p) x := by
  obtain ⟨c,hc,e⟩ := w_norm N hz hz' hk hb he hp
  let := Fintype.ofFinite {y // N y = x}
  calc
    _ = divProd N (x+N p) (w z p) / divProd N (x+N (p+p)) (w z p) := by
          rw [translate,translate]
          simp [divProd,sprig,finprod_eq_prod_of_fintype,Finset.prod_div_distrib]
    _ = _ := by rw [map_add,e _ h₁,e _ h₂,mul_div_mul_left _ _ hc]; rfl

end
end BSD.P6.Esis.Y.Bracer

end

@[expose] public noncomputable section

namespace BSD.P6.Esis

open BSD.Modular GF UpperHalfPlane
open Edge Polar Y Y.Bracer

namespace Garden

/-- Finite fiber of multiplication on the torus. -/
instance finite_division (N : ℕ) [NeZero N] (x : Tor) :
    Finite {y : Tor // N • y = x} := by
  obtain ⟨b,rfl⟩ := tor_div N x
  have e (y : {y : Tor // N • y = N • b}) : ∃ a, mark N a + b = y.val := by
    simp only [← eq_sub_iff_add_eq, exists_mark, smul_sub,y.property,sub_self]
  exact Finite.of_injective (fun y => (e y).choose)
    (fun y y' h => Subtype.ext (by dsimp only at h; rw [← (e y).choose_spec,h,(e y').choose_spec]))

variable {c : ℕ} {z z' : ℂ} {p x : Tor}

abbrev Knop (c : ℕ) := {p : Tor // c • p = 0 ∧ p ≠ 0}

instance finiteKnop [NeZero c] : Finite (Knop c) :=
  Finite.of_injective (fun p => (⟨p,p.2.1⟩ : {p : Tor // c • p = 0}))
    (fun _ _ e => Subtype.ext (Subtype.mk.inj e))

/-- Smooth theta unit evaluated at x. Meaningful when c • x ≠ 0;
for our applications c is coprime to 6. -/
def thetaAt (c : ℕ) (z : ℂ) (x : Tor) :=
  ∏ᶠ p : Knop c, sprig z p x

lemma low_ord (hp : c • p = 0) (hx : c • x ≠ 0) : ord p x = 0 :=
  ord_eq_zero.mpr ⟨fun h => hx (by rw [h,smul_zero]),
    fun h => hx (by rw [h,hp]),fun h => hx (by rw [h,smul_neg,hp,neg_zero])⟩

lemma low_ord1 (hp : c • p = 0) (hx : c • x ≠ 0) : ord p (x+p) = 0 :=
  low_ord hp (by rwa [smul_add,hp,add_zero])

lemma low_ord2 (hp : c • p = 0) (hx : c • x ≠ 0) : ord p (x+(p+p)) = 0 :=
  low_ord hp (by rwa [smul_add,smul_add,hp,zero_add,add_zero])

lemma sprig_ne (hz : 0 < z.im) (p : Knop c) (hx : c • x ≠ 0) :
    sprig z p x ≠ 0 :=
  div_ne_zero (w_ne hz p.2.2 (low_ord1 p.2.1 hx)) (w_ne hz p.2.2 (low_ord2 p.2.1 hx))

lemma six_neZero (hc : c.Coprime 6) : NeZero c :=
  ⟨by rintro rfl; simp at hc⟩

lemma thetaAt_ne (hc : c.Coprime 6) (hz : 0 < z.im) (hx : c • x ≠ 0) :
    thetaAt c z x ≠ 0 := by
  have := six_neZero hc
  let := Fintype.ofFinite (Knop c)
  rw [thetaAt,finprod_eq_prod_of_fintype]
  exact Finset.prod_ne_zero_iff.mpr (fun p _ => sprig_ne hz p hx)

lemma two_scalars {A : Type} [AddCommGroup A] {N : ℕ} (h : c.Coprime N) {x : A}
    (hx : c • x = 0) (hx' : N • x = 0) : x = 0 := by
  obtain ⟨a,b,e⟩ := h.isCoprime
  rw [← one_smul ℤ x,← e,add_smul,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul,hx,hx',
    smul_zero,smul_zero,zero_add]

lemma low_double {A : Type} [AddCommGroup A] (h : c.Coprime 6) {p : A}
    (hp : c • p = 0) (hn : p ≠ 0) : p+p ≠ 0 :=
  fun e => hn (two_scalars (h.of_dvd_right (by decide : 2 ∣ 6)) hp (by rwa [two_smul]))

lemma thetaAt_stencil [NeZero c] (τ : ℍ) (w : ℂ) :
    thetaAt c τ (per τ w) =
      ∏ h : Mark c with h ≠ 0,
        (Ell.x τ (w+Ell.loc h τ) - Ell.x τ (Ell.loc h τ)) /
        (Ell.x τ (w+2*Ell.loc h τ) - Ell.x τ (Ell.loc h τ)) := by
  let := Fintype.ofFinite (Knop c)
  rw [thetaAt,finprod_eq_prod_of_fintype]
  symm
  refine Finset.prod_bij (fun h hh => ⟨mark c h,(exists_mark _).mp ⟨h,rfl⟩,
    (map_ne_zero_iff _ (mark_injective c)).mpr (Finset.mem_filter.mp hh).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ e => mark_injective c (Subtype.mk.inj e)) ?_ ?_
  · rintro ⟨p,hp,hn⟩ _
    obtain ⟨h,rfl⟩ := (exists_mark _).mpr hp
    exact ⟨h,by simp [(map_ne_zero_iff _ (mark_injective c)).mp hn],rfl⟩
  · intro h _
    simp only [← Wave.tx_per, two_mul,map_add,Wave.per_loc]
    rfl

lemma thetaAt_norm (hc : c.Coprime 6) (hz : 0 < z.im) (hz' : 0 < z'.im)
    (f : Tor →+ Tor) (hk : ∀ x, Finite {y // f y = x})
    (hd : ∀ y, c • y = 0 → f y = 0 → y = 0)
    {b : ℂ} (hb : b ≠ 0) (he : ∀ w, f (per z w) = per z' (b*w)) (hx : c • x ≠ 0) :
    (∏ᶠ y : {y // f y = x}, thetaAt c z y) = thetaAt c z' x := by
  have := six_neZero hc
  let g (p : Knop c) : Knop c :=
    ⟨f p, by rw [← map_nsmul,p.2.1,map_zero], fun e => p.2.2 (hd _ p.2.1 e)⟩
  have hi : Function.Injective g := by
    intro p q e
    apply Subtype.ext
    rw [← sub_eq_zero]
    refine hd _ (by rw [smul_sub,p.2.1,q.2.1,sub_self]) ?_
    rw [map_sub]
    exact sub_eq_zero.mpr (Subtype.mk.inj e)
  let e := Equiv.ofBijective g ⟨hi, Finite.surjective_of_injective hi⟩
  unfold thetaAt
  conv_rhs => rw [← finprod_comp_equiv e]
  let := Fintype.ofFinite (Knop c)
  let := Fintype.ofFinite {y // f y = x}
  simp_rw [finprod_eq_prod_of_fintype]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← finprod_eq_prod_of_fintype]
  exact sprig_norm f hz hz' hk hb he (low_double hc (g p).2.1 (g p).2.2)
    (low_ord1 (g p).2.1 hx) (low_ord2 (g p).2.1 hx)

lemma thetaAt_div (hc : c.Coprime 6) (hz : 0 < z.im) (N : ℕ) [NeZero N]
    (hN : c.Coprime N) (hx : c • x ≠ 0) :
    (∏ᶠ y : {y // N • y = x}, thetaAt c z y) = thetaAt c z x := by
  exact thetaAt_norm hc hz hz (nsmulAddMonoidHom N) (finite_division N)
    (fun _ => two_scalars hN) (NeZero.ne (N : ℂ)) (fun w => by
      rw [← nsmul_eq_mul,map_nsmul]; rfl) hx

lemma nsmul_spot_ne {D : ℕ} [NeZero D] {P : Tile D} (hp : c • P ≠ 0) (M) :
    c • spot M P ≠ 0 := by
  rw [← map_nsmul]
  exact (map_ne_zero_iff _ (spot_injective M)).mpr hp

section

variable {D : ℕ} [NeZero D]

abbrev Fold (D c : ℕ) := {h : Tile D // c • h = 0 ∧ h ≠ 0}

def Fold.pt (M : Label D) (h : Fold D c) : Knop c :=
  ⟨spot M h, by rw [← map_nsmul,h.2.1,map_zero],
    (map_ne_zero_iff _ (spot_injective M)).mpr h.2.2⟩

lemma Fold.pt_bijective (hc : c ∣ D) (M : Label D) :
    Function.Bijective (pt (c := c) M) := by
  refine ⟨fun h g e => Subtype.ext (spot_injective M (Subtype.mk.inj e)), ?_⟩
  rintro ⟨p,e,n⟩
  obtain ⟨h,rfl⟩ := (exists_spot M p).mpr (by
    obtain ⟨k,hk⟩ := hc
    rw [hk,mul_comm,mul_smul,e,smul_zero])
  exact ⟨⟨h,spot_injective M (by rw [map_nsmul,e,map_zero]),by rintro rfl; simp at n⟩,rfl⟩

end

end Garden

namespace Y.Fleece

open Garden

lemma prod_deriv {ι : Type*} [Finite ι] (f : ι → ℂ → ℂ) (d : ι → ℂ)
    (h : ∀ i, HasDerivAt (f i) (f i 0 * (rho * d i)) 0) :
    HasDerivAt (fun w => ∏ᶠ i, f i w) ((∏ᶠ i, f i 0) * (rho * ∑ᶠ i, d i)) 0 := by
  classical
  let := Fintype.ofFinite ι
  simp_rw [finprod_eq_prod_of_fintype,finsum_eq_sum_of_fintype]
  convert! HasDerivAt.fun_finsetProd (fun i _ => h i) using 1
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [smul_eq_mul, ← mul_assoc _ (f i 0),Finset.prod_erase_mul _ _ hi]

def tipSlope (z : ℂ) (p x : Tor) :=
  2 * Wave.ty z x / w z p x

def sprigSlope (z : ℂ) (p x : Tor) :=
  tipSlope z p (x+p) - tipSlope z p (x+(p+p))

open scoped Classical in
def thetaSlope (c : ℕ) (z : ℂ) (x : Tor) :=
  if c • x ≠ 0 then ∑ᶠ p : Knop c, sprigSlope z p x else 0

/-- Vertical logarithmic derivative at the marking P, normalized
by 2πi. Zero by convention if c • P = 0. -/
def V {D : ℕ} [NeZero D] (c : ℕ) (P : Tile D) (M : Label D) (z : ℂ) :=
  thetaSlope c z (spot M P)

variable {z : ℂ} {p x : Tor} {c : ℕ}

private lemma deriv_w (hz : 0 < z.im) (hp : p ≠ 0) (hx : ord p x = 0) :
    HasDerivAt (fun t => w z p (x + per z t))
      (w z p x * (rho * tipSlope z p x)) 0 := by
  convert! (Wave.deriv_t (ord_eq_zero.mp hx).1 hz).sub_const _ using 1
  rw [tipSlope]
  field_simp [w_ne hz hp hx]

private lemma deriv_sprig (hz : 0 < z.im) (p : Knop c) (hx : c • x ≠ 0) :
    HasDerivAt (fun t => sprig z p (x + per z t))
      (sprig z p x * (rho * sprigSlope z p x)) 0 := by
  have hd := low_ord2 p.2.1 hx
  have hn := w_ne hz p.2.2 hd
  simp_rw [sprig, add_right_comm x (per z _)]
  convert! (deriv_w hz p.2.2 (low_ord1 p.2.1 hx)).div (deriv_w hz p.2.2 hd)
    (by simpa) using 1
  rw [sprigSlope,map_zero,add_zero,add_zero]
  field_simp [hn]

lemma deriv_theta (hc : c.Coprime 6) (hz : 0 < z.im) (hx : c • x ≠ 0) :
    HasDerivAt (fun t => thetaAt c z (x + per z t))
      (thetaAt c z x * (rho * thetaSlope c z x)) 0 := by
  have := six_neZero hc
  rw [thetaSlope,_root_.ite_eq_left hx]
  simpa [thetaAt] using prod_deriv (fun (p : Knop c) t => sprig z p (x+per z t))
    (fun p => sprigSlope z p x) (fun p => by simpa using deriv_sprig hz p hx)

lemma deriv_thetaAt {D : ℕ} [NeZero D] {P : Tile D} (hc : c.Coprime 6) (hp : c • P ≠ 0)
    (M) (hz : 0 < z.im) :
    HasDerivAt (fun t => thetaAt c z (spot M P + per z t))
      (thetaAt c z (spot M P) * (rho * V c P M z)) 0 :=
  deriv_theta hc hz (nsmul_spot_ne hp M)

open Filter _root_.Topology Topology

lemma nearby_low (z : ℂ) (hx : c • x ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), c • (x + per z t) ≠ 0 := by
  have h : Continuous (per z) := continuous_proj.comp (pair z).continuous
  have k := (continuous_const (y := x)).add h
  exact (k.nsmul c).continuousAt.eventually_ne (by simpa)

lemma sum_thetaSlope (hc : c.Coprime 6) (hz : 0 < z.im) (N : ℕ) [NeZero N]
    (hN : c.Coprime N) (hx : c • x ≠ 0) :
    (∑ᶠ y : {y // N • y = x}, thetaSlope c z y) = N * thetaSlope c z x := by
  let s := ∑ᶠ y : {y // N • y = x}, thetaSlope c z y
  let f := nsmulAddMonoidHom (α := Tor) N
  have lhs : HasDerivAt
      (fun t => divProd f x (fun y => thetaAt c z (y+per z t)))
      (thetaAt c z x * (rho*s)) 0 := by
    have hn (y : {y // N • y = x}) : c • y.val ≠ 0 :=
      fun e => hx (by rw [← y.2,smul_comm c N,e,smul_zero])
    rw [← thetaAt_div hc hz N hN hx]
    simpa only [map_zero,add_zero] using! prod_deriv
      (fun (y : {y // N • y = x}) t => thetaAt c z (y + per z t))
      (fun y => thetaSlope c z y) (fun y => by simpa using deriv_theta hc hz (hn y))
  have hn : HasDerivAt (fun t : ℂ => N • t) N 0 := by
    simpa [nsmul_eq_mul] using (hasDerivAt_id' (0 : ℂ)).const_mul (N : ℂ)
  have ht : Tendsto (fun t : ℂ => N • t) (𝓝 0) (𝓝 0) := by
    simpa using hn.continuousAt.tendsto
  apply mul_left_cancel₀ rho_ne
  apply mul_left_cancel₀ (thetaAt_ne hc hz hx)
  rw [mul_comm (N : ℂ), ← mul_assoc rho, ← mul_assoc (thetaAt c z x) _ (N : ℂ)]
  refine lhs.unique ((HasDerivAt.comp (h₂ := fun t => thetaAt c z (x+per z t)) 0
    (by simpa using deriv_theta hc hz hx) hn).congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually (nearby_low z hx)] with t h
  rw [Function.comp_apply, ← translate, ← thetaAt_div hc hz N hN h, map_nsmul]
  rfl

variable {D L : ℕ} [NeZero D] [NeZero L] {P : Tile D}

lemma V_congr {M : Label D} {M' : Label L} {Q : Tile L}
    (h : spot M P = spot M' Q) : V c P M z = V c Q M' z := by rw [V,V,h]

lemma sum_V {N : ℕ} (e : L = D*N) (hc : c.Coprime 6) (hn : c.Coprime N)
    (hp : c • P ≠ 0) (M : Label L) (hz : 0 < z.im) :
    (∑ W : Tile L with redTile (show D ∣ L from ⟨_,e⟩) W = P, V c W M z) =
      N * V c P (redLabel (show D ∣ L from ⟨_,e⟩) M) z := by
  have : NeZero N := ⟨fun h => NeZero.ne L (by rw [e,h,mul_zero])⟩
  let y := spot (redLabel (show D ∣ L from ⟨_,e⟩) M) P
  let := Fintype.ofFinite {t // N • t = y}
  change _ = N * thetaSlope c z y
  rw [← sum_thetaSlope hc hz N hn (nsmul_spot_ne hp _),finsum_eq_sum_of_fintype]
  refine Finset.sum_bij
    (fun W h => ⟨spot M W, by rw [nsmul_spot e,(Finset.mem_filter.mp h).2]⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => spot_injective M (Subtype.mk.inj h))
    ?_ (fun _ _ => rfl)
  rintro ⟨t,h⟩ _
  have ht : L • t = 0 := by rw [e,mul_smul,h,← map_nsmul,tile_order,map_zero]
  obtain ⟨W,rfl⟩ := (exists_spot M t).mpr ht
  rw [nsmul_spot e] at h
  exact ⟨W,Finset.mem_filter.mpr ⟨Finset.mem_univ _,spot_injective _ h⟩,rfl⟩

end Y.Fleece
end BSD.P6.Esis

end
end OAI.NumberTheory.BirchSwinnertonDyer
