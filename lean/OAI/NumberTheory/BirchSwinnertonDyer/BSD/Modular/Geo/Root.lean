module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Entry
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Meromorphic.FactorizedRational

/-!
# Clean classes to packets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open GF E
open UpperHalfPlane Filter Topology
open scoped LaurentSeries MatrixGroups

variable {p : Nat.Primes} {U : Level} {m : ℕ}

namespace Root

open Function Set Mer

open HahnSeries

private def ord (z : ℍ) (f : Mer) := (expansion z f).order

private lemma orderTop {z} {f : Mer} (h : f ≠ 0) :
    (expansion z f).orderTop = ord z f := by
  have n := (map_ne_zero (expansion z)).mpr h
  rw [ord,orderTop_of_ne_zero n,order_of_ne n]

private lemma add_ord {f g : Mer} (hf : f ≠ 0) (hg : g ≠ 0) (z) :
    ord z (f * g) = ord z f + ord z g := by
  rw [ord,map_mul]
  exact order_mul ((map_ne_zero _).mpr hf) ((map_ne_zero _).mpr hg)

private lemma pow_ord (z) (f : Mer) (n : ℕ) : ord z (f ^ n) = n * ord z f := by
  rw [ord,map_pow,order_pow_mul]
  rfl

private lemma prescribed (d : ℂ → ℤ) (h : d.HasFiniteSupport) :
    ∃ l : Mer, l ≠ 0 ∧ ∀ z, ord z l = d z := by
  let f := ∏ᶠ (u : ℂ), (fun x => x - u) ^ d u
  have e (z : ℍ) := (eventuallyEq_coe_comp_ofComplex z.im_pos).fun_comp f
  let l : Mer := ⟨fun z => f z, fun z =>
    (meromorphicNFAt_congr (e z)).mpr
    (FactorizedRational.meromorphicNFOn_univ d (mem_univ _))⟩
  have o (z : ℍ) : (expansion z l).orderTop = d z := by
    rw [expansion_order]
    exact (meromorphicOrderAt_congr ((e z).filter_mono nhdsWithin_le_nhds)).trans
      (FactorizedRational.meromorphicOrderAt_eq d h)
  have n : l ≠ 0 := by intro h; simpa [h] using o I
  exact ⟨l,n,fun z => WithTop.coe_eq_coe.mp (by rw [←orderTop n,o])⟩

private lemma split (hm : 0 < m) {f : Mer} (n : f ≠ 0) (hf : f.Hol)
    (d : ∀ z, (m : ℤ) ∣ ord z f) (K : Set ℂ) (hc : IsCompact K)
    (hp : ∀ z ∈ K, 0 < z.im) :
    ∃ l g : Mer, f = l ^ m * g ∧ ∀ z : ℍ, ↑z ∈ K → l.Reg z ∧ g z ≠ 0 := by
  have mer : MeromorphicOn (f ∘ ofComplex) K := fun z hz => f.meromorphic ⟨z,hp z hz⟩
  let a := MeromorphicOn.divisor (f ∘ ofComplex) K
  obtain ⟨l,nl,ol⟩ := prescribed (fun z => a z / m)
    ((a.finiteSupport hc).subset (fun z hz => by
      change a z ≠ 0
      change a z / m ≠ 0 at hz
      intro h; simp [h] at hz))
  let g := f / l ^ m
  have ng : g ≠ 0 := div_ne_zero n (pow_ne_zero _ nl)
  have e : f = l ^ m * g := (mul_div_cancel₀ _ (pow_ne_zero _ nl)).symm
  refine ⟨l,g,e,fun z hz => ?_⟩
  have hz' : a z = ord z f := by
    rw [mer.divisor_apply hz,← expansion_order,orderTop n]
    simp
  constructor
  · have h := (reg_iff _ _).mp (hf z)
    rw [orderTop n] at h
    rw [reg_iff,orderTop nl,ol,hz']
    exact WithTop.coe_le_coe.mpr (Int.ediv_nonneg (WithTop.coe_le_coe.mp h) (by omega))
  · have h := congrArg (ord z) e
    rw [add_ord (pow_ne_zero _ nl) ng, pow_ord, ol, hz',
      Int.mul_ediv_cancel' (d z)] at h
    rw [ne_zero_iff,orderTop ng,show ord z g = 0 by omega]
    rfl

/-- Local left inverse for nonzero power. -/
private lemma left (hm : 0 < m) {z : ℂ} (n : z ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L (z ^ m) ∧ ∀ᶠ y in 𝓝 z, L (y ^ m) = y := by
  have d : deriv (fun y => y ^ m) z ≠ 0 := by rw [(hasDerivAt_pow _ _).deriv]; exact mul_ne_zero (by exact_mod_cast hm.ne') (pow_ne_zero _ n)
  have h : AnalyticAt ℂ (fun y => y ^ m) z := analyticAt_id.pow _
  exact ⟨_, h.analyticAt_localInverse d, h.hasStrictDerivAt.eventually_left_inverse d⟩

private lemma nozero_root (hm : 0 < m) {S : Set ℂ} (ho : IsOpen S)
    (hc : Convex ℝ S) (hne : S.Nonempty) {f : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ f S) (n : ∀ z ∈ S, f z ≠ 0) :
    ∃ r, AnalyticOnNhd ℂ r S ∧ ∀ z, (r z : ℂ)^m = f z := by
  have := hc.contractibleSpace hne
  obtain ⟨r,c,e⟩ := Complex.exists_continuousOn_pow_eq
    (show SimplyConnectedSpace S by infer_instance) ho ha.continuousOn
    (by rintro ⟨z,hz,h⟩; exact n z hz h) hm.ne'
  refine ⟨r,fun z hz => ?_,e⟩
  obtain ⟨L,hL,l⟩ := left hm (show r z ≠ 0 by
    intro h; exact n z hz (by rw [← e,h,zero_pow hm.ne']))
  rw [e] at hL
  exact (hL.comp (ha z hz)).congr
    (((c.continuousAt (ho.mem_nhds hz)).eventually l).mono fun w hw => by
      change L (r w ^ m) = r w at hw
      rw [e] at hw; exact hw)

private structure Branch (f : ℂ → ℂ) (m : ℕ) (a b : ℂ) (S : Set ℂ) (r : ℂ → ℂ) :
    Prop where
  op : IsOpen S
  cv : Convex ℝ S
  contains : a ∈ S
  an : AnalyticOnNhd ℂ r S
  pin : r a = b
  root (z) : z ∈ S → r z ^ m = f z

private lemma Branch.agree (hm : 0 < m) {f a b S T r s}
    (h : Branch f m a b S r) (k : Branch f m a b T s) (nb : b ≠ 0) :
    EqOn r s (S ∩ T) := by
  have ha : a ∈ S ∩ T := ⟨h.contains,k.contains⟩
  refine (h.an.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (k.an.mono inter_subset_right) (h.cv.inter k.cv).isPreconnected ha ?_
  obtain ⟨L,-,l⟩ := left hm nb
  have t := (h.an _ h.contains).continuousAt.tendsto
  have u := (k.an _ k.contains).continuousAt.tendsto
  rw [h.pin] at t; rw [k.pin] at u
  filter_upwards [(h.op.inter k.op).mem_nhds ha,t.eventually l,u.eventually l]
    with z hz e e'
  rw [← e,← e',h.root z hz.1,k.root z hz.2]

private lemma pin (hm : 0 < m) {f a b S r}
    (ho : IsOpen S) (hc : Convex ℝ S) (ha : a ∈ S) (nb : b ≠ 0) (hb : b ^ m = f a)
    (an : AnalyticOnNhd ℂ r S) (p : ∀ z ∈ S, r z ^ m = f z) :
    ∃ s, Branch f m a b S s := by
  have n := pow_ne_zero m nb
  rw [hb, ← p a ha] at n
  have u : r a ≠ 0 := fun h => n (by rw [h,zero_pow hm.ne'])
  refine ⟨fun z => b / r a * r z, ho,hc,ha,fun z hz => analyticAt_const.mul (an z hz),
    div_mul_cancel₀ _ u, fun z hz => ?_⟩
  rw [mul_pow,div_pow,hb, ← p a ha,div_self n,one_mul,p z hz]

variable {f : Mer}

private lemma branch_through (hm : 0 < m) (n : f ≠ 0) (hf : f.Hol)
    (d : ∀ z, (m : ℤ) ∣ ord z f)
    {a : ℍ} {b : ℂ} (hb : b ^ m = f a) (nb : b ≠ 0) (z : ℍ) :
    ∃ S r, ↑z ∈ S ∧ Branch (f ∘ ofComplex) m a b S r := by
  obtain ⟨R,hR⟩ := exists_gt (max ‖(a : ℂ)‖ ‖(z : ℂ)‖)
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min a.im_pos z.im_pos)
  let K := Metric.closedBall (0 : ℂ) R ∩ {x | t ≤ x.im}
  let S := Metric.ball (0 : ℂ) R ∩ {x | t < x.im}
  have ho : IsOpen S :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hc : Convex ℝ S := (convex_ball ..).inter (convex_halfSpace_im_gt _)
  have hp : ∀ y ∈ K, 0 < y.im := fun y hy => lt_of_lt_of_le ht hy.2
  have sub : S ⊆ K := by intro y hy; exact ⟨Metric.ball_subset_closedBall hy.1,(show t < y.im from hy.2).le⟩
  obtain ⟨l,g,e,w⟩ := split hm n hf d K
    ((isCompact_closedBall ..).inter_right (isClosed_le continuous_const Complex.continuous_im))
    hp
  have ha : ↑a ∈ S :=
    ⟨by simpa using (max_lt_iff.mp hR).1,(lt_min_iff.mp ht').1⟩
  have hz : ↑z ∈ S :=
    ⟨by simpa using (max_lt_iff.mp hR).2,(lt_min_iff.mp ht').2⟩
  have an : AnalyticOnNhd ℂ (g ∘ ofComplex) S :=
    fun y h => Reg.of_ne (w ⟨y,hp y (sub h)⟩ (sub h)).2
  have al : AnalyticOnNhd ℂ (l ∘ ofComplex) S :=
    fun y h => (w ⟨y,hp y (sub h)⟩ (sub h)).1
  obtain ⟨r,ar,p⟩ := nozero_root hm ho hc ⟨_,ha⟩ an (fun y h => by
    rw [comp_apply,ofComplex_apply_of_im_pos (hp y (sub h))]
    exact (w _ (sub h)).2)
  suffices ∃ s, Branch (f ∘ ofComplex) m a b S s from ⟨_,_,hz,this.choose_spec⟩
  refine pin hm ho hc ha nb (by simpa) (al.mul ar) (fun y h => ?_)
  rw [mul_pow,p,e,comp_apply,comp_apply,comp_apply,
    ofComplex_apply_of_im_pos (hp y (sub h))]
  obtain ⟨h₁,h₂⟩ := w ⟨y,hp y (sub h)⟩ (sub h)
  exact ((h₁.spec.pow m).mul (Reg.of_ne h₂).spec).eq.symm

private lemma holomorphic (hm : 0 < m) (n : f ≠ 0) (hf : f.Hol)
    (d : ∀ z, (m : ℤ) ∣ ord z f) :
    ∃ g : Mer, g ^ m = f := by
  obtain ⟨a,ha⟩ : ∃ a, f a ≠ 0 := by
    by_contra! h; exact n (Mer.ext (by simp [h]))
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (f a) hm
  have nb : b ≠ 0 := by intro h; exact ha (by rw [← hb,h,zero_pow hm.ne'])
  choose S r e t using branch_through hm n hf d hb nb
  let g (z : ℍ) := r z z
  have hg (z : ℍ) : AnalyticAt ℂ (g ∘ ofComplex) (z : ℂ) := by
    apply ((t z).an _ (e z)).congr
    filter_upwards [(t z).op.mem_nhds (e z), eventuallyEq_coe_comp_ofComplex z.im_pos]
      with y hy ey
    change (ofComplex y : ℂ) = y at ey
    unfold g
    exact (congrArg (r z) ey.symm).trans
      (Branch.agree hm (t z) (t (ofComplex y)) nb ⟨by rwa [ey],e _⟩)
  refine ⟨ofHol _ hg, Mer.ext (fun z => ?_)⟩
  rw [(hol_ofHol _ hg z).pow_apply]
  exact ((t z).root _ (e z)).trans (by simp)

private lemma modular (hm : 0 < m) {f : F} (n : f.mer ≠ 0)
    (d : ∀ z, (m : ℤ) ∣ ord z f.mer) :
    ∃ g : Mer, g ^ m = f.mer := by
  obtain ⟨r,nr,h⟩ := F.clear f
  let c := F.mer (Polynomial.aeval F.j r)
  have nc : c ≠ 0 :=
    (map_ne_zero F.mer).mpr (fun e => F.transcendental_j ⟨r,nr,e⟩)
  have nm := pow_ne_zero m nc
  have hc : (c ^ m * f.mer).Hol := by
    rw [show c ^ m = c ^ (m-1) * c by rw [←pow_succ, Nat.sub_add_cancel hm],
        mul_assoc]
    have e : (c * f.mer).Hol := by rw [show c = F.mer _ from rfl,← map_mul]; exact h
    exact fun z => ((F.hol_aeval r z).pow (m-1)).mul (e z)
  obtain ⟨g,hg⟩ := holomorphic hm (mul_ne_zero nm n) hc (fun z => by
    rw [add_ord nm n,pow_ord]
    exact dvd_add (dvd_mul_right ..) (d z))
  exact ⟨g/c, by rw [div_pow,hg,mul_div_cancel_left₀ _ nm]⟩

end Root

open OnePoint
namespace Lift

variable {y : Kummer m U} {f : E U}

private lemma has_sheet (hy : y.Clean ℂ) (r : y.Rep f) (hm : 0 < m) (t : G) :
    ∃ g : Mer, g ^ m = readAt t f :=
  Root.modular hm (r.isUnit.map (readAt t)).ne_zero (fun z =>
    hy.order r ((Mer.expansion z).comp (readAt t)))

private lemma inv_fix (r : GQ) {x} (h : Mer.slash r x = x) :
    Mer.slash r⁻¹ x = x :=
  calc
    _ = Mer.slash r⁻¹ (Mer.slash r x) := by rw [h]
    _ = x := by rw [←Mer.slash_mul,mul_inv_cancel,Mer.slash_one]

private lemma fix_upper (hy : y.Clean ℂ) (r : y.Rep f) (hm : 0 < m)
    {k : Khat} {g : Mer} (hg : g ^ m = readAt (includeG k) f)
    (i : ℤ)
    (h : ∀ l : E U, Mer.slash (GQ.upper i) (readAt (includeG k) l) =
      readAt (includeG k) l) :
    Mer.slash (GQ.upper i) g = g := by
  have H {n : ℕ} (hn : 0 < n)
      (e : ∀ l : E U, Mer.slash (GQ.upper n) (readAt (includeG k) l) = readAt (includeG k) l) :
      Mer.slash (GQ.upper n) g = g :=
    (hy.root hm r hg ⟨hn,e⟩).choose_spec.period
  cases i with
  | ofNat i =>
    simp only [Int.ofNat_eq_natCast,Int.cast_natCast] at h ⊢
    rcases Nat.eq_zero_or_pos i with rfl|p
    · simp [Mer.slash_one]
    exact H p h
  | negSucc i =>
    have e : GQ.upper (Int.negSucc i) = (GQ.upper (i+1 : ℕ))⁻¹ := by
      simp [Int.negSucc_eq]
    rw [e] at *
    exact inv_fix _ (H (Nat.succ_pos _) (fun l => by simpa using inv_fix _ (h l)))

private lemma upper_form (γ : SL(2,ℤ)) (h : GQ.int γ • (∞ : OnePoint ℚ) = ∞) :
    ∃ (a : ℚˣ) (i : ℤ), GQ.int γ = GQ.scalar a * GQ.upper i := by
  have d := γ.property
  rw [GQ.smul_infty_eq,GQ.int_apply,Int.cast_eq_zero] at h
  rw [Matrix.det_fin_two,h,mul_zero,sub_zero] at d
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp d with ⟨ha,hb⟩|⟨ha,hb⟩
  · refine ⟨1, γ 0 1, GQ.ext ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ha,hb,h]
  · refine ⟨-1, -γ 0 1, GQ.ext ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [GQ.mul_apply,ha,hb,h]

private lemma fixed (hy : y.Clean ℂ) (r : y.Rep f) (hm : 0 < m)
    {k : Khat} {g : Mer} (hg : g ^ m = readAt (includeG k) f)
    (γ : SL(2,ℤ)) (e : GQ.int γ • (∞ : OnePoint ℚ) = ∞)
    (h : ∀ l : E U, Mer.slash (GQ.int γ) (readAt (includeG k) l) =
      readAt (includeG k) l) :
    Mer.slash (GQ.int γ) g = g := by
  obtain ⟨a,i,eq⟩ := upper_form γ e
  simp only [eq,Mer.slash_mul,Mer.slash_scalar] at h ⊢
  exact fix_upper hy r hm hg i h

private structure Arrow (U : Level) (γ : SL(2,ℤ)) (k : Khat) (a : OnePoint ℚ)
    (l : Khat) (b : OnePoint ℚ) : Prop where
  cusp : GQ.int γ • a = b
  transport (x : E U) :
    Mer.slash (GQ.int γ)⁻¹ (readAt (includeG k) x) = readAt (includeG l) x

variable {γ δ : SL(2,ℤ)} {k l t : Khat} {a b c : OnePoint ℚ}

private lemma arrow (U γ k a) :
    Arrow U γ k a (Khat.int γ * k) (GQ.int γ • a) :=
  ⟨rfl, fun _ => by rw [map_mul, ← rat_int, readAt_rat]⟩

private lemma Arrow.trans (h : Arrow U γ k a l b) (h' : Arrow U δ l b t c) :
    Arrow U (δ * γ) k a t c :=
  ⟨by rw [map_mul,mul_smul,h.cusp,h'.cusp],
    fun x => by rw [map_mul,mul_inv_rev,Mer.slash_mul,h.transport,h'.transport]⟩

private lemma Arrow.symm (h : Arrow U γ k a l b) : Arrow U γ⁻¹ l b k a :=
  ⟨by rw [map_inv, ← h.cusp,inv_smul_smul],
    fun x => by rw [map_inv,inv_inv,← h.transport, ← Mer.slash_mul,
      inv_mul_cancel,Mer.slash_one]⟩

private def base (U : Level) (l : Khat) (b : OnePoint ℚ) : Khat := Classical.epsilon fun k => ∃ γ, Arrow U γ k ∞ l b

private lemma Arrow.base_eq (h : Arrow U γ k a l b) : base U k a = base U l b := by
  unfold base
  congr 1
  funext t
  exact propext ⟨fun ⟨_,e⟩ => ⟨_,e.trans h⟩, fun ⟨_,e⟩ => ⟨_,e.trans h.symm⟩⟩

private lemma lift (U l b) : ∃ γ, Arrow U γ (base U l b) ∞ l b := by
  apply Classical.epsilon_spec (p := fun k => ∃ γ, Arrow U γ k ∞ l b)
  obtain ⟨γ,rfl⟩ := GQ.exists_int b
  refine ⟨(Khat.int γ)⁻¹ * l,γ,?_⟩
  simpa using arrow U γ ((Khat.int γ)⁻¹ * l) ∞

private lemma agree (hy : y.Clean ℂ) (r : y.Rep f) (hm : 0 < m)
    {g : Mer} (hg : g ^ m = readAt (includeG k) f)
    (h : Arrow U γ k ∞ l b) (h' : Arrow U δ k ∞ l b) :
    Mer.slash (GQ.int γ)⁻¹ g = Mer.slash (GQ.int δ)⁻¹ g := by
  have s := h'.trans h.symm
  have e := fixed hy r hm hg _ s.cusp (fun x => by
    simpa using s.symm.transport x)
  apply (Mer.slash (GQ.int δ)).injective
  rw [← Mer.slash_mul,← Mer.slash_mul,inv_mul_cancel,Mer.slash_one,
    ← map_inv, ← map_mul]
  exact e

end Lift

open Lift

lemma links_of_clean (hm : Power p m) {y : Kummer m U} (hy : y.Clean ℂ) :
    ∃ x : Raw (PMod p), Links x y := by
  obtain ⟨f,r⟩ := y.rep_exists
  choose g hg using has_sheet hy r hm.pos
  choose δ hδ using lift U
  let w k a := Mer.slash (GQ.int (δ k a))⁻¹ (g (includeG (base U k a)))
  have e {k l a b γ} (h : Arrow U γ k a l b) : w l b = Mer.slash (GQ.int γ)⁻¹ (w k a) := by
    unfold w
    rw [← Mer.slash_mul,← mul_inv_rev, ← map_mul, ←h.base_eq]
    exact agree hy r hm.pos (hg _) (by rw [h.base_eq]; exact hδ l b) ((hδ k a).trans h)
  obtain ⟨x,v,s,-⟩ := stem_compact hm r.isUnit w
    (fun γ k a => e (arrow U γ k a))
    (fun k u hu a => by
      have h : Arrow U 1 k a (k * u) a :=
        ⟨by simp,fun _ => by
          rw [map_one,inv_one,Mer.slash_one,map_mul,readAt_fixed _ _ (show includeG u ∈ _ from hu)]⟩
      simpa [Mer.slash_one] using e h)
    (fun k a => by unfold w; rw [←map_pow,hg,(hδ k a).transport])
  exact ⟨x,f,r,v,s⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
