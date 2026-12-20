module

public import OAI.NumberTheory.BSD.C07.Haar.Pin
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
set_option autoImplicit false
open Filter Topology Set
open scoped Quaternion

namespace OAI.NumberTheory.BSD

namespace UQuat

public theorem eq_one_of_one_le_re {g : UQuat} (h : 1 ≤ (g : ℍ).re) : g = 1 := by
  apply UQuat.ext
  rw [coe_one]
  have := g.coords_sq
  ext <;> simp <;> cash

private theorem re_mul_torus {x : UQuat} (y : UQuat) (hx : x ∈ torus) :
    ((x * y : UQuat) : ℍ).re =
      (x : ℍ).re * (y : ℍ).re - (x : ℍ).imI * (y : ℍ).imI := by
  obtain ⟨h₁,h₂⟩ := mem_torus_iff.mp hx
  simp [h₁,h₂]

private theorem aux_rotation {a b c d : ℝ} (ha : a^2+b^2=1) (hc : c^2+d^2=1)
    (hne : a < 1) (h₁ : a*c-b*d ≤ c) (h₂ : a*c - -b*d ≤ c) :
    a ≤ c := by
  have : (b*d)^2 ≤ ((1-a)*c)^2 := by cash
  cash

/-- For a closed subgroup containing a small nonidentity element of the torus,
approximate torus elements to accuracy controlled by that element. -/
private theorem approx_of_rotation {G : PhaseGroup} {x : UQuat} (hx : x ∈ torus)
    (hxG : x ∈ G) (hne : x ≠ 1) {w : UQuat} (hw : w ∈ torus) :
    ∃ z ∈ G, (x : ℍ).re ≤ ((z * w⁻¹ : UQuat) : ℍ).re := by
  have hc : IsCompact ((torus : Set UQuat) ∩ G) :=
    (torus.isClosed'.inter G.isClosed').isCompact
  have hf : Continuous (fun z : UQuat => ((z*w⁻¹ : UQuat) : ℍ).re) :=
    Quaternion.continuous_re.comp (by fun_prop)
  obtain ⟨z, ⟨zt, zg⟩, hz⟩ := hc.exists_isMaxOn ⟨x, hx, hxG⟩ hf.continuousOn
  refine ⟨z, zg, aux_rotation (torus_sq x hx) (torus_sq _ (torus.mul_mem zt
    (torus.inv_mem hw))) (lt_of_not_ge (hne ∘ eq_one_of_one_le_re)) ?_ ?_⟩
  · rw [← re_mul_torus _ hx, ← mul_assoc]
    exact hz (show x*z ∈ _ from ⟨torus.mul_mem hx zt, G.mul_mem hxG zg⟩)
  · have e : ((x⁻¹ : UQuat) : ℍ).imI = -(x : ℍ).imI := by simp [inv_eq_star]
    rw [← e, ← re_inv x, ← re_mul_torus _ (torus.inv_mem hx), ← mul_assoc]
    exact hz (show x⁻¹*z ∈ _ from ⟨torus.mul_mem (torus.inv_mem hx) zt,
      G.mul_mem (G.inv_mem hxG) zg⟩)

private theorem closed_exists {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [CompactSpace X] [CompactSpace Y]
    {P : X → Y → Prop} (h : IsClosed {p : X × Y | P p.1 p.2}) :
    IsClosed {x | ∃ y, P x y} := by
  convert (h.isCompact.image continuous_fst).isClosed using 1
  ext; simp

private def rotate (G : PhaseGroup) (q : UQuat) : PhaseGroup where
  toSubgroup := G.toSubgroup.comap (MulAut.conj q).symm.toMonoidHom
  isClosed' := by
    apply G.isClosed'.preimage
    change Continuous fun x => q⁻¹ * x * q
    fun_prop

private theorem mem_rotate {G : PhaseGroup} {q y : UQuat} :
    y ∈ rotate G q ↔ q⁻¹ * y * q ∈ G := Iff.rfl

private theorem closed_approx (G : PhaseGroup) :
    IsClosed {x : G | ∃ q : UQuat, ∀ w ∈ torus, ∃ z ∈ rotate G q,
      (x : ℍ).re ≤ ((z * w⁻¹ : UQuat) : ℍ).re} := by
  apply closed_exists
  simp_rw [mem_rotate, ofPred_forall]
  refine isClosed_iInter fun w => isClosed_iInter fun _ => ?_
  apply closed_exists
  exact (G.isClosed'.preimage (by fun_prop)).inter (isClosed_le
    (Quaternion.continuous_re.comp (by fun_prop)) (Quaternion.continuous_re.comp (by fun_prop)))

private theorem one_mem_of_punctured {G : PhaseGroup} [Infinite G] {s : Set G}
    (hs : IsClosed s) (h : ∀ x : G, x ≠ 1 → x ∈ s) : (1 : G) ∈ s := by
  by_contra h₁
  have e : sᶜ = {1} := subset_antisymm (fun x hx => not_ne_iff.mp (mt (h x) hx))
    (singleton_subset_iff.mpr h₁)
  have : DiscreteTopology G :=
    discreteTopology_of_isOpen_singleton_one (e ▸ hs.isOpen_compl)
  exact Infinite.not_finite (finite_of_compact_of_discrete (X := G))

public theorem torus_le_rotate (G : PhaseGroup) [Infinite G] :
    ∃ q : UQuat, ∀ w ∈ torus, q⁻¹ * w * q ∈ G := by
  refine (one_mem_of_punctured (closed_approx G) ?_).elim (fun q h => ?_)
  swap
  · refine ⟨q, fun w hw => ?_⟩
    obtain ⟨z,hz,h'⟩ := h w hw
    have e : z = w := mul_inv_eq_one.mp (eq_one_of_one_le_re h')
    exact mem_rotate.mp (e ▸ hz)
  · intro x hx
    obtain ⟨q, h⟩ := exists_conj_torus x
    refine ⟨q, fun w hw => ?_⟩
    rw [← re_conj q x]
    refine approx_of_rotation h (mem_rotate.mpr ?_) ?_ hw
    · simp [mul_assoc, x.property]
    · intro he
      apply hx
      exact Subtype.ext ((MulAut.conj q).injective (he.trans (map_one _).symm))

public theorem prepare (s : Set UQuat) :
    ∃ (q : UQuat) (G : PhaseGroup),
      (Finite G ∨ torus ≤ G) ∧
      (∀ x ∈ s, q*x*q⁻¹ ∈ G) ∧
      (∀ H : ClosedSubgroup G, (∀ x ∈ s, ∃ g : G, (g : UQuat) = q*x*q⁻¹ ∧ g ∈ H) →
        ∀ g : G, g ∈ H) := by
  let G₀ : PhaseGroup := ⟨_, (Subgroup.closure s).isClosed_topologicalClosure⟩
  obtain ⟨q, h⟩ : ∃ q : UQuat, Finite (rotate G₀ q) ∨ torus ≤ rotate G₀ q := by
    rcases finite_or_infinite G₀ with h | h
    · refine ⟨1, .inl ?_⟩
      have e : rotate G₀ 1 = G₀ := SetLike.ext fun _ => by simp [mem_rotate]
      rw [e]
      exact h
    · obtain ⟨q,hq⟩ := torus_le_rotate G₀
      exact ⟨q, .inr fun w hw => mem_rotate.mpr (hq w hw)⟩
  let G := rotate G₀ q
  refine ⟨q, G, h, fun x hx => mem_rotate.mpr ?_, ?_⟩
  · rw [show q⁻¹ * (q*x*q⁻¹) * q = x by simp [mul_assoc]]
    exact (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx))
  intro H hs g
  let H' : PhaseGroup :=
    { toSubgroup := H.toSubgroup.map G.toSubgroup.subtype
      isClosed' := (H.isClosed'.isCompact.image continuous_subtype_val).isClosed }
  have sub : G₀.toSubgroup ≤ (rotate H' q⁻¹).toSubgroup := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr ?_)
      (rotate H' q⁻¹).isClosed'
    intro x hx
    obtain ⟨y, he, hy⟩ := hs x hx
    exact mem_rotate.mpr ⟨y, hy, by rw [inv_inv, ← he]; rfl⟩
  have hh := mem_rotate.mp (sub (mem_rotate.mp g.property))
  rw [inv_inv, show q * (q⁻¹ * g * q) * q⁻¹ = (g : UQuat) by simp [mul_assoc]] at hh
  obtain ⟨y, hy, e⟩ := hh
  exact (Subtype.ext e : y = g) ▸ hy

private theorem aux_max {a b : ℝ}
    (h : ∀ c d : ℝ, c^2+d^2=1 → c*a-d*b ≤ a) : b = 0 := by
  by_contra hb
  let r := Real.sqrt (a^2+b^2)
  have hr : 0 < r := by cash
  have := h (a/r) (-b/r) (by field_simp; cash)
  field_simp at this
  cash over ℝ

private theorem im_zero_of_re_max (r : UQuat)
    (h : ∀ t ∈ torus, ((t * r : UQuat) : ℍ).re ≤ (r : ℍ).re) :
    (r : ℍ).imI = 0 := by
  refine aux_max (a := (r : ℍ).re) fun c d hcd => ?_
  obtain ⟨t,ht,rfl,rfl⟩ := exists_torus _ _ hcd
  rw [← re_mul_torus _ ht]
  exact h t ht

private theorem perp_of_re_max {G : PhaseGroup} (hle : torus ≤ G) (r : UQuat)
    (h : ∀ g ∈ G, ((g * r : UQuat) : ℍ).re ≤ (r : ℍ).re)
    (g : UQuat) (hg : g ∈ G) :
    (((g * qbU 1 * g⁻¹ * r : UQuat)) : ℍ).re = 0 := by
  let r' := g⁻¹ * r * g
  have e (t : UQuat) : ((g * t * g⁻¹ * r : UQuat) : ℍ).re =
      ((t * r' : UQuat) : ℍ).re := by
    rw [← re_conj g (t*r')]
    simp [r', mul_assoc]
  have hi : (r' : ℍ).imI = 0 := by
    refine im_zero_of_re_max r' fun t ht => ?_
    rw [← e, show (r' : ℍ).re = (r : ℍ).re by simpa [r'] using re_conj g⁻¹ r]
    exact h _ (G.mul_mem (G.mul_mem hg (hle ht)) (G.inv_mem hg))
  rw [e, re_mul_torus _ qb_one_mem_torus, hi, coe_qbU, qb_one]
  simp

private theorem exists_quarter_turn (p : UQuat) :
    ∃ t ∈ torus,
      (((t*p*t⁻¹ : UQuat)) : ℍ).imJ = -(p : ℍ).imK ∧
      (((t*p*t⁻¹ : UQuat)) : ℍ).imK = (p : ℍ).imJ := by
  obtain ⟨t,ht,h₁,h₂⟩ := exists_torus (Real.sqrt (1/2)) (Real.sqrt (1/2)) (by cash)
  obtain ⟨h₃,h₄⟩ := mem_torus_iff.mp ht
  refine ⟨t,ht, ?_⟩
  simp [inv_eq_star, h₁,h₂,h₃,h₄]
  constructor <;> field_simp <;> ring_nf <;> rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem aux_perp {a b c d : ℝ} (hab : a^2+b^2 > 0)
    (h₁ : - (c*a) - d*b = 0) (h₂ : d*a-c*b=0) :
    c = 0 ∧ d = 0 := by
  have : (c^2+d^2)*(a^2+b^2)=0 := by
    linear_combination (- (c*a) - d*b) * h₁ + (d*a-c*b) * h₂
  constructor <;> cash

private theorem torus_of_perp (p r : UQuat) (hp : (p : ℍ).re = 0)
    (hr : (r : ℍ).imI = 0) (hne : (r : ℍ).imJ ^ 2 + (r : ℍ).imK ^ 2 > 0)
    (h : ∀ t ∈ torus, ((t * p * t⁻¹ * r : UQuat) : ℍ).re = 0) :
    p ∈ torus := by
  obtain ⟨t,ht,hj,hk⟩ := exists_quarter_turn p
  refine mem_torus_iff.mpr (aux_perp hne ?_ ?_)
  · have := h 1 torus.one_mem
    simpa [hp, hr] using this
  · have := h t ht
    rw [coe_mul, Quaternion.re_mul, re_conj, hp, hr, hj, hk] at this
    simpa using this

public theorem mem_pin_of_conj_mem_torus {g : UQuat} (h : g * qbU 1 * g⁻¹ ∈ torus) :
    g ∈ pin := by
  rw [mem_pin, ← mul_inv_eq_iff_eq_mul, ← mul_inv_eq_iff_eq_mul]
  have he : ((g * qbU 1 * g⁻¹ : UQuat) : ℍ).re = 0 := by
    rw [re_conj, coe_qbU, qb_one]
  generalize (g * qbU 1 * g⁻¹ : UQuat) = p at *
  have := torus_sq p h
  obtain ⟨hj,hk⟩ := mem_torus_iff.mp h
  rcases le_total 0 (p : ℍ).imI with hi | hi
  · left; apply UQuat.ext; ext <;> simp [coe_qbU, qb_one] <;> cash
  · right; apply UQuat.ext; ext <;> simp [coe_qbU, qb_one] <;> cash

private theorem pin_of_re_max {G : PhaseGroup} (hle : torus ≤ G) (r : UQuat)
    (h : ∀ g ∈ G, ((g * r : UQuat) : ℍ).re ≤ (r : ℍ).re) (hne : r ≠ 1) :
    G ≤ pin := by
  have hi := im_zero_of_re_max r (fun _ ht => h _ (hle ht))
  have hne' : (r : ℍ).imJ ^ 2 + (r : ℍ).imK ^ 2 > 0 := by
    by_contra hn
    apply hne
    have := h (-1) (hle neg_one_mem_torus)
    simp at this
    exact eq_one_of_one_le_re (by cash [r.coords_sq])
  intro g hg
  refine mem_pin_of_conj_mem_torus (torus_of_perp _ r ?_ hi hne' ?_)
  · rw [re_conj, coe_qbU, qb_one]
  · intro t ht
    have := perp_of_re_max hle r h (t * g) (G.mul_mem (hle ht) hg)
    simpa only [mul_inv_rev, mul_assoc] using this

public theorem standard_of_torus_lt {G : PhaseGroup} (hlt : torus < G) :
    G.Standard := by
  by_cases hp : G ≤ pin
  · right
    have hj : qbU 2 ∈ G := by
      have : ¬ ∀ g ∈ G, g ∈ torus := fun h => hlt.not_ge (fun x hx => h x hx)
      push Not at this
      obtain ⟨g,hg,hg'⟩ := this
      obtain ⟨t,ht,rfl⟩ := (mem_pin_iff.mp (hp hg)).resolve_left hg'
      simpa using! G.mul_mem (G.inv_mem (hlt.le ht)) hg
    refine le_antisymm hp (fun x hx => ?_)
    rcases mem_pin_iff.mp hx with h | ⟨t,ht,rfl⟩
    · exact hlt.le h
    · exact G.mul_mem (hlt.le ht) hj
  left
  refine top_unique (fun w _ => ?_)
  have hf : Continuous (fun z : UQuat => ((z*w⁻¹ : UQuat) : ℍ).re) :=
    Quaternion.continuous_re.comp (by fun_prop)
  obtain ⟨z, hz, hm⟩ := G.isClosed'.isCompact.exists_isMaxOn ⟨1,G.one_mem⟩ hf.continuousOn
  have e : z * w⁻¹ = 1 := by
    by_contra hne
    refine hp (pin_of_re_max hlt.le _ (fun g hg => ?_) hne)
    rw [← mul_assoc]
    exact hm (G.mul_mem hg hz)
  exact mul_inv_eq_one.mp e ▸ hz

public theorem pow_four_commutator {G : PhaseGroup} (h : G.Standard) (g : G) :
    ∃ a b : G, g ^ 4 = a * b * a⁻¹ * b⁻¹ := by
  obtain ⟨q,hq⟩ : ∃ q : G, (q : UQuat) * (g : UQuat)^2 * (q : UQuat)⁻¹ ∈ torus := by
    rcases h with rfl | rfl
    · obtain ⟨q,hq⟩ := exists_conj_torus ((g : UQuat)^2)
      exact ⟨⟨q, trivial⟩, hq⟩
    · refine ⟨1, ?_⟩
      change 1 * (g : UQuat)^2 * 1⁻¹ ∈ torus
      rw [one_mul, inv_one, mul_one]
      exact sq_mem_torus_of_mem_pin g.property
  let c := MulAut.conj q
  let x := c (g^2)
  let j : G := ⟨_,h.qb_mem 2⟩
  have hh : j * x⁻¹ = x * j := by
    apply Subtype.ext
    have := qb_two_mul_of_mem_torus (torus.inv_mem hq)
    rw [inv_inv] at this
    exact this
  refine ⟨g^2, c.symm j, c.injective ?_⟩
  rw [show g ^ 4 = g ^ 2 * g ^ 2 by rw [← pow_add]]
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
  change x * x = x * j * x⁻¹ * j⁻¹
  rw [mul_assoc x, hh, ← mul_assoc, mul_inv_cancel_right]

end UQuat

namespace Z
variable {G : PhaseGroup}

public theorem dense_angle_closure (S : Set (Z G))
    (h : ∀ H : ClosedSubgroup G, (∀ z ∈ S, z.g ∈ H) → ∀ a : G, a ∈ H) :
    Dense (g '' (Submonoid.closure S : Set (Z G))) := by
  let A := Submonoid.closure (g '' S)
  have hd : Dense (A : Set G) := by
    apply dense_submonoidClosure_iff_subgroupClosure.mpr
    let H : ClosedSubgroup G := ⟨_, (Subgroup.closure (g '' S)).isClosed_topologicalClosure⟩
    exact h H fun z hz => (Subgroup.closure _).le_topologicalClosure
      (Subgroup.subset_closure (mem_image_of_mem g hz))
  apply hd.mono
  let f : Z G →* G := ⟨⟨g, rfl⟩, fun _ _ => rfl⟩
  change A ≤ (Submonoid.closure S).map f
  exact Submonoid.closure_le.mpr (image_mono Submonoid.subset_closure)

private theorem inv_mem_zero (W : Submonoid (Z G)) (hc : IsClosed (W : Set (Z G)))
    (w : Z G) (hw : w ∈ W) (ht : w.t = 0) : w⁻¹ ∈ W := by
  have h : w.g⁻¹ ∈ closure (range (w.g ^ · : ℕ → G)) := by
    rw [← closure_range_zpow_eq_pow]
    exact subset_closure ⟨-1, zpow_neg_one _⟩
  rw [show w⁻¹ = mk 0 w.g⁻¹ by ext1 <;> simp [ht]]
  refine closure_minimal ?_ (hc.preimage (f := mk 0) (by fun_prop)) h
  rintro _ ⟨n,rfl⟩
  change mk 0 (w.g ^ n) ∈ W
  rw [show mk 0 (w.g ^ n) = w ^ n by ext1 <;> simp [ht]]
  exact W.pow_mem hw n

private theorem all_mem (hG : G.Standard) (W : Submonoid (Z G)) (hc : IsClosed (W : Set (Z G)))
    (ht : ∀ x : ℝ, ∃ w ∈ W, w.t = x)
    (ha : Dense (g '' (W : Set (Z G)))) (z : Z G) :
    z ∈ W := by
  have hi {w} (hw : w ∈ W) : w⁻¹ ∈ W := by
    obtain ⟨v,hv,hv'⟩ := ht (-w.t)
    have := inv_mem_zero W hc _ (W.mul_mem hw hv) (by simp [hv'])
    rw [show w⁻¹ = v * (w*v)⁻¹ by simp]
    exact W.mul_mem hv this
  have hcmm (a b : G) : mk 0 (a * b * a⁻¹ * b⁻¹) ∈ W := by
    let f (p : G × G) := mk 0 (p.1 * p.2 * (p.1)⁻¹ * (p.2)⁻¹)
    change (a,b) ∈ f ⁻¹' (W : Set (Z G))
    refine closure_minimal ?_ (hc.preimage (f := f) (by unfold f; fun_prop)) (ha.prod ha (a,b))
    rintro ⟨_,_⟩ ⟨⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩
    have he : mk 0 (u.g * v.g * u.g⁻¹ * v.g⁻¹) = u * v * u⁻¹ * v⁻¹ := by
      ext1 <;> simp
    change mk 0 (u.g * v.g * u.g⁻¹ * v.g⁻¹) ∈ W
    rw [he]
    exact W.mul_mem (W.mul_mem (W.mul_mem hu hv) (hi hu)) (hi hv)
  have he (x : ℝ) : e x ∈ W := by
    obtain ⟨w,hw,ht⟩ := ht (x/4)
    obtain ⟨a,b,hab⟩ := UQuat.pow_four_commutator hG w.g
    rw [show e x = w ^ 4 * (mk 0 (w.g ^ 4))⁻¹ by ext1 <;> simp [ht]; ring, hab]
    exact W.mul_mem (W.pow_mem hw _) (hi (hcmm a b))
  change z.g ∈ (mk z.t) ⁻¹' (W : Set (Z G))
  refine closure_minimal ?_ (hc.preimage (f := mk z.t) (by fun_prop)) (ha z.g)
  rintro _ ⟨w,hw,rfl⟩
  change mk z.t w.g ∈ W
  rw [show mk z.t w.g = e (z.t - w.t) * w by ext1 <;> simp]
  exact W.mul_mem (he _) hw

public theorem dense_words (hG : G.Standard) (S : Set (Z G))
    (ht : ∀ x : ℝ, ∃ s ∈ S, s.t = x)
    (ha : Dense (g '' (Submonoid.closure S : Set (Z G)))) :
    Dense (Submonoid.closure S : Set (Z G)) := by
  let W := Submonoid.closure S
  intro z
  refine all_mem hG _ W.isClosed_topologicalClosure (fun x => ?_)
    (ha.mono (image_mono W.le_topologicalClosure)) z
  obtain ⟨s,hs,he⟩ := ht x
  exact ⟨s,W.le_topologicalClosure (Submonoid.subset_closure hs),he⟩

end Z
end OAI.NumberTheory.BSD
