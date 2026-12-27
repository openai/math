module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Sail

/-!
# Transport across finite stages and the limit

We give each stage a continuous coefficient lift (`raise`), multiplicative
after taking limits: modulo any finite target the lift is eventually multiplicative,
because assigning `gen ↦ 1 + key` becomes legitimate there. The maps to finite rings
separate elements of the board, so testing multiplicativity
on these maps suffices.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD Common

namespace BSD.P6.Patch

open Nat (Primes)
open Topology Filter Brand
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

variable {p : Primes} {S : Finset Primes} {m n : Finset Tape} {q r : Tape}

open MvPowerSeries

/-- Coefficient sequence ring. -/
abbrev Convoy (p : Primes) (m : Finset Tape) :=
  (i : ℕ) → A p (slice m i)

namespace Ferry

@[expose] def cut (m : Finset Tape) (i : ℕ) (q : m) : slice m i :=
  ⟨q.val i, apply_mem_slice q.prop i⟩

theorem cut_val (i : ℕ) (q : m) : (cut m i q).val = q.val i := rfl

theorem cut_surj (m i) : Function.Surjective (cut m i) := by
  rintro ⟨t,ht⟩
  obtain ⟨q,hq,rfl⟩ := mem_slice.mp ht
  exact ⟨⟨q,hq⟩,rfl⟩

theorem eventually_cut (hm : Mobile p m) :
    ∀ᶠ i in haze, Function.Bijective (cut m i) :=
  hm.inj.mono fun i hi => ⟨fun q r e =>
    Subtype.ext (hi q.prop r.prop (congrArg (Subtype.val : slice m i → Primes) e)),
      cut_surj m i⟩

variable {i : ℕ}

/-- Read the blade as a product of generators; valid in stages separating the tapes. -/
theorem blade_eq (hc : Function.Bijective (cut m i)) (x : Blades p (slice m i)) :
    (blade p (slice m i) x).val =
      ∏ q : m, (gen p (slice m i) (q.val i)).val ^ (x (cut m i q)).toAdd.val := by
  conv_lhs => rw [← leaf_span p x]
  rw [← hc.prod_comp, map_prod]
  change Units.coeHom _ _ = _
  rw [map_prod]
  simp [gen, cut_val]

def windup (p m i) (x : Blades p (slice m i)) : Board p m :=
  ∏ q : m, (1 + key p m q.val) ^ (x (cut m i q)).toAdd.val

def raise (p m i) (a : A p (slice m i)) : Board p m :=
  ∑ x, C (a.coeff x) * windup p m i x

theorem continuous_raise (p m i) : Continuous (raise p m i) := by
  apply continuous_finsetSum
  intro x _
  apply Continuous.mul_const
  exact WithPiTopology.continuous_C.comp <|
    IsModuleTopology.continuous_of_linearMap
      (show A p (slice m i) →ₗ[Λ p] Λ p from
        { toFun := fun a => a.coeff x, map_add' := by intros; rfl,
          map_smul' := by intros; rfl })

@[simp] theorem trimTo_raise (a : A p (slice m i)) :
    trimTo p m (raise p m i a) = trim p (slice m i) a := by
  simp [raise,windup,trim_sum]

variable {B : Type} [CommRing B]

structure Spec (φ : Board p m →+* B) (ψ : A p (slice m i) →+* B) : Prop where
  scalar (a) : ψ (Brand.scalar p _ a) = φ (C a)
  gen : ∀ q ∈ m, ψ (Brand.gen p _ (q i)).val = φ (1 + key p m q)

variable {φ : Board p m →+* B} {ψ : A p (slice m i) →+* B}

theorem Spec.blade (h : Spec φ ψ) (hc : Function.Bijective (cut m i))
    (x : Blades p (slice m i)) :
    ψ (Brand.blade p (slice m i) x).val = φ (windup p m i x) := by
  rw [blade_eq hc, windup, map_prod,map_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [map_pow,h.gen q.val q.prop,map_pow]

theorem Spec.raise (h : Spec φ ψ) (hc : Function.Bijective (cut m i))
    (a : A p (slice m i)) :
    ψ a = φ (Ferry.raise p m i a) := by
  conv_lhs => rw [← Brand.span p _ a]
  rw [Ferry.raise,map_sum,map_sum]
  simp only [map_mul,h.scalar,h.blade hc]

theorem Spec.less (e : n ⊆ m) {φ : Board p n →+* B} {ψ : A p (slice n i) →+* B}
    (h : Spec φ ψ) (hi : Set.InjOn (fun q : Tape => q i) m) :
    Spec (φ.comp (dropTo p e)) (ψ.comp (aug p (slice_mono e i))) := by
  refine ⟨by simp [h.scalar],fun q hq => ?_⟩
  simp only [RingHom.comp_apply,aug_gen,map_add,map_one,dropTo_key]
  by_cases hn : q ∈ n
  · rw [h.gen q hn,map_add,map_one]
  · have : q i ∉ slice n i := by
      rintro hh
      obtain ⟨r,hr,he⟩ := mem_slice.mp hh
      exact hn (hi (e hr) hq he ▸ hr)
    simp [gen_off _ _ this,key_zero p hn]

theorem exists_spec (φ : Board p m →+* B) (hc : Function.Bijective (cut m i))
    (hd : ∀ q ∈ m, φ (1 + key p m q) ^ gain p (q i) = 1) :
    ∃ ψ : A p (slice m i) →+* B, Spec φ ψ := by
  let e := Equiv.ofBijective _ hc
  have hu (q : m) : IsUnit (φ (1 + key p m q.val)) := by
    rw [← helix_one]
    exact (helix_unit ..).map φ
  let w (r : slice m i) := (hu (e.symm r)).unit
  have ew (q) : (w (e q)).val = φ (1 + key p m q.val) := by simp [w]
  have hw (r) : w r ^ gain p r.val = 1 := by
    obtain ⟨q,rfl⟩ := e.surjective r
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,ew]
    exact hd q.val q.prop
  refine ⟨extend p _ (φ.comp C) w hw, ?_,fun q hq => ?_⟩
  · intro a; rw [extend_scalar]; rfl
  · rw [extend_gen (h := apply_mem_slice hq i)]
    exact ew ⟨q,hq⟩

theorem gain_zero (hq : Returning p q) :
    Tendsto (fun i => (gain p (q i) : ℤ_[p])) haze (𝓝 0) := by
  refine (red_basis p 0).tendsto_right_iff.mpr fun n _ => ?_
  filter_upwards [hq.power n] with i hi
  rw [map_zero,map_natCast,ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow _ hi

theorem stable {R : Type} [CommRing R] [TopologicalSpace R] [Tight R]
    {f : ℕ → R} {x} (hf : Tendsto f haze (𝓝 x)) [Finite B] (φ : R →+* B) :
    ∀ᶠ i in haze, φ (f i) = φ x := by
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  exact ((Tight.continuous_finite φ).continuousAt.tendsto.comp hf).eventually
    (show ∀ᶠ b in 𝓝 (φ x), b = φ x from by simp)

theorem eventually_spec [Tight (Board p m)] (hm : Mobile p m)
    [Finite B] (φ : Board p m →+* B) :
    ∀ᶠ i in haze, ∃ ψ : A p (slice m i) →+* B, Spec φ ψ := by
  have hd : ∀ᶠ i in haze, ∀ q ∈ m, φ (1 + key p m q) ^ gain p (q i) = 1 := by
    rw [eventually_all_finset]
    intro q hq
    simpa only [helix_zero,map_pow,map_one,Function.comp_def,helix_nat] using stable
      ((continuous_helix p m q).continuousAt.tendsto.comp (gain_zero (hm.ret hq))) φ
  exact ((eventually_cut hm).and hd).mono fun _ hi => exists_spec φ hi.1 hi.2

end Ferry

open Ferry

def across (p : Primes) (m : Finset Tape) (a : Convoy p m) : Board p m :=
  fog (fun i => raise p m i (a i))

variable [Tight (Board p m)]

theorem tendsto_across (a : Convoy p m) :
    Tendsto (fun i => raise p m i (a i)) haze (𝓝 (across p m a)) :=
  tendsto_fog _

theorem across_congr {a b : Convoy p m} (h : ∀ᶠ i in haze, a i = b i) :
    across p m a = across p m b :=
  tendsto_nhds_unique ((tendsto_across a).congr' (h.mono fun _ => congrArg _))
    (tendsto_across b)

theorem trim_across (a : Convoy p m) :
    Tendsto (fun i => trim p (slice m i) (a i)) haze (𝓝 (trimTo p m (across p m a))) := by
  simpa [Function.comp_def] using
    (continuous_trimTo p m).continuousAt.tendsto.comp (tendsto_across a)

open IsLocalRing in
private lemma eq_of_finite_images (R : Type) [CommRing R] [TopologicalSpace R] [Tight R]
    {x y : R} (h : ∀ (B : Type) [CommRing B] [Finite B] (φ : R →+* B), φ x = φ y) :
    x = y := by
  refine sub_eq_zero.mp (Tight.zero_of_mem R R fun j => ?_)
  have := Tight.finite_level R j
  rw [Tight.layer_self, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  exact h _ (Ideal.Quotient.mk (maximalIdeal R ^ j))

namespace Mobile
variable (hm : Mobile p m)
include hm

theorem read_across (a : Convoy p m)
    {B : Type} [CommRing B] [Finite B] (φ : Board p m →+* B) :
    ∀ᶠ i in haze, ∀ ψ : A p (slice m i) →+* B, Spec φ ψ → ψ (a i) = φ (across p m a) := by
  filter_upwards [eventually_cut hm, stable (tendsto_across a) φ]
    with i hc he ψ hψ using (hψ.raise hc _).trans he

open IsLocalRing

theorem across_eq (a : Convoy p m) (x : Board p m)
    (h : ∀ (B : Type) [CommRing B] [Finite B] (φ : Board p m →+* B),
      ∀ᶠ i in haze, ∀ ψ : A p (slice m i) →+* B, Spec φ ψ → ψ (a i) = φ x) :
    across p m a = x := by
  refine eq_of_finite_images (Board p m) fun B _ _ φ => ?_
  obtain ⟨i,⟨ψ,hψ⟩,h₁,h₂⟩ := ((eventually_spec hm φ).and
    ((hm.read_across a φ).and (h B φ))).exists
  exact (h₁ ψ hψ).symm.trans (h₂ ψ hψ)

@[expose] def ferry : Convoy p m →+* Board p m where
  toFun := across p m
  map_zero' := hm.across_eq _ _ fun _ _ _ _ => .of_forall (by simp)
  map_one' := hm.across_eq _ _ fun _ _ _ _ => .of_forall (by simp)
  map_add' a b := hm.across_eq _ _ fun _ _ _ φ =>
    ((hm.read_across a φ).and (hm.read_across b φ)).mono fun i hi ψ hψ => by
      rw [Pi.add_apply,map_add,map_add,hi.1 ψ hψ,hi.2 ψ hψ]
  map_mul' a b := hm.across_eq _ _ fun _ _ _ φ =>
    ((hm.read_across a φ).and (hm.read_across b φ)).mono fun i hi ψ hψ => by
      rw [Pi.mul_apply,map_mul,map_mul,hi.1 ψ hψ,hi.2 ψ hψ]

theorem ferry_congr {a b : Convoy p m} (h : ∀ᶠ i in haze, a i = b i) :
    hm.ferry a = hm.ferry b := across_congr h

theorem ferry_scalar {a : ℕ → Λ p} {x} (ha : Tendsto a haze (𝓝 x)) :
    hm.ferry (fun i => scalar p _ (a i)) = C x := by
  apply hm.across_eq
  intro B _ _ φ
  filter_upwards [stable ha (φ.comp C)] with i hi ψ hψ using (hψ.scalar _).trans hi

theorem ferry_zp {a : ℕ → ℤ_[p]} {x} (ha : Tendsto a haze (𝓝 x)) :
    hm.ferry (fun i => algebraMap ℤ_[p] _ (a i)) = algebraMap ℤ_[p] _ x := by
  simpa [board_alg,Function.comp_def,scalar_C] using hm.ferry_scalar
    (PowerSeries.WithPiTopology.continuous_C.continuousAt.tendsto.comp ha)

theorem ferry_gen (hq : q ∈ m) :
    hm.ferry (fun i => (gen p _ (q i)).val) = 1 + key p m q :=
  hm.across_eq _ _ fun _ _ _ _ => .of_forall fun _ _ hψ => hψ.gen q hq

theorem dropTo_ferry [Tight (Board p n)] (e : n ⊆ m) (a : Convoy p m) :
    dropTo p e (hm.ferry a) =
      (hm.subset e).ferry (fun i => aug p (slice_mono e i) (a i)) := by
  symm
  apply (hm.subset e).across_eq
  intro B _ _ φ
  filter_upwards [hm.read_across a (φ.comp (dropTo p e)), hm.inj]
    with i h hi ψ hψ using h _ (hψ.less e hi)

theorem ferry_gust (τ : Branch p) (g : G) :
    hm.ferry (fun i => gust τ _ (g i)) = coat τ m g := by
  have hwin : Tendsto (fun i => windup p m i (tips p (slice m i) (g i))) haze
      (𝓝 (∏ q ∈ m, helix p m q (dial p q g))) := by
    rw [← Finset.prod_attach]
    change Tendsto (fun i => ∏ q : m, (1 + key p m q.val) ^ teeth p (q.val i) (g i)) _ _
    refine tendsto_finsetProd _ fun q _ => ?_
    simpa only [Function.comp_def,helix_nat] using
      (continuous_helix p m q.val).continuousAt.tendsto.comp
        (tendsto_dial (hm.ret q.prop) g)
  have hgal : Tendsto (fun i => (C (gal τ (g i)).val : Board p m)) haze
      (𝓝 (C (gal τ (blur g)).val)) :=
    (WithPiTopology.continuous_C.comp (continuous_wind τ)).continuousAt.tendsto.comp
      (tendsto_blur g)
  apply hm.across_eq
  intro B _ _ φ
  filter_upwards [eventually_cut hm,stable hgal φ,stable hwin φ] with i hc h₁ h₂ ψ hψ
  rw [gust_apply,val_galAux,map_mul,hψ.scalar,hψ.blade hc,h₁,h₂,coat_apply,map_mul]

end Mobile

end BSD.P6.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
