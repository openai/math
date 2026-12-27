module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SquareLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothLift
public import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# Congruence filtration

Completeness of points over complete local rings. Consecutive layers on smooth
group schemes via the square-zero logarithm.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Congruence
open Function TensorProduct

variable {R : Type} [CommRing R] (G : GS R) (t : R) {m n k : ℕ}

abbrev modulus (n : ℕ) : Ideal R := Ideal.span {t^n}
abbrev O (n : ℕ) := R ⧸ modulus t n
abbrev mk (n : ℕ) := algebraMap R (O t n)

lemma mk_surjective (n : ℕ) : Surjective (mk t n) := Ideal.Quotient.mk_surjective

lemma mk_eq_zero (x : R) (n : ℕ) : mk t n x = 0 ↔ t^n ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

lemma modulus_anti : Antitone (modulus t) :=
  fun _ _ h => Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t h)

def pi (h : n ≤ m) : O t m →+* O t n :=
  Ideal.Quotient.factor (modulus_anti t h)

lemma pi_surjective (h : n ≤ m) : Surjective (pi t h) :=
  Surjective.of_comp (g := mk t m) (mk_surjective t n)

def red (n : ℕ) : G.pts R →+ G.pts (O t n) := G.map (mk t n) rfl

def proj (h : n ≤ m) : G.pts (O t m) →+ G.pts (O t n) := G.map (pi t h) rfl

lemma proj_red (h : n ≤ m) (x : G.pts R) :
    proj G t h (red G t m x) = red G t n x :=
  G.map_map _ _ _ _ _

variable {G t} in
lemma red_zero_mono (h : n ≤ m) {x : G.pts R} (hx : red G t m x = 0) :
    red G t n x = 0 := by rw [← proj_red G t h, hx, map_zero]

abbrev I (h : n ≤ m) := RingHom.ker (pi t h)

lemma I_sq (h : n ≤ m) (hm : m ≤ 2*n) : (I t h)^2 = ⊥ := by
  rw [sq, ← le_bot_iff, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a,rfl⟩ := mk_surjective t m x
  obtain ⟨b,rfl⟩ := mk_surjective t m y
  rw [Ideal.mem_bot, ← map_mul, mk_eq_zero]
  have : t^m ∣ (t^n)*(t^n) := by rw [← pow_add]; exact pow_dvd_pow _ (by omega)
  exact this.trans (mul_dvd_mul ((mk_eq_zero t a n).mp hx) ((mk_eq_zero t b n).mp hy))

lemma ker_proj (h : n ≤ m) :
    (proj G t h).ker = G.reductionKernel (I t h) := by
  let e := RingHom.quotientKerEquivOfSurjective (pi_surjective t h)
  let a := Ideal.Quotient.mk (I t h)
  have hi : e.symm.toRingHom.comp (pi t h) = a := by
    exact RingHom.ext (fun x => e.symm_apply_apply (a x))
  have hi' : e.symm.toRingHom.comp (mk t n) = a.comp (mk t m) := by
    rw [← hi, RingHom.comp_assoc]; rfl
  ext x
  change G.map (pi t h) rfl x = 0 ↔ G.map a rfl x = 0
  constructor
  · intro hx
    exact (G.map_map_eq (i:=pi t h) (f:=mk t m) (hi:=rfl) (hj:=hi') hi x).symm.trans
      ((congrArg _ hx).trans (map_zero _))
  · intro hx
    exact (G.map_map a rfl e.toRingHom rfl x).symm.trans
      ((congrArg _ hx).trans (map_zero _))

section Smooth
variable [G.IsSmooth]

def layer (h : n ≤ m) (hm : m ≤ 2*n) :
    (proj G t h).ker ≃+ (I t h ⊗[R] G.Lie) :=
  (AddEquiv.addSubgroupCongr (ker_proj G t h)).trans (G.sqLog _ (I_sq t h hm))

lemma proj_surjective (h : n ≤ m) (hm : m ≤ 2*n) : Surjective (proj G t h) :=
  G.surjective_map_nilpotent _ _ (pi_surjective t h) ⟨2, I_sq t h hm⟩

lemma nsmul_layer_bijective (h : n ≤ m) (hm : m ≤ 2*n) (hk : IsUnit (k : R)) :
    Bijective (fun x : (proj G t h).ker => k • x) := by
  let e := (layer G t h hm).symm
  have a : Bijective (fun x : I t h ⊗[R] G.Lie => k • x) := by
    simpa only [Nat.cast_smul_eq_nsmul] using (hk.smul_bijective (β := I t h ⊗[R] G.Lie))
  rw [← Bijective.of_comp_iff _ e.bijective]
  simpa only [Function.comp_def, map_nsmul] using e.bijective.comp a

end Smooth

variable [IsLocalRing R] [IsAdicComplete (Ideal.span {t}) R]

lemma nontrivial (hn : 0 < n) : Nontrivial (O t n) := by
  rw [Ideal.Quotient.nontrivial_iff]
  have h : modulus t n ≤ Ideal.span {t} := by simpa [modulus] using modulus_anti t (show 1 ≤ n from hn)
  intro he
  apply bot_ne_top (α := Ideal R)
  apply Ideal.jacobson_eq_top_iff.mp
  exact top_unique (he ▸ h.trans (IsAdicComplete.le_jacobson_bot _))

lemma isLocal (hn : 0 < n) : IsLocalRing (O t n) := by
  have := nontrivial t hn
  have := IsLocalHom.of_surjective _ (mk_surjective t n)
  exact IsLocalRing.of_surjective _ (mk_surjective t n)

variable {A : Type} [CommRing A]
omit [IsLocalRing R] in
lemma hom_ext (n : ℕ) {i j : A →+* R}
    (h : ∀ k, (mk t (n+k)).comp i = (mk t (n+k)).comp j) : i = j := by
  refine DFunLike.coe_injective (IsHausdorff.StrictMono.funext' (Ideal.span {t})
    (strictMono_nat_of_lt_succ (f := fun k => n+k) fun _ => by omega) ?_)
  intro k x
  rw [Ideal.span_singleton_pow]
  exact DFunLike.congr_fun (h k) x

omit [IsLocalRing R] in
lemma hom_lim (n : ℕ) (i : ∀ k, A →+* O t (n+k))
    (hi : ∀ k, (pi t (show n+k ≤ n+(k+1) by omega)).comp (i (k+1)) = i k) :
    ∃ j : A →+* R, ∀ k, (mk t (n+k)).comp j = i k := by
  suffices ∀ P : ℕ → Ideal R, P = (fun k => Ideal.span {t} ^ (n+k)) →
      ∀ (hp : ∀ k, P (k+1) ≤ P k) (i : ∀ k, A →+* (R ⧸ P k)),
        (∀ k, (Ideal.Quotient.factor (hp k)).comp (i (k+1)) = i k) →
          ∃ j : A →+* R, ∀ k, (Ideal.Quotient.mk (P k)).comp j = i k from by
    exact this (fun k => modulus t (n+k)) (by simp [modulus, Ideal.span_singleton_pow])
      (fun _ => modulus_anti t (by omega)) i hi
  rintro P rfl hp v hv
  have h : StrictMono (fun k : ℕ => n+k) := fun _ _ h => Nat.add_lt_add_left h n
  exact ⟨_, fun k => IsAdicComplete.StrictMono.mk_comp_liftRingHom _ h v (fun {k} => hv k)⟩

lemma red_ext (hn : 0 < n) {x y : G.pts R}
    (h : ∀ k, red G t (n+k) x = red G t (n+k) y) : x = y := by
  change ∀ k, G.space.map (mk t (n+k)) rfl x = G.space.map (mk t (n+k)) rfl y at h
  obtain ⟨c,hx⟩ := G.space.exists_affChart_contains x
  have := isLocal t (show 0 < n+0 by omega)
  have := IsLocalHom.of_surjective _ (mk_surjective t (n+0))
  have hy : c.contains y := by
    rw [← c.contains_map_local_iff y (mk t (n+0)) rfl, ← h 0]
    exact c.contains_map hx _ _
  obtain ⟨i,hi,rfl⟩ := c.exists_lift hx
  obtain ⟨j,hj,rfl⟩ := c.exists_lift hy
  simp only [Sch.map_map] at h
  exact G.space.map_congr (hom_ext t n (fun k => c.map_inj (h k))) _

lemma red_lim (hn : 0 < n) (x : ∀ k, G.pts (O t (n+k)))
    (h : ∀ k, proj G t (show n+k ≤ n+(k+1) by omega) (x (k+1)) = x k) :
    ∃ y, ∀ k, red G t (n+k) y = x k := by
  change ∀ k, G.space.map (pi t _) rfl (x (k+1)) = x k at h
  have loc (k) := isLocal t (show 0 < n+k by omega)
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains (x 0)
  have hx (k) : c.contains (x k) := by
    induction k with
    | zero => exact hc
    | succ k ih =>
      have hk : n+k ≤ n+(k+1) := by omega
      have := IsLocalHom.of_surjective _ (pi_surjective t hk)
      rw [← c.contains_map_local_iff _ (pi t hk) rfl, h]
      exact ih
  choose i hi he using fun k => c.exists_lift (hx k)
  simp only [← he, Sch.map_map] at h
  obtain ⟨j,hj⟩ := hom_lim t n i (fun k => c.map_inj (h k))
  have a : j.comp c.a = algebraMap R R := hom_ext t n (fun k => by
    rw [← RingHom.comp_assoc, hj, hi]; rfl)
  refine ⟨G.space.map _ a c.pt, fun k => ?_⟩
  change G.space.map _ _ _ = _
  rw [Sch.map_map, ← he]
  exact G.space.map_congr (hj k) _

lemma red_exists (hn : 0 < n) (P : ∀ m, G.pts (O t m) → Prop)
    (step : ∀ m, n ≤ m → ∀ x, P m x →
      ∃ y, P (m+1) y ∧ proj G t m.le_succ y = x)
    (x) (hx : P n x) :
    ∃ y, red G t n y = x ∧ ∀ k, P (n+k) (red G t (n+k) y) := by
  let A (k) := { x // P (n+k) x }
  have surj (k : ℕ) (x : A k) : ∃ y : A (k+1),
      proj G t (show n+k ≤ n+(k+1) by omega) y.val = x.val := by
    obtain ⟨y,hy,e⟩ := step (n+k) (by omega) x.val x.prop
    exact ⟨⟨y,hy⟩,e⟩
  choose f hf using surj
  let z : ∀ k, A k := Nat.rec ⟨x,hx⟩ f
  obtain ⟨y,hy⟩ := red_lim G t hn (fun k => (z k).val) (fun k => hf k (z k))
  exact ⟨y, hy 0, fun k => (hy k).symm ▸ (z k).prop⟩

variable [G.IsSmooth]

lemma red_surjective (hn : 0 < n) : Surjective (red G t n) := by
  intro x
  obtain ⟨y,hy,_⟩ := red_exists G t hn (fun _ _ => True) (fun m hm x _ => by
    obtain ⟨y,hy⟩ := proj_surjective G t m.le_succ (by omega) x
    exact ⟨y,trivial,hy⟩) x trivial
  exact ⟨y,hy⟩

lemma nsmul_lift (hn : 0 < n) (hk : IsUnit (k : R)) (x : G.pts R) (y)
    (hy : red G t n x = k • y) :
    ∃! z, k • z = x ∧ red G t n z = y := by
  let P := fun m y => red G t m x = k • y
  have step (m) (hm : n ≤ m) (y) (hy : P m y) :
      ∃ z, P (m+1) z ∧ proj G t m.le_succ z = y := by
    obtain ⟨w,hw⟩ := proj_surjective G t m.le_succ (by omega) y
    have hr : proj G t m.le_succ (red G t (m+1) x - k • w) = 0 := by
      rw [map_sub, proj_red, map_nsmul, hw, sub_eq_zero]; exact hy
    obtain ⟨v,hv⟩ := (nsmul_layer_bijective G t m.le_succ (by omega) hk).surjective ⟨_,hr⟩
    refine ⟨v.val + w, ?_, ?_⟩
    · dsimp [P]
      rw [smul_add, ← sub_eq_iff_eq_add]
      exact congrArg Subtype.val hv.symm
    · rw [map_add, show proj G t m.le_succ v.val = 0 from v.prop, zero_add, hw]
  obtain ⟨z,hy,hx⟩ := red_exists G t hn P step y hy
  have hz : k • z = x := red_ext G t hn fun i => by rw [map_nsmul]; exact (hx i).symm
  refine ⟨z,⟨hz,hy⟩,?_⟩
  rintro z' ⟨hz',hy'⟩
  rw [← sub_eq_zero]
  have d : k • (z' - z) = 0 := by rw [smul_sub, hz', hz, sub_self]
  refine red_ext G t hn ?_
  intro i
  rw [map_zero]
  induction i with
  | zero => rw [Nat.add_zero, map_sub, hy', hy, sub_self]
  | succ i ih =>
    have h : n+i ≤ n+(i+1) := by omega
    have hv : proj G t h (red G t (n+(i+1)) (z'-z)) = 0 := by rw [proj_red, ih]
    have : (⟨_,hv⟩ : (proj G t h).ker) = 0 := by
      apply (nsmul_layer_bijective G t h (by omega) hk).injective
      apply Subtype.ext
      change k • red G t _ _ = k • 0
      rw [← map_nsmul, d, map_zero, smul_zero]
    exact congrArg Subtype.val this

variable (ht : Ideal.span {t} = IsLocalRing.maximalIdeal R)
include ht
open IsLocalRing

lemma residue_surjective : Surjective (G.map (residue R) rfl : G.pts R →+ G.pt (residue R)) := by
  change Surjective (G.map (Ideal.Quotient.mk (maximalIdeal R)) rfl : G.pts R →+ _)
  rw [show maximalIdeal R = modulus t 1 by simp [← ht, modulus]]
  exact red_surjective G t Nat.zero_lt_one

lemma residue_nsmul_lift (hk : IsUnit (k : R)) (x : G.pts R) :
    ∀ y, G.map (residue R) rfl x = k • y →
      ∃! z, k • z = x ∧ G.map (residue R) rfl z = y := by
  change ∀ y, G.map (Ideal.Quotient.mk (maximalIdeal R)) rfl x = k • y →
    ∃! z, k • z = x ∧ G.map (Ideal.Quotient.mk (maximalIdeal R)) rfl z = y
  rw [show maximalIdeal R = modulus t 1 by simp [← ht, modulus]]
  exact nsmul_lift G t Nat.zero_lt_one hk x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Congruence
