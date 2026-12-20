module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Completion

/-!
# Geometric boundary ring

`Lc` is the periodic completion of the local Laurent ring. This is
the lift of `Lg`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La
open OAI.NumberTheory.Transcendence Function Crystal

variable (p : ℕ) [Fact p.Prime]

def Lc : Type := periodic p (aLf p)

instance : CommRing (Lc p) :=
  inferInstanceAs (CommRing (periodic p (aLf p)))
instance : IsAdicComplete (powerIdeal p (Lc p)) (Lc p) :=
  periodic_complete (regular_Lf p)

def full : Lc p →+* Lf p := (periodic p (aLf p)).subtype
lemma full_injective : Injective (full p) := Subtype.val_injective
lemma periodic_full (x : Lc p) : full p x ∈ periodic p (aLf p) := x.2

lemma full_mp_injective (n : ℕ) : Injective (ModPower.map p n (full p)) :=
  periodic_inj (regular_Lf p) n

lemma regular_Lc : IsRegular (p:Lc p) :=
  regular_of_inj _ (full_injective p) (regular_Lf p)

def rLc : Lc p →+* Lg p :=
  ((rLf p).comp (full p)).codRestrict (lg p) (fun x =>
    periodic_image_returns (n := 1) (rLf p) (by rw [pow_one, (reduction_rLf p).kill])
      (rLf_a p) (periodic_full p x))

lemma val_rLc (x : Lc p) : (rLc p x).val = rLf p (full p x) := rfl

def rLn (n : ℕ) : Lc p →+* LaurentSeries (Wn p n) :=
  (rLfn p n).comp (full p)

lemma reduction_rLc : Reduction p (rLc p) := by
  constructor
  · intro x
    obtain ⟨a,e,ha⟩ := lang_returns_lift (lang_aLf p) (reduction_rLf p) (rLf_a p) x.2
    exact ⟨⟨a,ha.periodic_mem p⟩,Subtype.ext e⟩
  · intro x
    have h : (p:Lf p)^1 ∣ full p x ↔ (p:Lc p)^1 ∣ x :=
      periodic_saturated (regular_Lf p) x
    rw [← Subtype.val_inj, val_rLc, Subfield.coe_zero, (reduction_rLf p).eq_zero]
    simpa only [pow_one] using h

def ιc (v : Bool) : Gc p →+* Lc p :=
  (ιf p v).codRestrict (periodic p (aLf p)) (fun x =>
    periodic_map _ (ιf_a p v) (periodic_Gc p x))

lemma full_ιc (v : Bool) (x : Gc p) : full p (ιc p v x) = ιf p v x := rfl

lemma rLc_ιc (v : Bool) (x : Gc p) : rLc p (ιc p v x) = ιg v (rGc p x) :=
  Subtype.ext (rLf_ιf p v x)

lemma rLn_ιc (n : ℕ) (v : Bool) (x : Gc p) :
    rLn p n (ιc p v x) = ι v (rGn p n x) :=
  rLfn_ιf p n v x

def aLc : Lc p ≃+* Lc p where
  toFun x := ⟨aLf p (full p x), periodic_map _ (fun _ => rfl) (periodic_full p x)⟩
  invFun x := ⟨(aLf p).symm (full p x),
    periodic_map (aLf p).symm (fun y => by simp) (periodic_full p x)⟩
  left_inv x := full_injective p ((aLf p).symm_apply_apply (full p x))
  right_inv x := full_injective p ((aLf p).apply_symm_apply (full p x))
  map_mul' x y := full_injective p (by
    calc
      aLf p (full p (x * y)) = aLf p (full p x * full p y) :=
        congrArg (aLf p) ((full p).map_mul x y)
      _ = aLf p (full p x) * aLf p (full p y) := (aLf p).map_mul _ _
      _ = _ := rfl)
  map_add' x y := full_injective p (by
    calc
      aLf p (full p (x + y)) = aLf p (full p x + full p y) :=
        congrArg (aLf p) ((full p).map_add x y)
      _ = aLf p (full p x) + aLf p (full p y) := (aLf p).map_add _ _
      _ = _ := rfl)

def φLc := (aLc p).symm

def σLc : Lc p →+* Lc p :=
  ((σLf p).comp (full p)).codRestrict (periodic p (aLf p)) (fun x =>
    periodic_map (σLf p) (fun _ => (aLf_σ ..).symm) (periodic_full p x))

def δLc (v : Bool) : Derivation ℤ (Lc p) (Lc p) :=
  let d : Lc p →+ Lc p :=
    (((δLf p v).toLinearMap.toAddMonoidHom).comp
      (full p).toAddMonoidHom).codRestrict (periodic p (aLf p)) (fun x =>
      periodic_map (δLf p v) (fun _ => (aLf_δ ..).symm) (periodic_full p x))
  Derivation.mk' d.toIntLinearMap (by
    intro x y
    apply full_injective p
    simp only [smul_eq_mul,map_add,map_mul]
    change δLf p v (full p (x*y)) = _
    rw [map_mul]; exact Derivation.leibniz ..)

lemma full_a (x : Lc p) : full p (aLc p x) = aLf p (full p x) := rfl
lemma full_φ (x : Lc p) : full p (φLc p x) = φLf p (full p x) := rfl
lemma full_σ (x : Lc p) : full p (σLc p x) = σLf p (full p x) := rfl
lemma full_δ (v : Bool) (x : Lc p) : full p (δLc p v x) = δLf p v (full p x) := rfl

lemma δLc_σ (v : Bool) (x : Lc p) : δLc p v (σLc p x) = p * σLc p (δLc p v x) :=
  full_injective p (by rw [map_mul,map_natCast]; exact δLf_σ p v (full p x))

lemma aLc_σ (x : Lc p) : aLc p (σLc p x) = σLc p (aLc p x) :=
  full_injective p (aLf_σ p (full p x))

lemma aLc_δ (v : Bool) (x : Lc p) : aLc p (δLc p v x) = δLc p v (aLc p x) :=
  full_injective p (aLf_δ p v (full p x))

lemma frob_σLc : FrobLift p (σLc p) := by
  intro x
  rw [← (reduction_rLc p).eq_iff]
  apply Subtype.ext
  rw [val_rLc, val_rLc, full_σ, map_pow, (reduction_rLf p).eq_iff]
  exact frob_σLf ..

lemma ιc_a (v : Bool) (x : Gc p) : ιc p v (aGc p x) = aLc p (ιc p v x) :=
  full_injective p (ιf_a p v x)
lemma ιc_σ (v : Bool) (x : Gc p) : ιc p v (σGc p x) = σLc p (ιc p v x) :=
  full_injective p (ιf_σ p v x)
lemma ιc_δ (v : Bool) (x : Gc p) : ιc p v (δGc p x) = δLc p v (ιc p v x) :=
  full_injective p (ιf_δ p v x)

lemma rLc_a (x : Lc p) : rLc p (aLc p x) = aL p (rLc p x) :=
  Subtype.ext (rLf_a p (full p x))

lemma rLc_δ (v : Bool) (x : Lc p) :
    (rLc p (δLc p v x)).val = Lδ v (rLc p x).val :=
  rLf_δ p v (full p x)

lemma rLn_a (n : ℕ) (x : Lc p) : rLn p n (aLc p x) = Lequiv (aWn p n) (rLn p n x) :=
  rLfn_a p n (full p x)
lemma rLn_σ (n : ℕ) (x : Lc p) :
    rLn p n (σLc p x) = Lσ p (aWn p n) (rLn p n x) :=
  rLfn_σ p n (full p x)
lemma rLn_δ (n : ℕ) (v : Bool) (x : Lc p) :
    rLn p n (δLc p v x) = Lδ v (rLn p n x) :=
  rLfn_δ p n v (full p x)

/-! Geometric Frobenius -/

lemma semiconj_symm {A B : Type} [CommRing A] [CommRing B]
    {e : A ≃+* A} {f : B ≃+* B} (i : A → B) (h : Semiconj i e f) (x : A) :
    i (e.symm x) = f.symm (i x) := by
  rw [RingEquiv.eq_symm_apply, ← h, RingEquiv.apply_symm_apply]

lemma φGc_cGW (x : GW p) : φGc p (cGW p x) = cGW p x :=
  (aGc p).symm_apply_eq.mpr (aGc_cGW p x).symm

lemma rGc_φ (x : Gc p) : rGc p (φGc p x) = φG p (rGc p x) :=
  semiconj_symm _ (rGc_a p) x

lemma rLc_φ (x : Lc p) : rLc p (φLc p x) = φL p (rLc p x) :=
  semiconj_symm _ (rLc_a p) x

lemma ιc_φ (v : Bool) (x : Gc p) : ιc p v (φGc p x) = φLc p (ιc p v x) :=
  semiconj_symm _ (ιc_a p v) x

lemma rGn_φ (n : ℕ) (x : Gc p) :
    rGn p n (φGc p x) = Gequiv (φWn p n) (rGn p n x) :=
  semiconj_symm _ (rGn_a p n) x

lemma φGc_σ (x : Gc p) :
    φGc p (σGc p x) = σGc p (φGc p x) :=
  (semiconj_symm (e := aGc p) (f := aGc p) (σGc p)
    (fun _ => (aGc_σ p _).symm) x).symm

lemma φGc_δ (x : Gc p) :
    φGc p (δGc p x) = δGc p (φGc p x) :=
  (semiconj_symm (e := aGc p) (f := aGc p) (δGc p)
    (fun _ => (aGc_δ p _).symm) x).symm

lemma rLfn_φ (n : ℕ) (x : Lf p) :
    rLfn p n (φLf p x) = Lequiv (φWn p n) (rLfn p n x) :=
  semiconj_symm _ (rLfn_a p n) x

lemma φLf_σ (x : Lf p) :
    φLf p (σLf p x) = σLf p (φLf p x) :=
  (semiconj_symm (e := aLf p) (f := aLf p) (σLf p)
    (fun _ => (aLf_σ p _).symm) x).symm

lemma φLf_δ (v : Bool) (x : Lf p) :
    φLf p (δLf p v x) = δLf p v (φLf p x) :=
  (semiconj_symm (e := aLf p) (f := aLf p) (δLf p v)
    (fun _ => (aLf_δ p v _).symm) x).symm

lemma rLn_φ (n : ℕ) (x : Lc p) :
    rLn p n (φLc p x) = Lequiv (φWn p n) (rLn p n x) :=
  semiconj_symm _ (rLn_a p n) x

lemma φLc_σ (x : Lc p) :
    φLc p (σLc p x) = σLc p (φLc p x) :=
  (semiconj_symm (e := aLc p) (f := aLc p) (σLc p)
    (fun _ => (aLc_σ p _).symm) x).symm

lemma φLc_δ (v : Bool) (x : Lc p) :
    φLc p (δLc p v x) = δLc p v (φLc p x) :=
  (semiconj_symm (e := aLc p) (f := aLc p) (δLc p v)
    (fun _ => (aLc_δ p v _).symm) x).symm

lemma returns_mpLc (n : ℕ) (x : ModPower p (Lc p) n) :
    Returns (mpEquiv p n (aLc p)) x := by
  have h : Semiconj (ModPower.map p n (full p)) (mpEquiv p n (aLc p))
      (mpEquiv p n (aLf p)) := by
    intro y
    obtain ⟨y,rfl⟩ := ModPower.mk_surjective p n y
    rw [mpEquiv_mk, ModPower.map_mk, ModPower.map_mk, mpEquiv_mk, full_a]
  obtain ⟨x,rfl⟩ := ModPower.mk_surjective p n x
  obtain ⟨d,hd,e⟩ := (mem_periodic ..).mp (periodic_full p x) n
  refine ⟨d,hd,full_mp_injective p n ?_⟩
  rw [h.iterate_right d, ModPower.map_mk]; exact e

lemma full_mp_exists {n : ℕ} {x : ModPower p (Lf p) n}
    (hx : Returns (mpEquiv p n (aLf p)) x) :
    ∃ y : ModPower p (Lc p) n, ModPower.map p n (full p) y = x := by
  obtain ⟨a,e,ha⟩ := lang_returns_lift (lang_aLf p) (reduce_mk p n)
    (fun _ => (mpEquiv_mk ..).symm) hx
  let b : Lc p := ⟨a, ha.periodic_mem p⟩
  exact ⟨ModPower.mk p n b, (ModPower.map_mk p n (full p) b).trans e⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
