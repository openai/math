module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Transfer

/-!
# From singular classes to ideal classes
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve

open NumberField Function Filter

variable {K L : Type} [Field K] [Field L]
variable {G : Type} [CommGroup G]

variable [NumberField K] [NumberField L]
variable (q : ℕ)

/-- q-torsion in the ideal class group. -/
@[expose] def Piece (L : Type) [Field L] [NumberField L] (q : ℕ) :=
  Additive ↥(powMonoidHom q : ClassGroup (𝓞 L) →* _).ker

instance : AddCommGroup (Piece L q) := inferInstanceAs (AddCommGroup (Additive _))

instance : Finite (Piece L q) := inferInstanceAs (Finite (Additive _))

instance : Module (ZMod q) (Piece L q) :=
  AddCommGroup.zmodModule (G := Piece L q) (n := q) fun x =>
    Additive.toMul.injective (Subtype.ext (Additive.toMul x).property)

variable [NeZero q]

private def con (L : Type) [Field L] [NumberField L] :=
  (Rill.connect L q).codRestrict (powMonoidHom q).ker (fun x => by
    rw [← Rill.connect_range]
    exact ⟨x, rfl⟩)

def siphon : V L q →+ Piece L q where
  toFun x := Additive.ofMul (con q L ⟨_, x.property⟩)
  map_zero' := congrArg Additive.ofMul (map_one (con q L))
  map_add' x y := congrArg Additive.ofMul (map_mul (con q L) ⟨_, x.property⟩ ⟨_, y.property⟩)

lemma siphon_surjective : Surjective (siphon q (L := L)) := by
  intro z
  have h : (Additive.toMul z).val ∈ (Rill.connect L q).range := by
    rw [Rill.connect_range]; exact (Additive.toMul z).property
  obtain ⟨x, hx⟩ := h
  exact ⟨⟨_, x.property⟩, Additive.toMul.injective (Subtype.ext hx)⟩

lemma siphon_eq_zero (x : V L q) : siphon q x = 0 ↔ x.val ∈ U L q := by
  refine Additive.toMul.injective.eq_iff.symm.trans (Subtype.ext_iff.trans ?_)
  exact Rill.connect_trivial L q ⟨_, x.property⟩

section

variable (f : M K q →+ M L q)
variable (hv : ∀ ⦃x⦄, x ∈ V K q → f x ∈ V L q)
variable (hu : ∀ ⦃x⦄, x ∈ U K q → f x ∈ U L q)

/-- Descend to ideal classes. -/
def pourClass (hv : ∀ ⦃x⦄, x ∈ V K q → f x ∈ V L q)
    (hu : ∀ ⦃x⦄, x ∈ U K q → f x ∈ U L q) :
    Piece K q →+ Piece L q :=
  (siphon q).liftOfSurjective (siphon_surjective q)
    ⟨(siphon q).comp ((f.comp (V K q).subtype).codRestrict _ (fun x => hv x.property)), fun _ hx =>
      (siphon_eq_zero q _).mpr (hu ((siphon_eq_zero q _).mp hx))⟩

lemma pourClass_apply (x : V K q) :
    pourClass q f hv hu (siphon q x) = siphon q ⟨_, hv x.property⟩ := by
  rw [pourClass, AddMonoidHom.liftOfSurjective, AddMonoidHom.liftOfRightInverse_comp_apply]
  rfl

end

section

variable [Algebra K L] (σ : G ≃* Gal(L/K))
omit [NumberField K]

private def classGo (g : G) : Piece L q →+ Piece L q :=
  pourClass q (ride q σ g) (fun {_} => stable_V σ g _) (fun {_} => stable_U σ g _)

private lemma go (g : G) (x : V L q) :
    classGo q σ g (siphon q x) = siphon q ⟨_, stable_V σ g _ x.property⟩ := by
  rw [classGo, pourClass_apply]

def classRide : G →* AddMonoid.End (Piece L q) where
  toFun g := classGo q σ g
  map_one' := by
    apply AddMonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := siphon_surjective q z
    rw [go]
    exact congrArg (siphon q) (Subtype.ext (acts_one (ride q σ) x))
  map_mul' g t := by
    apply AddMonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := siphon_surjective q z
    change _ = classGo q σ g (classGo q σ t (siphon q x))
    rw [go, go, go]
    exact congrArg (siphon q) (Subtype.ext (acts_mul (ride q σ) g t x))

lemma classRide_apply (g : G) (x : V L q) :
    classRide q σ g (siphon q x) = siphon q ⟨_, stable_V σ g _ x.property⟩ :=
  go q σ g x

end

lemma low_water (L : Type) [Field L] [NumberField L] (p : Nat.Primes) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ h : p.val^n ∣ p.val^m, (V L _).map (lower h) = U L _ := by
  let r := (Nat.card (ClassGroup (𝓞 L))).factorization p.val
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  filter_upwards [eventually_ge_atTop (n + r)] with m hm
  have hd := pow_dvd_pow p.val (show n ≤ m by omega)
  refine ⟨hd, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := surj_cl _ x
    rw [lower_cl]
    have hz := Rill.connect_range L (p.val^m)
    replace hx := (mem_V _).mp hx
    obtain ⟨I, hi⟩ := (Rill.mem_V L).mp hx
    let k := p.val^(m-n)
    have hi' : _ = (I ^ k) ^ (p.val^n) := hi.trans (by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (by omega)])
    have hx' := (Rill.mem_V L).mpr ⟨_, hi'⟩
    refine (Rill.connect_trivial L (p.val^n) ⟨_, hx'⟩).mp ?_
    rw [Rill.connect_eq L _ _ rfl hi', map_pow]
    have ht : Rill.ofFraction L I ∈ (powMonoidHom (p.val^m)).ker := by
      rw [← hz]
      exact ⟨⟨_, hx⟩, Rill.connect_eq _ _ _ rfl hi⟩
    rw [← orderOf_dvd_iff_pow_eq_one]
    refine dvd_trans ?_ (pow_dvd_pow p.val (show r ≤ m-n by omega))
    rw [orderOf_dvd_iff_pow_eq_one]
    have h := pow_card_eq_one'
      (x := (⟨_, ht⟩ : (powMonoidHom (p.val^m) : ClassGroup (𝓞 L) →* _).ker))
    rw [Rill.card_ker _ p m (show r ≤ m by omega)] at h
    exact congrArg Subtype.val h
  · intro x hx
    obtain ⟨u, rfl⟩ := (mem_U _).mp hx
    exact ⟨_, U_le _ ((mem_U _).mpr ⟨u, rfl⟩), rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve
