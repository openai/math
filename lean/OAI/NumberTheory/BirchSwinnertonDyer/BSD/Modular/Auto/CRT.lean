module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.LevelAPI
public import Mathlib.Data.ZMod.Units
import Mathlib.Data.ZMod.QuotientRing

/-!
# Reducing modulo a natural number

Chinese remaindering realizes principal level as the kernel of a surjective
map from the maximal compact to GL₂(Z/N).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto

variable {M N : ℕ} [NeZero M] [NeZero N] {q : Nat.Primes} {n : ℕ}

@[expose] public def factorCast (N : ℕ) (q : Nat.Primes) :
    ZMod N →+* ZMod ((q : ℕ)^(N.factorization q)) :=
  ZMod.castHom (Nat.ordProj_dvd _ _) _

private def toPrime (p : N.primeFactors) : Nat.Primes :=
  ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩

private lemma factorCast_eq (z : ZMod N) (p : N.primeFactors) :
    factorCast N (toPrime p) z = ZMod.equivPi N (NeZero.ne _) z p := by
  let f := (Pi.evalRingHom _ p).comp (ZMod.equivPi N (NeZero.ne _)).toRingHom
  rw [show factorCast N (toPrime p) = f from Subsingleton.elim _ _]
  rfl

public lemma factor_ext {x y : ZMod N}
    (h : ∀ q, factorCast N q x = factorCast N q y) : x = y :=
  (ZMod.equivPi N (NeZero.ne _)).injective (funext fun p => by
    rw [← factorCast_eq, ← factorCast_eq, h])

/-- Reduction on the profinite integers. -/
public def Rhat.reduce (N : ℕ) [NeZero N] : Rhat →+* ZMod N :=
  (ZMod.equivPi N (NeZero.ne _)).symm.toRingHom.comp (RingHom.pi fun p =>
    (PadicInt.toZModPow (p := toPrime p) _).comp (Pi.evalRingHom _ (toPrime p)))

public section
namespace Rhat

lemma factor_reduce (x : Rhat) (q : Nat.Primes) :
    factorCast N q (reduce N x) = PadicInt.toZModPow _ (x q) := by
  by_cases h : (q : ℕ) ∣ N
  · let p : N.primeFactors := ⟨q, Nat.mem_primeFactors.mpr ⟨q.property, h, NeZero.ne _⟩⟩
    change factorCast N (toPrime p) _ = _
    rw [factorCast_eq, reduce, RingHom.comp_apply]
    change (ZMod.equivPi ..) ((ZMod.equivPi ..).symm _) _ = _
    rw [RingEquiv.apply_symm_apply]
    rfl
  · have : Subsingleton (ZMod ((q : ℕ)^N.factorization q)) := by
      rw [Nat.factorization_eq_zero_of_not_dvd h, pow_zero]
      infer_instance
    exact Subsingleton.elim _ _

lemma cast_pow_reduce (h : (q : ℕ)^n ∣ N) (x : Rhat) :
    ZMod.castHom h _ (reduce N x) = PadicInt.toZModPow n (x q) := by
  have hn := (q.property.pow_dvd_iff_le_factorization (NeZero.ne N)).mp h
  rw [show ZMod.castHom h (ZMod ((q : ℕ)^n)) =
    (ZMod.castHom (pow_dvd_pow _ hn) _).comp (factorCast N q) from Subsingleton.elim _ _,
    RingHom.comp_apply, factor_reduce, ← RingHom.comp_apply,
    PadicInt.zmod_cast_comp_toZModPow _ _ hn]

lemma cast_reduce (h : M ∣ N) (x : Rhat) :
    ZMod.castHom h _ (reduce N x) = reduce M x := by
  refine factor_ext fun q => ?_
  rw [factor_reduce, ← RingHom.comp_apply]
  have hd := (Nat.ordProj_dvd M q.val).trans h
  rw [show (factorCast M q).comp _ = ZMod.castHom hd _ from Subsingleton.elim _ _,
    cast_pow_reduce]

lemma reduce_pow (x : Rhat) (q : Nat.Primes) (n : ℕ) :
    reduce ((q : ℕ)^n) x = PadicInt.toZModPow n (x q) := by
  rw [← cast_reduce (dvd_refl _), cast_pow_reduce]

lemma reduce_prime (x : Rhat) (q : Nat.Primes) :
    reduce q x = PadicInt.toZMod (x q) := by
  let n := (reduce q x).val
  have hn : reduce q (n : Rhat) = reduce q x := by simp [n]
  have h₁ : reduce ((q : ℕ)^1) (n : Rhat) = reduce ((q : ℕ)^1) x := by
    rw [← cast_reduce (show (q : ℕ)^1 ∣ q by simp),
        ← cast_reduce (show (q : ℕ)^1 ∣ q by simp), hn]
  rw [reduce_pow, reduce_pow, mod_one_eq] at h₁
  simpa [n] using h₁

lemma reduce_surjective (N : ℕ) [NeZero N] : Function.Surjective (reduce N) :=
  ZMod.ringHom_surjective _

end Rhat

lemma norm_local_nat (q : Nat.Primes) (N : ℕ) [NeZero N] :
    ‖(N : ℚ_[q])‖ = (((q : ℕ) : ℝ)⁻¹)^(N.factorization q) := by
  rw [Padic.norm_eq_zpow_neg_valuation (by simp [NeZero.ne N]), Padic.valuation_natCast,
      Nat.factorization_def _ q.property, zpow_neg, zpow_natCast, inv_pow]

lemma Rhat.reduce_eq_zero (x : Rhat) :
    Rhat.reduce N x = 0 ↔ (N : Rhat) ∣ x := by
  constructor
  · intro h
    have hh (q : Nat.Primes) : ‖(x q : ℚ_[q]) / N‖ ≤ 1 := by
      rw [norm_div, div_le_one (by simp [NeZero.ne N]), norm_local_nat,
          ← mod_pow_eq_zero_norm, ← factor_reduce, h, map_zero]
    refine ⟨fun q => ⟨_, hh q⟩, funext fun q => PadicInt.ext ?_⟩
    simp [mul_div_cancel₀, NeZero.ne N]
  · rintro ⟨y, rfl⟩
    simp

namespace Uhat

/-- Underlying profinite integer. -/
@[expose] def val : Uhat →* Rhat where
  toFun a q := a q
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma val_apply (a : Uhat) (q) : val a q = a q := rfl

lemma val_injective : Function.Injective val :=
  fun _ _ h => funext fun q => Units.ext (congrFun h q)

/-- Comparison with units. -/
@[expose] def units : Uhat ≃* Rhatˣ where
  toFun := MonoidHom.toHomUnits val
  invFun u q := Units.map (Pi.evalMonoidHom _ q) u
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := Units.ext rfl

@[simp] lemma coe_units (a : Uhat) : (units a : Rhat) = val a := rfl

/-- Reduction of profinite units. -/
def reduce (N : ℕ) [NeZero N] : Uhat →* (ZMod N)ˣ :=
  (Units.map (Rhat.reduce N).toMonoidHom).comp units.toMonoidHom

lemma coe_reduce (a : Uhat) :
    (reduce N a : ZMod N) = Rhat.reduce N (val a) := by rfl

lemma cast_reduce (h : M ∣ N) (a : Uhat) :
    ZMod.unitsMap h (reduce N a) = reduce M a := by
  exact Units.ext (Rhat.cast_reduce h (val a))

lemma reduce_pow (a : Uhat) (q : Nat.Primes) (n : ℕ) :
    reduce ((q : ℕ)^n) a = reduceUnitN q n (a q) := by
  exact Units.ext (Rhat.reduce_pow (val a) q n)

lemma reduce_prime (a : Uhat) (q : Nat.Primes) :
    reduce q a = reduceUnit q (a q) := by
  exact Units.ext (Rhat.reduce_prime (val a) q)

end Uhat

namespace Khat

/-- Entry as profinite integer. -/
@[expose] def entry (k : Khat) (i j : Fin 2) : Rhat :=
  fun q => k q i j

@[simp] lemma entry_apply (k : Khat) (i j) (q) : entry k i j q = k q i j := rfl

lemma det_eq (k : Khat) :
    Uhat.val k.det = k.entry 0 0 * k.entry 1 1 - k.entry 0 1 * k.entry 1 0 :=
  funext fun q => GL2.det_eq (k q)

@[simp] lemma entry_one (i j) :
    entry 1 i j = if i = j then 1 else 0 := by
  funext q; by_cases h : i=j <;> simp [h]

lemma entry_mul (k l : Khat) (i j) :
    entry (k*l) i j = k.entry i 0 * l.entry 0 j + k.entry i 1 * l.entry 1 j :=
  funext fun q => GL2.mul_apply (k q) (l q) i j

/-- Comparison as GL₂ of profinite integers. -/
def gl2 : Khat ≃* GL2 Rhat where
  toFun k := GL2.mk (Matrix.of k.entry) (by
    simp only [Matrix.det_fin_two, Matrix.of_apply, ← det_eq]
    exact (Uhat.units k.det).isUnit)
  invFun g q := GL2.map (Pi.evalRingHom _ q) g
  left_inv k := funext fun _ => GL2.ext fun _ _ => rfl
  right_inv g := GL2.ext fun _ _ => rfl
  map_mul' k l := GL2.ext fun i j => by rw [GL2.mul_apply]; exact entry_mul k l i j

@[simp] lemma gl2_apply (k : Khat) (i j) :
    k.gl2 i j = k.entry i j := by rfl

@[simp] lemma gl2_symm (g : GL2 Rhat) (q) :
    gl2.symm g q = GL2.map (Pi.evalRingHom _ q) g := by rfl

@[simp] lemma det_gl2 (k : Khat) : k.gl2.det = Uhat.units k.det := by
  apply Units.ext; simp [GL2.det_eq, det_eq]

/-- Reduction. -/
def reduce (N : ℕ) [NeZero N] : Khat →* GL2 (ZMod N) :=
  (GL2.map (Rhat.reduce N)).comp gl2.toMonoidHom

lemma reduce_apply (k : Khat) (i j) :
    reduce N k i j = Rhat.reduce N (k.entry i j) := by rfl

@[simp] lemma det_reduce (k : Khat) :
    (reduce N k).det = Uhat.reduce N k.det := by
  apply Units.ext
  simp [GL2.det_eq, reduce_apply, Uhat.coe_reduce, det_eq]

lemma cast_reduce (h : M ∣ N) (k : Khat) :
    GL2.map (ZMod.castHom h _) (reduce N k) = reduce M k :=
  GL2.ext fun i j => by rw [GL2.map_apply, reduce_apply, Rhat.cast_reduce, reduce_apply]

lemma reduce_pow (k : Khat) (q : Nat.Primes) (n : ℕ) :
    reduce ((q : ℕ)^n) k = reduceKn q n (k q) :=
  GL2.ext fun i j => by simp [reduce_apply, Rhat.reduce_pow]

lemma reduce_prime (k : Khat) (q : Nat.Primes) :
    reduce q k = reduceK q (k q) :=
  GL2.ext fun i j => by simp [reduce_apply, Rhat.reduce_prime]

lemma factor_reduce (k : Khat) (q : Nat.Primes) :
    GL2.map (factorCast N q) (reduce N k) =
      reduceKn q (N.factorization q) (k q) :=
  GL2.ext fun i j => by simp [reduce_apply, Rhat.factor_reduce]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.GL2.factor_ext {g h : GL2 (ZMod N)}
    (he : ∀ q, GL2.map (factorCast N q) g = GL2.map (factorCast N q) h) : g = h :=
  GL2.ext fun i j => Auto.factor_ext fun q => congrArg (fun m : GL2 _ => m i j) (he q)

lemma reduce_surjective (N : ℕ) [NeZero N] : Function.Surjective (reduce N) := by
  intro g
  choose k hk using fun q => reduceKn_surjective _ (GL2.map (factorCast N q) g)
  exact ⟨k, GL2.factor_ext fun q => by rw [factor_reduce, hk]⟩

@[expose] def upper (x : Rhat) : Khat := fun q => GL2.upper (x q)

@[simp] lemma upper_apply (x : Rhat) (q) : upper x q = GL2.upper (x q) := rfl

@[simp] lemma gl2_upper (x : Rhat) : gl2 (upper x) = GL2.upper x := by
  apply gl2.symm.injective
  rw [MulEquiv.symm_apply_apply]
  funext q
  simp

@[simp] lemma det_upper (x : Rhat) : det (upper x) = 1 :=
  funext fun _ => GL2.det_upper _

@[simp] lemma upper_zero : upper 0 = 1 :=
  funext fun _ => GL2.upper_zero

lemma upper_add (x y : Rhat) : upper (x+y) = upper x * upper y :=
  funext fun _ => GL2.upper_add _ _

@[simp] lemma inv_upper (x : Rhat) : (upper x)⁻¹ = upper (-x) :=
  funext fun _ => GL2.inv_upper _

@[simp] lemma reduce_upper (x : Rhat) :
    reduce N (upper x) = GL2.upper (Rhat.reduce N x) := by
  change GL2.map _ (gl2 _) = _
  simp

@[expose] def lower (x : Rhat) : Khat := fun q => GL2.lower (x q)

@[simp] lemma lower_apply (x : Rhat) (q) : lower x q = GL2.lower (x q) := rfl

@[simp] lemma gl2_lower (x : Rhat) : gl2 (lower x) = GL2.lower x := by
  apply gl2.symm.injective
  rw [MulEquiv.symm_apply_apply]
  funext q
  simp

@[simp] lemma det_lower (x : Rhat) : det (lower x) = 1 :=
  funext fun _ => GL2.det_lower _

@[simp] lemma lower_zero : lower 0 = 1 :=
  funext fun _ => GL2.lower_zero

lemma lower_add (x y : Rhat) : lower (x+y) = lower x * lower y :=
  funext fun _ => GL2.lower_add _ _

@[simp] lemma inv_lower (x : Rhat) : (lower x)⁻¹ = lower (-x) :=
  funext fun _ => GL2.inv_lower _

@[simp] lemma reduce_lower (x : Rhat) :
    reduce N (lower x) = GL2.lower (Rhat.reduce N x) := by
  change GL2.map _ (gl2 _) = _
  simp

lemma diag_self (a : Uhat) : diag a a = scalar a :=
  funext fun _ => GL2.diag_self _

@[simp] lemma gl2_diag (a d : Uhat) :
    gl2 (diag a d) = GL2.diag (Uhat.units a) (Uhat.units d) := by
  apply gl2.symm.injective
  rw [MulEquiv.symm_apply_apply]
  funext q
  rw [diag_apply, gl2_symm, GL2.map_diag]
  rfl

@[simp] lemma gl2_scalar (a : Uhat) :
    gl2 (scalar a) = GL2.scalar (Uhat.units a) := by
  rw [← diag_self, gl2_diag, GL2.diag_self]

@[simp] lemma reduce_diag (a d : Uhat) :
    reduce N (diag a d) = GL2.diag (Uhat.reduce N a) (Uhat.reduce N d) := by
  change GL2.map _ (gl2 _) = _
  rw [gl2_diag, GL2.map_diag]
  rfl

@[simp] lemma reduce_scalar (a : Uhat) :
    reduce N (scalar a) = GL2.scalar (Uhat.reduce N a) := by
  rw [← diag_self, reduce_diag, GL2.diag_self]

lemma reduce_surjective_det (g : GL2 (ZMod N)) (a : Uhat)
    (ha : Uhat.reduce N a = g.det) :
    ∃ k, reduce N k = g ∧ k.det = a := by
  obtain ⟨k, rfl⟩ := reduce_surjective N g
  exact ⟨diag (a * k.det⁻¹) 1 * k, by simp [ha], by simp⟩

end Khat

lemma Uhat.reduce_surjective (N : ℕ) [NeZero N] :
    Function.Surjective (Uhat.reduce N) := by
  intro a
  obtain ⟨k, hk⟩ := Khat.reduce_surjective N (GL2.diag a 1)
  exact ⟨k.det, by rw [← Khat.det_reduce, hk, GL2.det_diag, mul_one]⟩

namespace Level

lemma mem_principal (k : Khat) :
    k ∈ (principal N).compact ↔ Khat.reduce N k = 1 := by
  simp only [mem_compact, principal_apply, LocalLevel.mem_ball, ← Khat.factor_reduce]
  constructor
  · exact fun h => GL2.factor_ext fun q => by rw [h, map_one]
  · intro h q; rw [h, map_one]

lemma principal_compact (N : ℕ) [NeZero N] :
    (principal N).compact = (Khat.reduce N).ker := by
  ext; exact mem_principal _

lemma include_mem_principal (k : Khat) :
    includeG k ∈ (principal N).sub ↔ Khat.reduce N k = 1 :=
  mem_principal _

lemma mem_kZero (k : Khat) :
    k ∈ (kZero N).compact ↔ Khat.reduce N k 1 0 = 0 := by
  rw [mem_compact]
  simp only [kZero_apply, LocalLevel.mem_borel, Khat.reduce_apply]
  simp only [← Khat.entry_apply k, ← Rhat.factor_reduce]
  constructor
  · exact fun h => factor_ext fun q => by rw [h, map_zero]
  · intro h q; rw [h, map_zero]

lemma kZero_compact (N : ℕ) [NeZero N] :
    (kZero N).compact = (GL2.borel _).comap (Khat.reduce N) := by
  ext; exact mem_kZero _

lemma include_mem_kZero (k : Khat) :
    includeG k ∈ (kZero N).sub ↔ Khat.reduce N k 1 0 = 0 :=
  mem_kZero _

lemma diag_mem_kZero (N : ℕ) (a d : Uhat) :
    Khat.diag a d ∈ (kZero N).compact := by
  simp [mem_compact, kZero_apply, LocalLevel.mem_borel]

lemma upper_mem_kZero (N : ℕ) (x : Rhat) :
    Khat.upper x ∈ (kZero N).compact := by
  simp [mem_compact, kZero_apply, LocalLevel.mem_borel]

lemma mem_principal_center (k : Khat) :
    k ∈ (principal N).center.compact ↔ ∃ a, Khat.reduce N k = GL2.scalar a := by
  change includeG k ∈ (principal N).center.sub ↔ _
  rw [mem_center]
  constructor
  · rintro ⟨g, hg, a, he⟩
    obtain ⟨l, rfl⟩ := le_range _ hg
    rw [← map_mul] at he
    rw [← includeG_injective he, map_mul, (include_mem_principal _).mp hg, one_mul,
        Khat.reduce_scalar]
    exact ⟨_, rfl⟩
  · rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := Uhat.reduce_surjective N a
    refine ⟨includeG (k * (Khat.scalar b)⁻¹), ?_, b, by simp⟩
    rw [include_mem_principal]
    simp [ha]

lemma reduce_eq_iff (k l : Khat) :
    Khat.reduce N k = Khat.reduce N l ↔ k⁻¹ * l ∈ (principal N).compact := by
  rw [mem_principal, map_mul, map_inv, inv_mul_eq_one]

lemma mem_compact_reduce {K : Level} (h : principal N ≤ K) (k : Khat) :
    k ∈ K.compact ↔ Khat.reduce N k ∈ K.compact.map (Khat.reduce N) := by
  constructor
  · exact fun hk => ⟨k, hk, rfl⟩
  · rintro ⟨l, hl, he⟩
    simpa using K.compact.mul_mem hl (compact_mono h ((reduce_eq_iff _ _).mp he))

end Level

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto
