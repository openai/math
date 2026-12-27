module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.LocalAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Reps

/-!
# Levels API

* Coordinates and cutting into factors
* Update and representatives
* Principal, centered and neat levels
* Normalizers
* Finite index and conjugation shrinking
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Modular.Auto

variable {q r : Nat.Primes} {K L : Level} {g : G}

/-! ## Coordinates -/

lemma here_injective : Function.Injective (here q) :=
  Function.LeftInverse.injective (g := G.eval q) (fun _ => here_self _)

lemma hereK_injective : Function.Injective (hereK q) :=
  here_injective.comp includeK_injective

namespace G

@[simp] lemma pow_apply (g : G) (n : ℕ) (q) : (g^n) q = (g q)^n :=
  map_pow (eval q) g n
@[simp] lemma zpow_apply (g : G) (n : ℤ) (q) : (g^n) q = (g q)^n :=
  map_zpow (eval q) g n

lemma mem_center :
    g ∈ Subgroup.center G ↔ ∀ q : Nat.Primes, g q ∈ Subgroup.center (GL2 ℚ_[q]) := by
  simp only [Subgroup.mem_center_iff]
  constructor
  · intro hg q x
    simpa using congrArg (eval q) (hg (here q x))
  · exact fun hg x => ext fun q => hg q (x q)

/-- Keep only components in S. -/
def cut (S : Set Nat.Primes) : G →* G := by
  classical
  exact {
    toFun := fun g => mk (fun q => if q ∈ S then g q else 1) (by
      filter_upwards [g.integral] with q h
      split
      · exact h
      · exact Subgroup.one_mem _)
    map_one' := ext fun q => by simp
    map_mul' := fun g h => ext fun q => by
      by_cases hq : q ∈ S <;> simp [hq]
  }

@[simp] lemma cut_mem (g : G) {S : Set Nat.Primes} (h : q ∈ S) :
    cut S g q = g q := by simp [cut, h]

@[simp] lemma cut_notMem (g : G) {S : Set Nat.Primes} (h : q ∉ S) :
    cut S g q = 1 := by simp [cut, h]

lemma cut_mul_cut_compl (S : Set Nat.Primes) (g : G) :
    cut S g * cut Sᶜ g = g := ext fun q => by
      by_cases h : q ∈ S <;> simp [h]

lemma cut_singleton (g : G) (q : Nat.Primes) :
    cut {q} g = here q (g q) := ext fun r => by
      by_cases h : r = q
      · subst r; simp
      · simp [h]

lemma cut_induction {P : G → Prop} (one : P 1)
    (mul : ∀ {x y}, P x → P y → P (x*y))
    {S : Set Nat.Primes} (hfin : S.Finite)
    (h : ∀ q ∈ S, P (here q (g q))) :
    P (cut S g) := by
  induction S, hfin using Set.Finite.induction_on with
  | empty =>
    have e : cut ∅ g = 1 := ext fun q => by simp
    rw [e]
    exact one
  | @insert q S hq _ ih =>
    have e : cut (insert q S) g = here q (g q) * cut S g := ext fun r => by
      by_cases hr : r = q
      · subst r; simp [hq]
      · by_cases hm : r ∈ S <;> simp [hr, hm]
    rw [e]
    exact mul (h q (by simp)) (ih (fun r hr => h r (by simp [hr])))

def away (q : Nat.Primes) : G →* G := cut ({q}ᶜ)

@[simp] lemma away_self (g : G) (q) : away q g q = 1 := by simp [away]
@[simp] lemma away_ne (g : G) (h : r ≠ q) : away q g r = g r := by simp [away, h]

lemma here_mul_away (g : G) (q : Nat.Primes) :
    here q (g q) * away q g = g := by
  rw [← cut_singleton, away, cut_mul_cut_compl]

lemma away_mul_here (g : G) (q : Nat.Primes) :
    away q g * here q (g q) = g := by
  rw [← (here_commute (by simp)).eq, here_mul_away]

end G

lemma here_scalar_mem_center (a : ℚ_[q]ˣ) :
    here q (GL2.scalar a) ∈ Subgroup.center G :=
  Subgroup.mem_center_iff.mpr fun _ =>
    (here_commute (GL2.scalar_commute a _)).symm

namespace Level

lemma cut_mem (hg : g ∈ K.sub) (S : Set Nat.Primes) : G.cut S g ∈ K.sub := by
  intro q
  by_cases h : q ∈ S
  · rw [G.cut_mem _ h]; exact hg q
  · rw [G.cut_notMem _ h]; exact (K q).image.one_mem

lemma sub_le_sub : K.sub ≤ L.sub ↔ K ≤ L := by
  constructor
  · intro h q
    rw [LocalLevel.le_def]
    intro g hg
    exact (L.hereK_mem g).mp (h ((K.hereK_mem g).mpr hg))
  · exact fun h => sub_mono h

@[simp] lemma sub_inf (K L : Level) : (K ⊓ L).sub = K.sub ⊓ L.sub := by
  ext g; simp [mem_sub, forall_and]

lemma le_range (K : Level) : K.sub ≤ includeG.range := by
  rw [← sub_top]
  exact sub_mono le_top

lemma mem_sub_exists : g ∈ K.sub ↔ ∃ k : Khat, (∀ q, k q ∈ (K q).sub) ∧ includeG k = g := by
  constructor
  · intro hg
    obtain ⟨k, rfl⟩ := le_range K hg
    exact ⟨k, (K.include_mem k).mp hg, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact (K.include_mem k).mpr hk

/-- Realization as subgroup of Khat. -/
def compact (K : Level) : Subgroup Khat :=
  K.sub.comap includeG

lemma mem_compact {k : Khat} : k ∈ K.compact ↔ ∀ q, k q ∈ (K q).sub :=
  K.include_mem k

lemma compact_mono : Monotone compact :=
  fun _ _ h => Subgroup.comap_mono (sub_mono h)

lemma map_compact (K : Level) : K.compact.map includeG = K.sub :=
  Subgroup.map_comap_eq_self (le_range K)

@[simp] lemma compact_top : (⊤ : Level).compact = ⊤ := by
  ext k; simp [mem_compact]

/-! ## Update -/

variable {D E : LocalLevel q}

lemma mem_update :
    g ∈ (K.update q D).sub ↔
      g q ∈ D.image ∧ ∀ r ≠ q, g r ∈ (K r).image := by
  constructor
  · intro hg
    exact ⟨by simpa using hg q, fun r hr => by simpa [hr] using hg r⟩
  · rintro ⟨hq, hg⟩ r
    by_cases h : r = q
    · subst r; simpa using hq
    · simpa [h] using hg r h

lemma update_mono (h : K ≤ L) (h' : D ≤ E) :
    K.update q D ≤ L.update q E := by
  intro r
  by_cases hr : r = q
  · subst r; simpa using h'
  · simpa [hr] using h r

lemma update_le :
    K.update q D ≤ L ↔ D ≤ L q ∧ ∀ r ≠ q, K r ≤ L r := by
  constructor
  · intro h
    exact ⟨by simpa using h q, fun r hr => by simpa [hr] using h r⟩
  · rintro ⟨hq, h⟩ r
    by_cases hr : r = q
    · subst r; simpa using hq
    · simpa [hr] using h r hr

lemma le_update :
    K ≤ L.update q D ↔ K q ≤ D ∧ ∀ r ≠ q, K r ≤ L r := by
  constructor
  · intro h
    exact ⟨by simpa using h q, fun r hr => by simpa [hr] using h r⟩
  · rintro ⟨hq, h⟩ r
    by_cases hr : r = q
    · subst r; simpa using hq
    · simpa [hr] using h r hr

lemma update_eq (h : K q = D) : K.update q D = K :=
  Level.ext fun r => by
    by_cases hr : r = q
    · subst r; simp [h]
    · simp [hr]

@[simp] lemma update_same (K : Level) (q) : K.update q (K q) = K := update_eq rfl

@[simp] lemma update_update (K : Level) (D E : LocalLevel q) :
    (K.update q D).update q E = K.update q E :=
  Level.ext fun r => by
    by_cases hr : r = q
    · subst r; simp
    · simp [hr]

lemma update_comm (K : Level) (D : LocalLevel q) (F : LocalLevel r) (h : q ≠ r) :
    (K.update q D).update r F = (K.update r F).update q D :=
  Level.ext fun p => by
    by_cases hp : p = q
    · subst p; simp [h]
    by_cases hp' : p = r
    · subst p; simp [hp]
    simp [hp, hp']

lemma away_mem (hg : g ∈ (K.update q D).sub) : G.away q g ∈ K.sub := by
  intro r
  by_cases h : r = q
  · subst r; simp
  · simpa [h] using hg r

lemma reps_update (K : Level) {ι : Type*} {f : ι → GL2 ℤ_[q]}
    (hf : Reps D.sub E.sub f) :
    Reps (K.update q D).sub (K.update q E).sub (fun i => hereK q (f i)) where
  mem i := by simpa using hf.mem i
  inj h := hf.inj (by simpa [← map_inv, ← map_mul] using h)
  cover g hg := by
    obtain ⟨⟨k, hk, he⟩, ho⟩ := mem_update.mp hg
    obtain ⟨i, hi⟩ := hf.cover _ hk
    exact ⟨i, mem_update.mpr ⟨by simpa [← he, ← map_inv, ← map_mul] using hi,
      fun r hr => by simpa [hr] using ho r hr⟩⟩

lemma reps_here {ι : Type*} {f : ι → GL2 ℤ_[q]}
    (hf : Reps (K q).sub (L q).sub f) (h : ∀ r ≠ q, K r = L r) :
    Reps K.sub L.sub (fun i => hereK q (f i)) := by
  have he : K.update q (L q) = L := Level.ext fun r => by
    by_cases hr : r = q
    · subst r; simp
    · simpa [hr] using h r hr
  simpa [he] using reps_update K hf

/-! ## Principal levels -/

lemma principal_apply (N q) :
    principal N q = LocalLevel.ball q (N.factorization q) := rfl

lemma kZero_apply (N q) :
    kZero N q = LocalLevel.borel q (N.factorization q) := rfl

lemma principal_at {N : ℕ} (h : ¬(q : ℕ) ∣ N) :
    principal N q = ⊤ := by
  simp [principal_apply, Nat.factorization_eq_zero_of_not_dvd h]

lemma kZero_at {N : ℕ} (h : ¬(q : ℕ) ∣ N) :
    kZero N q = ⊤ := by
  simp [kZero_apply, Nat.factorization_eq_zero_of_not_dvd h]

lemma principal_le {M N : ℕ} (hN : N ≠ 0) (h : M ∣ N) :
    principal N ≤ principal M :=
  fun _ => LocalLevel.ball_anti ((Nat.factorization_le_iff_dvd
    (ne_zero_of_dvd_ne_zero hN h) hN).mpr h _)

lemma kZero_le {M N : ℕ} (hN : N ≠ 0) (h : M ∣ N) :
    kZero N ≤ kZero M :=
  fun _ => LocalLevel.borel_anti ((Nat.factorization_le_iff_dvd
    (ne_zero_of_dvd_ne_zero hN h) hN).mpr h _)

lemma exists_principal_le (K : Level) :
    ∃ N : ℕ, N ≠ 0 ∧ principal N ≤ K := by
  classical
  choose n hn using fun q => (K q).exists_ball_le
  have hs : {q | K q ≠ ⊤}.Finite := K.full
  let N := ∏ q ∈ hs.toFinset, (q : ℕ)^(n q)
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ =>
    pow_ne_zero _ q.property.ne_zero
  refine ⟨N, hN, fun q => ?_⟩
  by_cases h : K q = ⊤
  · simp [h]
  exact le_trans (LocalLevel.ball_anti ((q.property.pow_dvd_iff_le_factorization hN).mp
    (Finset.dvd_prod_of_mem _ (hs.mem_toFinset.mpr h)))) (hn q)

/-! ## Center -/

@[simp] lemma center_apply (K : Level) (q) : K.center q = (K q).center := rfl

lemma Centered.inf (hK : K.Centered) (hL : L.Centered) : (K ⊓ L).Centered :=
  fun q => (hK q).inf (hL q)

lemma Centered.mono (hK : K.Centered) (h : K ≤ L) : L.Centered :=
  fun q => (hK q).mono (h q)

lemma center_le (hL : L.Centered) : K.center ≤ L ↔ K ≤ L :=
  forall_congr' fun q => LocalLevel.center_le (hL q)

lemma Centered.center_eq (hK : K.Centered) : K.center = K :=
  Level.ext fun q => (hK q).center_eq

lemma center_mono : Monotone center :=
  fun _ _ h q => LocalLevel.center_mono (h q)

lemma Centered.update (hK : K.Centered) (hD : D.Centered) :
    (K.update q D).Centered := by
  intro r
  by_cases h : r = q
  · subst r; simpa using hD
  · simpa [h] using hK r

lemma update_center (K : Level) (D : LocalLevel q) :
    (K.update q D).center = K.center.update q D.center :=
  Level.ext fun r => by
    by_cases h : r = q
    · subst r; simp
    · simp [h]

end Level

/-- Profinite integers, concretely the product of local integers. -/
abbrev Rhat := ∀ q : Nat.Primes, ℤ_[q]

/-- Tuples of local units. -/
abbrev Uhat := ∀ q : Nat.Primes, ℤ_[q]ˣ

namespace Khat

def scalar : Uhat →* Khat where
  toFun a q := GL2.scalar (a q)
  map_one' := funext fun _ => map_one GL2.scalar
  map_mul' _ _ := funext fun _ => map_mul GL2.scalar _ _

@[simp] lemma scalar_apply (a : Uhat) (q) :
    scalar a q = GL2.scalar (a q) := rfl

def det : Khat →* Uhat where
  toFun k q := (k q).det
  map_one' := funext fun _ => map_one GL2.det
  map_mul' _ _ := funext fun _ => map_mul GL2.det _ _

@[simp] lemma det_apply (k : Khat) (q) : k.det q = (k q).det := rfl

def diag (a d : Uhat) : Khat := fun q => GL2.diag (a q) (d q)

@[simp] lemma diag_apply (a d : Uhat) (q) :
    diag a d q = GL2.diag (a q) (d q) := rfl

@[simp] lemma det_diag (a d : Uhat) : det (diag a d) = a*d :=
  funext fun _ => GL2.det_diag _ _

lemma diag_mul (a d a' d' : Uhat) :
    diag a d * diag a' d' = diag (a*a') (d*d') :=
  funext fun _ => GL2.diag_mul _ _ _ _

@[simp] lemma diag_one_one : diag 1 1 = 1 :=
  funext fun _ => GL2.diag_one_one

@[simp] lemma inv_diag (a d : Uhat) : (diag a d)⁻¹ = diag a⁻¹ d⁻¹ :=
  funext fun _ => GL2.inv_diag _ _

end Khat

lemma include_scalar_mem_center (a : Uhat) :
    includeG (Khat.scalar a) ∈ Subgroup.center G := by
  rw [G.mem_center]
  intro q
  rw [includeG_apply, Khat.scalar_apply, includeK_scalar, GL2.center_eq_range_scalar]
  exact ⟨_, rfl⟩

namespace Level

lemma Centered.scalar_mem (hK : K.Centered) (a : Uhat) :
    includeG (Khat.scalar a) ∈ K.sub :=
  (K.include_mem _).mpr fun q => hK q _

lemma mem_center :
    g ∈ K.center.sub ↔
      ∃ h ∈ K.sub, ∃ a : Uhat, h * includeG (Khat.scalar a) = g := by
  constructor
  · rw [mem_sub_exists]
    rintro ⟨k, hk, rfl⟩
    choose l hl a ha using fun q => ((K q).mem_center (k q)).mp (hk q)
    refine ⟨includeG l, (K.include_mem _).mpr hl, a, ?_⟩
    rw [← map_mul, show l * Khat.scalar a = k from funext ha]
  · rintro ⟨h, hh, a, rfl⟩
    exact K.center.sub.mul_mem (sub_mono K.le_center hh)
      (K.centered_center.scalar_mem a)

end Level

/-! ## Normalizers -/

lemma conj_here (g : G) (x : GL2 ℚ_[q]) :
    g * here q x * g⁻¹ = here q (g q * x * (g q)⁻¹) :=
  G.ext fun r => by
    by_cases h : r = q
    · subst r; simp
    · simp [h]

lemma normalizer_map_iff {A B : Type*} [Group A] [Group B] {f : A →* B}
    (hf : Function.Injective f) (H : Subgroup A) (a : A) :
    f a ∈ Subgroup.normalizer (H.map f) ↔ a ∈ Subgroup.normalizer H := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h x
    simpa [← map_mul, ← map_inv, Subgroup.mem_map_iff_mem hf] using h (f x)
  · intro h y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (h x).mp hx, by simp⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨a⁻¹ * x * a, (h _).mpr (by simpa [mul_assoc]), by simp [he, mul_assoc]⟩

lemma LocalLevel.include_normalizer (D : LocalLevel q) (x : GL2 ℤ_[q]) :
    includeK q x ∈ Subgroup.normalizer D.image ↔ x ∈ Subgroup.normalizer D.sub :=
  normalizer_map_iff includeK_injective _ _

namespace Level

lemma mem_normalizer :
    g ∈ Subgroup.normalizer K.sub ↔
      ∀ q, g q ∈ Subgroup.normalizer (K q).image := by
  simp only [Subgroup.mem_normalizer_iff]
  constructor
  · intro h q x
    simpa only [conj_here, here_mem] using h (here q x)
  · intro h x
    rw [mem_sub, mem_sub]
    exact forall_congr' fun q => h q _

@[simp] lemma here_normalizer (K : Level) (x : GL2 ℚ_[q]) :
    here q x ∈ Subgroup.normalizer K.sub ↔
      x ∈ Subgroup.normalizer (K q).image := by
  rw [mem_normalizer]
  constructor
  · intro h; simpa using h q
  · intro h r
    by_cases hr : r = q
    · subst r; simpa using h
    · simp [hr]

@[simp] lemma hereK_normalizer (K : Level) (x : GL2 ℤ_[q]) :
    hereK q x ∈ Subgroup.normalizer K.sub ↔
      x ∈ Subgroup.normalizer (K q).sub :=
  (K.here_normalizer _).trans ((K q).include_normalizer _)

lemma include_normalizer (K : Level) (k : Khat) :
    includeG k ∈ Subgroup.normalizer K.sub ↔
      k ∈ Subgroup.normalizer K.compact := by
  simpa [map_compact] using normalizer_map_iff includeG_injective K.compact k

lemma compact_normalizer {k : Khat} :
    k ∈ Subgroup.normalizer K.compact ↔
      ∀ q, k q ∈ Subgroup.normalizer (K q).sub := by
  rw [← include_normalizer, mem_normalizer]
  exact forall_congr' fun q => (K q).include_normalizer _

lemma sub_le_normalizer :
    L.sub ≤ Subgroup.normalizer K.sub ↔
      ∀ q, (L q).sub ≤ Subgroup.normalizer (K q).sub := by
  constructor
  · intro h q x hx
    exact (K.hereK_normalizer x).mp (h ((L.hereK_mem x).mpr hx))
  · intro h g hg
    obtain ⟨k, hk, rfl⟩ := mem_sub_exists.mp hg
    exact (K.include_normalizer _).mpr (compact_normalizer.mpr fun q => h q (hk q))

lemma top_le_normalizer (K : Level) [K.compact.Normal] :
    (⊤ : Level).sub ≤ Subgroup.normalizer K.sub := by
  rw [sub_top]
  rintro _ ⟨k, rfl⟩
  rw [include_normalizer, Subgroup.normalizer_eq_top]
  exact Subgroup.mem_top _

lemma compact_normal :
    K.compact.Normal ↔ ∀ q, (K q).sub.Normal := by
  constructor
  · intro h q
    have hl := sub_le_normalizer.mp (top_le_normalizer K) q
    rw [top_apply, LocalLevel.sub_top] at hl
    exact Subgroup.normalizer_eq_top_iff.mp (top_unique hl)
  · intro h
    rw [← Subgroup.normalizer_eq_top_iff]
    refine top_unique fun k _ => compact_normalizer.mpr fun q => ?_
    rw [Subgroup.normalizer_eq_top_iff.mpr (h q)]
    exact Subgroup.mem_top _

instance (N : ℕ) : (principal N).compact.Normal := by
  rw [compact_normal]
  intro q
  rw [principal_apply]
  infer_instance

instance (K : Level) [hn : K.compact.Normal] : K.center.compact.Normal := by
  rw [compact_normal]
  intro q
  rw [center_apply]
  have := compact_normal.mp hn q
  infer_instance

lemma mem_normalizer_update (h : g ∈ Subgroup.normalizer K.sub) (D : LocalLevel q)
    (hq : g q ∈ Subgroup.normalizer D.image) :
    g ∈ Subgroup.normalizer (K.update q D).sub := by
  rw [mem_normalizer] at h ⊢
  intro r
  by_cases hr : r = q
  · subst r; simpa using hq
  · simpa [hr] using h r

lemma mem_update_of_one (D : LocalLevel q) (h : g q = 1) :
    g ∈ (K.update q D).sub ↔ g ∈ K.sub := by
  rw [mem_sub, mem_sub]
  refine forall_congr' fun r => ?_
  by_cases hr : r = q
  · subst r; simp [h]
  · simp [hr]

end Level

lemma Deck.update {ι : Type*} {f : ι → G} (hf : Deck K.sub f)
    (D : LocalLevel q) (h : ∀ i, f i q = 1) :
    Deck (K.update q D).sub f where
  nonempty := hf.nonempty
  normal i := Level.mem_normalizer_update (hf.normal i) D (by simp [h])
  inj he := hf.inj ((Level.mem_update_of_one D (by simp [h])).mp he)
  mul i j := (hf.mul i j).imp fun _ => (Level.mem_update_of_one D (by simp [h])).mpr

/-! ## Neat -/

@[simp] lemma neat_self :
    neat prime3 = (LocalLevel.ball prime3 1).center :=
  Level.update_self ..

@[simp] lemma neat_ne (h : q ≠ prime3) : neat q = ⊤ :=
  Level.update_ne _ _ h

instance : neat.compact.Normal := by
  rw [Level.compact_normal]
  intro q
  by_cases h : q = prime3
  · subst q; rw [neat_self]; infer_instance
  · rw [neat_ne h, LocalLevel.sub_top]; infer_instance

lemma le_neat :
    K ≤ neat ↔ K prime3 ≤ (LocalLevel.ball prime3 1).center := by
  simp [neat, Level.le_update]

lemma update_le_neat (D : LocalLevel q) (h : q ≠ prime3) :
    K.update q D ≤ neat ↔ K ≤ neat := by
  simp [le_neat, h.symm]

lemma include_mem_neat (k : Khat) :
    includeG k ∈ neat.sub ↔ ∃ a, reduceK prime3 (k prime3) = GL2.scalar a := by
  rw [Level.include_mem, ← LocalLevel.mem_ball_one_center, ← neat_self]
  constructor
  · exact fun h => h prime3
  · intro h q
    by_cases hq : q = prime3
    · subst q; exact h
    · simp [hq]

lemma neat_eq : neat = (Level.principal 3).center := by
  refine Level.ext fun q => ?_
  rw [Level.center_apply]
  by_cases h : q = prime3
  · subst q; rw [neat_self, Level.principal_apply]
    simp [prime3, Nat.prime_three.factorization_self]
  · have hn : ¬(q : ℕ) ∣ 3 :=
      fun hh => h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property Nat.prime_three).mp hh))
    rw [neat_ne h, Level.principal_at hn, LocalLevel.center_top]

/-! ## Finite index -/

namespace Level

instance (K : Level) : K.compact.FiniteIndex := by
  let S := {q | K q ≠ ⊤}
  have : Finite S := (show S.Finite from K.full).to_subtype
  let H (q : Nat.Primes) : Subgroup Khat :=
    (K q).sub.comap (Pi.evalMonoidHom _ q)
  have : (⨅ q : S, H q).FiniteIndex :=
    Subgroup.finiteIndex_iInf (fun q => by
      unfold H
      rw [Subgroup.finiteIndex_iff, Subgroup.index_comap]
      rw [Subgroup.relIndex, ← Subgroup.finiteIndex_iff]
      infer_instance)
  refine Subgroup.finiteIndex_of_le (H := ⨅ q : S, H q) ?_
  intro k hk
  rw [mem_compact]
  intro q
  by_cases h : K q = ⊤
  · simp [h]
  · exact Subgroup.mem_iInf.mp hk ⟨q, h⟩

lemma reps (K L : Level) : ∃ n, ∃ f : Fin n → G, Reps K.sub L.sub f := by
  obtain ⟨n, f, hf⟩ := Reps.exists_fin K.compact L.compact
  exact ⟨n, _, by simpa only [map_compact] using hf.map includeG_injective⟩

instance (K L : Level) : K.sub.IsFiniteRelIndex L.sub := by
  obtain ⟨n, f, hf⟩ := K.reps L
  exact ⟨Subgroup.finiteIndex_iff.mp (hf.finite_iff.mp inferInstance)⟩

/-! ## Shrinking under conjugation -/

lemma exists_level {P : (q : Nat.Primes) → LocalLevel q → Prop}
    (h : ∀ q, ∃ D, P q D) (ht : ∀ᶠ q in cofinite, P q ⊤) :
    ∃ K : Level, ∀ q, P q (K q) ∧ (P q ⊤ → K q = ⊤) := by
  have H (q) : ∃ D, P q D ∧ (P q ⊤ → D = ⊤) := by
    by_cases hq : P q ⊤
    · exact ⟨⊤, hq, fun _ => rfl⟩
    · exact (h q).imp fun _ hd => ⟨hd, fun hp => (hq hp).elim⟩
  choose D hD using H
  exact ⟨⟨D, ht.mono fun q => (hD q).2⟩, hD⟩

lemma exists_shrink (K : Level) (g : G) :
    ∃ L : Level, ∀ q, ∀ x ∈ (L q).image, (g q)⁻¹ * x * g q ∈ (K q).image := by
  have ht : ∀ᶠ q in cofinite, ∀ x ∈ (⊤ : LocalLevel q).image,
      (g q)⁻¹ * x * g q ∈ (K q).image := by
    filter_upwards [K.full, g.integral] with q hK hg
    rw [hK, LocalLevel.image_top]
    exact fun _ hx => mul_mem (mul_mem (inv_mem hg) hx) hg
  obtain ⟨L, hL⟩ := exists_level (fun q => (K q).shrink (g q)) ht
  exact ⟨L, fun q => (hL q).1⟩

lemma shrink_sub (K : Level) (g : G) :
    ∃ L : Level, ∀ x ∈ L.sub, g⁻¹ * x * g ∈ K.sub := by
  obtain ⟨L, h⟩ := K.exists_shrink g
  exact ⟨L, fun x hx q => h q (x q) (hx q)⟩

end Level

end BSD.Modular.Auto

end OAI.NumberTheory.BirchSwinnertonDyer
