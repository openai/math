module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Rational

/-!
# Finite adelic GL₂ and levels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Matrix Filter

namespace BSD.Modular.Auto

/-- Restricted product condition. -/
def adelicSub : Subgroup (∀ q : Nat.Primes, GL2 ℚ_[q]) where
  carrier := {g | ∀ᶠ q in cofinite, g q ∈ (includeK q).range}
  one_mem' := by
    simp only [_root_.Set.mem_ofPred_eq, Pi.one_apply]
    exact Eventually.of_forall fun _ => Subgroup.one_mem _
  mul_mem' := by
    simp only [_root_.Set.mem_ofPred_eq, Pi.mul_apply]
    intro x y hx hy
    exact (hx.and hy).mono fun _ h => Subgroup.mul_mem _ h.1 h.2
  inv_mem' := by
    simp only [_root_.Set.mem_ofPred_eq, Pi.inv_apply]
    intro x hx
    exact hx.mono fun _ h => Subgroup.inv_mem _ h

/-- Finite adelic GL₂. -/
def G : Type := adelicSub

namespace G

instance : Group G := inferInstanceAs (Group adelicSub)
instance : Inhabited G := ⟨1⟩

def tuple (g : G) : ∀ q : Nat.Primes, GL2 ℚ_[q] := g.1

instance : CoeFun G (fun _ => ∀ q : Nat.Primes, GL2 ℚ_[q]) := ⟨tuple⟩

theorem integral (g : G) : ∀ᶠ q in cofinite, g q ∈ (includeK q).range :=
  g.2

def mk (f : ∀ q : Nat.Primes, GL2 ℚ_[q])
    (hf : ∀ᶠ q in cofinite, f q ∈ (includeK q).range) : G :=
  ⟨f, hf⟩

@[simp] lemma mk_apply (f) (hf) (q) : mk f hf q = f q := rfl

@[simp] lemma one_apply (q) : (1 : G) q = 1 := rfl
@[simp] lemma mul_apply (g h : G) (q) : (g*h) q = g q * h q := rfl
@[simp] lemma inv_apply (g : G) (q) : g⁻¹ q = (g q)⁻¹ := rfl

def eval (q : Nat.Primes) : G →* GL2 ℚ_[q] where
  toFun g := g q
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma eval_apply (g : G) (q) : eval q g = g q := rfl

@[ext] lemma ext {g h : G} (e : ∀ q, g q = h q) : g = h := Subtype.ext (funext e)

lemma commute {g h : G} (hc : ∀ q, Commute (g q) (h q)) : Commute g h :=
  ext hc

end G

/-- Local factor embedding. -/
def here (q : Nat.Primes) : GL2 ℚ_[q] →* G :=
  (MonoidHom.mulSingle (fun r : Nat.Primes => GL2 ℚ_[r]) q).codRestrict adelicSub fun g => by
    change ∀ᶠ r in cofinite, Pi.mulSingle (M := fun r : Nat.Primes => GL2 ℚ_[r]) q g r ∈ _
    filter_upwards [eventually_cofinite_ne q] with r h
    simp [h]

/-- Local integral factor embedding. -/
def hereK (q : Nat.Primes) : GL2 ℤ_[q] →* G :=
  (here q).comp (includeK q)

variable {q r : Nat.Primes}

@[simp] lemma here_self (g : GL2 ℚ_[q]) : here q g q = g :=
  Pi.mulSingle_eq_same ..

@[simp] lemma here_ne (g : GL2 ℚ_[q]) (h : r ≠ q) : here q g r = 1 :=
  Pi.mulSingle_eq_of_ne h _

@[simp] lemma hereK_self (g : GL2 ℤ_[q]) : hereK q g q = includeK q g :=
  here_self _

@[simp] lemma hereK_ne (g : GL2 ℤ_[q]) (h : r ≠ q) : hereK q g r = 1 :=
  here_ne _ h

lemma here_commute {g : GL2 ℚ_[q]} {h : G}
    (hc : Commute g (h q)) : Commute (here q g) h := by
  apply G.commute
  intro r
  by_cases hr : r = q
  · subst r; simpa using hc
  · simp [hr]

lemma here_commute_of_ne (hqr : q ≠ r) (g : GL2 ℚ_[q]) (h : GL2 ℚ_[r]) :
    Commute (here q g) (here r h) :=
  here_commute (by simp [hqr])

/-- Maximal compact in product coordinates. -/
abbrev Khat := ∀ q : Nat.Primes, GL2 ℤ_[q]

def includeG : Khat →* G where
  toFun k := G.mk (fun q => includeK q (k q)) (Eventually.of_forall fun _ => ⟨_, rfl⟩)
  map_one' := G.ext fun q => map_one (includeK q)
  map_mul' _ _ := G.ext fun q => map_mul (includeK q) _ _

@[simp] lemma includeG_apply (k : Khat) (q) : includeG k q = includeK q (k q) := rfl

lemma includeG_injective : Function.Injective includeG :=
  fun _ _ e => funext fun q => includeK_injective (congrArg (G.eval q) e)

/-- Localization of rational group. -/
def ratAt (q : Nat.Primes) : GQ →* GL2 ℚ_[q] :=
  (GL2.map (Rat.castHom _)).comp GQ.toGL

@[simp] lemma ratAt_apply (g : GQ) (i j) : ratAt q g i j = g i j := rfl

/-- A criterion for membership in the maximal compact locally. -/
lemma mem_range_includeK (g : GL2 ℚ_[q]) :
    g ∈ (includeK q).range ↔ (∀ i j, ‖g i j‖ ≤ 1) ∧ ∀ i j, ‖g⁻¹ i j‖ ≤ 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [← map_inv]
    exact ⟨fun i j => (k i j).2, fun i j => (k⁻¹ i j).2⟩
  · rintro ⟨hg, hi⟩
    let A : Matrix (Fin 2) (Fin 2) ℤ_[q] := Matrix.of fun i j => ⟨g i j, hg i j⟩
    let B : Matrix (Fin 2) (Fin 2) ℤ_[q] := Matrix.of fun i j => ⟨g⁻¹ i j, hi i j⟩
    let f := RingHom.mapMatrix (m := Fin 2) (algebraMap ℤ_[q] ℚ_[q])
    have hf : Function.Injective f :=
      fun _ _ e => Matrix.ext fun i j => PadicInt.ext (Matrix.ext_iff.mpr e i j)
    have hab : A * B = 1 := hf (by
      rw [map_mul, map_one]
      exact g.gl.val_inv)
    have hba : B * A = 1 := hf (by
      rw [map_mul, map_one]
      exact g.gl.inv_val)
    exact ⟨⟨A, B, hab, hba⟩, GL2.mat_injective rfl⟩

lemma eventually_large_prime (n : ℕ) :
    ∀ᶠ q : Nat.Primes in cofinite, n < (q : ℕ) := by
  have hh : Tendsto (fun q : Nat.Primes => (q : ℕ)) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  exact hh.eventually (eventually_gt_atTop n)

private lemma integral_rat (g : GQ) :
    ∀ᶠ q in cofinite, ratAt q g ∈ (includeK q).range := by
  simp only [mem_range_includeK, ← map_inv, ratAt_apply,
             eventually_and, eventually_all]
  have H (x : ℚ) : ∀ᶠ q : Nat.Primes in cofinite, ‖(x : ℚ_[q])‖ ≤ 1 :=
    (eventually_large_prime x.den).mono fun _ h =>
      Padic.norm_rat_le_one (Nat.not_dvd_of_pos_of_lt x.den_pos h)
  exact ⟨fun _ _ => H _, fun _ _ => H _⟩

/-- Diagonal inclusion. -/
def ratG : GQ →* G where
  toFun g := G.mk (fun q => ratAt q g) (by exact integral_rat g)
  map_one' := G.ext fun q => map_one (ratAt q)
  map_mul' _ _ := G.ext fun q => map_mul (ratAt q) _ _

@[simp] lemma ratG_apply (g : GQ) (q) : ratG g q = ratAt q g := rfl

lemma ratG_injective : Function.Injective ratG := by
  intro g h he
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  exact GQ.ext fun i j => Rat.cast_injective (α := ℚ_[q])
    (congrArg (fun k : G => k q i j) he)

/-- Compact open level inside maximal compact, in product form. -/
structure Level where
  coord (q : Nat.Primes) : LocalLevel q
  full : ∀ᶠ q in cofinite, coord q = ⊤

namespace Level

instance : CoeFun Level (fun _ => ∀ q : Nat.Primes, LocalLevel q) := ⟨coord⟩

@[ext] lemma ext {K L : Level} (h : ∀ q, K q = L q) : K = L := by
  cases K; cases L
  cases funext h
  rfl

instance : SemilatticeInf Level where
  le K L := ∀ q, K q ≤ L q
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' q := (h q).trans (h' q)
  le_antisymm _ _ h h' := Level.ext fun q => le_antisymm (h q) (h' q)
  inf K L := ⟨fun q => K q ⊓ L q, (K.full.and L.full).mono fun q h =>
    show K q ⊓ L q = ⊤ by rw [h.1, h.2, inf_idem]⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' q := le_inf (h q) (h' q)

instance : OrderTop Level where
  top := ⟨fun _ => ⊤, Eventually.of_forall fun _ => rfl⟩
  le_top _ _ := le_top

instance : Inhabited Level := ⟨⊤⟩

lemma le_def {K L : Level} : K ≤ L ↔ ∀ q, K q ≤ L q := Iff.rfl

@[simp] lemma inf_apply (K L : Level) (q) :
    (K ⊓ L) q = K q ⊓ L q := rfl

@[simp] lemma top_apply (q) : (⊤ : Level) q = ⊤ := rfl

/-- Realization as subgroup of adelic group. -/
def sub (K : Level) : Subgroup G where
  carrier := {g | ∀ q, g q ∈ (K q).image}
  one_mem' q := (K q).image.one_mem
  mul_mem' {_ _} hg hh q := (K q).image.mul_mem (hg q) (hh q)
  inv_mem' {_} hg q := (K q).image.inv_mem (hg q)

lemma mem_sub {K : Level} {g : G} :
    g ∈ K.sub ↔ ∀ q, g q ∈ (K q).image := Iff.rfl

lemma sub_mono : Monotone sub := by
  intro K L h g hg q
  exact Subgroup.map_mono (h q) (hg q)

@[simp] lemma include_mem (K : Level) (g : Khat) :
    includeG g ∈ K.sub ↔ ∀ q, g q ∈ (K q).sub := by
  simp [mem_sub]

@[simp] lemma here_mem (K : Level) (g : GL2 ℚ_[q]) :
    here q g ∈ K.sub ↔ g ∈ (K q).image := by
  constructor
  · intro h; simpa using h q
  · intro h r
    by_cases hr : r = q
    · subst r; simpa using h
    · rw [here_ne _ hr]; exact (K r).image.one_mem

@[simp] lemma hereK_mem (K : Level) (g : GL2 ℤ_[q]) :
    hereK q g ∈ K.sub ↔ g ∈ (K q).sub := by
  simp [hereK]

lemma sub_top : (⊤ : Level).sub = includeG.range := by
  ext g
  constructor
  · intro hg
    have H (q : Nat.Primes) : ∃ k, includeK q k = g q :=
      (⊤ : Level) q |>.le_image (hg q)
    choose k hk using H
    exact ⟨k, G.ext hk⟩
  · rintro ⟨k, rfl⟩
    rw [include_mem]
    intro q
    rw [top_apply, LocalLevel.sub_top]
    exact Subgroup.mem_top _

/-- Change local level at one prime. -/
def update (K : Level) (q : Nat.Primes) (L : LocalLevel q) : Level where
  coord := Function.update K.coord q L
  full := by
    filter_upwards [eventually_cofinite_ne q, K.full] with r h hr
    simpa [h] using hr

@[simp] lemma update_self (K : Level) (q : Nat.Primes) (L : LocalLevel q) :
    K.update q L q = L := Function.update_self ..

@[simp] lemma update_ne (K : Level) (L : LocalLevel q) (h : r ≠ q) :
    K.update q L r = K r := Function.update_of_ne h ..

lemma eventually_factorization_zero (N : ℕ) :
    ∀ᶠ q : Nat.Primes in cofinite, N.factorization q = 0 := by
  filter_upwards [eventually_large_prime N] with q h
  rcases N.eq_zero_or_pos with rfl | hp
  · simp
  · exact Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hp h)

/-- Principal congruence level (top at N=0). -/
def principal (N : ℕ) : Level where
  coord q := LocalLevel.ball q (N.factorization q)
  full := by
    filter_upwards [eventually_factorization_zero N] with q h
    simp [h]

/-- Upper triangular mod N (top at N=0). -/
def kZero (N : ℕ) : Level where
  coord q := LocalLevel.borel q (N.factorization q)
  full := by
    filter_upwards [eventually_factorization_zero N] with q h
    simp [h]

lemma principal_le_kZero (N : ℕ) : principal N ≤ kZero N :=
  fun _ => LocalLevel.ball_le_borel _

/-- Level contains scalar units everywhere. -/
def Centered (K : Level) : Prop := ∀ q, (K q).Centered

lemma top_centered : (⊤ : Level).Centered :=
  fun _ => LocalLevel.top_centered

lemma kZero_centered (N : ℕ) : (kZero N).Centered :=
  fun _ => LocalLevel.borel_centered _

def center (K : Level) : Level where
  coord q := (K q).center
  full := K.full.mono fun q h => top_unique (h ▸ (K q).le_center)

lemma le_center (K : Level) : K ≤ K.center := fun _ => LocalLevel.le_center _

lemma centered_center (K : Level) : K.center.Centered :=
  fun _ => LocalLevel.centered_center _

end Level

/-- Our fixed auxiliary prime for "neat" levels, in both launches. -/
def prime3 : Nat.Primes := ⟨3, Nat.prime_three⟩

/-- Largest level used for cofreeness. Scalar mod 3. -/
def neat : Level := (⊤ : Level).update prime3 (LocalLevel.ball prime3 1).center

lemma neat_centered : neat.Centered := by
  intro q
  by_cases h : q = prime3
  · subst q; simpa [neat] using LocalLevel.centered_center (LocalLevel.ball prime3 1)
  · simp [neat, h]

end BSD.Modular.Auto

end OAI.NumberTheory.BirchSwinnertonDyer
