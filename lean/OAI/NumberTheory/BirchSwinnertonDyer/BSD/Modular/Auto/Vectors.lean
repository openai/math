module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Hecke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.LevelAPI

/-!
# Vector predicate API

* Operations on fixed vectors; localized analogues for a single prime
  (here "local" means at that factor of G, not Hecke localization).
* For smooth vectors, `Smooth.fixed_iff` local-to-global fixed criterion.
* Additive closure and submodule bundles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Modular.Auto

variable {V : Type*} {K L : Level} {q : Nat.Primes} {D E : LocalLevel q}
variable {x : V}

section
variable [MulAction G V]

lemma Fixed.smul_eq (hx : Fixed K x) {g h : G} (he : g⁻¹ * h ∈ K.sub) :
    g • x = h • x :=
  coset_smul_eq hx he

lemma Fixed.conjugate (hx : Fixed K x) {g : G}
    (hg : ∀ a ∈ L.sub, g⁻¹ * a * g ∈ K.sub) :
    Fixed L (g • x) := by
  intro a ha
  rw [← mul_smul]
  exact (hx.smul_eq (by rw [← mul_assoc]; exact hg a ha)).symm

lemma Fixed.translate (hx : Fixed K x) {g : G}
    (hg : g ∈ Subgroup.normalizer K.sub) :
    Fixed K (g • x) :=
  hx.conjugate fun a ha => (Subgroup.mem_normalizer_iff''.mp hg a).mp ha

lemma Fixed.include_translate [K.compact.Normal] (hx : Fixed K x) (k : Khat) :
    Fixed K (includeG k • x) :=
  hx.translate <| K.top_le_normalizer (by rw [Level.sub_top]; exact ⟨_, rfl⟩)

lemma Smooth.translate' (hx : Smooth x) (g : G) : Smooth (g • x) := by
  obtain ⟨K, hx⟩ := hx
  obtain ⟨L, h⟩ := K.shrink_sub g
  exact ⟨L, hx.conjugate h⟩

lemma Fixed.center (hx : Fixed K x) (hc : Central x) :
    Fixed K.center x := by
  intro g hg
  obtain ⟨h, hh, a, rfl⟩ := Level.mem_center.mp hg
  rw [mul_smul, hc _ (include_scalar_mem_center _), hx _ hh]

namespace FixedAt

lemma image (hx : FixedAt q D x) {g : GL2 ℚ_[q]} (hg : g ∈ D.image) :
    here q g • x = x := by
  obtain ⟨k, hk, rfl⟩ := hg
  exact hx k hk

lemma spherical (hx : FixedAt q ⊤ x) (g : GL2 ℤ_[q]) :
    hereK q g • x = x :=
  hx g (by simp)

lemma smul_eq (hx : FixedAt q D x) {g h : GL2 ℚ_[q]} (he : g⁻¹ * h ∈ D.image) :
    here q g • x = here q h • x := by
  rw [smul_eq_iff_eq_inv_smul, ← mul_smul, ← map_inv, ← map_mul, hx.image he]

lemma smul_away (hx : FixedAt q D x) {g : G} (hg : g q ∈ D.image) :
    g • x = G.away q g • x := by
  calc
    g • x = (G.away q g * here q (g q)) • x := by rw [G.away_mul_here]
    _ = _ := by rw [mul_smul, hx.image hg]

lemma conjugate (hx : FixedAt q D x) {g : G}
    (hg : ∀ a ∈ E.image, (g q)⁻¹ * a * g q ∈ D.image) :
    FixedAt q E (g • x) := by
  intro a ha
  change here q _ • _ = _
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul,
      show g⁻¹ * here q (includeK q a) * g =
        here q ((g q)⁻¹ * includeK q a * g q) by
          simpa only [inv_inv, G.inv_apply] using conj_here g⁻¹ (includeK q a)]
  exact hx.image (hg _ ⟨_, ha, rfl⟩)

lemma translate (hx : FixedAt q D x) {g : G}
    (hg : g q ∈ Subgroup.normalizer D.image) :
    FixedAt q D (g • x) :=
  hx.conjugate fun a ha => (Subgroup.mem_normalizer_iff''.mp hg a).mp ha

lemma away (hx : FixedAt q D x) {g : G} (hg : g q = 1) : FixedAt q D (g • x) :=
  hx.translate (by simp [hg])

lemma hereK_translate (hx : FixedAt q D x) {k}
    (hk : k ∈ Subgroup.normalizer D.sub) :
    FixedAt q D (hereK q k • x) :=
  hx.translate (by simpa [D.include_normalizer] using hk)

lemma center (hx : FixedAt q D x) (hc : Central x) :
    FixedAt q D.center x := by
  intro g hg
  obtain ⟨h, hh, a, rfl⟩ := (D.mem_center g).mp hg
  rw [map_mul, mul_smul, hc, hx _ hh]
  simp only [hereK, MonoidHom.comp_apply, includeK_scalar]
  exact here_scalar_mem_center _

end FixedAt

lemma Fixed.update (hx : Fixed K x) (hq : FixedAt q D x) :
    Fixed (K.update q D) x := by
  intro g hg
  rw [hq.smul_away (Level.mem_update.mp hg).1, hx _ (Level.away_mem hg)]

lemma Fixed.fixedAt (hx : Fixed K x) (h : K q = D) : FixedAt q D x :=
  h ▸ hx.here q

lemma Smooth.fixed_iff (hx : Smooth x) :
    Fixed K x ↔ ∀ q, FixedAt q (K q) x := by
  refine ⟨Fixed.here, ?_⟩
  obtain ⟨L, hx⟩ := hx
  intro ha g hg
  let S := {q | L q ≠ ⊤}
  rw [← G.cut_mul_cut_compl S g, mul_smul, hx (G.cut Sᶜ g)]
  · refine G.cut_induction (P := fun g => g • x = x) (one_smul _ _)
      (fun hu hv => by rw [mul_smul, hv, hu]) L.full ?_
    exact fun q _ => (ha q).image (hg q)
  · intro q
    by_cases h : L q = ⊤
    · rw [h, LocalLevel.image_top, G.cut_mem _ (by simp [S, h])]
      exact LocalLevel.le_image (hg q)
    · simp [S, h]

lemma Smooth.principal (hx : Smooth x) :
    ∃ N : ℕ, N ≠ 0 ∧ Fixed (Level.principal N) x := by
  obtain ⟨K, hx⟩ := hx
  obtain ⟨N, hN, h⟩ := K.exists_principal_le
  exact ⟨N, hN, hx.mono h⟩

end

section
variable [AddCommGroup V] [DistribMulAction G V]

@[simp] lemma Smooth.zero : Smooth (0 : V) := ⟨⊤, .zero⟩

lemma Smooth.neg (hx : Smooth x) : Smooth (-x) :=
  Exists.imp (fun _ h => Fixed.neg h) hx

lemma Smooth.smul {R : Type*} [SMul R V] [SMulCommClass G R V]
    (hx : Smooth x) (a : R) : Smooth (a • x) :=
  Exists.imp (fun _ h => Fixed.smul h a) hx

/-! ## Submodule bundles -/

variable {p : Nat.Primes} {t : Packet p} {y : V} {ι : Type*}

variable (R : Type*) [Semiring R] [Module R V] [SMulCommClass G R V]

lemma Fixed.sub (hx : Fixed K x) (hy : Fixed K y) :
    Fixed K (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

variable (V) in
def fixedSpace (K : Level) : Submodule R V where
  carrier := {x | Fixed K x}
  zero_mem' := .zero
  add_mem' hx hy := Fixed.add hx hy
  smul_mem' _ _ hx := Fixed.smul hx _

@[simp] lemma mem_fixedSpace : x ∈ fixedSpace V R K ↔ Fixed K x := Iff.rfl

lemma Fixed.sum {s : Finset ι} {f : ι → V} (h : ∀ i ∈ s, Fixed K (f i)) :
    Fixed K (∑ i ∈ s, f i) :=
  (fixedSpace V ℤ K).sum_mem h

lemma FixedAt.sub (hx : FixedAt q D x) (hy : FixedAt q D y) :
    FixedAt q D (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

variable (V) in
def fixedAtSpace (q : Nat.Primes) (D : LocalLevel q) : Submodule R V where
  carrier := {x | FixedAt q D x}
  zero_mem' := .zero
  add_mem' hx hy := FixedAt.add hx hy
  smul_mem' _ _ hx := FixedAt.smul hx _

@[simp] lemma mem_fixedAtSpace : x ∈ fixedAtSpace V R q D ↔ FixedAt q D x := Iff.rfl

lemma FixedAt.sum {s : Finset ι} {f : ι → V} (h : ∀ i ∈ s, FixedAt q D (f i)) :
    FixedAt q D (∑ i ∈ s, f i) :=
  (fixedAtSpace V ℤ q D).sum_mem h

lemma NewAt.sub (hx : NewAt q x) (hy : NewAt q y) :
    NewAt q (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

variable (V) in
def newSpace (q : Nat.Primes) : Submodule R V where
  carrier := {x | NewAt q x}
  zero_mem' := .zero
  add_mem' hx hy := NewAt.add hx hy
  smul_mem' _ _ hx := NewAt.smul hx _

@[simp] lemma mem_newSpace : x ∈ newSpace V R q ↔ NewAt q x := Iff.rfl

lemma NewAt.sum {s : Finset ι} {f : ι → V} (h : ∀ i ∈ s, NewAt q (f i)) :
    NewAt q (∑ i ∈ s, f i) :=
  (newSpace V ℤ q).sum_mem h

lemma Smooth.sub (hx : Smooth x) (hy : Smooth y) :
    Smooth (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

variable (V) in
def smoothSpace : Submodule R V where
  carrier := {x | Smooth x}
  zero_mem' := .zero
  add_mem' hx hy := Smooth.add hx hy
  smul_mem' _ _ hx := Smooth.smul hx _

@[simp] lemma mem_smoothSpace : x ∈ smoothSpace V R ↔ Smooth x := Iff.rfl

lemma Smooth.sum {s : Finset ι} {f : ι → V} (h : ∀ i ∈ s, Smooth (f i)) :
    Smooth (∑ i ∈ s, f i) :=
  (smoothSpace V ℤ).sum_mem h

lemma Central.sub (hx : Central x) (hy : Central y) :
    Central (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

variable (V) in
def centralSpace : Submodule R V where
  carrier := {x | Central x}
  zero_mem' := .zero
  add_mem' hx hy := Central.add hx hy
  smul_mem' _ _ hx := Central.smul hx _

@[simp] lemma mem_centralSpace : x ∈ centralSpace V R ↔ Central x := Iff.rfl

lemma Central.sum {s : Finset ι} {f : ι → V} (h : ∀ i ∈ s, Central (f i)) :
    Central (∑ i ∈ s, f i) :=
  (centralSpace V ℤ).sum_mem h

lemma Localized.sub (hx : Localized t x) (hy : Localized t y) :
    Localized t (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

variable (V) in
def locSpace (t : Packet p) : Submodule R V where
  carrier := {x | Localized t x}
  zero_mem' := .zero
  add_mem' hx hy := Localized.add hx hy
  smul_mem' _ _ hx := Localized.smul hx _

@[simp] lemma mem_locSpace : x ∈ locSpace V R t ↔ Localized t x := Iff.rfl

lemma Localized.sum {s : Finset ι} {f : ι → V} (h : ∀ i ∈ s, Localized t (f i)) :
    Localized t (∑ i ∈ s, f i) :=
  (locSpace V ℤ t).sum_mem h

/-! ## Transfers and compact orbits -/

lemma Fixed.transfer {f : ι → G} [Fintype ι] (hx : Fixed K x)
    (hf : Reps K.sub L.sub f) :
    Fixed L (∑ i, f i • x) :=
  fun _ hg => hf.fixed_sum hx hg

end

lemma Smooth.finite_orbit [MulAction G V] (hx : Smooth x) (L : Level) :
    Set.Finite {y | ∃ g ∈ L.sub, g • x = y} := by
  obtain ⟨K, hx⟩ := hx
  obtain ⟨n, f, hf⟩ := K.reps L
  refine (Set.finite_range (fun i => f i • x)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨i, hi⟩ := hf.cover g hg
  exact ⟨i, hx.smul_eq hi⟩

end BSD.Modular.Auto

end OAI.NumberTheory.BirchSwinnertonDyer
