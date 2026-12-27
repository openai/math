module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate.Reduction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Criteria
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic.Fin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cocart.Coinv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.WeightsAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EchoAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.FiniteTypeZ.Samples
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseDerived

/-!
# Construction of the pushforward packet

Assembly from the étale theory: realization, ambidexterity, weights and
trace formula. Includes passing through to direct summands.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory BSDSpec.Moon BSDSpec.Abelian BSDSpec.Trace
open Land Box

variable {k K : Type} [Field k] [Field K] [Countable k] [Countable K] [Algebra K k]
variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {w d : ℕ}
variable {V : Rho (Galois k)}
variable {X B : Land} {η : spec k ⟶ X} {θ : spec K ⟶ B} {g : X ⟶ B}

/-! ## Realizing the coefficients and making the pushforward lisse -/

structure Realized (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (w d : ℕ)
    (V : Rho (Galois k))
    (η : spec k ⟶ X) (θ : spec K ⟶ B) (g : X ⟶ B) where
  stage : Stage ℓ d η θ g
  input : Input η.scm ℓ w V
  A : Box X
  s : Pin k
  t : Pin K
  system : IntegralSystem ℓ A
  colour : Coloured V (rho s (system.adic.pull η) 0)
  split : Split V (rho s (system.adic.pull η) 0)
  lisse : (K! g A).Lisse

private theorem prepare (st : Stage ℓ d η θ g) (inp : Input η.scm ℓ w V) :
    ∃ (X' B' : Land) (η' : spec k ⟶ X') (θ' : spec K ⟶ B') (g' : X' ⟶ B')
      (i : X' ⟶ X) (j : B' ⟶ B),
      Op j ∧ PB i g' g j ∧ η' ≫ i = η ∧ θ' ≫ j = θ ∧
      Nonempty (Realized ℓ w d V η' θ' g') := by
  have := st.aff
  let s := Pin.std k
  -- Enlarge V to a lisse integral system
  obtain ⟨A, a, col, u, v, retr⟩ :=
    realizer s st.model.toNormalGeneric inp.semi inp.weak inp.unram
  -- Push with compact support; arrange lissity
  have dpush := a.adic.K st.inv st.chart.compact
  obtain ⟨U, j, hj, hi, l⟩ := dpush.strat (𝟙 _) st.base.model.integral
  obtain ⟨B', e, he, hn, ha, -⟩ :=
    affine_refine (B := U) ⊤ Set.univ_nonempty
  obtain ⟨X', i, z, y, f, sq, hz, hy, st'⟩ :=
    st.restrict _ (he.comp hj)
  have := (he.comp hj).bc sq.flip
  have := st.model.ft
  have := st'.model.ft
  -- Using strict functoriality at the generic point
  subst η
  refine ⟨_, _, _, _, _, _, _, he.comp hj, sq, rfl, hy,
    ⟨st', inp.shrink i.scm (comp_scm ..).symm, pull i A, s, Pin.std K, a.pull i, col,
      ⟨_, _, u.isIntertwining, v.isIntertwining, retr⟩, ?_⟩⟩
  exact (lisse_iso ((K_bc st.inv st.chart.compact sq).go a.adic.primary)).mp (l.pull e)

namespace Realized

variable (r : Realized ℓ w d V η θ g)

abbrev W : Rho (Galois k) := rho r.s (r.system.adic.pull η) 0

theorem adic : Adic ℓ (K! g r.A) :=
  r.system.adic.K r.stage.inv r.stage.chart.compact

abbrev N (i : ℕ) : Rho (Galois K) := rho r.t (r.adic.pull θ) i

/-- Pair of endomorphisms on generic stalks induced by one coefficient endomorphism. -/
def pair {z : r.A ⟶ r.A} (dz : Deg 0 z) : Pair r.W r.N :=
  ⟨rmap ℓ (η r.s.pt) 0 dz, fun i => rmap ℓ (θ r.t.pt) i (dz.km g)⟩

end Realized

/-! ## Top compact pushforward and coinvariants -/

namespace Realized

variable (r : Realized ℓ w d V η θ g)

-- Over the generic point of the base, get the adjunction arrow with
-- target using the restriction of our global compact pushforward.
private theorem adjoint {P : Land} {a : P ⟶ X} {f : P ⟶ spec K} (sq : PB a f g θ) :
    let v := r.stage.inv.pull θ
    ∃ u : pull a r.A ⟶ pull f (twist v d (pull θ (K! g r.A))),
      Cocart f u ↑(2*d : ℕ) ∧
      ∀ z : r.A ⟶ r.A, u ≫ pb f (Box.Tate v d ◁[ℓ] pb θ (km g z)) = pb a z ≫ u := by
  intro v
  have chart := r.stage.chart.bc sq
  let b := K_bc r.stage.inv r.stage.chart.compact sq
  have h := r.system.adic.primary
  have hp := h.pull a
  let u := bieye v chart hp ≫ pb f (Box.Tate v d ◁[ℓ] inv (b.go h))
  refine ⟨u, ?_, ?_⟩
  · push_cast
    exact (bieye_cocart v chart hp).base₀ ((b.deg h).inv₀.whiskerLeft ℓ _)
  · intro z
    dsimp only [u]
    rw [Category.assoc, ← pb_comp, ← Box.whiskerLeft_comp, ← b.inv_natural h h z,
      Box.whiskerLeft_comp, pb_comp, bieye_natural_assoc _ _ hp hp]

theorem projection :
    ∃ p : r.W →ₗ[ℂ] r.N (2*d),
      Projects (res K k) r.W ((r.N (2*d)).twist (cyclo K ℓ ^ d)) p ∧
      ∀ {z : r.A ⟶ r.A} (dz : Deg 0 z) x,
        p ((r.pair dz).1 x) = (r.pair dz).2 (2*d) (p x) := by
  obtain ⟨P, a, f, sq⟩ := r.stage.chart.sm.ft.pb θ
  obtain ⟨-, ν, eq, comm, n⟩ := r.stage.generic sq
  subst η
  obtain ⟨u, hu, natural⟩ := r.adjoint sq
  let j := GalAbs.lift K k
  have jc : j.toRingHom.comp (algebraMap _ _) = (algebraMap _ _).comp (ν ≫ f).ring := by
    rw [comm, specMap_ring]
    exact RingHom.ext fun x =>
      (j.commutes x).trans (IsScalarTower.algebraMap_apply K k _ _)
  obtain ⟨p, hp, nat⟩ := hu.coinv n _ jc (res K k)
    (fun σ x => (GalAbs.restrict_apply j σ x).symm)
    (GalAbs.restrict j).continuous r.stage.onto r.s r.t
    (r.system.adic.pull a) ((r.system.pull a).single.derived.le)
    (r.adic.pull θ) _ _
  refine ⟨p, hp, ?_⟩
  intro z dz x
  have hnat := nat _ _ (dz.pb a) ((dz.km g).pb θ) (natural z)
  change p ∘ₗ rmap ℓ (ν r.s.pt) 0 (dz.pb a) =
    rmap ℓ r.t.pt ↑(2*d : ℕ) ((dz.km g).pb θ) ∘ₗ p at hnat
  rw [rmap_pb _ _ _ _ dz, rmap_pb _ _ _ _ (dz.km g)] at hnat
  exact DFunLike.congr_fun hnat x

end Realized

/-! ## Lower-degree spectral bounds -/

variable {F : Type} [Field F] [Finite F]

omit [Algebra ℚ_[ℓ] ℂ] [Algebra K k] in
theorem sample_lift [FiniteTypeZ X.scm] (n : Model η.scm) (x : spec F ⟶ X) :
    Lift η.scm (x.scm (IsLocalRing.closedPoint F)) (Nat.card F) (atSample η.scm x.scm) := by
  rw [← CP.pow_atPt x.scm]
  exact (Classical.epsilon_spec (n.exists_lift (CP.atPt x.scm))).pow _

namespace Realized

variable (r : Realized ℓ w d V η θ g)

-- The pure bound transfers to the ℚℓ-system via conjugacy;
-- here in pointwise trace form.
private theorem upstairs (x : spec F ⟶ X) :
    ‖algebraMap ℚ_[ℓ] ℂ (chi ℓ (𝟙 (pull x r.A)))‖ ^ 2 ≤
      (r.W.dim : ℝ)^2 * (Nat.card F : ℝ) ^ (w : ℤ) := by
  have := r.stage.model.ft
  rw [chi_rho_single_id r.s r.stage.model.toNormalGeneric r.system.adic
    r.system.lives.lisse (sample_lift r.stage.model x) (r.system.single.derived _)]
  have e : (Nat.card F : ℝ) ^ (w : ℤ) =
      ((Nat.card F : ℝ) ^ ((w : ℝ)/2)) ^ 2 := by
    rw [← Real.rpow_mul_natCast (by positivity), zpow_natCast, ← Real.rpow_natCast]
    congr 1
    push_cast; ring
  rw [e, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply r.W.norm_char_le_mul
  rw [atSample, r.W.roots_pow]
  intro z hz
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hz
  obtain ⟨a, ha, σ, rfl⟩ := r.colour.roots _ _ ht
  obtain ⟨E, -, hp⟩ := r.input.good.2
  rw [norm_pow, (hp _).norm a ha σ, ← CP.pow_atPt x.scm, Nat.cast_pow,
    ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast_mul (by positivity), mul_comm]

-- Now apply weights on fibers.
private theorem downstairs [FiniteTypeZ B.scm] (i : ℕ) (y : spec F ⟶ B) :
    ∀ z ∈ (r.N i).roots (atSample θ.scm y.scm), ‖z‖ ^ 2 ≤
      (Nat.card F : ℝ) ^ ((w : ℤ) + i) := by
  obtain ⟨P, a, f, sq⟩ := r.stage.chart.sm.ft.pb y
  let bc := K_bc r.stage.inv r.stage.chart.compact sq
  let pt := (Pin.std F).pt
  rw [N, ← roots_rho _ r.stage.base.model.toNormalGeneric r.adic r.lisse
    (sample_lift r.stage.base.model y) pt, roots_iso ℓ pt (bc.deg r.system.adic.primary), add_zero]
  exact fun z => roots_norm_le (r.stage.inv.pull y) (r.stage.chart.compact.bc sq)
    (r.system.adic.pull a) ((r.system.pull a).single.derived)
    (r.system.pull a).divisible_H (fun z => r.upstairs (z ≫ a)) pt _ z

theorem bounds : Bounds θ.scm ℓ w d r.N where
  soft := rho_soft _ _ _
  unram y := rho_unram r.t _ r.stage.base.model.toNormalGeneric r.adic r.lisse _
  lower i hi y z hz := by
    have := r.stage.base.model.ft
    have t := r.downstairs i (arrow y.fromCP)
    rw [arrow_scm, atSample, CP.atPt_fromCP, CP.degPt_fromCP, pow_one] at t
    have t' : ‖z‖ ^ 2 ≤ (y.q : ℝ) ^ ((w : ℤ) + i) := t z hz
    refine le_of_sq_le_sq (t'.trans ?_) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast y.one_lt.le)
    have : (i : ℝ) + 1 ≤ 2 * d := by exact_mod_cast hi
    push_cast
    linarith

end Realized

/-! ## Trace formula with endomorphisms -/

namespace Realized

variable (r : Realized ℓ w d V η θ g)

private theorem outside {i : ℤ} (hi : i < 0 ∨ 2*d < i) :
    Subsingleton (rho r.t (r.adic.pull θ) i) := by
  apply rho_vanish
  have s := r.system.single.derived
  rcases hi with h|h
  · exact s.ge.K g _ h
  · exact (le_K_chart r.stage.inv r.stage.chart r.system.adic.primary s.le)
      _ (by simpa using h)

theorem above (i : ℕ) (h : 2*d < i) : Subsingleton (r.N i) :=
  r.outside (.inr (by exact_mod_cast h))

private theorem band (f : ℤ → ℂ) (n : ℕ) (h : ∀ i : ℤ, i < 0 ∨ n < i → f i = 0) :
    ∑ᶠ i, f i = ∑ i ∈ Finset.range (n+1), f i := by
  rw [← Finset.sum_image (s := Finset.range (n+1))
    (g := fun i : ℕ => (i : ℤ)) (f := f) (Nat.cast_injective.injOn)]
  apply finsum_eq_sum_of_support_subset
  intro i hne
  have : 0 ≤ i ∧ i ≤ n := by
    by_contra hn
    exact hne (h i (by omega))
  exact Finset.mem_image.mpr ⟨i.toNat, Finset.mem_range.mpr (by omega), by simp [this.1]⟩

variable [FiniteTypeZ X.scm] [FiniteTypeZ B.scm]
variable {z : r.A ⟶ r.A} (dz : Deg 0 z)

omit [FiniteTypeZ X.scm] in
private theorem chi_push (y : spec F ⟶ B) :
    algebraMap ℚ_[ℓ] ℂ (chi ℓ (pb y (km g z))) =
      ∑ i ∈ Finset.range (2*d+1), (-1)^i * trace θ.scm (r.N i) y.scm ((r.pair dz).2 i) := by
  rw [chi_rho r.t r.stage.base.model.toNormalGeneric r.adic r.lisse
    (sample_lift r.stage.base.model y) (dz.km g), band _ (2*d)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [zpow_natCast]
    rfl
  · intro i hi
    push_cast at hi
    have := r.outside hi
    rw [show (_ ∘ₗ _ : Module.End ℂ (rho r.t (r.adic.pull θ) i)) = 0 from
      LinearMap.ext fun _ => Subsingleton.elim .., map_zero, mul_zero]

theorem formula (y : Spec (.of F) ⟶ B.scm) :
    (∑ᶠ x : {x : Spec (.of F) ⟶ X.scm // x ≫ g.scm = y},
      trace η.scm r.W x.1 (r.pair dz).1) =
      ∑ i ∈ Finset.range (2*d+1), (-1)^i * trace θ.scm (r.N i) y ((r.pair dz).2 i) := by
  obtain ⟨y, rfl⟩ : ∃ t : spec F ⟶ B, t.scm = y := ⟨arrow y, arrow_scm _⟩
  have := r.stage.chart.sm.ft.finite_samples y
  rw [← r.chi_push, trace_fiber r.stage.inv r.stage.chart.compact r.system.adic dz,
    map_finsum _ (Set.toFinite _)]
  erw [← finsum_comp_equiv (Samples.scmEquiv g y)]
  exact finsum_congr fun x =>
    (chi_rho_single r.s r.stage.model.toNormalGeneric r.system.adic
      r.system.lives.lisse (sample_lift r.stage.model x.1)
      (r.system.single.derived _) dz).symm

end Realized

/-! ## Extracting the compact pushforward packet -/

namespace Realized

variable (r : Realized ℓ w d V η θ g)

-- Through the integral system we can use endomorphisms
-- simultaneously upstairs and downstairs.
def image : Set (Pair r.W r.N) :=
  {m | ∃ (z : r.A ⟶ r.A) (dz : Deg 0 z), r.pair dz = m}

lemma mul_mem : ∀ x ∈ r.image, ∀ y ∈ r.image, x * y ∈ r.image := by
  rintro _ ⟨z, dz, rfl⟩ _ ⟨u, du, rfl⟩
  refine ⟨_, du.comp dz, Prod.ext (rmap_comp _ _ _ du dz) (funext fun i => ?_)⟩
  exact (rmap_congr _ _ _ ((du.comp dz).km g) ((du.km g).comp (dz.km g)) (km_comp g u z)).trans
    (rmap_comp _ _ _ (du.km g) (dz.km g))

lemma one_mem : 1 ∈ r.image :=
  ⟨_, deg_id _, Prod.ext (rmap_id ..) (funext fun _ =>
    (rmap_congr _ _ _ ((deg_id _).km g) (deg_id _) (km_id g _)).trans (rmap_id ..))⟩

lemma span : r.split.e ∈ Submodule.span ℂ (Prod.fst '' r.image) := by
  have h := r.system.span r.s r.stage.model.toNormalGeneric
    (.ofLinearMap r.split.e <| by
      intro σ x
      simp only [Split.e, LinearMap.comp_apply, r.split.pmap, r.split.imap])
  refine Submodule.span_mono ?_ h
  rintro _ ⟨z, dz, rfl⟩
  exact ⟨_, ⟨z, dz, rfl⟩, rfl⟩

variable [FiniteTypeZ X.scm] [FiniteTypeZ B.scm]

include r in
theorem packet :
    ∃ M, Packet (res K k) η.scm θ.scm g.scm ℓ w d V M := by
  obtain ⟨p, hp, nat⟩ := r.projection
  -- Lift the projector onto the coefficient V.
  have := finite_family r.N r.above
  have := Rho.finite r.W
  obtain ⟨f, idem, mem⟩ := lift_idem r.image r.mul_mem r.one_mem
    r.split.e r.split.idem.eq r.span
  -- Descend the packet along the projector.
  refine packet_of_pair r.bounds hp r.split (r.split.e, f)
    (Prod.ext r.split.idem.eq idem) rfl ?_
  refine compatible_span (FiniteTypeZ.finite X.scm) ?_ mem
  rintro _ ⟨z, dz, rfl⟩
  refine ⟨?_, nat dz, fun _ _ _ => r.formula dz⟩
  intro i σ x
  exact DFunLike.congr_fun
    (rho_rmap_pb r.t θ r.adic r.adic i (dz.km g) σ).symm x

end Realized

theorem construction : Claim := by
  intro k K _ _ _ _ _ ℓ _ w d V X B η θ g st inp
  obtain ⟨X', B', z, y, f, i, j, hj, sq, hz, hy, ⟨r⟩⟩ := prepare st inp
  have := r.stage.model.ft
  have := r.stage.base.model.ft
  obtain ⟨M, hm⟩ := r.packet
  exact ⟨_, _, _, _, _, _, _, _, _, _, hj, sq, hz, hy, r.stage, hm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate
