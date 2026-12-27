module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.VectorsBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.CoeffAPI

/-!
# Characteristic-zero realizations

Finite presentations produce coefficients against additive functionals.
This file proves coefficient continuity, lattice bounds, and constructs
the realization as symbols with values in any field extending Cp
(noncontinuously).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Auto Filter Topology

variable {p : Nat.Primes}

namespace Tests

theorem exists_apply_one (y : PMod p) : ∃ u : Tests p, u 1 = y := by
  obtain ⟨z,rfl⟩ := PMod.proj_surjective y
  let i := Algebra.linearMap ℚ_[p] (Cp p)
  obtain ⟨g,hg⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ_[p] (Cp p)).injective)
  refine ⟨PMod.proj p ∘ₗ (z • g).restrictScalars ℤ_[p], ?_⟩
  have eq := DFunLike.congr_fun hg 1
  simp [i] at eq
  simp [eq]

theorem separate {a b : Cp p} (h : ∀ u : Tests p, u a = u b) : a = b := by
  by_contra hab
  have trivial (y : PMod p) : y = 0 := by
    obtain ⟨u,rfl⟩ := exists_apply_one y
    rw [← inv_mul_cancel₀ (sub_ne_zero.mpr hab), mul_sub, map_sub,
      sub_eq_zero]
    exact h (pre _ u)
  exact (one_ne_zero (α := ℤ_[p])) (PMod.faithful fun y => by rw [trivial y]; simp)

end Tests

namespace Presented

variable {A : Type*} [AddCommGroup A] {x : Tests p → A}

theorem exists_coeff (h : Presented x) (f : A →+ PMod p) :
    ∃ c, ∀ u : Tests p, u c = f (x u) := by
  induction h with
  | single φ c =>
      obtain ⟨z,hz⟩ := PMod.end_scalar (f.comp φ)
      exact ⟨z • c, fun u => (u.map_smul ..).trans (hz _).symm⟩
  | add _ _ i j =>
      obtain ⟨a,ha⟩ := i
      obtain ⟨b,hb⟩ := j

      exact ⟨a+b, fun u => by simp [ha, hb]⟩

def coeff (h : Presented x) (f : A →+ PMod p) : Cp p :=
  (h.exists_coeff f).choose

theorem test_coeff (h : Presented x) (f : A →+ PMod p) (u : Tests p) :
    u (h.coeff f) = f (x u) :=
  (h.exists_coeff f).choose_spec _

private theorem coeff_single (φ : PMod p →+ A) (c : Cp p) (f : A →+ PMod p)
    {z : ℤ_[p]} (hz : ∀ y, (f.comp φ) y = z • y) :
    (single φ c).coeff f = z • c := by
  apply Tests.separate
  intro u
  rw [test_coeff, map_smul]
  exact hz _

private theorem coeff_add (hx : Presented x) {y} (hy : Presented y) (f : A →+ PMod p) :
    (hx.add hy).coeff f = hx.coeff f + hy.coeff f :=
  Tests.separate fun u => by simp [test_coeff]

theorem lattice (hx : Presented x) :
    ∃ S : Submodule ℤ_[p] (Cp p), S.FG ∧ ∀ f, hx.coeff f ∈ S := by
  induction hx with
  | single φ c =>
      refine ⟨_, Submodule.fg_span_singleton c, fun f => ?_⟩
      obtain ⟨z,hz⟩ := PMod.end_scalar (f.comp φ)
      rw [coeff_single _ _ _ hz]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  | add h h' i j =>
      obtain ⟨S,hS,m⟩ := i
      obtain ⟨T,hT,n⟩ := j
      refine ⟨_, hS.sup hT, fun f => ?_⟩
      rw [coeff_add h h']
      exact Submodule.add_mem_sup (m f) (n f)

theorem tendsto (hx : Presented x)
    {ι : Type*} {l : Filter ι} {f : ι → A →+ PMod p} {F : A →+ PMod p}
    (h : ∀ a, ∀ᶠ i in l, f i a = F a) :
    Tendsto (fun i => hx.coeff (f i)) l (𝓝 (hx.coeff F)) := by
  induction hx with
  | single φ c =>
      choose z hz using fun t => PMod.end_scalar (AddMonoidHom.comp t φ)
      have hz' : Tendsto (fun i => z (f i)) l (𝓝 (z F)) :=
        PMod.tendsto_of_smul (fun y => by
          simp only [← hz]
          exact h _)
      simp only [coeff_single _ _ _ (hz _)]
      exact hz'.smul tendsto_const_nhds
  | add h h' i j =>
      simp only [coeff_add h h']
      exact i.add j

end Presented

namespace Spectral

variable {t : Packet p}

/-- Pairing with an additive functional. -/
def coeff (f : H t →+ PMod p) : Spectral t →ₗ[Cp p] Cp p where
  toFun x := x.pres.coeff f
  map_add' x y := Tests.separate fun u => by simp [Presented.test_coeff]
  map_smul' c x := Tests.separate fun u => by
    rw [Presented.test_coeff, cp_smul_apply]
    exact (x.pres.test_coeff f (Tests.pre c u)).symm

theorem test_coeff (f : H t →+ PMod p) (x : Spectral t) (u : Tests p) :
    u (coeff f x) = f (x u) :=
  x.pres.test_coeff ..

def endpoint (g : G) (a b : OnePoint ℚ) : H t →+ PMod p :=
  (Raw.eval g a b).comp H.raw.toAddMonoidHom

theorem test_endpoint (g a b) (x : Spectral t) (u : Tests p) :
    u (coeff (endpoint g a b) x) = (x u).raw g a b :=
  test_coeff ..

/-- Realization on raw symbols. -/
def realize : Spectral t →ₗ[Cp p] Raw (Cp p) where
  toFun x := {
    val := fun g a b => coeff (endpoint g a b) x
    cocycle := fun g a b c => Tests.separate fun u => by
      simp only [map_add, test_endpoint, Raw.cocycle]
    covariant := fun r g a b => Tests.separate fun u => by
      rw [test_endpoint, test_endpoint, Raw.covariant]
    smooth' := by
      obtain ⟨K,hK⟩ := x.smooth'
      exact ⟨K, fun _ hh _ _ _ => Tests.separate fun u => by
        rw [test_endpoint, test_endpoint, Raw.shift (H.fixed_raw.mpr (hK u)) _ hh]⟩
  }

  map_add' x y := Raw.ext fun g a b => (coeff (endpoint g a b)).map_add x y
  map_smul' c x := Raw.ext fun g a b => (coeff (endpoint g a b)).map_smul c x

theorem test_realize (x : Spectral t) (u : Tests p) (g a b) :
    u (realize x g a b) = (x u).raw g a b :=
  test_endpoint ..

theorem realize_injective : Function.Injective (realize (t := t)) :=
  fun _ _ h => ext fun _ => H.raw_injective (Raw.ext fun _ _ _ => by
    rw [← test_realize, ← test_realize, h])

theorem coeff_ext {x y : Spectral t} (h : ∀ f, coeff f x = coeff f y) : x = y :=
  realize_injective (Raw.ext fun g a b => h (endpoint g a b))

theorem realize_translate (g : G) (x : Spectral t) :
    realize (g • x) = g • realize x :=
  Raw.ext fun _ _ _ => Tests.separate fun _ => by
    simp [test_realize]

variable {F : Type*} [Field F] (σ : Cp p →+* F)

/-- Change fields (e.g., realize over ℂ). -/
def over : Spectral t →+ Raw F :=
  (Raw.map σ.toAddMonoidHom).comp realize.toAddMonoidHom

theorem over_injective : Function.Injective (over (t := t) σ) := by
  intro x y h
  refine realize_injective (Raw.ext fun g a b => σ.injective ?_)
  exact congrArg (fun z : Raw F => z g a b) h

theorem over_smul (c : Cp p) (x : Spectral t) :
    over σ (c • x) = σ c • over σ x := by
  ext g a b
  change σ (realize (c • x) g a b) = σ c * σ (realize x g a b)
  simp

theorem over_translate (g : G) (x : Spectral t) :
    over σ (g • x) = g • over σ x := by
  simp [over, realize_translate, Raw.map_translate]

theorem over_fixed {x : Spectral t} {K : Level} (hx : Fixed K x) :
    Fixed K (over σ x) :=
  fun _ hg => by rw [← over_translate, hx _ hg]

theorem over_central (x : Spectral t) : Central (over σ x) :=
  fun _ hg => by rw [← over_translate, x.central _ hg]

theorem over_hecke (q : Nat.Primes) (x : Spectral t) :
    over σ (hecke q x) = hecke q (over σ x) := by
  simp [Auto.hecke_apply, Auto.up_apply, over_translate]

/-! Eigen-operator tests. -/

theorem exists_coeff_ne {x : Spectral t} (hx : x ≠ 0) :
    ∃ f, coeff f x ≠ 0 := by
  by_contra! h
  exact hx (coeff_ext fun f => by rw [h, map_zero])

theorem coeff_comp (x y : Spectral t) (T : AddMonoid.End (H t))
    (h : ∀ u, T (x u) = y u) (f : H t →+ PMod p) :
    coeff (f.comp T) x = coeff f y :=
  Tests.separate fun _ => by rw [test_coeff, test_coeff]; exact congrArg f (h _)

theorem continuous_coeff {I : Type*} [TopologicalSpace I]
    (x : Spectral t) (y : I → Spectral t) (T : I → AddMonoid.End (H t))
    (hc : ∀ i a, ∀ᶠ j in 𝓝 i, T j a = T i a)
    (h : ∀ i u, T i (x u) = y i u) (f : H t →+ PMod p) :
    Continuous (fun i => coeff f (y i)) := by
  simp only [← coeff_comp x _ _ (h _) f]
  apply continuous_iff_continuousAt.mpr
  intro i
  exact x.pres.tendsto (fun a => (hc i a).mono fun _ => congrArg f)

def Scale (x : Spectral t) (T : AddMonoid.End (H t)) (c : Cp p) : Prop :=
  ∀ u, T (x u) = (c • x) u

namespace Scale

variable {x : Spectral t} {T U : AddMonoid.End (H t)} {c d : Cp p}

theorem add (h : x.Scale T c) (h' : x.Scale U d) :
    x.Scale (T+U) (c+d) :=
  fun u => by rw [add_smul, add_apply, ← h, ← h']; rfl

theorem mul (h : x.Scale T c) (h' : x.Scale U d) :
    x.Scale (T*U) (c*d) := by
  intro u
  rw [end_mul_apply, h', cp_smul_apply, h, mul_comm c, mul_smul]
  rfl

theorem pow (h : x.Scale T c) (n : ℕ) : x.Scale (T^n) (c^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; intro u; rw [one_smul]; rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem scalar (z : ℤ_[p]) :
    x.Scale (Module.toAddMonoidEnd _ _ z) (algebraMap ℤ_[p] (Cp p) z) := by
  intro u
  rw [algebraMap_smul]
  rfl

theorem coeff_eq (h : x.Scale T c) (f : H t →+ PMod p) :
    coeff (f.comp T) x = c * coeff f x := by
  rw [coeff_comp x (c • x) T h, map_smul, smul_eq_mul]


theorem nil (h : x.Scale T c) (hx : x ≠ 0)
    (hn : ∀ a, ∃ n : ℕ, (T^n) a = 0) : ‖c‖ < 1 := by
  obtain ⟨f,hf⟩ := x.exists_coeff_ne hx
  have t : Tendsto (fun n : ℕ => coeff (f.comp (T^n)) x) atTop (𝓝 (coeff 0 x)) :=
    x.pres.tendsto (fun a => by
      obtain ⟨n,e⟩ := hn a
      filter_upwards [eventually_ge_atTop n] with m hm
      change f ((T^m) a) = 0
      rw [← Nat.sub_add_cancel hm, pow_add, end_mul_apply, e, map_zero, map_zero])
  rw [show coeff 0 x = 0 from Tests.separate fun _ => by simp [test_coeff]] at t
  simp only [(h.pow _).coeff_eq] at t
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [hf] using t.div_const (coeff f x)

end Scale

theorem finite_coeff {x : Spectral t} (hx : x ≠ 0) {ι : Type*}
    (r : ι → Cp p) (h : ∀ i, ∃ T, x.Scale T (r i)) :
    Module.Finite ℤ_[p] (Algebra.adjoin ℤ_[p] (Set.range r)) := by
  obtain ⟨f,hf⟩ := x.exists_coeff_ne hx
  have h' (c) (hc : c ∈ Algebra.adjoin ℤ_[p] (Set.range r)) :
      ∃ T, x.Scale T c := by
    induction hc using Algebra.adjoin_induction with
    | mem _ hmem =>
        obtain ⟨i,rfl⟩ := hmem
        exact h i
    | algebraMap => exact ⟨_, .scalar _⟩
    | add _ _ _ _ i j => exact ⟨_, i.choose_spec.add j.choose_spec⟩

    | mul _ _ _ _ i j => exact ⟨_, i.choose_spec.mul j.choose_spec⟩
  obtain ⟨L,hL,m⟩ := x.pres.lattice
  have := Module.Finite.of_fg hL
  let map : (Algebra.adjoin ℤ_[p] (Set.range r)) →ₗ[ℤ_[p]] L :=
    { toFun := fun c => ⟨c.val * coeff f x, by
        obtain ⟨T,hT⟩ := h' _ c.property
        rw [← hT.coeff_eq]
        exact m _⟩
      map_add' _ _ := Subtype.ext (add_mul ..)
      map_smul' _ _ := Subtype.ext (smul_mul_assoc ..) }
  exact Module.Finite.of_injective map
    (fun _ _ e => Subtype.ext (mul_right_cancel₀ hf (congrArg Subtype.val e)))

theorem hits (S : AddSubgroup (H t)) (K : Level)
    (fixed : ∀ x ∈ S, Fixed K x)
    (ht : ∀ x : H t, ∃ m : ℕ, p.val ^ m • x = 0)
    (hd : ∀ x ∈ S, ∃ y ∈ S, p.val • y = x)
    (x : H t) (hx : x ∈ S) :
    ∃ y ∈ onGroup S, ∃ u, y u = x := by
  obtain ⟨φ,z,hz⟩ := PMod.hits (p := p)
    (fun a : S => (ht a).imp fun _ h => Subtype.ext h)
    (fun a => by
      obtain ⟨b,hb,eq⟩ := hd _ a.property
      exact ⟨⟨b,hb⟩, Subtype.ext eq⟩) ⟨x,hx⟩
  obtain ⟨u,rfl⟩ := Tests.exists_apply_one z
  refine ⟨⟨_, Presented.single (S.subtype.comp φ) 1,
    K, fun _ => fixed _ (φ _).property⟩, fun _ => (φ _).property, u, ?_⟩
  exact congrArg Subtype.val hz

end Spectral
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
