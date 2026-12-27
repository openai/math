module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gear
public import Mathlib.Topology.Algebra.LinearTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Basic

/-!
# Lifting classes from finite probes

Let `G` be a topological group, `R` a profinite coefficient ring,
`ρ` a continuous matrix representation. A class in continuous
`H^1(G,ρ)` is determined uniquely by its image class under each
finite probe (locally constant algebra homomorphism into a finite
ring). Conversely these image classes may be prescribed with only
the compatibility constraint under changing probe by postcomposition.

Here phrased in terms of concrete cocycle representatives.
Only needs an arbitrary topology on the group; its interaction with
the group structure does not matter here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Spray

open Patch Filter Topology Function

lemma shapePush {G ι R S T : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] [CommRing T] (ρ : RepMat G ι R) (f : R →+* S) (g : S →+* T) :
    pushM (g.comp f) ρ = pushM g (pushM f ρ) := by
  ext; rfl

/-- A finite probe of a topological algebra. -/
structure Probe (B R : Type) [CommRing B] [CommRing R] [Algebra B R] [TopologicalSpace R] where
  A : Type
  [ring : CommRing A]
  [alg : Algebra B A]
  [fin : Finite A]
  f : R →ₐ[B] A
  lc : IsLocallyConstant f

attribute [instance] Probe.ring Probe.alg Probe.fin

variable {B R : Type} [CommRing B] [CommRing R] [Algebra B R] [TopologicalSpace R]

namespace Probe

def factorsVia (a b : Probe B R) : Prop := ∃ φ : b.A →ₐ[B] a.A, φ.comp b.f = a.f

def Surj (a : Probe B R) := Surjective a.f

lemma joint (a b : Probe B R) :
    ∃ c : Probe B R, c.Surj ∧ a.factorsVia c ∧ b.factorsVia c := by
  let d := a.f.prod b.f
  have lc : IsLocallyConstant d.rangeRestrict := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(a.lc.prodMk b.lc).eventually_eq x] with y hy
    exact Subtype.ext hy
  refine ⟨⟨_,d.rangeRestrict,lc⟩, d.rangeRestrict_surjective, ?_, ?_⟩
  · exact ⟨(AlgHom.fst B _ _).comp d.range.val,rfl⟩
  · exact ⟨(AlgHom.snd B _ _).comp d.range.val,rfl⟩

lemma compactness {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (t : Probe B R → Set X)
    (hcl : ∀ a, IsClosed (t a))
    (hdir : ∀ a b : Probe B R, a.factorsVia b → t b ⊆ t a)
    (hne : ∀ a : Probe B R, a.Surj → (t a).Nonempty) :
    ∃ x, ∀ a, x ∈ t a := by
  cases isEmpty_or_nonempty (Probe B R)
  · exact ⟨Classical.ofNonempty, (isEmptyElim ·)⟩
  have d : Directed (· ⊇ ·) t := by
    intro a b
    obtain ⟨c,-,hc,hd⟩ := joint a b
    exact ⟨c,hdir a c hc,hdir b c hd⟩
  have ne a : (t a).Nonempty := by
    obtain ⟨c,h,hc,-⟩ := joint a a
    exact (hne c h).mono (hdir _ _ hc)

  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t d ne (fun a => (hcl a).isCompact) hcl
  exact ⟨x,Set.mem_iInter.mp hx⟩

section Profinite

variable (B) [IsTopologicalRing R] [CompactSpace R] [IsLinearTopology R R]

lemma catches {x : R} {U : Set R} (hU : U ∈ 𝓝 x) :
    ∃ a : Probe B R, {y | a.f y = a.f x} ⊆ U := by
  have hx : Tendsto (· + x) (𝓝 (0 : R)) (𝓝 x) := by
    simpa using! (continuous_id.add continuous_const (g := fun _ => x)).tendsto 0
  obtain ⟨I,hI,hIU⟩ := IsLinearTopology.hasBasis_open_ideal.mem_iff.mp (hx hU)
  let f := Ideal.Quotient.mkₐ B I
  have e (y z : R) : f y = f z ↔ y - z ∈ I := Ideal.Quotient.eq
  have lc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro z
    change IsOpen {y | f y = f z}
    simp only [e]
    exact hI.preimage (continuous_id.sub continuous_const)
  have : Finite (R ⧸ I) := Set.finite_univ_iff.mp <|
    ((Ideal.Quotient.mkₐ_surjective B I).range_eq) ▸ lc.range_finite
  refine ⟨⟨_,f,lc⟩, fun y hy => ?_⟩
  simpa using (show y - x + x ∈ U from hIU ((e _ _).mp hy))

variable {B}

lemma ext_of_all [T2Space R] {x y : R}
    (h : ∀ a : Probe B R, a.f x = a.f y) : x = y := by
  by_contra! ne
  obtain ⟨a,ha⟩ := catches B (x := y) (U := {x}ᶜ)
    (isOpen_compl_singleton.mem_nhds ne.symm)
  exact ha (h a) rfl

lemma continuous_of_all {X : Type*} [TopologicalSpace X] {z : X → R}
    (h : ∀ a : Probe B R, IsLocallyConstant (a.f ∘ z)) : Continuous z := by
  apply continuous_iff_continuousAt.mpr
  intro x U hU
  obtain ⟨a,ha⟩ := catches B hU
  change ∀ᶠ y in 𝓝 x, z y ∈ U
  filter_upwards [(h a).eventually_eq x] with y hy
  exact ha hy

end Profinite

end Probe

/-! ### Comparison of classes -/

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  {ρ : RepMat G ι R} {z z' : G → ι → R}

variable [IsTopologicalRing R] [T2Space R] [CompactSpace R] [IsLinearTopology R R]

/-- Cohomologous if cohomologous after every finite probe. -/
theorem coin_of_probe
    (h : ∀ a : Probe B R, a.Surj →
      Coin (pushM a.f.toRingHom ρ) (rinse a.f z) (rinse a.f z')) :
    Coin ρ z z' := by
  let t (a : Probe B R) := {x | rinse a.f z = rinse a.f (z' + post ρ x)}
  suffices ∃ x, ∀ a, x ∈ t a by
    obtain ⟨x,hx⟩ := this
    exact ⟨x, funext fun g => funext fun i =>
      Probe.ext_of_all (fun a => congrFun (congrFun (hx a) g) i)⟩
  apply Probe.compactness t
  · intro a
    let : TopologicalSpace a.A := ⊥
    have : DiscreteTopology a.A := ⟨rfl⟩
    refine isClosed_eq continuous_const ?_
    refine continuous_pi fun g => continuous_pi fun i => ?_
    apply a.lc.continuous.comp
    apply (continuous_const.add ?_)
    simp only [post, act_eq, Pi.sub_apply]
    exact ((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)).sub
      (continuous_apply i)
  · rintro a b ⟨φ,e⟩ x hx
    dsimp [t]
    rw [← e]
    exact congrArg (rinse φ) hx
  · intro a ha
    obtain ⟨v,hv⟩ := h a ha
    choose w hw using fun i => ha (v i)
    refine ⟨w,?_⟩
    change rinse a.f.toRingHom _ = rinse a.f.toRingHom _
    rw [rinse_add, rinse_post, show a.f.toRingHom ∘ w = v from funext hw]
    exact hv

theorem law_of_probe
    (h : ∀ a : Probe B R, Law (pushM a.f.toRingHom ρ) (rinse a.f z)) :
    Law ρ z := by
  intro g j
  ext i
  apply Probe.ext_of_all (B := B)
  intro a
  change a.f.toRingHom _ = a.f.toRingHom _
  rw [Pi.add_apply, map_add, act_eq, RingHom.map_mulVec]
  exact congrFun (h a g j) i

variable [TopologicalSpace G]

omit [T2Space R] [Group G] [Fintype ι] [DecidableEq ι] in
theorem continuous_of_probe
    (h : ∀ a : Probe B R, IsLocallyConstant (rinse a.f z)) :
    Continuous z := by
  refine continuous_pi fun i => Probe.continuous_of_all (B := B) ?_
  intro a
  exact (h a).comp (· i)

omit [T2Space R] [IsLinearTopology R R] [CompactSpace R] [IsTopologicalRing R] in
private lemma Probe.lc_coin {a : Probe B R} {v w : G → ι → a.A} (hc : Continuous ρ)
    (hw : Coin (pushM a.f.toRingHom ρ) v w) (hv : IsLocallyConstant v) :
    IsLocallyConstant w := by
  let : TopologicalSpace a.A := ⊥
  have : DiscreteTopology a.A := ⟨rfl⟩
  rw [IsLocallyConstant.iff_continuous]
  apply hw.continuous _ hv.continuous
  apply continuous_matrix
  exact fun i j => a.lc.continuous.comp (hc.matrix_elem i j)

omit [T2Space R] [IsLinearTopology R R] [CompactSpace R] [IsTopologicalRing R]
  [TopologicalSpace G] in
lemma probe_push (a b : Probe B R) (φ : b.A →ₐ[B] a.A) :
    pushM (φ.comp b.f).toRingHom ρ = pushM φ.toRingHom (pushM b.f.toRingHom ρ) :=
  shapePush ρ b.f.toRingHom φ.toRingHom

/-- Existence of global lift: prescribe the class after each finite
probe, compatibly under postcomposition. -/
theorem exists_of_probe (hc : Continuous ρ)
    (W : (a : Probe B R) → (G → ι → a.A) → Prop)
    (hne : ∀ a, ∃ w, W a w)
    (hw : ∀ a w, W a w → Law (pushM a.f.toRingHom ρ) w ∧ IsLocallyConstant w)
    (compat : ∀ (a b : Probe B R) (φ : b.A →ₐ[B] a.A), φ.comp b.f = a.f →
      ∀ v w, W a v → W b w → Coin (pushM a.f.toRingHom ρ) (rinse φ w) v) :
    ∃ z : G → ι → R, Law ρ z ∧ Continuous z ∧
      ∀ a w, W a w → Coin (pushM a.f.toRingHom ρ) (rinse a.f z) w := by
  choose v hv using hne
  let t (a : Probe B R) := {z | Coin (pushM a.f.toRingHom ρ) (rinse a.f z) (v a)}
  suffices ∃ z, ∀ a, z ∈ t a by
    obtain ⟨z,hz⟩ := this
    change ∀ a, Coin _ _ _ at hz
    refine ⟨z, law_of_probe (B := B) ?_, continuous_of_probe (B := B) ?_, ?_⟩
    · intro a
      exact (hz a).symm.law (hw a _ (hv a)).1
    · intro a
      exact Probe.lc_coin hc (hz a).symm (hw a _ (hv a)).2
    · intro a w hw
      exact (hz a).trans (compat a a (.id _ _) rfl _ _ hw (hv a))
  apply Probe.compactness t
  · intro a
    let : TopologicalSpace a.A := ⊥
    have : DiscreteTopology a.A := ⟨rfl⟩
    dsimp [t, Coin]
    rw [_root_.Set.ofPred_exists]
    apply isClosed_iUnion_of_finite
    intro x
    refine isClosed_eq ?_ continuous_const
    exact continuous_pi fun g => continuous_pi fun i =>
      a.lc.continuous.comp ((continuous_apply i).comp (continuous_apply g))
  · rintro a b ⟨φ,e⟩ z hz
    change Coin _ _ _
    refine Coin.trans ?_ (compat a b φ e _ _ (hv a) (hv b))
    rw [← e]
    rw [probe_push]
    change Coin _ _ _ at hz
    exact hz.map φ.toRingHom
  · intro a ha
    choose z hz using fun g i => ha (v a g i)
    exact ⟨z,Coin.of_eq (funext fun g => funext (hz g))⟩

end BSD.P6.Spray

namespace BSD.P6.Spray

open Patch Filter Topology

/-! ### p-adic application -/

lemma factors_pow (p : Nat.Primes) {A : Type*} [CommRing A] (r : ℤ_[p] →+* A)
    (h : IsLocallyConstant r) :
    ∀ᶠ n in atTop, ∃ φ : ZMod (p.val^n) →+* A, φ.comp (PadicInt.toZModPow n) = r := by
  have lim : Tendsto (fun n : ℕ => (p.val : ℤ_[p])^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr <|
      PadicInt.norm_natCast_lt_one_iff.mpr (dvd_refl _)
  filter_upwards [lim.eventually (h.eventually_eq 0)] with n hn
  have hk : RingHom.ker (PadicInt.toZModPow n) ≤ RingHom.ker r := by
    rw [PadicInt.ker_toZModPow, Ideal.span_le, Set.singleton_subset_iff]
    exact RingHom.mem_ker.mpr (hn.trans (map_zero _))
  exact ⟨_,RingHom.liftOfSurjective_comp _ (Brand.red_surjective p n) ⟨r,hk⟩⟩

theorem coin_of_pow (p : Nat.Primes)
    {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    {ρ : RepMat G ι ℤ_[p]} {z w : G → ι → ℤ_[p]}
    (h : ∀ n, Coin (pushM (PadicInt.toZModPow n) ρ)
      (rinse (PadicInt.toZModPow n) z) (rinse (PadicInt.toZModPow n) w)) :
    Coin ρ z w := by
  have := Brand.linearTopology p
  apply coin_of_probe (B := ℤ_[p])
  intro a _
  obtain ⟨n,φ,e⟩ := (factors_pow p a.f.toRingHom a.lc).exists
  change Coin _ (rinse a.f.toRingHom _) (rinse a.f.toRingHom _)
  rw [← e, shapePush]
  exact (h n).map φ

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
