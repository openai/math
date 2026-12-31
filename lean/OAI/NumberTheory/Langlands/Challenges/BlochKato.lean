module

public import OAI.NumberTheory.Langlands.Challenges.WeightMonodromy
import OAI.NumberTheory.Langlands.BlochKato.OrdersOfVanishing
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.FRep.Cocycles
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.WD.WDEuler
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Build.ConcreteClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound.DdR
import OAI.NumberTheory.Langlands.Period.Factor.Operators
import OAI.NumberTheory.Langlands.Period.Classic.Kernels
import OAI.NumberTheory.Langlands.Period.Classic.S.Semistable
import OAI.NumberTheory.Langlands.FRep.Localization
import OAI.NumberTheory.Langlands.FRep.Local
import OAI.NumberTheory.Langlands.SelmerGlobal
import OAI.NumberTheory.Langlands.FRep.Action
import OAI.NumberTheory.Langlands.FRep.GeoLoc
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Challenges.GaloisTheory

open Function Filter _root_.NumberField

section

variable {k G : Type} [Field k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
  [IsTopologicalRing k] (X : FRep k G)

/-- Continuous crossed homomorphisms. -/
def cocycles : Submodule k (G → X) where
  carrier := {c | (∀ g h, c (g*h) = c g + X.ρ g (c h)) ∧
    ∀ f : X →ₗ[k] k, Continuous (fun g => f (c g))}
  zero_mem' := by
    constructor
    · simp
    · intro f
      simp only [Pi.zero_apply, map_zero]
      exact continuous_const
  add_mem' := by
    rintro c d ⟨hc, hc'⟩ ⟨hd, hd'⟩
    constructor
    · intro g h
      simp [hc, hd]
      exact add_add_add_comm _ _ _ _
    · intro f
      simpa using! (hc' f).add (hd' f)
  smul_mem' := by
    rintro a c ⟨hc, hc'⟩
    exact ⟨fun g h => by simp [hc, smul_add],
      fun f => by simpa using! continuous_const (y := a) |>.mul (hc' f)⟩

/-- Coboundaries inside the space of continuous cocycles. -/
def boundaries : Submodule k (cocycles X) where
  carrier := {c | ∃ x, ∀ g, c.val g = X.ρ g x - x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro c d ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x + y, ?_⟩
    intro g
    simp [hx, hy]
    exact sub_add_sub_comm _ _ _ _
  smul_mem' := by
    rintro a c ⟨x, hx⟩
    exact ⟨a • x, fun g => by simp [hx, smul_sub]⟩

/-- The extension of the trivial representation by X classified by c. -/
def extension (c : cocycles X) : FRep k G := FRep.of (W := X × k) {
  toFun g :=
    { toFun := fun (x,r) => (X.ρ g x + r • c.val g, r)
      map_add' := by
        rintro ⟨x,r⟩ ⟨y,s⟩
        simp [add_smul]
        exact add_add_add_comm _ _ _ _
      map_smul' := by rintro a ⟨x,r⟩; simp [mul_smul, smul_add] }
  map_one' := by
    have h : c.val 1 = 0 := by simpa using c.property.1 1 1
    ext <;> simp [h]
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro z
    simp [c.property.1, map_mul, smul_add]
    simp only [add_left_comm, add_comm]
}

end

section

variable [Closures] {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
  (w : World p F) (X : GaloisRep p F)

/-- The local Euler roots are the eigenvalues of geometric Frobenius on
the inertia invariants of the kernel of monodromy, with multiplicities. -/
def EulerRoots (v : FinPlace F) (α : Multiset (Coeff p)) : Prop :=
  let s := w.s v
  let d := w.D X v
  ∃ (E : FRep (Coeff p) s.W) (j : E →ₗ[Coeff p] d.r),
    Injective j ∧ (∀ g x, j (E.ρ g x) = d.r.ρ g (j x)) ∧
    (∀ x, x ∈ Set.range j ↔ d.N x = 0 ∧ ∀ g, s.deg g = 0 → d.r.ρ g x = x) ∧
    α = (E.ρ s.frob⁻¹).charpoly.roots

def eulerPolynomial (ι : Coeff p ≃+* ℂ) (α : ∀ _ : FinPlace F, Multiset (Coeff p))
    (s : ℂ) (v : FinPlace F) : ℂ :=
  ((α v).map fun a => 1 - (v.q : ℂ) ^ (-s) * ι a).prod

/-- The crystalline periods inside B_dR are the image of the kernel of
monodromy on B_st, with the restricted Galois action. -/
structure Crystalline (b : Beaker p) where
  R : Subalgebra ℚ_[p] b.B
  image (x) : x ∈ R ↔ ∃ y, b.N y = 0 ∧ b.inc y = x
  act : Gp p → (R →ₐ[ℚ_[p]] R)
  via (g x) : (act g x).val = b.gal g x.val

variable {b : Beaker p} (D : Crystalline b)
  (j : ∀ v : FinPlace F, v.p.val = p → Sound.Lift p (w.s v))

attribute [local instance] Sound.scalars Sound.tower

/-- The Bloch–Kato finite condition. The localized class vanishes on inertia
away from p and becomes trivial over B_cris at places above p. -/
def FiniteLocal (c : cocycles X) (v : FinPlace F) : Prop :=
  let s := w.s v
  (v.p.val ≠ p → ∃ x : X, ∀ g, s.deg g = 0 →
    c.val (s.gal (s.send g)) = X.ρ (s.gal (s.send g)) x - x) ∧
  (∀ h : v.p.val = p, ∃ x : Sound.T X D.R, ∀ g : Galois s.K,
    TensorProduct.tmul ℚ_[p] (c.val (s.gal g)) (1 : D.R) =
      Sound.tensor X X (X.ρ (s.gal g)) (D.act ((j v h).gal g)).toLinearMap x - x)

/-- At weight −1 the Bloch–Kato Selmer group is the subspace of continuous
H¹ consisting of geometric extensions. -/
def CentralOrder (ι : Coeff p ≃+* ℂ) (α : FinPlace F → Multiset (Coeff p)) : Prop :=
  ∃ (S : Submodule (Coeff p) (↥(cocycles X) ⧸ boundaries X)) (L : ℂ → ℂ),
    FiniteDimensional (Coeff p) S ∧
    (∀ c : cocycles X, (boundaries X).mkQ c ∈ S ↔ ∀ v, FiniteLocal w X D j c v) ∧
    (∀ c : cocycles X, (boundaries X).mkQ c ∈ S ↔ w.Geometric (extension X c)) ∧
    Meromorphic L ∧ AnalyticAt ℂ L 0 ∧
    (∃ A : ℝ, ∀ s : ℂ, A < s.re →
      (∀ v, eulerPolynomial ι α s v ≠ 0) ∧
      HasProd (fun v => (eulerPolynomial ι α s v)⁻¹) (L s) ∧ L s ≠ 0) ∧
    meromorphicOrderAt L 0 = ↑(Module.finrank (Coeff p) S : ℤ)

end

open WeightMonodromy
open scoped Period.Canonical LocalWD.Canonical

set_option maxHeartbeats 2000000

namespace Concrete

attribute [local instance] closures

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
  (X : FRep (QpBar p) (AbsGal F))

private lemma euler (v : FinPlace F) :
    EulerRoots (world p F) X v (X.wd v).eulerRoots := by
  let D := X.wd v
  let j : D.eulerPart →ₗ[QpBar p] D.r :=
    { toFun x := x.val.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨D.eulerPart, j, ?_, fun _ _ => rfl, ?_, rfl⟩
  · exact fun _ _ h => Subtype.ext (Subtype.ext h)
  · intro x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y.val.property, ?_⟩
      intro g hg
      exact congrArg Subtype.val (y.property ⟨g,hg⟩)
    · rintro ⟨hn, hi⟩
      refine ⟨⟨⟨x,hn⟩, ?_⟩, rfl⟩
      intro g
      exact Subtype.ext (hi g g.property)

open ArithmeticGeometry.Langlands Period.Classic
open scoped FF.Canonical

private abbrev crystallineData (p : ℕ) [Fact p.Prime] :
    Crystalline (periods (Charter.Build.beaker p)) where
  R := crystalline p
  act := C.act
  via := C.embed_act
  image x := by
    constructor
    · intro hx
      let z : C p := ⟨x,hx⟩
      refine ⟨Polynomial.C z, ?_, S.embed_incl z⟩
      change -Polynomial.derivative (Polynomial.C z) = 0
      rw [Polynomial.derivative_C, neg_zero]
    · rintro ⟨y, hy, rfl⟩
      change -Polynomial.derivative y = 0 at hy
      change S.embed p y ∈ crystalline p
      rw [Polynomial.eq_C_of_derivative_eq_zero (neg_eq_zero.mp hy)]
      exact (S.embed_incl (y.coeff 0)).symm ▸ (y.coeff 0).property

private abbrev localLift (v : FinPlace F) (h : v.p.val = p) :
    Sound.Lift p ((world p F).s v) :=
  let c := Charter.Sound.lift (s := Charter.camp v) (p := p)
    (by change (resChar v.Comp).val = p; rwa [v.resChar_comp]) v.resCard_comp
  ⟨c.bar, c.isometry, c.gal, c.conjugate, c.f, c.size⟩

attribute [local instance] Charter.Sound.scalars Charter.Sound.tower

private theorem finiteLocal_iff (c : X.Z1) (v : FinPlace F) :
    X.locH1 v (X.mkH1 c) ∈ (X.loc v).localCondition p .f ↔
      FiniteLocal (world p F) X (crystallineData p) localLift c v := by
  rw [X.locH1_mkH1]
  by_cases hp : v.p.val = p
  · have h : (resChar v.Comp).val = p := by rwa [v.resChar_comp]
    rw [FRep.localCondition_at _ h, C.condition_f _ _ (Period.Factor.openEmbedding h).isOpen_range]
    let e := Charter.Sound.pass (X.loc v) (C p)
    let i := pGal v.Comp p h
    have eq (y) (g : AbsGal v.Comp) :
        (PT.tmul ℚ_[p] (QpBar p) (X.locZ1 v c g) (1 : C p) =
          (X.loc v).diag (C.rep i) g y - y) ↔
        TensorProduct.tmul ℚ_[p] (X.locZ1 v c g) (1 : C p) =
          Charter.Sound.tensor (X.loc v) (X.loc v) ((X.loc v).ρ g)
            (C.rep i g) (e y) - e y := by
      rw [← e.injective.eq_iff, map_sub, FRep.diag_apply, ← Charter.Sound.tensor_pass]
      rw [show e (PT.tmul ℚ_[p] (QpBar p) (X.locZ1 v c g) (1 : C p)) =
        TensorProduct.tmul ℚ_[p] (X.locZ1 v c g) (1 : C p) from PT.equivTensor_tmul ..]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨fun hn => False.elim (hn hp), fun _ => ⟨e y, fun g => (eq y g).mp (hy g)⟩⟩
    · intro hc
      obtain ⟨y, hy⟩ := hc.2 hp
      obtain ⟨z, rfl⟩ := e.surjective y
      exact ⟨z, fun g => (eq z g).mpr (hy g)⟩
  · have h : (resChar v.Comp).val ≠ p := by rwa [v.resChar_comp]
    rw [FRep.localCondition_away _ h, FRep.awayCondition_f, FRep.mkH1_mem_unramH1]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨fun _ => ⟨x, fun g hg => hx _ ((LocalWeil.mem_inertia g).mp hg)⟩,
        fun he => False.elim (hp he)⟩
    · intro hc
      obtain ⟨x,hx⟩ := hc.1 hp
      refine ⟨x, fun g hg => ?_⟩
      obtain ⟨t, rfl, ht⟩ := LocalWeil.exists_lift_na g 0
        (by rw [show AbsGal.degree v.Comp g = 1 from hg]; simp)
      exact hx t ht

private lemma formula (hg : X.Geometric) (ι : QpBar p ≃+* ℂ)
    (hw : ∀ᶠ v in cofinite, ∀ a ∈ (X.wd v).eulerRoots, ‖ι a‖ = (v.q : ℝ) ^ (-(1 : ℝ)/2)) :
    CentralOrder (world p F) X (crystallineData p) localLift ι (fun v => (X.wd v).eulerRoots) := by
  have wt : X.HasWeight ι (-1) := by
    filter_upwards [hg.finitelyRamified.eventually_good, hw] with v hv h
    rw [(hg.wd_unramified hv).eulerRoots, hg.wd_roots_frob_inv hv] at h
    simpa using h
  obtain ⟨prod, fin, eq, ext, ord⟩ := BlochKato.centralOrder ι X hg wt
  let L := X.L ι ∅
  refine ⟨X.selmer ∅, L, fin, ?_, ?_, L.meromorphic, ?_, ?_, ?_⟩
  · intro c
    let c₁ : X.Z1 := c
    exact (X.mem_selmer_empty (X.mkH1 c₁)).trans (forall_congr' (finiteLocal_iff X c₁))
  · intro c
    let c₁ : X.Z1 := c
    exact (show X.mkH1 c₁ ∈ X.selmer ∅ ↔ c₁.extension.Geometric by
      rw [eq, ext]).trans (Charter.geometric c₁.extension).symm
  · exact (L.ord_nonneg_iff 0).mp (ord.symm ▸ Int.natCast_nonneg _)
  · obtain ⟨A, hA⟩ := prod
    refine ⟨A, ?_⟩
    intro s hs
    obtain ⟨hn, hp, ne⟩ := hA s hs
    refine ⟨fun v => hn v (by simp), ?_, ne⟩
    have incl : mulSupport (fun v => (BlochKato.denominator X ι v s)⁻¹) ⊆
        {v : FinPlace F | v ∉ (∅ : Finset (FinPlace F))} := fun v _ => by simp
    exact (hasProd_subtype_iff_of_mulSupport_subset incl).mp hp
  · exact (L.ord_eq_iff 0 _).mp ord

end Concrete

/-- Bloch–Kato over every number field. For geometric p-adic representations
of weight −1 the finite local conditions cut out precisely the geometric
extensions, and their dimension equals the order of vanishing at zero. -/
theorem blochKato :
    ∃ _ : Closures, ∀ (p : ℕ) [Fact p.Prime], ∃ b : Beaker p, Standard b ∧
      Nonempty (Coeff p ≃+* ℂ) ∧ ∃ D : Crystalline b,
      ∀ (F : Type) [Field F] [NumberField F], ∃ w : World p F, w.SoundAt b ∧
        ∃ j : ∀ v : FinPlace F, v.p.val = p → Sound.Lift p (w.s v),
        ∀ X : GaloisRep p F, w.Geometric X →
          ∃ α : FinPlace F → Multiset (Coeff p), (∀ v, EulerRoots w X v (α v)) ∧
            ∀ ι : Coeff p ≃+* ℂ,
              (∀ᶠ v in cofinite, ∀ a ∈ α v, ‖ι a‖ = (v.q : ℝ) ^ (-(1 : ℝ)/2)) →
              CentralOrder w X D j ι α := by
  refine ⟨Concrete.closures, ?_⟩
  intro p _
  refine ⟨_, Concrete.standard (Charter.Build.standard p), exists_padic_complex_equiv p,
    Concrete.crystallineData p, ?_⟩
  intro F _ _
  obtain ⟨_, _, _, h⟩ := Charter.reliable p
  refine ⟨Concrete.world p F, Concrete.sound (h F).1 (Charter.Build.sound p),
    Concrete.localLift, ?_⟩
  intro X hx
  have hg := (Charter.geometric X).mp hx
  exact ⟨_, Concrete.euler X, Concrete.formula X hg⟩

end OAI.NumberTheory.Langlands.Challenges.GaloisTheory
