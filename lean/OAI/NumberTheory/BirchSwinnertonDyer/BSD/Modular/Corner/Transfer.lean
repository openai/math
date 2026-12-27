module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Corner.Corner
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Mini
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Expr

/-!
# Morita transfer

On trace-eigenvectors, one can read off relations in the two-dimensional
representation from relations among the Galois operators acting on the
orbit (and conversely). The assertion is useful in char. zero and at
finite height. Uses the algebra of Corner on a cyclic span.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace Corner

open Common B

variable (S : Type*) {R M : Type*} [CommRing R] [CommRing S] [Algebra S R]
    [AddCommGroup M] [Module S M] [DistribMulAction Gℚ M]

/-- The same operation written in matrices and on vectors. -/
inductive Match (ρ : Gℚ → Mat R) : Mat R → (M → M) → Prop
| scalar (s : S) : Match ρ (algebraMap S _ s) (fun x => s • x)
| action (g : Gℚ) : Match ρ (ρ g) (fun x => g • x)
| add {a b f g} : Match ρ a f → Match ρ b g →
    Match ρ (a+b) (fun x => f x + g x)
| mul {a b f g} : Match ρ a f → Match ρ b g →
    Match ρ (a*b) (fun x => f (g x))

variable {S}

namespace Match

variable {ρ : Gℚ → Mat R} {a b : Mat R} {f g : M → M}

theorem zero : Match S ρ (0 : Mat R) (fun _ : M => 0) := by
  simpa using scalar (M := M) (ρ := ρ) (0 : S)

theorem one : Match S ρ 1 (fun x : M => x) := by
  simpa using scalar (M := M) (ρ := ρ) (1 : S)

theorem smul (h : Match S ρ a f) (c : S) :
    Match S ρ (c • a) (fun x => c • f x) := by
  rw [Algebra.smul_def]
  exact mul (scalar _) h

theorem neg (h : Match S ρ a f) : Match S ρ (-a) (fun x => -f x) := by
  simpa using h.smul (-1)

theorem sub (h : Match S ρ a f) (h' : Match S ρ b g) :
    Match S ρ (a-b) (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {ι : Type*} (s : Finset ι) {a : ι → Mat R} {f : ι → M → M}
    (h : ∀ i, Match S ρ (a i) (f i)) :
    Match S ρ (∑ i ∈ s, a i) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ hi ih => simp only [Finset.sum_insert hi]; exact add (h _) ih

end Match

variable (S)

/-- Cyclic Galois span. -/
def orbit (x : M) : Submodule S M :=
  Submodule.span S (Set.range fun g : Gℚ => g • x)

namespace orbit

variable (x : M)

def atVec (g : Gℚ) : orbit S x :=
  ⟨g • x, Submodule.subset_span ⟨g,rfl⟩⟩

variable [SMulCommClass Gℚ S M]

def act : Gℚ →* Module.End S (orbit S x) where
  toFun g := (DistribSMul.toLinearMap S M g).restrict (by
    intro y hy
    change g • y ∈ orbit S x
    induction hy using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨z,rfl⟩ := hy
        exact Submodule.subset_span ⟨g*z,mul_smul ..⟩
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ i j => rw [smul_add]; exact Submodule.add_mem _ i j
    | smul c _ _ i => rw [smul_comm g c]; exact Submodule.smul_mem _ _ i)
  map_one' := LinearMap.ext fun y => Subtype.ext (one_smul Gℚ (y:M))
  map_mul' g h := LinearMap.ext fun y => Subtype.ext (mul_smul g h (y:M))

variable {S x}

omit [SMulCommClass Gℚ S M] in
theorem end_ext {F G : Module.End S (orbit S x)}
    (h : ∀ g, (F (atVec S x g) : M) = (G (atVec S x g) : M)) :
    F = G := by
  refine LinearMap.ext ?_
  rintro ⟨y,hy⟩
  induction hy using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨g,rfl⟩ := hy
      exact Subtype.ext (h g)
  | zero => change F 0 = G 0; simp
  | add _ _ hy hz i j =>
      change F (⟨_,hy⟩ + ⟨_,hz⟩) = G (⟨_,hy⟩ + ⟨_,hz⟩)
      rw [map_add, map_add, i, j]
  | smul c _ hy i =>
      change F (c • ⟨_,hy⟩) = G (c • ⟨_,hy⟩)
      rw [map_smul, map_smul, i]

theorem end_scalar_zero (s : S) :
    algebraMap S (Module.End S (orbit S x)) s = 0 ↔ s • x = 0 := by
  constructor
  · intro h
    have hh : s • ((1 : Gℚ) • x) = 0 :=
      congrArg (fun F : Module.End S (orbit S x) => (F (atVec S x 1) : M)) h
    rwa [one_smul] at hh
  · intro h
    refine end_ext fun g => ?_
    change s • (g • x) = 0
    rw [← smul_comm g s, h, smul_zero]

theorem end_algebra (hs : Function.Surjective (algebraMap S R))
    (faith : ∀ s, algebraMap S R s = 0 ↔ s • x = 0) :
    ∃ _ : Algebra R (Module.End S (orbit S x)),
      Function.Injective (algebraMap R (Module.End S (orbit S x))) ∧
      ∀ s, algebraMap R _ (algebraMap S R s) =
        algebraMap S (Module.End S (orbit S x)) s := by
  let j := (algebraMap S R).liftOfSurjective hs
    ⟨algebraMap S (Module.End S (orbit S x)), fun s h =>
      (end_scalar_zero _).mpr ((faith s).mp h)⟩
  have eq (s) : j (algebraMap S R s) = algebraMap S _ s := by
    unfold j RingHom.liftOfSurjective
    rw [RingHom.liftOfRightInverse_comp_apply]
  refine ⟨j.toAlgebra' (fun r B => ?_), ?_, eq⟩
  · obtain ⟨s,rfl⟩ := hs r
    rw [eq, Algebra.commutes]
  · change Function.Injective j
    rw [injective_iff_map_eq_zero]
    intro r
    obtain ⟨s,rfl⟩ := hs r
    rw [eq, end_scalar_zero, faith]
    exact id

variable {p : Nat.Primes} [Algebra ℤ_[p] R]

theorem ch
    (hs : Function.Surjective (algebraMap S R))
    [Algebra R (Module.End S (orbit S x))]
    (scalar : ∀ s, algebraMap R _ (algebraMap S R s) =
      algebraMap S (Module.End S (orbit S x)) s)
    (tr : Gℚ → R)
    (he : ∀ g s t, algebraMap S R s = algebraMap ℤ_[p] R (cyc ℚ p g) →
      algebraMap S R t = tr g →
      ∀ h : Gℚ, g • (h • x) + s • (g⁻¹ • (h • x)) = t • (h • x))
    (g : Gℚ) :
    act S x g + algebraMap ℤ_[p] R (cyc ℚ p g) • act S x g⁻¹ =
      tr g • (1 : Module.End S (orbit S x)) := by
  obtain ⟨s,hs'⟩ := hs (algebraMap ℤ_[p] R (cyc ℚ p g))
  obtain ⟨t,ht⟩ := hs (tr g)
  rw [← hs', ← ht, Algebra.smul_def, Algebra.smul_def, scalar, scalar]
  exact end_ext (he g s t hs' ht)

theorem match_val
    [Algebra R (Module.End S (orbit S x))]
    (scalar : ∀ s, algebraMap R _ (algebraMap S R s) =
      algebraMap S (Module.End S (orbit S x)) s)
    (ρ : Gℚ → Mat R)
    (j : Mat R →ₐ[R] Module.End S (orbit S x))
    (image : ∀ g, j (ρ g) = act S x g)
    {a} {f : M → M} (hw : Match S ρ a f) (y : orbit S x) :
    (j a y : M) = f y := by
  induction hw generalizing y with

  | scalar s =>
      rw [IsScalarTower.algebraMap_apply S R, AlgHom.commutes, scalar]
      rfl
  | action g => rw [image]; rfl
  | add _ _ i k => dsimp only; rw [map_add, ← i, ← k]; rfl
  | mul _ _ i k => rw [map_mul, Module.End.mul_apply, i, k]

theorem match_test [TopologicalSpace R] (h2 : IsUnit (2 : ℤ_[p]))
    (hs : Function.Surjective (algebraMap S R))
    (faith : ∀ s, algebraMap S R s = 0 ↔ s • x = 0)
    (ρ : GRep Gℚ R)
    (conj : ρ qbarConj = signMat R)
    (ux : ∃ g, IsUnit (ρ g 0 1)) (uy : ∃ g, IsUnit (ρ g 1 0))
    (he : ∀ g s t, algebraMap S R s = algebraMap ℤ_[p] R (cyc ℚ p g) →
      algebraMap S R t = ρ.tr g →
      ∀ h : Gℚ, g • (h • x) + s • (g⁻¹ • (h • x)) = t • (h • x))
    {a} {f : M → M} (hw : Match S ρ a f) :
    a = 0 ↔ ∀ h : Gℚ, f (h • x) = 0 := by
  obtain ⟨alg, inj, scalar⟩ := end_algebra hs faith
  obtain ⟨j,image⟩ := embed h2 ρ conj ux uy (act S x)
    (ch hs scalar ρ.tr he)
  have app (h) : (j a (atVec S x h) : M) = f (h • x) :=
    match_val scalar ρ j image hw _
  constructor
  · intro ha h
    rw [← app, ha, map_zero]
    rfl
  · intro h
    apply injective_mat inj j
    rw [map_zero]
    exact end_ext (fun g => (app g).trans (h g))

end orbit

variable {p : Nat.Primes}

section char0

variable [Module (Cp p) M] [SMulCommClass Gℚ (Cp p) M]
    {X : Start p} {x : M}

omit [SMulCommClass Gℚ (Cp p) M] in
private theorem cp_he (tr : Gℚ → Cp p)
    (he : ∀ g h : Gℚ, g • (h • x) + algebraMap ℤ_[p] (Cp p) (cyc ℚ p g) •
      (g⁻¹ • (h • x)) = tr g • (h • x)) :
    ∀ g s t, algebraMap (Cp p) (Cp p) s = algebraMap ℤ_[p] (Cp p) (cyc ℚ p g) →
      algebraMap (Cp p) (Cp p) t = tr g →
      ∀ h : Gℚ, g • (h • x) + s • (g⁻¹ • (h • x)) = t • (h • x) := by
  simpa using he

theorem lift_orbit {tr : Gℚ → Cp p}
    (cont : Continuous tr) (red : ∀ g, Reduces (tr g) (X.r.tr g)) (hx : x ≠ 0)
    (he : ∀ g h : Gℚ, g • (h • x) + algebraMap ℤ_[p] (Cp p) (cyc ℚ p g) •
      (g⁻¹ • (h • x)) = tr g • (h • x)) :
    ∃ ρ, X.Lift ρ ∧ ρ.tr = tr := by
  have : Nontrivial (orbit (Cp p) x) := by
    refine ⟨orbit.atVec (Cp p) x 1,0,fun h => ?_⟩
    apply hx
    rw [← one_smul Gℚ x]
    exact congrArg Subtype.val h
  exact lift X cont red (orbit.act _ _)
    (orbit.ch (S := Cp p) (by simpa using Function.surjective_id) (by simp) tr (cp_he tr he))

theorem test_cp {ρ : GRep Gℚ (Cp p)} (h2 : IsUnit (2 : ℤ_[p]))
    (conj : ρ qbarConj = signMat (Cp p))
    (ux : ∃ g, ρ g 0 1 ≠ 0) (uy : ∃ g, ρ g 1 0 ≠ 0)
    (hx : x ≠ 0)
    (he : ∀ g h : Gℚ, g • (h • x) + algebraMap ℤ_[p] (Cp p) (cyc ℚ p g) •
      (g⁻¹ • (h • x)) = ρ.tr g • (h • x))
    {a} {f : M → M} (hw : Match (Cp p) ρ a f) :
    a = 0 ↔ ∀ h : Gℚ, f (h • x) = 0 := by
  exact orbit.match_test h2 (by simpa using Function.surjective_id) (by simp [hx])
    ρ conj (ux.imp fun _ => isUnit_iff_ne_zero.mpr) (uy.imp fun _ => isUnit_iff_ne_zero.mpr)
    (cp_he _ he) hw

end char0

section torsion

variable {X : Start p} {n : ℕ} {x : M}
    [Module ℤ_[p] M] [SMulCommClass Gℚ ℤ_[p] M]
    {ρ : GRep Gℚ (Mini p n)}

omit [SMulCommClass Gℚ ℤ_[p] M] in
theorem expr_match (P : Expr p Gℚ) :
    Match ℤ_[p] ρ (P.eval ρ)
      (P.op (DistribMulAction.toAddMonoidEnd Gℚ M)) := by
  induction P with
  | C => exact Match.scalar _
  | X => exact Match.action _
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

theorem test_torsion (hρ : X.MiniLift ρ) (hx : addOrderOf x = p.val ^ n)
    (he : ∀ g h : Gℚ, Mini.Act (ρ.tr g) (h • x)
      (g • (h • x) + (cyc ℚ p g).val • (g⁻¹ • (h • x))))
    (P : Expr p Gℚ) :
    P.eval ρ = 0 ↔ ∀ h : Gℚ,
      P.op (DistribMulAction.toAddMonoidEnd Gℚ M) (h • x) = 0 := by
  have kill : p.val ^ n • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hx])
  refine orbit.match_test X.two_unit (Mini.onto _ _) ?_ ρ hρ.conj ?_ ?_ ?_ (expr_match P)
  · intro s
    have act := Mini.Act.of_map kill s
    constructor
    · intro hs
      exact (act 0 (by rw [map_zero, hs])).symm.trans (zero_smul ..)
    · intro h
      exact (h ▸ act : Mini.Act _ x 0).faithful hx
  · obtain ⟨g,hg⟩ := X.upper
    exact ⟨g, (Mini.isUnit_iff hρ.pos _).mpr (by rwa [hρ.red])⟩
  · obtain ⟨g,hg⟩ := X.lower
    exact ⟨g, (Mini.isUnit_iff hρ.pos _).mpr (by rwa [hρ.red])⟩
  · intro g s t hs ht h
    rw [he g h t ht]
    congr 1
    exact Mini.Act.of_map (by rw [smul_comm _ g⁻¹, smul_comm _ h, kill, smul_zero, smul_zero])
      _ s hs

end torsion
end Corner
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
