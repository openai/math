module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CxPeel
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FiberRank
import OAI.NumberTheory.Transcendence.Geo.Cx.HBCExact

/-!
# Cohomology and base change: the complex argument

For a complex with bounded finite cohomology over a noetherian ring, at
a digit with constant fiber dimension and over a reduced base (or if
the dimension is zero), cohomology is projective there, commutes with
base change there and one digit back.

Proof: peel off top cohomology until reduced to a four-term exact sequence
of the shape

    0 → H^i(X) → M → F → H^{i+1}(X) → 0,

where after derived base change of X one gets the same shape with the
terms after the first obtained by module extension of scalars.
-/

@[expose] public section
open Function Module TensorProduct

namespace OAI.NumberTheory.Transcendence.Cx

/-- Constant derived fiber dimension (testing on closed points is enough in case d=0). -/
def FiberDim (R : Type) [CommRing R] (X : Cx.{0}) [X.Scalar R] (i : ℤ) (d : ℕ) : Prop :=
  ∀ (k : Type) [Field k] (σ : R →+* k),
    (d = 0 → (RingHom.ker σ).IsMaximal) →
    ∃ (X' : Cx.{0}) (_ : X'.Scalar k) (β : X ⟶ₖ X'),
      β.RBC σ ∧ finrank k (X'.H i) = d

def CommutesBC (R : Type) [CommRing R] (X : Cx.{0}) [X.Scalar R] (i : ℤ) : Prop :=
  ∀ {S : Type} [CommRing S] {σ : R →+* S} {X' : Cx.{0}} [X'.Scalar S] {β : X ⟶ₖ X'},
    β.RBC σ → IsBC σ (β.H i)

variable {R : Type} [CommRing R] {X P : Cx.{0}} [X.Scalar R] [P.Scalar R]
  {i n : ℤ} {d : ℕ}

private lemma cone.four {u : P ⟶ₖ X} [h : Fact (u.Linear R)]
    (hp : Subsingleton (P.H i)) (hc : Subsingleton ((cone u).H (i+1))) :
    ∃ (a : X.H i →ₗ[R] (cone u).H i)
      (b : (cone u).H i →ₗ[R] P.H (i+1))
      (c : P.H (i+1) →ₗ[R] X.H (i+1)),
      Function.Injective a ∧ Exact a b ∧ Exact b c ∧ Surjective c :=
  ⟨(ι u).HLinear linear_ι _, { δ u rfl with map_smul' := δ_smul _ }, u.HLinear h.out _,
    inj_of_exact_zero ((les u).mid _) hp,
    (les u).right rfl, (les u).left rfl,
    surj_of_exact_zero ((les u).mid _) hc⟩

variable {u : P ⟶ₖ X} [Fact (u.Linear R)]

lemma Peel.fiberDim (p : Peel R n u) (hi : i+1 < n) (h : FiberDim R X i d) :
    FiberDim R (cone u) i d := by
  intro k _ σ hk
  obtain ⟨X',_,β,b,e⟩ := h k σ hk
  obtain ⟨P',_,u',_,_,_,_,v,c,-⟩ := p.bc b
  exact ⟨_, _, _, c, ((LinearEquiv.ofBijective
    ((cone.ι u').HLinear cone.linear_ι i) (cone.bijective_ι (v _ (by omega))
      (v _ (by omega)))).finrank_eq.symm.trans e)⟩

lemma Peel.commutes (p : Peel R n u) (hi : i+1 < n)
    (h : CommutesBC R (cone u) i) : CommutesBC R X i := by
  intro S _ σ X' _ β b
  obtain ⟨P',_,u',_,_,γ,_,v,c,e⟩ := p.bc b
  refine (IsBC.iff_bijective_square
    ((cone.ι u).HLinear cone.linear_ι i)
    ((cone.ι u').HLinear cone.linear_ι i) ?_
    (p.iso (by omega) (by omega))
    (cone.bijective_ι (v _ (by omega)) (v _ (by omega)))).mpr (h c)
  intro x
  change (cone.ι u').H i _ = γ.H i ((cone.ι u).H i _)
  simpa using congrArg (fun z => z.H i x) e.symm

private def ProjAbove (R : Type) [CommRing R] (X : Cx.{0}) [X.Scalar R] (i : ℤ) : Prop :=
  ∀ j, i < j → Projective R (X.H j)

private lemma ProjAbove.commutes (h : ProjAbove R X n) (hn : n ≤ i) : CommutesBC R X i :=
  fun b => b.isBC _ (.inr fun j hj => have := h j (by omega); inferInstance)

private lemma Peel.projAbove (p : Peel R (n+1) u) (h : ProjAbove R X (n+1)) :
    ProjAbove R (cone u) n := by
  intro j hj
  by_cases e : j = n+1
  · subst j; have := p.killed; infer_instance
  have := h j (by omega)
  exact Projective.of_equiv (LinearEquiv.ofBijective ((cone.ι u).HLinear cone.linear_ι _)
    (p.iso e (by omega)))

private lemma Peel.proj (p : Peel R n u) (hi : i+1 < n)
    (h : Projective R ((cone u).H i)) : Projective R (X.H i) :=
  Projective.of_equiv (LinearEquiv.ofBijective ((cone.ι u).HLinear cone.linear_ι _)
    (p.iso (by omega) (by omega))).symm

namespace FiberDim

variable [IsNoetherianRing R]

private lemma projective_step (h : FiberDim R X i d) (fin : IsHFinite R X)
    (red : IsReduced R ∨ d = 0)
    (high : ProjAbove R X (i+1)) :
    Projective R (X.H i) ∧ Projective R (X.H (i+1)) := by
  obtain ⟨P,_,u,_,p⟩ := peel (fin.finite (i+1))
  have top := p.projAbove high
  have := (p.cone_finite fin).finite i
  have := fin.finite (i+1)
  have := p.free
  have := p.finite
  have num (k : Type) [Field k] [Algebra R k]
      (hk : d = 0 → (RingHom.ker (algebraMap R k)).IsMaximal) :
      finrank k (k ⊗[R] (cone u).H i) + finrank k (k ⊗[R] X.H (i+1)) =
        d + finrank k (k ⊗[R] P.H (i+1)) := by
    obtain ⟨X',_,_,β,e⟩ := h k (algebraMap R k) hk
    obtain ⟨P',_,u',_,_,_,α,v,γ,-⟩ := p.bc β
    have bc := top.commutes le_rfl γ
    have bx := high.commutes le_rfl β
    have := bc.finite
    have := (α (i+1)).finite
    have := p.killed
    obtain ⟨a,b,c,inj,l,r,sur⟩ := cone.four (R := k) (v i (by omega))
      (top.commutes (show i ≤ i+1 by omega) γ).subsingleton_target
    rw [bc.equiv.finrank_eq, bx.equiv.finrank_eq, (α _).equiv.finrank_eq, ← e]
    have rb := b.finrank_range_add_finrank_ker
    have rc := c.finrank_range_add_finrank_ker
    rw [l.linearMap_ker_eq, LinearMap.finrank_range_of_inj inj] at rb
    rw [r.linearMap_ker_eq, LinearMap.range_eq_top.mpr sur, finrank_top] at rc
    omega
  obtain ⟨a,b,c,inj,l,r,sur⟩ := cone.four (R := R) (p.vanish i (by omega)) p.killed
  have : FinitePresentation R ((cone u).H i) := finitePresentation_of_finite ..
  have : FinitePresentation R (X.H (i+1)) := finitePresentation_of_finite ..
  obtain ⟨pm,pn⟩ := projective_of_fiber_ker_dim r sur red num
  have := projective_of_exact_left (Res.range_exact r) (Submodule.subtype_injective _) sur
  refine ⟨projective_of_exact_left ?_ inj b.surjective_rangeRestrict, pn⟩
  intro x
  rw [← l]
  exact Subtype.ext_iff

theorem baseChange (h : FiberDim R X i d) (fin : IsHFinite R X)
    (red : IsReduced R ∨ d = 0) :
    Projective R (X.H i) ∧ CommutesBC R X i ∧ CommutesBC R X (i-1) ∧
      (FiberDim R X (i-2) 0 → Projective R (X.H (i-1))) := by
  obtain ⟨n,hn,high⟩ : ∃ n, i+1 ≤ n ∧ ProjAbove R X n := by
    obtain ⟨n,hn⟩ := fin.above
    exact ⟨_, le_max_left _ n, fun j hj => have := hn j (by omega); inferInstance⟩
  induction n, hn using Int.leInduction generalizing X with
  | base =>
    obtain ⟨a,b⟩ := h.projective_step fin red high
    have high' : ProjAbove R X (i-1) := by
      intro j hj
      rcases show j=i ∨ j=i+1 ∨ i+1 < j by omega with rfl|rfl|gt
      · exact a
      · exact b
      · exact high _ gt
    refine ⟨a, high'.commutes (by omega), high'.commutes le_rfl, fun h' => ?_⟩
    rw [show i-1 = i-2+1 by omega] at high' ⊢
    exact (h'.projective_step fin (.inr rfl) high').2
  | succ n hn ih =>
    obtain ⟨P,_,u,_,p⟩ := peel (fin.finite (n+1))
    obtain ⟨a,b,c,t⟩ := ih (p.fiberDim (by omega) h) (p.cone_finite fin) (p.projAbove high)
    exact ⟨p.proj (by omega) a, p.commutes (by omega) b, p.commutes (by omega) c,
      fun h' => p.proj (by omega) (t (p.fiberDim (by omega) h'))⟩

lemma vanish (h : FiberDim R X i 0) (fin : IsHFinite R X) :
    Subsingleton (X.H i) := by
  obtain ⟨_,bc,-⟩ := h.baseChange fin (.inr rfl)
  have := fin.finite i
  rw [← support_eq_empty_iff (R := R), Set.eq_empty_iff_forall_notMem]
  intro q
  obtain ⟨m,hm,hq⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
  let p : PrimeSpectrum R := ⟨m, inferInstance⟩
  suffices p ∉ Module.support R (X.H i) from
    fun hh => this (mem_support_mono (show q ≤ p from hq) hh)
  rw [mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
  let k := p.asIdeal.ResidueField
  obtain ⟨X',_,_,b,e⟩ := h k (algebraMap R k) (fun _ => by
    rw [Ideal.ker_algebraMap_residueField]; exact hm)
  exact (finrank_eq_zero_iff_of_free k _).mp ((bc b).equiv.finrank_eq.trans e)

end FiberDim
end OAI.NumberTheory.Transcendence.Cx
