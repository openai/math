module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Pin
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Ladder.Interpolate
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Ladder.Ends

/-!
# Mint a fundamental Lie module by specialization
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open Function
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {s : Set H} {c : H → H} {g : Type} [LieRing g] [LieAlgebra ℂ g]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {D : Action g V} {S : Submodule ℂ V}

def Invariant.restrict (st : Invariant D S) : Action g S where
  toFun x := (D x).restrict (fun _ => st x)
  map_add' x y := LinearMap.ext fun v => Subtype.ext
    (LinearMap.congr_fun (map_add D x y) v)
  map_smul' a x := LinearMap.ext fun v => Subtype.ext
    (LinearMap.congr_fun (map_smul D a x) v)
  map_lie' {x y} := LinearMap.ext fun v => Subtype.ext (act_bracket D x y v)

def Invariant.quotient (st : Invariant D S) : Action g (V ⧸ S) where
  toFun x := S.mapQ S (D x) (fun _ => st x)
  map_add' x y := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨v,rfl⟩ := S.mkQ_surjective v
    exact congrArg S.mkQ (LinearMap.congr_fun (map_add D x y) v)
  map_smul' a x := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨v,rfl⟩ := S.mkQ_surjective v
    exact congrArg S.mkQ (LinearMap.congr_fun (map_smul D a x) v)
  map_lie' {x y} := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨v,rfl⟩ := S.mkQ_surjective v
    exact congrArg S.mkQ (act_bracket D x y v)


def Action.pi {ι : Type} {W : ι → Type} [∀ i, AddCommGroup (W i)]
    [∀ i, Module ℂ (W i)] (A : ∀ i, Action g (W i)) : Action g (∀ i, W i) where
  toFun x := LinearMap.pi fun i => A i x ∘ₗ LinearMap.proj i
  map_add' x y := LinearMap.ext fun v => funext fun i =>
    LinearMap.congr_fun (map_add (A i) x y) (v i)
  map_smul' a x := LinearMap.ext fun v => funext fun i =>
    LinearMap.congr_fun (map_smul (A i) a x) (v i)
  map_lie' {x y} := LinearMap.ext fun v => funext fun i =>
    act_bracket (A i) x y (v i)

namespace Pin

/-- A pinned Lie representation with a highest vector. -/
structure Note (p : Pin s c g) (m : H) where
  space : Type
  [add : AddCommGroup space]
  [mod : Module ℂ space]
  act : Action g space
  v : space
  nz : v ≠ 0
  high : (p.ladder act).High m v

attribute [instance] Note.add Note.mod

variable {p : Pin s c g} {x m : H}

abbrev Note.lad (n : p.Note m) := p.ladder n.act


private theorem reduced (gen : p.Generates) (d : Action g V) (v : V)
    (high : (p.ladder d).High m v) (bare : (p.ladder d).Bare v ⊥) :
    ∃ n : p.Note m, n.lad.Simple := by
  let T := (p.ladder d).down {v}
  have st : Invariant d T := gen.invariant high.stable
  have r : (p.ladder st.restrict).Respects (p.ladder d) T.subtype :=
    ⟨by intros; rfl,by intros; rfl,by intros; rfl⟩
  refine ⟨⟨T,st.restrict,⟨v,(p.ladder d).mem_down rfl⟩,?_,
    r.of_high Subtype.val_injective high⟩,bare.simple r⟩
  intro e
  exact bare.free (show v = 0 from congrArg Subtype.val e)

private theorem stamp (gen : p.Generates) {v : V}
    (bare : (p.ladder D).Bare v S)
    (hh : ∀ y, (p.ladder D).ht y v - (⟪m,y⟫ : ℂ) • v ∈ S)
    (hu : ∀ a, (p.ladder D).up a v = 0) :
    ∃ n : p.Note m, n.lad.Simple := by
  have st := gen.invariant bare.stable
  have r : (p.ladder D).Respects (p.ladder st.quotient) S.mkQ :=
    ⟨by intros; rfl,by intros; rfl,by intros; rfl⟩
  have b : (p.ladder D).Bare v (LinearMap.ker S.mkQ) := by rwa [Submodule.ker_mkQ]
  refine reduced gen st.quotient (S.mkQ v) ⟨?_,?_⟩ (b.quotient r S.mkQ_surjective)
  · intro y
    rw [←r.ht,←map_smul,←sub_eq_zero,←map_sub,←LinearMap.mem_ker,Submodule.ker_mkQ]
    exact hh y
  · intro a
    rw [←r.up,hu,map_zero]

theorem specialize (gen : p.Generates) (hx : Ladder.Strict s x)
    {f : ℕ → ℝ} (inj : Injective f)
    (h : ∀ i, Nonempty (p.Note (f i • m))) :
    ∃ n : p.Note m, n.lad.Simple := by
  let n := fun i => Classical.choice (h i)
  let A := Action.pi fun i => (n i).act
  have r (i) : (p.ladder A).Respects (n i).lad (LinearMap.proj i) :=
    ⟨by intros; rfl,by intros; rfl,by intros; rfl⟩
  obtain ⟨S,bare,hh,hu⟩ := Ladder.interpolate (v := fun i => (n i).v)
    r (fun i => (n i).high) hx (fun i => (n i).nz) inj
  exact stamp gen bare hh hu

end Pin

namespace Ladder

variable [FiniteDimensional ℂ V] {L : Ladder s c V} {m x : H} {v : V}

private theorem some_zero {f : ℕ → H} {u : ℕ → V}
    (inj : Injective fun n => ⟪f n,x⟫) (h : ∀ n, L.Weight (f n) (u n)) :
    ∃ n, u n = 0 := by
  by_contra! nz
  have : Finite ℕ := ((L.ht x).eigenvectors_linearIndependent' _
    (Complex.ofReal_injective.comp inj) u fun n =>
      Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (h n x),nz n⟩).finite
  exact not_finite ℕ

theorem Weight.kill_up (hv : L.Weight m v) (hx : Strict s x) (a : s) :
    ∃ n : ℕ, (L.up a ^ n) v = 0 := by
  apply some_zero (x := x) _ (hv.up_pow a)
  intro i j e
  simpa [inner_add_left, real_inner_smul_left, (hx a).ne'] using e

theorem Weight.kill_dn (hv : L.Weight m v) (hx : Strict s x) (a : s) :
    ∃ n : ℕ, (L.dn a ^ n) v = 0 := by
  apply some_zero (x := x) _ (hv.dn_pow a)
  intro i j e
  simpa [inner_sub_left, real_inner_smul_left, (hx a).ne'] using e

end Ladder

namespace Pin
variable (p : Pin s c g)

abbrev adjoint : Ladder s c g := p.ladder (LieAlgebra.ad ℂ g)

theorem e_weight (a : s) : p.adjoint.Weight a (p.e a) := fun x => p.he x a

theorem f_weight (a : s) : p.adjoint.Weight (-(a:H)) (p.f a) := by
  intro x
  rw [inner_neg_left, Complex.ofReal_neg]
  exact p.hf x a

variable [FiniteDimensional ℂ g] {x m : H}

theorem nil (D : Action g V) (hx : Ladder.Strict s x) (a b : s) :
    ∃ n, (commuteWith ((p.ladder D).dn a))^[n] ((p.ladder D).dn b) = 0 := by
  have step (n : ℕ) :
      (commuteWith ((p.ladder D).dn a))^[n] ((p.ladder D).dn b) =
      D ((p.adjoint.dn a ^ n) (p.f b)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', ih, pow_succ']
      exact (D.map_lie (p.f a) _).symm
  obtain ⟨n,h⟩ := (p.f_weight b).kill_dn hx a
  exact ⟨n,by rw [step,h,map_zero]⟩

end Pin
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
