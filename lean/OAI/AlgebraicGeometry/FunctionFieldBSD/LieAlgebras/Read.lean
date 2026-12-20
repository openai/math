module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Bundle
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Tan

public import OAI.NumberTheory.Transcendence.Geo.QC.Push
import OAI.NumberTheory.Transcendence.Geo.Log.StrictBasis
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-!
# Reading tangent vectors in the Lie bundle

Differentiating functions on the group and evaluating in
`lieBundle`. The differentials of local coordinates recover a
frame.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} (G : AGp S)


abbrev zLie : S ⟶ G.alg.X := G.zeroHom.hom

def invMap :
    ModSh.Map G.zLie.map𝒪 (LieBundle.diffs G.alg.π).omega G.invBundle :=
  G.zLie.map𝒪.unitMod _

def invD (x : S) (a : G.alg.X.Os (G.zLie x)) : G.invBundle x :=
  G.invMap x (((LieBundle.diffs G.alg.π).stalk _).dx a)

lemma regAt_invD {x : S} {a : G.alg.X.Raw} (ha : G.alg.X.RegAt (G.zLie x) a) :
    G.invBundle.RegAt x (fun y => G.invD y (a (G.zLie y))) :=
  G.invMap.regAt ((LieBundle.diffs G.alg.π).map_dx.regAt (G.alg.X.regAt_𝒪.mpr ha))

lemma invD_add (x : S) (a b : G.alg.X.Os (G.zLie x)) :
    G.invD x (a+b) = G.invD x a + G.invD x b := by
  rw [invD, map_add, map_add]; rfl

lemma invD_mul (x : S) (a b : G.alg.X.Os (G.zLie x)) :
    G.invD x (a*b) = G.zLie.mapOs x a • G.invD x b +
      G.zLie.mapOs x b • G.invD x a := by
  rw [invD, Diff.dx_mul, map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
  rfl


lemma invD_base (x : S) (a : S.Os (G.alg.π (G.zLie x))) :
    G.invD x (G.alg.π.mapOs _ a) = 0 := by
  rw [invD, show ((LieBundle.diffs G.alg.π).stalk _).dx (G.alg.π.mapOs _ a) = 0
    from Diff.rel_dx ((LieBundle.trivMap G.alg.π).stalk _) a, map_zero]

variable {ι : Type}

lemma basis_invD (x : S) {z : ι → G.alg.X.Os (G.zLie x)}
    (c : G.alg.π.Chart (G.zLie x) z) :
    ∃ b : Module.Basis ι (S.Os x) (G.invBundle x), ∀ i, b i = G.invD x (z i) := by
  have hb : G.invMap.IsBC := G.zLie.map𝒪.isBC_unitMod _
  have h : ((LieBundle.trivMap G.alg.π).stalk (G.zLie x)).IsStrict :=
    .of_trivial _ (fun _ => IsUnit.map _ isUnit_one) (fun _ => isUnit_one)
  exact ⟨(hb x).basis (c.formal.relBasis h), fun i =>
    ((hb x).basis_apply _ i).trans (congrArg _ (c.formal.relBasis_apply h i))⟩

variable [Smooth G.alg.π]

def funcLie {x : S} (m : G.lieBundle x) : G.invBundle x →ₗ[S.Os x] S.Os x := m

def readLie (z : G.alg.X.Raw) (x : S) : G.lieBundle x →ₗ[S.Os x] S.Os x where
  toFun m := G.funcLie m (G.invD x (z (G.zLie x)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


lemma regAt_readLie {x : S} {m : G.lieBundle.Raw} (hm : G.lieBundle.RegAt x m)
    {a : G.alg.X.Raw} (ha : G.alg.X.RegAt (G.zLie x) a) :
    S.RegAt x (fun y => G.readLie a y (m y)) :=
  S.regAt_𝒪.mp (G.vb_invBundle.fp.regAt_ihom_iff.mp hm _ (G.regAt_invD ha))

lemma bijective_readLie (x : S) {z : ι → G.alg.X.Raw}
    (c : G.alg.π.Chart (G.zLie x) (fun i => z i (G.zLie x))) :
    Bijective (fun m => fun i => G.readLie (z i) x m) := by
  obtain ⟨b,hb⟩ := G.basis_invD x c
  change Bijective (fun m : G.invBundle x →ₗ[S.Os x] S.Os x =>
    fun i => m (G.invD x (z i (G.zLie x))))
  constructor
  · intro m n e
    exact b.ext fun i => by rw [hb]; exact congrFun e i
  · intro a
    exact ⟨b.constr (S.Os x) a, funext fun i => by simpa only [hb] using b.constr_basis (S.Os x) a i⟩

variable {A : Type} [CommRing A] [IsLocalRing A]

lemma exists_localLie {s : S.pt A} {x : S} (φ : S.Os x →+* A)
    [IsLocalHom φ] (e : (S.ptOs x).map φ = s) (m : G.lieBundle x) :
    ∃ v : G.Lie s, ∀ a, v.tan.raw a = φ (G.readLie a x m) := by
  have ex : s.support = x := by rw [← e, Scheme.pt.support_map, Scheme.pt.support_ptOs]
  subst x
  have h : φ = s.evalOs :=
    Scheme.ptOs_map_injective _ (e.trans s.ptOs_map_evalOs.symm)
  subst φ
  suffices ∃ v : G.alg.π.Tangent (0 : G.pt s).val,
      ∀ a, v.raw a = s.evalOs (G.readLie a s.support m) by
    obtain ⟨v,hv⟩ := this
    exact ⟨⟨v⟩, hv⟩
  rw [← zeroHom_val]
  change ∃ v : (G.alg.π.mapOs (G.zLie s.support)).Tangent (G.zLie.pt s).evalOs,
    ∀ a : G.alg.X.Raw, RingHom.Tangent.eval (a (G.zLie s.support)) v =
      s.evalOs (G.readLie a s.support m)
  erw [Scheme.pt.evalOs_pt]
  refine ⟨RingHom.Tangent.mk
    (fun z => s.evalOs (G.funcLie m (G.invD _ z))) ?_ ?_ ?_, fun _ => rfl⟩
  · intro a b; rw [G.invD_add, map_add, map_add]
  · intro a b
    rw [G.invD_mul, map_add, map_add, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul]
    rfl
  · intro a
    rw [G.invD_base, map_zero, map_zero]


variable {s : S.pt A} {x : S}

def localLie (φ : S.Os x →+* A) [IsLocalHom φ] (e : (S.ptOs x).map φ = s) :
    G.lieBundle x →ₛₗ[φ] G.Lie s where
  toFun m := (G.exists_localLie φ e m).choose
  map_add' m n := by
    refine Lie.ext (Scheme.Hom.Tangent.ext_raw fun z => ?_)
    refine ((G.exists_localLie φ e (m+n)).choose_spec z).trans ?_
    simp [(G.exists_localLie φ e _).choose_spec]
  map_smul' a m := by
    refine Lie.ext (Scheme.Hom.Tangent.ext_raw fun z => ?_)
    refine ((G.exists_localLie φ e (a • m)).choose_spec z).trans ?_
    simp [(G.exists_localLie φ e _).choose_spec]

lemma raw_localLie (φ : S.Os x →+* A) [IsLocalHom φ] (e : (S.ptOs x).map φ = s)
    (m : G.lieBundle x) (z) :
    (G.localLie φ e m).tan.raw z = φ (G.readLie z x m) :=
  (G.exists_localLie φ e m).choose_spec z


lemma isBC_localLie (φ : S.Os x →+* A) [IsLocalHom φ] (e : (S.ptOs x).map φ = s) :
    IsBC φ (G.localLie φ e) := by
  obtain ⟨z,-,c⟩ := (G.alg.π.smoothAt (G.zLie x)).exists_chart_raw
  let ι := Fin (G.alg.π.rdim (G.zLie x))
  let E : G.lieBundle x ≃ₗ[S.Os x] (ι → S.Os x) :=
    LinearEquiv.ofBijective (LinearMap.pi (fun i => G.readLie (z i) x))
      (G.bijective_readLie x c)
  have c' : G.alg.π.Chart (0 : G.pt s).val.support
      (fun i => z i (0 : G.pt s).val.support) := by
    rw [← zeroHom_val, Scheme.pt.support_pt, ← e, Scheme.pt.support_map, Scheme.pt.support_ptOs]
    exact c
  let D : G.Lie s ≃ₗ[A] (ι → A) := (Lie.tanEquiv G s).trans
    (LinearEquiv.ofBijective _ c'.bijective_tangentEval)
  have h : ⇑(G.localLie φ e) = fun m => D.symm (φ ∘ E m) := by
    funext m
    exact D.toEquiv.eq_symm_apply.mpr
      (funext fun i => G.raw_localLie φ e m (z i))
  rw [h]
  exact (IsBC.of_linearEquiv D.symm).comp
    ((IsBC.pi (fun _ : ι => IsBC.ringHom φ)).comp (IsBC.of_linearEquiv E))

end OAI.NumberTheory.Transcendence.AGp
