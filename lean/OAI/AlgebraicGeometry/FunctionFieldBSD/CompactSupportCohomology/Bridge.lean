module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.BankDisk
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Pack
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Witness

/-!
# Compact-support comparison (interface)

For a witness presenting a permutation sheaf, `Model.bridge` is the compact-support
Shapiro isomorphism between

* the pocket using the punctured disks on the base curve;
* constant cochains on a model, relativized along formal disks (the whole trait,
  not just geometric edge points).

Two naturalities are needed: coefficient change (`bridge_post`), and
semilinear motion with coefficient change (`bridge_sail`).
`Witness.shapiro` is the ordinary (non-compact) cohomological comparison.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open Sel
open Coast

structure Bridges where
  shapiro
      {U V : Scheme.{0}} {g : V ⟶ U} [IsFinite g]
      {A : AbSh.{1,0} (EtSite U)} {R : Type} [AddCommGroup R] (w : Witness g A R) (i : ℤ) :
      A.H i ≃+ Et.cohom R V i
  shapiro_naturality
      {U V : Scheme.{0}} {g : V ⟶ U} [IsFinite g]
      {A : AbSh.{1,0} (EtSite U)} {R : Type} [AddCommGroup R] (w : Witness g A R)
      {U' V' : Scheme.{0}} {g' : V' ⟶ U'} [IsFinite g']
      {B : AbSh.{1,0} (EtSite U')} {S : Type} [AddCommGroup S] (w' : Witness g' B S)
      (a : A.Arrow B) (r : V' ⟶ V) (ψ : R →+ S)
      (h : w.Align w' a r ψ) (i : ℤ) (x : A.H i) :
      shapiro w' i (a.H i x) =
        (Et.post _ ψ).H i ((Et.pull R r).H i (shapiro w i x))
  bridge
      {k : Type} [Field k] [IsAlgClosed k]
      {U V : Scheme.{0}} {g : V ⟶ U} [IsFinite g] {C : Coast k U} (M : C.Model g)
      {A : AbSh.{1,0} (EtSite U)} {R : Type} [AddCommGroup R] (w : Witness g A R) (i : ℤ) :
      (C.pack A).C.H i ≃+ (M.bank R).C.H i
  bridge_post
      {k : Type} [Field k] [IsAlgClosed k]
      {U V : Scheme.{0}} {g : V ⟶ U} [IsFinite g] {C : Coast k U} (M : C.Model g)
      {A : AbSh.{1,0} (EtSite U)} {R : Type} [AddCommGroup R] (w : Witness g A R)
      {B : AbSh.{1,0} (EtSite U)} {S : Type} [AddCommGroup S] (w' : Witness g B S)
      (ψ : R →+ S) (a : (C.pack A).Hom (C.pack B))
      (h : w.Align w' a.U.arrow (𝟙 _) ψ)
      (i : ℤ) (x : (C.pack A).C.H i) :
      bridge M w' i (a.C.H i x) = (M.post ψ).C.H i (bridge M w i x)
  bridge_sail
      {k : Type} [Field k] [IsAlgClosed k]
      {U V : Scheme.{0}} {g : V ⟶ U} [IsFinite g] {C : Coast k U} (M : C.Model g)
      {A : AbSh.{1,0} (EtSite U)} {R : Type} [AddCommGroup R] (w : Witness g A R)
      {B : AbSh.{1,0} (EtSite U)} {S : Type} [AddCommGroup S] (w' : Witness g B S)
      (ψ : R →+ S)
      {σ : k →+* k} {m : C.Motion σ} (s : Sail M m)
      (a : (C.pack A).Arrow (C.pack B))
      (hl : ∀ v, (a.L v).base = EtSite.map (Shore.spin σ))
      (h : w.Align w' a.U s.main ψ)
      (i : ℤ) (x : (C.pack A).C.H i) :
      bridge M w' i (a.C.H i x) = (s.post ψ).C.H i (bridge M w i x)

class BridgeTheory : Prop where
  exists_data : Nonempty Bridges

variable [BridgeTheory]

def bridges : Bridges := Classical.choice BridgeTheory.exists_data

namespace Witness

def shapiro
    {U V : Scheme.{0}} {g : V ⟶ U} [IsFinite g]
    {A : AbSh.{1,0} (EtSite U)} {R : Type} [AddCommGroup R] (w : Witness g A R) (i : ℤ) :
    A.H i ≃+ Et.cohom R V i :=
  bridges.shapiro w i

lemma shapiro_naturality
    {U V : Scheme.{0}} {g : V ⟶ U} [IsFinite g]
    {A : AbSh.{1,0} (EtSite U)} {R : Type} [AddCommGroup R] (w : Witness g A R)
    {U' V' : Scheme.{0}} {g' : V' ⟶ U'} [IsFinite g']
    {B : AbSh.{1,0} (EtSite U')} {S : Type} [AddCommGroup S] (w' : Witness g' B S)
    (a : A.Arrow B) (r : V' ⟶ V) (ψ : R →+ S)
    (h : w.Align w' a r ψ) (i : ℤ) (x : A.H i) :
    shapiro w' i (a.H i x) =
      (Et.post _ ψ).H i ((Et.pull R r).H i (shapiro w i x)) :=
  bridges.shapiro_naturality w w' a r ψ h i x

end Witness

namespace Coast.Model

def bridge
    {k : Type} [Field k] [IsAlgClosed k]
    {U V : Scheme.{0}} {g : V ⟶ U} [IsFinite g] {C : Coast k U} (M : C.Model g)
    {A : AbSh.{1,0} (EtSite U)} {R : Type} [AddCommGroup R] (w : Witness g A R) (i : ℤ) :
    (C.pack A).C.H i ≃+ (M.bank R).C.H i :=
  bridges.bridge M w i

lemma bridge_post
    {k : Type} [Field k] [IsAlgClosed k]
    {U V : Scheme.{0}} {g : V ⟶ U} [IsFinite g] {C : Coast k U} (M : C.Model g)
    {A : AbSh.{1,0} (EtSite U)} {R : Type} [AddCommGroup R] (w : Witness g A R)
    {B : AbSh.{1,0} (EtSite U)} {S : Type} [AddCommGroup S] (w' : Witness g B S)
    (ψ : R →+ S) (a : (C.pack A).Hom (C.pack B))
    (h : w.Align w' a.U.arrow (𝟙 _) ψ)
    (i : ℤ) (x : (C.pack A).C.H i) :
    bridge M w' i (a.C.H i x) = (M.post ψ).C.H i (bridge M w i x) :=
  bridges.bridge_post M w w' ψ a h i x

lemma bridge_sail
    {k : Type} [Field k] [IsAlgClosed k]
    {U V : Scheme.{0}} {g : V ⟶ U} [IsFinite g] {C : Coast k U} (M : C.Model g)
    {A : AbSh.{1,0} (EtSite U)} {R : Type} [AddCommGroup R] (w : Witness g A R)
    {B : AbSh.{1,0} (EtSite U)} {S : Type} [AddCommGroup S] (w' : Witness g B S)
    (ψ : R →+ S)
    {σ : k →+* k} {m : C.Motion σ} (s : Sail M m)
    (a : (C.pack A).Arrow (C.pack B))
    (hl : ∀ v, (a.L v).base = EtSite.map (Shore.spin σ))
    (h : w.Align w' a.U s.main ψ)
    (i : ℤ) (x : (C.pack A).C.H i) :
    bridge M w' i (a.C.H i x) = (s.post ψ).C.H i (bridge M w i x) :=
  bridges.bridge_sail M w w' ψ s a hl h i x

end Coast.Model
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
