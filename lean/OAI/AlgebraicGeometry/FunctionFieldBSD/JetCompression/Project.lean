module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.SheafCodes.Base
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.PushSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Shape
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Square
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic

/-!
# Pulling back along the projection
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Function

private lemma bijective_raw {I Y : Type} (M : I → Type) [∀ i, Zero (M i)]
    {i j : I} (e : i = j) {a : M i → Y} {b : M j → Y}
    (ha : Bijective a) (h : ∀ s : ∀ i, M i, b (s j) = a (s i)) : Bijective b := by
  classical
  subst j
  have : b = a := funext fun v => by simpa using h (Function.update 0 i v)
  rwa [this]

lemma Carrier.squarePush_bijective
    {X X' Y Y' : Scheme.{0}}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {a : X' ⟶ X} {b : Y' ⟶ Y}
    {N : X.Mod} {N' : X'.Mod}
    (w : a ≫ f = g ≫ b) (hf : Topology.IsInducing f) (hg : Topology.IsInducing g)
    (v : ModSh.Map a.map𝒪 N N')
    {x : X'} (hv : Bijective (v x)) :
    Bijective ((N'.isPush_counit g).squarePush (N.counit f) v w (g x)) :=
  (((N'.isPush_counit g).bijective_of_isInducing hg x).of_comp_iff' _).mp
    (bijective_raw (N.fwd f) (show f (a x) = b (g x) from congrArg (fun u => u x) w)
      (hv.comp ((N.isPush_counit f).bijective_of_isInducing hf (a x)))
      (fun s => congrFun ((N'.isPush_counit g).squarePush_raw _ v w s) x))

variable {k : Type} [Field k] [Fact (ringChar k).Prime] {d m : ℕ}
local notation "p" => ringChar k
open Carrier Coding Endpoint

namespace Panel

variable (U : Panel k d) (e : ℕ)

lemma carrier_frob_inducing (m : ℕ) : Topology.IsInducing (U.frobD e m) := by
  apply (U.ι m).isClosedEmbedding.isInducing.of_comp_iff.mp
  change Topology.IsInducing (U.frobD e m ≫ U.ι m)
  rw [Scheme.thickFrob_ι]
  exact (U.ι _).isClosedEmbedding.isInducing

lemma carrier_frob_pointD (hm : 0 < m) (b) :
    U.frobD e m (U.pointD (mul_pow_pos' hm e) b) = U.pointD hm b := by
  apply (U.ι m).isClosedEmbedding.injective
  rw [← Scheme.Hom.comp_apply, Scheme.thickFrob_ι, Scheme.Hom.comp_apply,
    Scheme.iterateFrobenius_apply, U.ι_pointD, U.ι_pointD]

end Panel

namespace DeformationData

variable {U : Panel k d} (D : DeformationData U) (q : Setup d) (e : ℕ)

lemma κ_square (m : ℕ) :
    BFlag.mapD D.flag _ ≫ D.A.frobD e m = U.frobD e m ≫ BFlag.mapD D.flag m := by
  rw [← cancel_mono (D.A.ι m), Category.assoc, Category.assoc, Scheme.thickFrob_ι,
    BFlag.mapD_ι_assoc, BFlag.mapD_ι, Scheme.thickFrob_ι_assoc,
    Scheme.iterateFrobenius_naturality]

lemma project_code
    {M : (D.A.D (q.m*p^e)).Mod} {N : (U.D (q.m*p^e)).Mod}
    (a : (M.pb (BFlag.mapD D.flag _)).Equiv N) :
    ∃ g : (D.A.code q (M.fwd (D.A.frobD e q.m))).Hom (U.code q (N.fwd (U.frobD e q.m))),
      ∀ i, Bijective (g.cor i).f := by
  let v := (M.unit _).postcomp a.toHom
  let w := (N.isPush_counit _).squarePush (M.counit _) v (D.κ_square e q.m)
  have hv : v.IsBC := (M.isBC_unit _).postcomp _ (fun x => (a x).bijective)

  have hb (b) : Bijective (w (U.pointD q.mpos b)) := by
    rw [← U.carrier_frob_pointD e]
    exact squarePush_bijective _ (D.A.carrier_frob_inducing ..) (U.carrier_frob_inducing ..)
      v ((hv _).bijective (Scheme.Hom.bijective_mapOs_baseChange
        (BFlag.isPullback_mapD D.flag _) (by rw [U.ι_pointD]; exact D.stalk _)))
  have hg : (BFlag.mapD D.flag q.m).lineMap (D.A.HD q.m ^ q.s) = U.HD q.m ^ q.s := by
    rw [map_pow, BFlag.carrier_HD]
  obtain ⟨g, h, _⟩ := (U.change_node q D.flag D.ν_π).hom q (twistMap w hg) (fun _ => hb _)
  exact ⟨g,h⟩

end DeformationData
end OAI.AlgebraicGeometry.FunctionFieldBSD
