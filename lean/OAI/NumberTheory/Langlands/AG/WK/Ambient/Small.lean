module

public import OAI.NumberTheory.Langlands.AG.WK.Ambient.Push
public import OAI.NumberTheory.Langlands.AG.EG.Wide
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.IsBCTensor

/-! # Small modules: killed by the ideal
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Mesh
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {s : Set X.Pt}

namespace WK.Ambient
open EG
variable {W : Space k} {H : GD W} {u : W ⟶ X} {i : H.Map G u}
variable {A B : CommAlgCat.{0} k}
variable (h : Ambient i s)


lemma point_iff (x : X A) (p) :
    point x p ∈ s ↔ h.I x ≤ p.asIdeal := by
  have g : Set.range (ptMap u) ⊆ h.closed.ideal.vanishing := by
    rintro _ ⟨t,rfl⟩
    cases t with | point _ y _ =>
    rw [ptMap_point,QIdeal.mem_vanishing,(h.closed.defines.mem _).mp ⟨y,rfl⟩]
    exact bot_le
  refine ⟨fun e => g ((Set.ext_iff.mp h.range _).mpr e), fun le => ?_⟩
  obtain ⟨y,e⟩ := (h.closed.defines.mem (X.map (toResidue p) x)).mpr (by
    rw [QIdeal.naturality,ideal_map_bot_iff]
    exact le.trans (le_of_eq (congrArg PrimeSpectrum.asIdeal (primeMap_toResidue p ⊥)).symm))
  rw [← h.range]
  exact ⟨point y ⊥, by rw [ptMap_point,e,point_toResidue]⟩

lemma fg (x : X A) : (h.I x).FG := by
  rw [← (h.cut x).ker]
  let := (ring (h.q x)).toAlgebra
  have : Algebra.FinitePresentation A (h.R x) := (h.lfp.base (h.cut x).sq).spec
  exact Algebra.FinitePresentation.ker_fG_of_surjective
    (Algebra.ofId A (h.R x)) (h.cut x).surj

structure Small (h : Ambient i s) (V : MD G.net) : Prop where
  ok : Ok G s V
  killed : h.Killed V


variable {V T : MD G.net}

lemma killed_support (z : h.Killed V) : V.NetSupp s := by
  intro A _ x hx
  have e : h.I x.val = ⊤ := by
    by_contra a
    exact hx ((h.point_iff ..).mpr (IsLocalRing.le_maximalIdeal a))
  have zero (v : V.obj x) : v = 0 := (one_smul A v).symm.trans (z x _ (by rw [e]; trivial) v)
  exact ⟨fun v w => (zero v).trans (zero w).symm⟩

lemma sub {f : T ⟶ V} (z : h.Killed V)
    (hf : ∀ ⦃A⦄ (x : G.net.pt A), Function.Injective (f.app x)) :
    h.Killed T :=
  fun _ x r e v => hf x (by rw [map_smul,z x r e,map_zero])

lemma quot {f : V ⟶ T} (z : h.Killed V)
    (hf : ∀ ⦃A⦄ (x : G.net.pt A), Function.Surjective (f.app x)) :
    h.Killed T := by
  intro A x r e v
  obtain ⟨v,rfl⟩ := hf x v
  rw [← map_smul,z x r e,map_zero]

lemma replete_small : Replete h.Small where
  vanish t := ⟨replete.vanish t, fun _ x _ _ _ => t x _⟩
  bij b := ⟨fun v => ⟨(replete.bij b).mp v.ok, h.quot v.killed (fun _ x => (b x).2)⟩,
    fun t => ⟨(replete.bij b).mpr t.ok, h.sub t.killed (fun _ x => (b x).1)⟩⟩

lemma cut_flat (x : G.net.pt A) : Flat (ofPoint (h.pt x.val)) :=
  x.property.base (h.cut x.val).sq.flip

def cutter (h : Ambient i s) (x : G.net.pt A) : H.net.pt (h.R x.val) :=
  ⟨h.pt x.val,h.cut_flat x⟩

lemma atlas_cut (x : G.net.pt A) (hx : FpqcSurj (ofPoint x.val)) :
    FpqcSurj (ofPoint (h.cutter x).val) :=
  hx.base (h.cut x.val).sq.flip

lemma cut_fp (x : X A) (M : ModuleCat.{0} (h.R x)) (m : Module.FinitePresentation (h.R x) M) :
    Module.FinitePresentation A (plain (h.q x) M) := by
  let := (ring (h.q x)).toAlgebra
  let := Module.compHom M (ring (h.q x))
  have : IsScalarTower A (h.R x) M := .of_algebraMap_smul (fun _ _ => rfl)
  have : Module.FinitePresentation A (h.R x) :=
    Module.finitePresentation_of_surjective (Algebra.linearMap _ _) (h.cut x).surj
      (show (RingHom.ker (h.cut x).q.hom).FG from (h.cut x).ker.symm ▸ h.fg x)
  exact Module.FinitePresentation.trans A M (h.R x)

lemma cart_wet {N : MD G.mesh} (n : N.Cart) : N.net.Wet :=
  fun _ _ _ _ _ a _ => n a

lemma push_small {M : MD H.mesh} (m : M.Cart) (o : Ok H Set.univ M.net) :
    h.Small (h.push M).net where
  killed := h.push_killed M
  ok := ⟨cart_wet (h.push_cart m), fun _ x => h.cut_fp x.val _ (o.fp (h.cutter x)),
    h.killed_support (h.push_killed M)⟩


lemma bc_fp {R S M N : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {φ : R →+* S} {f : M →ₛₗ[φ] N} (c : IsBC f) (m : Module.FinitePresentation R M) :
    Module.FinitePresentation S N :=
  letI := φ.toAlgebra
  .of_equiv (IsBC.fromTensor (R := R) (S := S) c)

lemma restrict_cart {N : MD G.mesh} (n : N.Cart) : (restrict i N).Cart :=
  fun _ _ _ _ _ a => n (GD.Step.push a i)

lemma restrict_ok (x : G.net.pt A) (d : Detect (h.cutter x))
    {N : MD G.mesh} (n : N.Cart) (o : Ok G s N.net) :
    Ok H Set.univ (restrict i N).net := by
  have w := cart_wet (restrict_cart (i := i) n)
  exact ⟨w, d w (bc_fp (n (h.π x.val)) (o.fp x)), fun _ _ _ b => (b trivial).elim⟩

end WK.Ambient

end OAI.NumberTheory.Langlands.AG
