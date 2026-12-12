module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure.ArithmeticTransport
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.Approximation

/-!
# Field automorphism paths
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open OAI.NumberTheory.Transcendence Groups PurePeriod OAI.NumberTheory.Transcendence.Curves.Paths AG Jacobi.Pure Filter CategoryTheory _root_.AlgebraicGeometry

variable {σ : GalC} {k l : Fieldlet}
variable {X Y : Scheme.{0}} {x y z : X.pt ℂ}

def Takes (σ : GalC) {X : Scheme.{0}} (x y : X.pt ℂ) : Prop := x.map σ.toRingHom = y

lemma Takes.send (h : Takes σ x y) (f : X ⟶ Y) {a b : Y.pt ℂ}
    (ha : f.pt x = a) (hb : f.pt y = b) : Takes σ a b := by
  unfold Takes
  rw [← ha, ← Scheme.pt.pt_map,h,hb]

lemma takes_pin (h : Fixes σ k.E) : Takes σ k.pin k.pin := by
  unfold Takes Fieldlet.pin
  rw [Sp.pt_map]
  exact congrArg _ (RingHom.ext h)

lemma Fieldlet.fix_down (h : k ≤ l) (f : Fixes σ l.E) : Fixes σ k.E :=
  fun a => f ⟨_, h a.property⟩

def Takes.path (h : Takes σ x y) : ComplexEtalePath x y :=
  EtEmbedding.path ⟨σ.toRingHom,congrArg Scheme.pt.hom h⟩

lemma Takes.send_path (h : Takes σ x y) (f : X ⟶ Y) {a b : Y.pt ℂ}
    (ha : f.pt x = a) (hb : f.pt y = b) :
    OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath f ha hb h.path = (h.send _ ha hb).path :=
  mapEtalePath_embedding _ _ _ _ _ rfl

lemma Takes.path_shift (h : Takes σ x y) (e : y = z) :
    h.path.trans (Route.id e) = (show Takes σ x z from e ▸ h).path := by
  subst z
  exact Site.FPath.trans_refl _

lemma Route.small_pin {U : Set (ComplexEtalePath k.pin k.pin)} (h : U ∈ nhds 1) :
    ∀ᶠ l : Fieldlet in atTop, ∀ σ : GalC, Fixes σ l.E →
      ∃ e : Takes σ k.pin k.pin, e.path ∈ U := by
  obtain ⟨Z,g,_,_,z,hz,t⟩ := basis 1 h
  filter_upwards [factors (g ≫ k.base) z] with l hl σ hσ
  obtain ⟨s,rfl⟩ := hl
  have a : Takes σ (s.pt l.pin) (s.pt l.pin) := (takes_pin hσ).send _ rfl rfl
  refine ⟨a.send _ hz hz,t _ ?_⟩
  rw [← a.send_path g hz hz,arrival_one,arrival_send_self]

variable {A : Type} [Var A] [QForm A]
namespace Model
variable (M : Model (qmodel A) k)

lemma takes_spot (h : Fixes σ k.E) (a) :
    ∃ b, Takes σ (M.spot a) (M.spot b) := by
  obtain ⟨b,e⟩ := (M.range_spot ((M.spot a).map σ.toRingHom)).mpr (by
    rw [Scheme.pt.pt_map,spot_over]
    exact takes_pin h)
  exact ⟨_,e.symm⟩

lemma takes_raise_iff (h : k ≤ l) (f : Fixes σ l.E) (a b) :
    Takes σ ((M.raise h).spot a) ((M.raise h).spot b) ↔ Takes σ (M.spot a) (M.spot b) := by
  have p (c) (e : Takes σ ((M.raise h).spot a) ((M.raise h).spot c)) :=
    e.send _ (M.cas_spot h a) (M.cas_spot h c)
  refine ⟨p _,fun g => ?_⟩
  obtain ⟨c,e⟩ := (M.raise h).takes_spot f a
  obtain rfl : b = c := M.spot_injective (g.symm.trans (p _ e))
  exact e

lemma takes_small {a} (ha : QPt a) {U : Set (ComplexEtalePath (M.spot a) (M.spot a))} (h : U ∈ nhds 1) :
    ∀ᶠ l : Fieldlet in atTop, ∀ σ : GalC, Fixes σ l.E →
      ∃ e : Takes σ (M.spot a) (M.spot a), e.path ∈ U := by
  obtain ⟨b,hs,i⟩ := ((M.sec ha).and (eventually_ge_atTop k)).exists
  obtain ⟨s,hs⟩ := hs i
  have w : (s ≫ M.cas i).pt b.pin = M.spot a := by
    rw [Scheme.pt.pt_comp,hs,cas_spot]
  have p : mapEtalePath _ w w ⁻¹' U ∈ nhds 1 := by
    refine (continuous_mapEtalePath ..).continuousAt.preimage_mem_nhds ?_
    rw [show mapEtalePath _ w w 1 = 1 from Route.id_send _ w w rfl]
    exact h
  filter_upwards [Route.small_pin p] with l hl σ hσ
  obtain ⟨e,he⟩ := hl σ hσ
  exact ⟨e.send _ w w,by rw [← e.send_path _ w w];exact he⟩

end Model
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
