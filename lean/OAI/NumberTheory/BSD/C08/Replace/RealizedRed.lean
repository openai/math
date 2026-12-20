module

public import OAI.NumberTheory.BSD.C08.Replace.Realized
public import OAI.NumberTheory.BSD.C08.Replace.Spectate
public import OAI.NumberTheory.BSD.C08.Pose.Red
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C04.RF.Strong
import OAI.NumberTheory.BSD.C08.Replace.SpecializeLimit

/-!
# Specializing realization

Combines specialization estimate with escaping radix.
At all linked places, given nearness, Realized isomorphisms are biregular,
with explicit bridges on their reductions.
-/

@[expose] public section
noncomputable section

open Function Filter
open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD

variable {A A' : AC} [A.Tensor] [A'.Tensor]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {G : PhaseGroup}
variable {I : Type} {u : Ultrafilter I}

namespace AC

private theorem data (v : A.Place) (t : ℝ) {B X} (P : Bundle.Pose B X) :
    Bundle.Pose.RedData v t P (P.red v t) where
  hi := (P.spec_hi v t).symm
  coin _ _ h := h

namespace Transport.Link

variable {T : Transport u (fun _ => A) A'}
variable {v : A.Place} {v' : A'.Place} (hv : T.PlaceLink (fun _ => v) v') (t : ℝ)
variable {B D X Y : I → A.Bundle} {x y : A'.Bundle}
variable (l : T.Link X x) (m : T.Link Y y)

private theorem rel_red_prod :
    ((l.prod m).red hv.bare t).relIso ((l.red hv.bare t).prod (m.red hv.bare t))
      (fun i => (v.red t).prodIso (X i).obj (Y i).obj)
      ((v'.red t).prodIso x.obj y.obj) :=
  ((l.rel_fst m).red hv.bare t).prod ((l.rel_snd m).red hv.bare t)

open Obj.Pose in
theorem specialize_bridge
    (P : ∀ i, (B i).Pose (X i)) (Q : ∀ i, (D i).Pose (Y i))
    (f : ∀ i, B i ⟶ᵦ D i)
    (near : Near u (fun i => (P i).fiber) (fun i => (Q i).fiber) (fun i => (f i).fiber))
    (hinj : ∀ᶠ i in (u : Filter I), Injective ((v.red t).map (f i).obj))
    (e : x.fiber ≅ₒ y.fiber)
    (he : Covers (fun i => (P i).fiber) (fun i => (Q i).fiber)
      (fun i => (f i).fiber) l.fiber m.fiber e) :
    ∃ g : v'.R t x ≅ₒ v'.R t y, v'.Sync t x y e.hom g.hom ∧
      Covers (fun i => (P i).red v t) (fun i => (Q i).red v t)
        (fun i => (v.red t).map (f i).obj) (l.red hv.bare t) (m.red hv.bare t) g :=
  bridge_sync v v' t P Q _ _ f (fun i => data v t (P i)) (fun i => data v t (Q i))
    near hinj _ _ e
    ((rel_red_prod hv t l m).hom.map (hv.spec t (l.prod m) he.graph))

end Transport.Link
end AC

open AC

variable {R : Rot V G} {R' : Rot V' G} {S : AC.Strong A A'}
variable {T : AC.Transport u (fun _ => A) A'}
variable (K : ReSetting R R' S T)

variable (x : MObj R) (B : Box) (k : SlotKey G) (w : ℝ) (c : I → ℝ)
variable {C D X' Y : I → A.Bundle}
variable (ℓ : ∀ i, x.bag B k (w + c i) ⊗ᵦ C i ≅ᵦ D i)
variable (P' : ∀ i, (C i).Pose (X' i)) (Q : ∀ i, (D i).Pose (Y i))

namespace MObj

private theorem leap_sharp (hk : x.masks.BagLaw V B k) (p : pr) (i : I) (hc : 0 ≤ c i) :
    ((x.masks.bagRad B k).leap p w (c i) ⊗ₕᵦ (C i).id).Sharp (V.place p) := by
  rw [BDiag.leap_eq _ _ _ hc]
  exact (hk.sharp p _).tens_right _

theorem flight_bijective (hk : x.masks.BagLaw V B k)
    (u : Ultrafilter I) (i : I) (hc : 0 ≤ c i) :
    Bijective (x.flight B k w c ℓ u i).fiber :=
  (ℓ i).fiber.bijective.comp (leap_sharp _ _ _ _ _ hk _ i hc).bijective

theorem flight_red [SharpAPI] [UFree u]
    (hk : x.masks.BagLaw V B k)
    (hc : ∀ᶠ i in (u : Filter I), 0 ≤ c i) (p : pr) (t : ℝ) :
    ∀ᶠ i in (u : Filter I), Injective (((V.place p).red t).map (x.flight B k w c ℓ u i).obj) := by
  filter_upwards [hc, V.escaping_ne u p] with i hi ne
  rw [flight, Bundle.Hom.comp_obj, AddFun.map_comp]
  exact (((V.place p).red t).mapIso (ℓ i).obj).injective.comp
    (((leap_sharp _ _ _ _ _ hk _ i hi).red_other (V.coprime ne) t).1)

abbrev lhs (i : I) :=
  (Bundle.Pose.full (x.bag B k w)).tens (P' i)

structure Juxtaposed (u : Ultrafilter I) : Prop where
  law : x.masks.BagLaw V B k
  nonneg : ∀ᶠ i in (u : Filter I), 0 ≤ c i
  near : Obj.Pose.Near u (fun i => (x.lhs B k w P' i).fiber)
    (fun i => (Q i).fiber) (fun i => (x.flight B k w c ℓ u i).fiber)

variable {x B k w c ℓ P' Q}

theorem Juxtaposed.realized (a : x.Juxtaposed B k w c ℓ P' Q u) {j y}
    (l : T.G.Link (fun i => (X' i).fiber) j) (m : T.G.Link (fun i => (Y i).fiber) y) :
    ∃ e, K.Realized x B k w c ℓ P' Q l m e :=
  a.near.exists_covers T.limit ((K.fiber _).tens l) m

end MObj

namespace ReSetting

@[implicit_reducible] def spectate (X : A.Bundle) {J : A'.Bundle} (l : T.Link X' J) :
    T.Link (fun i => X ⊗ᵦ X' i) ((J.tensRight.comp S.toMap).bundle X) :=
  (K.bundle X).spectate S.toMap l

variable {K x B k w c ℓ P' Q} [T.IsLimit] [SharpAPI]

namespace Realized
variable {J y : A'.Bundle}
variable {l : T.Link X' J} {m : T.Link Y y}
variable {e : S.G.obj (x.bag B k w).fiber ⊗ₒ J.fiber ≅ₒ y.fiber}
variable (h : K.Realized x B k w c ℓ P' Q l.fiber m.fiber e)

variable (a : x.Juxtaposed B k w c ℓ P' Q u) (p : pr) (t : ℝ)
include h a

private theorem spec :
    ∃ g : (V'.place p).R t ((J.tensRight.comp S.toMap).bundle (x.bag B k w)) ≅ₒ
        (V'.place p).R t y, (V'.place p).Sync t _ _ e.hom g.hom ∧
        Obj.Pose.Covers
          (fun i => (x.lhs B k w P' i).red (V.place p) t)
          (fun i => (Q i).red (V.place p) t)
          (fun i => (x.flight B k w c ℓ u i).red (V.place p) t)
          ((K.spectate (x.bag B k w) l).red (K.place p).bare t)
          (m.red (K.place p).bare t) g := by
  let := T.ufree
  exact (K.spectate (x.bag B k w) l).specialize_bridge (K.place p) t m
    (x.lhs B k w P') Q (x.flight B k w c ℓ u) a.near
    (x.flight_red B k w c ℓ a.law a.nonneg p t) e h.covers

theorem bireg :
    (V'.place p).Bireg ((J.tensRight.comp S.toMap).bundle (x.bag B k w)) y e := by
  intro t
  obtain ⟨g,hg,_⟩ := h.spec a p t
  exact ⟨g,hg⟩

theorem covers_red :
    Obj.Pose.Covers
      (fun i => (x.lhs B k w P' i).red (V.place p) t)
      (fun i => (Q i).red (V.place p) t)
      (fun i => (x.flight B k w c ℓ u i).red (V.place p) t)
      ((K.spectate (x.bag B k w) l).red (K.place p).bare t)
      (m.red (K.place p).bare t) ((h.bireg a p).redIso t) := by
  obtain ⟨g,hg,h'⟩ := h.spec a p t
  rwa [show (h.bireg a p).redIso t = g from Obj.Iso.ext_hom hg.rhom_eq]

end Realized
end ReSetting
end OAI.NumberTheory.BSD
