module

public import OAI.NumberTheory.BSD.C08.Replace.MObj
public import OAI.NumberTheory.BSD.C07.Profile.TransferDefs

/-!
# Renewal data

Centered replacement outputs a new full masked family per old one.
On slots the renewal is identified *generically*, compatibly with
places, and on arrows between families it acts via this identification.

This interface is independent of the particular construction by limits.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD

variable {A A' : AC} [A.Tensor] [A'.Tensor]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {G : PhaseGroup}

structure Renewal (R : Rot V G) (R' : Rot V' G) (M : V.Map V') where
  obj (x : MObj R) : MObj R'
  rho (x : MObj R) : (obj x).x.rho = x.x.rho

  link (x : MObj R) : M.RLink x.x (obj x).x
  gain (x : MObj R) : x.masks.Gain (link x) 1
  transfer (x : MObj R) : x.masks.transfer (link x) = (obj x).masks

  map {x y : MObj R} (f : x.x ⟶ᴰ y.x) (hf : x.masks.Respects y.masks f) :
    (obj x).x ⟶ᴰ (obj y).x
  map_link {x y : MObj R} {f : x.x ⟶ᴰ y.x} (hf : x.masks.Respects y.masks f) :
    (link x).Rel (link y) f (map f hf)
  respects {x y : MObj R} {f : x.x ⟶ᴰ y.x} (hf : x.masks.Respects y.masks f) :
    (obj x).masks.Respects (obj y).masks (map f hf)

  bagGood (x : MObj R) (B : Box) (K : SlotKey G) (h : x.masks.BagGood B K) :
    (obj x).masks.BagGood B K
  bagLink (x : MObj R) (B : Box) (K : SlotKey G) (w : ℝ) (h : x.masks.BagGood B K) :
    M.WeakLink (x.bag B K w) ((obj x).bag B K w)
  bag_proj (x : MObj R) (B : Box) (K : SlotKey G) (w : ℝ) (h : x.masks.BagGood B K) :
    ((link x).slot B w).fiber.relHom (bagLink x B K w h).fiber
      (x.masks.bagProj B K w).fiber ((obj x).masks.bagProj B K w).fiber
  bag_rank (x : MObj R) (B : Box) (K : SlotKey G) (w : ℝ) (h : x.masks.BagGood B K) :
    ((obj x).bag B K w).rank = (x.bag B K w).rank
  bag_mass (x : MObj R) (B : Box) (K : SlotKey G) (w : ℝ) (h : x.masks.BagGood B K) :
    ((obj x).bag B K w).mass = (x.bag B K w).mass

namespace Renewal

variable {R : Rot V G} {R' : Rot V' G} {M : V.Map V'}
variable (r : Renewal R R' M) (x : MObj R)

theorem bagLink_full (B : Box) (w : ℝ) (h : x.masks.BagGood B .full) :
    r.bagLink x B .full w h = (r.link x).slot B w := by
  symm
  apply PlaceEnv.Map.WeakLink.ext
  exact AddFun.Link.eq_of_rel_id (r.bag_proj x B .full w h)

theorem slot_mass (B : Box) (w : ℝ) :
    ((r.obj x).x.slot B w).mass = (x.x.slot B w).mass :=
  ((r.gain x).mass B w).trans (one_mul _)

theorem law : (r.obj x).masks.law = x.masks.law := by
  rw [← r.transfer]
  rfl

end Renewal
end OAI.NumberTheory.BSD
