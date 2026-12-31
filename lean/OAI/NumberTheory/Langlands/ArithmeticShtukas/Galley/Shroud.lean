module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Winch.Truck
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Hallier
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Full collar; winch activation
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S} {A : Dock z F L}

variable {N : Layout S} {D : Dock z F N}

namespace Winch

variable {σ : Type} {d : σ → ℕ}
    (w : Winch z F L N) (a : Aperture z F d)

def pin (v) (X) (t) := x.Ws.A.wl (w.wire X) (w.slip a v t) ≫ₐ w.switched X _

variable {w a}

namespace Fits

variable {v : z.Y F L} {t : Line ℚ d} (h : w.Fits a v t)
include h

theorem pin_iso (X) : (w.pin a v X t).IsIso := by
  refine Mor.IsIso.seq ?_ (w.switched_iso ..)
  obtain ⟨f, l, r⟩ := h.iso
  exact (x.Ws.A.wlIso _ ⟨_, f, l, r⟩).hom_isIso

theorem beat_page (p : a.Passive) (p' : (w.inlet a).Passive)
    {t'} (h' : w.Fits a v t') (f : t ⟶ t') (X) :
    a.beat (w.word v) X f ≫ₐ x.Ws.A.wl X (w.slip a v t') =
      x.Ws.A.wl X (w.slip a v t) ≫ₐ (w.inlet a).beat v X f := by
  unfold Aperture.beat
  rw [← x.Ws.A.wl_passive, ← x.Ws.A.wl_seq, h.tick p p' h', Active.wl_seq,
    Active.wl_passive _ _ ((w.inlet a).tick _ _)]

omit h [Serre.Available] in
private theorem pair {C : Ac} {X Y Z X' Y' Z' : C} {f : Mor X Y} {g : Mor Y Z}
    {f' : Mor X' Y'} {g' : Mor Y' Z'} {a : Mor X X'} {b : Mor Y Y'} {c : Mor Z Z'}
    (e : a ≫ₐ f' = f ≫ₐ b) (e' : b ≫ₐ g' = g ≫ₐ c) :
    a ≫ₐ f' ≫ₐ g' = (f ≫ₐ g) ≫ₐ c := by
  rw [← Mor.seq_assoc, e, Mor.seq_assoc, e', Mor.seq_assoc]

theorem pin_tick (p : a.Passive) (p' : (w.inlet a).Passive)
    {t'} (h' : w.Fits a v t') (f : t ⟶ t') (X) :
    a.beat (w.word v) (w.wire X) f ≫ₐ w.pin a v X t' =
      w.pin a v X t ≫ₐ w.rush.map ((w.inlet a).beat v X f) :=
  pair (h.beat_page p p' h' f _) (w.switch_page ..)

theorem pin_turn [S.Pulls] [Rollout.Tools]
    {u X Y} (h' : w.Fits a u t)
    (f : z.Arrow F L ⟨v, X⟩ ⟨u, Y⟩) :
    a.stroke 1 (w.turn f) t ≫ₐ w.pin a u Y t =
      w.pin a v X t ≫ₐ w.rush.map ((w.inlet a).stroke 1 f t) :=
  pair (h.page_turn h' f) (w.switch_turn _ _ _ h.left h'.left)

omit h in
theorem pin_wire {X Y} (f : x.Ws.arr X Y) :
    x.Ws.A.wr (w.take f) _ ≫ₐ w.pin a v Y t =
      w.pin a v X t ≫ₐ w.rush.map (x.Ws.A.wr f _) :=
  pair (Active.Commute.passive_right x.Ws.A (w.take f) (w.ribbon a v t)) (w.switch_wire ..)

end Fits

variable [Fintype σ]
    (h : (w.inlet a).Opens A) (k : a.Opens D)

include h k in
theorem fits {v t} (e : (w.inlet a).Sees v t) : w.Fits a v t :=
  ⟨Aperture.fits_live h e, Aperture.fits_live k ((w.sees a v t).mp e)⟩

variable [S.Pulls] [Rollout.Tools]

@[instance_reducible] def shroud : w.Collar a 1 1 w.rush where
  zip := w.pin a
  iso _ X _ e := (fits h k e).pin_iso X
  tick _ X _ _ f e e' := (fits h k e).pin_tick k.passive h.passive (fits h k e') f X
  turn f _ e e' := (fits h k e).pin_turn (fits h k e') f

theorem handles : (shroud h k).Handles :=
  fun _ _ _ f _ _ => Fits.pin_wire f

end Winch

omit [Serre.Available] in
theorem shrouded [Db.Law] [Rollout.Tools] [SealLaw] [PricingAPI]
    [ComparisonAPI] [PrismLaw] [InkLaw] : WinchLaw where
  holds g := by
    obtain ⟨_, _, _, _, k, h⟩ := g.watch
    exact (Winch.shroud h k).tight g h k (Winch.lawful _) (Winch.measures _)
      (Winch.handles h k)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
