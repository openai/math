module

public import OAI.NumberTheory.BSD.C04.Packet.Fixed
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.Central.Point.Good
public import OAI.NumberTheory.BSD.Central.Arith.Projects
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.C04.LocalEval.PlacePoint

/-!
# Point for one crossing

Given a crossing on restriction families and a sector (branch place),
there is a single good Point with a natural crossing arrow for all these
families, respecting packet relabeling controlled on the sector.

We take the Place point and project the rational-place crossing to
the block for the sector.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.C06.Ice
open ShaFiniteness Stage Obj AC Function OrderDual

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}

/-- One crossing, from box lo to box hi (dual orientation), on sector x. -/
public structure Event (V : PlaceEnv A pr) (p : pr) (i : ℤ)
    (lo hi : Box) (x : A.Place) where
  Q : A.Point
  good : Q.Good V.place
  arrow (X : RDiag A pr) (w : ℝ) :
    Q.obj (X.slot hi w) ⟶ₒ Q.obj (X.slot lo w)
  epi {X : RDiag A pr} (hx : X.Pre V) (w : ℝ) : Surjective (arrow X w)
  natural {X Y : RDiag A pr} (hx : X.Pre V) (hy : Y.Pre V)
      (f : X ⟶ᴰ Y) (w : ℝ) :
    Q.map (f.slot lo w) ∘ₒ arrow X w = arrow Y w ∘ₒ Q.map (f.slot hi w)
  packet {X : RDiag A pr} {rel : Relabel V} {a : ℝ} {y}
      (law : PacketLawOne V rel X a y)
      (w : ℝ) {g g' : Dyad} (h : rel p i x g g') (d : ℝ) :
    (arrow X w).map (Q.spec _ (ofDual (y hi w g' d))) ≤
      Q.spec _ (ofDual (y lo w g d))

namespace Event

/-! ## Projected block arrows -/

section

variable {v x : A.Place} (h : v.Branch x)
  {t : ℝ} {B C D : A.Bundle}

private def projected (v x : A.Place) (f : v.R t B ⟶ₒ v.R t C) :
    x.RK t B ⟶ₒ x.RK t C :=
  x.wrapRKHom t B C (v.block x f)

include h

private lemma projected_comp (g : v.R t C ⟶ₒ v.R t D) (f : v.R t B ⟶ₒ v.R t C) :
    projected v x (g ∘ₒ f) = projected v x g ∘ₒ projected v x f := by
  unfold projected
  rw [h.block_comp, x.wrapRKHom_comp]

private lemma projected_bundle (f : B ⟶ᵦ C) :
    projected v x (f.red v t) = (x.redK t).map f.obj := by
  unfold projected
  rw [h.block_red]
  rfl

private lemma projected_epi {f : v.R t B ⟶ₒ v.R t C} (hf : Surjective f) :
    Surjective (projected v x f) := by
  rw [← Hom.range_eq_top, projected, x.wrapRKHom_range,
    Hom.range_eq_top.mpr (h.block_surjective hf), map_top]

private lemma projected_natural {D' : A.Bundle} (f : v.R t B ⟶ₒ v.R t C)
    (f' : v.R t D ⟶ₒ v.R t D') (l : B ⟶ᵦ D) (r : C ⟶ᵦ D')
    (e : r.red v t ∘ₒ f = f' ∘ₒ l.red v t) :
    (x.redK t).map r.obj ∘ₒ projected v x f =
      projected v x f' ∘ₒ (x.redK t).map l.obj := by
  rw [← projected_bundle h, ← projected_bundle h, ← projected_comp h, ← projected_comp h, e]

private lemma projected_packet (vp : v.Projects x)
    (f : v.R t B ⟶ₒ v.R t C) (X : B.Cut) (Y : C.Cut)
    (hf : (x.sel _ ∘ₒ f).map (v.spec t B X) ≤ v.spec t C Y) :
    (projected v x f).map (x.specK t B X) ≤ x.specK t C Y := by
  rw [projected, ← x.wrapRK_spec, ← x.wrapRK_spec, x.wrapRKHom_map]
  apply (x.wrapRK t C).monotone
  rw [← vp.spec, ← vp.spec, ← h.down_map_map]
  have hh := Hom.map_mono (v.down x t C.obj) hf
  rw [← Hom.comp_map, ← Hom.assoc, h.down_sel, Hom.comp_map] at hh
  exact hh

end

/-! ## The event -/

variable [BarePlace.EvalGap] [A.TorsionComplete] {V : PlaceEnv A pr}
  {p : pr} {i : ℤ} {lo hi : Box} {x : A.Place} {t : ℝ}

private lemma good_point (h : (V.place p).Projects x) (ht : 0 < t) :
    (x.point t ht).Good V.place := by
  intro B X Y he
  rw [x.point_rigid_iff, ← h.spec, ← h.spec, ← h.spec,
    ← Hom.map_sup, he p t ht]

public theorem exists_event [SlotAPI] (ht : 0 < t) (hc : CrossAt p i t hi lo)
    (hb : (V.place p).Branch x) (hp : (V.place p).Projects x) :
    Nonempty (Event V p i lo hi x) := by
  let aux {X : RDiag A pr} (hx : X.Pre V) := hx.hasCross p hc.spec
  exact ⟨{
    Q := x.point t ht
    good := good_point hp ht
    arrow X w := projected (V.place p) x (X.cross (V.place p) t hi lo w)
    epi hx w := projected_epi hb (hx.cross_surjective (aux hx) w)
    natural hx hy f w := projected_natural hb _ _ _ _
      (hx.natural_cross hy f (aux hx) (aux hy) w)
    packet law w _ _ h d := projected_packet hb hp _ _ _ (law.cross p ht hc w h d)
  }⟩

end Event
end OAI.NumberTheory.BSD.C06.Ice
