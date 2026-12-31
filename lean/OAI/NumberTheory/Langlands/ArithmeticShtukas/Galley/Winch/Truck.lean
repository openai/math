module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Robe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Sheave
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Full-bay collar payload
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

/-- The payload recipe, after hauling. -/
@[instance_reducible] def push : Press.Recipe x.Ws x.Ws :=
  match w with
  | .boost .. => Press.Recipe.id _
  | .lay _ P | .insert _ _ P => hoist P

abbrev rush := (x.haul w.wind.ν).seq w.push

theorem lawful_push : w.push.Lawful := by
  cases w with
  | boost => exact Press.Recipe.lawful_id
  | lay | insert => exact lawful_hoist _

theorem lawful : w.rush.Lawful :=
  (x.lawful_haul _).seq w.lawful_push

theorem measures : w.rush.Measures w.weight := by
  cases w with
  | boost => exact fun _ => (one_mul _).symm
  | lay | insert => exact measures_hoist _

/-- After hauling, before page change. -/
@[instance_reducible] def run {u v X Y} (f : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩) :
    z.Arrow F N ⟨u.enlarge w.wind.roles, w.wire X⟩ ⟨v.enlarge w.wind.roles, w.wire Y⟩ :=
  match w with
  | .boost k => k.drift f
  | .lay k P | .insert k _ P => Wind.lay P (k.drift f)

@[instance_reducible] def swap (X Y) : IsoA (w.wire X ⊗ₒ Y) (w.push.obj (X ⊗ₒ Y)) :=
  match w with
  | .boost .. => .refl _
  | .lay .. | .insert .. => swab ..

@[instance_reducible] def switched (X Y) := x.Ws.F.map (w.swap X Y).hom

theorem switched_iso (X Y) : (w.switched X Y).IsIso :=
  x.Ws.F.map_isIso (w.swap X Y).hom_isIso

theorem switched_boost (k : Wind L N) (X Y : x.Spool) :
    (boost (z := z) (F := F) k).switched X Y = aid (x.Ws.F (X ⊗ₒ Y)) :=
  x.Ws.F.map_aid _

theorem switch_wire {X Y} (f : x.Ws.arr X Y) (P) :
    x.Ws.A.wr (w.take f) P ≫ₐ w.switched Y P =
      w.switched X P ≫ₐ w.rush.map (x.Ws.A.wr f P) := by
  change _ = _ ≫ₐ w.push.map (x.Ws.stored.move _ _)
  rw [Stored.move_wr]
  cases w with
  | boost =>
    rw [switched_boost, switched_boost]
    exact (Mor.seq_aid _).trans (Mor.aid_seq _).symm
  | lay | insert => exact swab_wire ..

theorem switch_page (X) {Y Y' : x.Spool} (f : Mor Y Y') :
    x.Ws.F.map (w.wire X ◁ₐ f) ≫ₐ w.switched X Y' =
      w.switched X Y ≫ₐ w.rush.map (x.Ws.F.map (X ◁ₐ f)) := by
  change _ = _ ≫ₐ w.push.map (x.Ws.stored.move _ _)
  rw [Stored.move_passive, ← x.Ws.A.wl_passive, ← x.Ws.A.wl_passive]
  cases w with
  | boost =>
    rw [switched_boost, switched_boost]
    exact (Mor.seq_aid _).trans (Mor.aid_seq _).symm
  | lay | insert => exact swab_page ..

theorem switch_turn [Rollout.Tools] [S.Pulls] {u v X Y}
    (f : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩) (t) (h : a.Fits u t) (g : a.Fits v t) :
    a.stroke 1 (w.run f) t ≫ₐ w.switched Y _ =
      w.switched X _ ≫ₐ w.rush.map (a.stroke 1 f t) := by
  change _ = _ ≫ₐ w.push.map (x.Ws.stored.move _ _)
  erw [a.stroke_drift w.wind f h g]
  cases w with
  | boost =>
    rw [switched_boost, switched_boost]
    exact (Mor.seq_aid _).trans (Mor.aid_seq _).symm
  | lay k P | insert k _ P => exact a.stroke_swab (bay_one N) (k.drift f) P h g

@[instance_reducible] def ribbon (v : z.Y F L) (t) :
    Mor (a.page (w.word v) t) ((w.inlet a).page v t) :=
  match w with
  | .insert k o _ => a.gusset k o v t
  | .lay .. | .boost .. => aid _

abbrev slip (v) (t) := x.Ws.F.map (w.ribbon a v t)

variable (v : z.Y F L) (t : Line ℚ d)

structure Fits : Prop where
  left : (w.inlet a).Fits v t
  right : a.Fits (w.word v) t

namespace Fits

variable {w a v t} (h : w.Fits a v t)
include h

omit h in
theorem straddles {k : Wind L N} {o P} (h : (insert k o P).Fits a v t) :
    a.Straddles k o v t := ⟨h.left, h.right⟩

theorem iso : (w.slip a v t).IsIso := by
  cases w with
  | boost | lay => exact x.Ws.F.map_isIso (IsoA.refl _).hom_isIso
  | insert => exact h.straddles.iso

theorem tick (p : a.Passive) (p' : (w.inlet a).Passive)
    {t'} (h' : w.Fits a v t') (f : t ⟶ t') :
    x.Ws.F.map (a.tick (w.word v) f) ≫ₐ w.slip a v t' =
      w.slip a v t ≫ₐ x.Ws.F.map ((w.inlet a).tick v f) := by
  cases w with
  | insert => exact (h.straddles.tick p' p h'.straddles f).symm
  | boost | lay =>
    erw [← x.Ws.F.map_seq, ← x.Ws.F.map_seq]
    exact congrArg _ ((Mor.seq_aid _).trans (Mor.aid_seq _).symm)

omit h in
private theorem same {X X' Y Y' : x.Spool}
    (f : x.Ws.arr (X ⊗ₒ Y) (X' ⊗ₒ Y')) :
    f ≫ₐ x.Ws.A.wl _ (x.Ws.F.map (aid _)) =
      x.Ws.A.wl _ (x.Ws.F.map (aid _)) ≫ₐ f := by
  rw [x.Ws.F.map_aid, x.Ws.F.map_aid, Active.wl_aid, Active.wl_aid, Mor.seq_aid, Mor.aid_seq]

theorem page_turn [S.Pulls] [Rollout.Tools]
    {u X Y} (h' : w.Fits a u t)
    (f : z.Arrow F L ⟨v, X⟩ ⟨u, Y⟩) :
    a.stroke 1 (w.turn f) t ≫ₐ x.Ws.A.wl (w.wire Y) (w.slip a u t) =
      x.Ws.A.wl (w.wire X) (w.slip a v t) ≫ₐ (w.inlet a).stroke 1 (w.run f) t := by
  cases w with
  | insert => exact h.straddles.turn h'.straddles f _
  | boost | lay => exact same _

end Fits
end Winch
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
