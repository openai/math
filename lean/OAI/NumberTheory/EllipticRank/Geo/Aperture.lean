module

public import OAI.NumberTheory.EllipticRank.Geo.Lens
public import OAI.NumberTheory.EllipticRank.Geo.Strobe
public import OAI.NumberTheory.EllipticRank.SAM.Rig
public import OAI.NumberTheory.RankCircuits.HX.Quotient

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

@[internal] abbrev Points (p : ★(Stage)) : NSA.Obj := ★(Node p)
@[internal] abbrev Fuels (p : ★(Stage)) : NSA.Obj := ★(Flash p)

/-- Zoom by a mask of nodes (reading node with phase set to zero). -/
@[internal] def aperture {p : ★(Stage)} (P : Window p) (l : IPred (Points p)) :
    Window p := ★(focus P l)

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

variable (P : Window p)

def zoom (l : IPred (Points p)) :=
  (a.view P).inc.preimage (a.view (aperture P l))

@[legal] theorem legal_zoom : Legal (a.zoom P) := by unfold zoom; legal

theorem zoom_image (l) :
    (a.view P).inc.image (a.zoom P l) = a.view (aperture P l) := by
  rw [zoom,Hom.image_preimage,Sub.inc_range]
  exact inf_eq_right.mpr (a.view_mono (by standardize; exact fun _ => And.left))

theorem zoom_dim (l) : (a.zoom P l).dim = (a.view (aperture P l)).dim := by
  rw [← zoom_image,(a.view P).inc_injective.dim_image]

open IPred

/-- Screen within window, using nodes as points. -/
def screen : SAM.Screen (Points p) (a.view P).obj where
  atSet := a.zoom P
  legal_atSet := a.legal_zoom _
  full := by
    have e : aperture P fullP = P := by
      standardize; funext; exact propext (and_iff_left trivial)
    rw [zoom,e]
    ext; simp
  empty := by
    have k : a.view (aperture P emptyP) = ⊥ :=
      a.view_bot (by standardize; exact fun _ => And.right)
    rw [←Sub.dim_eq_zero, a.zoom_dim,k,Sub.dim_bot]
  cap {u v t} h := by
    have e : a.view (aperture P t) = a.view (aperture P u) ⊓ a.view (aperture P v) := by
      apply a.view_inf; standardize with h
      intro i
      simp only [focus,h]
      tauto
    rw [zoom,e,Hom.preimage_inf]
    rfl
  cup {u v t} h := by
    have e : a.view (aperture P t) = a.view (aperture P u) ⊔ a.view (aperture P v) := by
      apply a.view_sup; standardize with h
      intro i
      simp only [focus,h]
      tauto
    rw [← (a.view P).inc_injective.preimage_image (a.zoom P u ⊔ a.zoom P v),
      Hom.image_sup, zoom_image,zoom_image,←e]
    rfl

variable [track : Track p G]
open scoped Track SAM.Clock

def beat : SAM.Beat (meter p G) V where
  w := a.wave
  legal_w := a.legal_wave
  zero := a.wave_zero
  add := a.wave_add
  half := a.wave_half
  period := a.wave_period
  two_ker := a.odd

/-- Phase action restricted to rotating window. -/
def subBeat (h : ★(Rotates P)) : SAM.Beat (meter p G) (a.view P).obj where
  w n := (a.wave n).subMap _ _ (a.wave_stable h n)
  legal_w := by legal
  zero := by
    ext; apply (a.view P).inc_injective
    simp [a.wave_zero]
  add m n := by
    ext; apply (a.view P).inc_injective
    simp [a.wave_add]
  period n := by
    ext; apply (a.view P).inc_injective
    simp [a.wave_period]
  half := by
    ext; apply (a.view P).inc_injective
    simp [a.wave_half]
  two_ker := by
    apply bot_unique; rw [Sub.le_iff]
    intro x hx
    rw [Sub.mem_bot, ← Sub.inc_eq_zero, ← Sub.mem_bot, ← a.odd]
    rw [Hom.mem_ker,Hom.add_apply,Hom.id_apply] at hx ⊢
    rw [← Hom.apply_add,hx,Hom.apply_zero]

@[simp] theorem subBeat_inc (h n) (x : (a.view P).obj.El ⊤) :
    (a.view P).inc ((a.subBeat P h).w n x) = a.wave n ((a.view P).inc x) :=
  Hom.inc_subMap _ _ _ (a.wave_stable h n) _

theorem subBeat_stable (h l) : (a.subBeat P h).Stable (a.zoom P l) := by
  intro n
  rw [Hom.image_le_iff,zoom]
  simp only [Hom.mem_preimage,subBeat_inc]
  exact fun _ hx => Hom.map_mem
    (a.wave_stable (P:=aperture P l) (by standardize with h; exact h.focus _) n) hx

end Console
end OAI.NumberTheory.EllipticRank.Geo
