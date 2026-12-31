module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorRes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CoNear
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorRes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Gather
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PartOut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SourcePlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatPeek

/-! Sector restriction of lattices. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} [Grouping R] {u v : R.Place} {A B : R.Bundle}

namespace SectorOf
variable (h : v.SectorOf u)
include h

theorem resLat_grow (a b : ℝ) (S : Sb (u.reduce a b A.obj)) :
    u.resLat v (u.grow a b A S) = v.grow a b A ((u.partOut v a b _).push S) := by
  let p (y : v.Lat A) := ∀ c d (T : Sb (u.reduce c d A.obj)),
    u.grow a b A S = u.grow c d A T → y = v.grow c d A ((u.partOut v c d _).push T)
  have ex : ∃ y, p y := by
    refine ⟨_, fun c d T e =>
      ((h.coNear_grow S).symm.trans ?_).eq_lat⟩
    rw [e]; exact h.coNear_grow T
  exact Classical.epsilon_spec ex a b S rfl

theorem coNear_resLat (x : u.Lat A) :
    v.CoNear x.form (u.resLat v x).form := by
  obtain ⟨a,b,hx⟩ := x.exists_between
  rw [← hx.grow_peek, h.resLat_grow]
  exact h.coNear_grow _

theorem resLat_eq {x : u.Lat A} {y : v.Lat A} (he : v.CoNear x.form y.form) :
    u.resLat v x = y :=
  ((h.coNear_resLat x).symm.trans he).eq_lat

theorem resLat_zero : u.resLat v (0 : u.Lat A) = 0 :=
  h.resLat_eq CoNear.refl

theorem resLat_tensor (x : u.Lat A) (y : u.Lat B) :
    u.resLat v (x.tensor y) = (u.resLat v x).tensor (u.resLat v y) :=
  h.resLat_eq ((h.coNear_resLat x).tensor (h.coNear_resLat y))

theorem resLat_bip (x : u.Lat A) (y : u.Lat B) :
    u.resLat v (x.bip y) = (u.resLat v x).bip (u.resLat v y) :=
  h.resLat_eq ((h.coNear_resLat x).bip (h.coNear_resLat y))

theorem resLat_sup (x y : u.Lat A) :
    u.resLat v (x ⊔ y) = u.resLat v x ⊔ u.resLat v y := by
  obtain ⟨a,b,hx,hy⟩ := x.exists_between_pair y
  rw [← hx.grow_peek, ← hy.grow_peek, ← grow_sup,
    h.resLat_grow, h.resLat_grow, h.resLat_grow, Mor.push_sup, grow_sup]

theorem resLat_inf (x y : u.Lat A) :
    u.resLat v (x ⊓ y) = u.resLat v x ⊓ u.resLat v y := by
  obtain ⟨a,b,hx,hy⟩ := x.exists_between_pair y
  rw [← hx.grow_peek, ← hy.grow_peek, ← grow_inf,
    h.resLat_grow, h.resLat_grow, h.resLat_grow, h.partOut_push_inf, grow_inf]

theorem resLat_scalarLat (c : ℝ) :
    u.resLat v (u.scalarLat A c) = v.scalarLat A c := by
  rw [← u.grow_top c, h.resLat_grow, h.partOut_push_top, grow_top]

theorem coNear_path (c : ℝ) : v.CoNear (u.path c) (v.path c) := by
  have e := h.coNear_resLat (u.scalarLat R.unit c)
  rw [h.resLat_scalarLat] at e
  change v.CoNear (u.path c + (0 : R.UnitForm)) (v.path c + (0 : R.UnitForm)) at e
  rwa [add_zero, add_zero] at e

theorem resLat_move (x : u.Lat A) (c : ℝ) : u.resLat v (x.move c) = (u.resLat v x).move c :=
  h.resLat_eq (((h.coNear_path c).tensor (h.coNear_resLat x)).reframe (tLUnit _))

theorem coNear {P : R.G} {x y : Form P} (he : u.CoNear x y) : v.CoNear x y := by
  obtain ⟨_, _, h, i, rfl⟩ := h
  induction he with
  | refl => exact CoNear.refl
  | tail _ he ih =>
    obtain ⟨w,hc,he⟩ := he
    exact CoNear.trans ih (CoNear.step ((h.api.coprime_iff w).mp hc i) he)

theorem resLat_resLat {w : R.Place} (g : w.SectorOf v) (x : u.Lat A) :
    v.resLat w (u.resLat v x) = u.resLat w x :=
  ((g.in_sector h).resLat_eq ((g.coNear (h.coNear_resLat x)).trans (g.coNear_resLat _))).symm

end SectorOf

theorem resLat_self (x : u.Lat A) : u.resLat u x = x :=
  u.sector_self.resLat_eq CoNear.refl

theorem Groups.resLat_onto {ι : Type} {v : ι → R.Place} (h : u.Groups v)
    (y : ∀ i, (v i).Lat A) : ∃ x, ∀ i, u.resLat (v i) x = y i := by
  obtain ⟨x,hx⟩ := h.gather y
  exact ⟨x, fun i => (h.sector i).resLat_eq (hx i)⟩

theorem SectorOf.resLat_surjective (h : v.SectorOf u) :
    Function.Surjective (u.resLat v (A := A)) := by
  classical
  obtain ⟨_,_,h,i,rfl⟩ := h
  intro y
  obtain ⟨x,hx⟩ := h.resLat_onto (Function.update (fun _ => (0 : Lat _ A)) i y)
  exact ⟨x, by simpa using hx i⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
