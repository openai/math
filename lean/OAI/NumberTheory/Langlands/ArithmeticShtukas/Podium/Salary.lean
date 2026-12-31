module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Marker.Lantern

/-!
# Readiness bundle

Operational consequence of an opened pair of apertures. Includes
an existential comparison for undoing inflation on the preferred
lamp. Does not include price claims.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}

open Probe

variable [Db.Law]
variable {F V : Face} {σ : Type} [Fintype σ] {d : σ → ℕ}
    {A : Aperture a.bow F d} {O : Aperture o.bow F d}

structure Salary (t : Antenna u.flight A O) (wx : u.Crew F) : Prop where
  top : t.Ready wx.top (squeeze r)
  low : t.Ready wx.low (squeeze r)
  inflate : (Strap.boost (inflator r)).Ready wx.low wx.top
  shrink : (Strap.boost (down r)).Ready wx.top wx.back
  grow : (Strap.boost (up r)).Ready wx.back wx.top
  adjust : ∃ l r', ((t.leg wx.top (squeeze r)).comp wx.inflate).Compares
    (t.leg wx.low (squeeze r)) l r'
  graft {V : Face} (m : Marker a o g F V) : m.graft.Ready wx.low wx.top
  inlet {V : Face} (m : Marker a o g F V) : (m.inlet t wx).Ready wx.low (squeeze r)
  bunk {V : Face} (m : Marker a o g F V) : m.bunk.Ready wx.top wx.top
  guide (y) (w : Pack a o g) : (a.guide y w.src).Ready wx.top w.bill

namespace Salary
variable {t : Antenna u.flight A O} {wx : u.Crew F} (h : Salary t wx)

include h

lemma hand (y) : (a.hand y).Ready wx.top (Cover.unit g) :=
  h.guide y .unit

lemma lead_fits (y) : (wx.lead y).Fits :=
  (h.hand y).leg_fits

lemma guide_ready (m : Marker a o g V F) : m.guide.Ready wx.top m.v.bill :=
  h.guide m.y m.v

lemma L_fits (m : Marker a o g V F) : (m.L wx).Fits :=
  (h.guide_ready m).leg_fits

variable (m : Marker a o g F V)

lemma little_fits : (m.little wx).Fits := (h.graft m).leg_fits

lemma T₂_fits : (m.T₂ wx).Fits := (h.bunk m).leg_fits

lemma tiny_fits : (m.tiny t wx).Fits := (h.inlet m).leg_fits

variable {k : wx.Key} (hk : k.Good)
include hk

lemma T₁_fits : (m.T₁ wx k).Fits := (h.little_fits m).comp hk.fits

lemma T_fits : (m.T wx k).Fits := (h.T₂_fits m).comp (h.T₁_fits m hk)

lemma G_fits : (m.G t wx k).Fits := by
  unfold Marker.G
  split
  · exact h.top.leg_fits
  · exact (h.tiny_fits m).comp hk.fits

lemma S_fits {σ' : Type} [Fintype σ'] {d' : σ' → ℕ}
    {A' : Aperture a.bow V d'} {O' : Aperture o.bow V d'}
    {t' : Antenna u.flight A' O'} {wy : u.Crew V}
    (hy : Salary t' wy) : (m.S t wx k wy).Fits :=
  ((hy.L_fits m).raise _).comp (h.G_fits m hk)

lemma G_compares :
    ∃ l r, ((m.G t wx k).comp wx.inflate).Compares (m.tiny t wx) l r := by
  rcases m with ⟨_|x,y,v,w⟩
  · exact h.adjust
  let m : Marker a o g F V := ⟨some x,y,v,w⟩
  change ∃ l r, (((m.tiny t wx).comp k.k).comp _).Compares _ l r
  have H := hk.latch.postLeg (h.tiny_fits m)
  rw [Hall.Leg.comp_refl, ← Hall.Leg.comp_assoc] at H
  exact ⟨_,_,H⟩

end Salary

section

variable (r : S.Routes)
omit [Serre.Available] [Db.Law]
theorem bay_big : Bay (big r) (squeeze r) := (squeeze_top r).ge
theorem bay_small : Bay (small r) (squeeze r) := (squeeze_top r).ge
theorem bay_cache : Bay (cache r) (squeeze r) := (cache_seed r).trans (bay_big r)

end

omit [Db.Law] in
lemma Room.small_guide (a : Room K r) (y : a.bow.Y F (big r)) (X : a.br.Spool) :
    (a.guide y X).Small :=
  (fee_movement r).le.trans (cache_seed r)

structure Room.Vault (a : Room K r) (A : Aperture a.bow F d) : Prop where
  top : A.Opens (a.dock _ (big r))
  low : A.Opens (a.dock _ (small r))
  back : A.Opens (a.dock _ (cache r))
  shift (x : a.bow.Lad F Layout.R₂) : (A.shift x).Opens (a.dock _ (small r))

namespace Room.Vault

omit [Db.Law] in
theorem inlet_left (h : a.Vault A) (m : Marker a o g F V) :
    (m.graft.left.inlet A).Opens (a.dock _ (small r)) := by
  rcases m with ⟨_|x,_⟩
  · exact h.low
  · exact h.shift x

omit [Db.Law] in
theorem inlet_right (h : o.Vault O) (m : Marker a o g F V) (wx : u.Crew F) :
    ((m.graft.right wx.top).inlet O).Opens (o.dock _ (small r)) := by
  rcases m with ⟨_|x,_⟩
  · exact h.low
  · exact h.shift ((a.oar x).shadow wx.top).v

end Room.Vault
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
