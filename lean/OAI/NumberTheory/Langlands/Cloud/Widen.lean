module

public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.Cloud.CloudArmor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wash
public import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeArrows

/-!
# Narrow sprees

Wash cuts along a spree at a normalized aperture. We work in wide
coordinates using inclusion, an isomorphism on subobject lattices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Depths LatticeModifications
open scoped Ac

namespace Cloud

variable [Wires.ExtensionKit.{0,0}]
variable (A : Cloud) (w : {x : ℝ // 0 < x})

/-- Wide coordinates for normalized subobject lattices. -/
def spread (X : A.N) :
    Sb (A.W.aperture w X) ≃o Sb (A.W.eval w X) where
  toEquiv := Equiv.ofBijective Aperture.incl.sub <| by
    exact ⟨(Aperture.faithful A.C w).sub_injective, fun p => by
      obtain ⟨Y,f,rfl⟩ := A.W.X_range_surj (d := w) (X := X) p
      exact ⟨((A.W.iris w).map f).range, (Aperture.exact A.C w).sub_range _⟩⟩
  map_rel_iff' := AF.Faithful.sub_le_sub (Aperture.faithful A.C w)

variable {A w}
variable {X Y : A.N} (f : Mor (A.W.aperture w X) (A.W.aperture w Y))

/-- Retype a narrow arrow. -/
def long : Mor (A.W.eval w X) (A.W.eval w Y) := f

lemma spread_range : A.spread w Y f.range = (long f).range :=
  (Aperture.exact A.C w).sub_range f

lemma spread_push (p) :
    A.spread w Y (f.push p) = (long f).push (A.spread w X p) :=
  (Aperture.exact A.C w).sub_push f p

lemma spread_pull (p) :
    A.spread w X (f.pull p) = (long f).pull (A.spread w Y p) :=
  (Aperture.exact A.C w).sub_pull f p

lemma spread_ker : A.spread w X f.ker = (long f).ker :=
  (Aperture.exact A.C w).sub_ker f

lemma aperture_rk (p : Sb (A.W.aperture w X)) :
    rk p = (len A.C).sb (A.spread w X p) / w :=
  Aperture.sb_eq p

namespace Spree

variable {B : Cloud} {F : AF A.N B.N}
variable (s : A.Spree B F)

/-- Wash on apertures. -/
def tintWash (w) (X) : Wash (A.W.aperture w X) (B.W.aperture w (F X)) where
  toFun p := (B.spread w _).symm (s.sp (A.spread w _ p))
  monotone := (OrderIso.monotone _).comp (s.mono.comp (OrderIso.monotone _))
  map_top := by simp
  map_bot := by simp
  scale := s.scale
  scale_nonneg := s.pos.le
  rk_apply p := by rw [aperture_rk, aperture_rk, OrderIso.apply_symm_apply, s.len_sp, mul_div_assoc]

lemma spread_tintWash (p) :
    B.spread w _ (s.tintWash w X p) = s.sp (A.spread w X p) :=
  OrderIso.apply_symm_apply _ _

variable {s f} {g : Mor (B.W.aperture w (F X)) (B.W.aperture w (F Y))}

lemma follows_tintWash (h : s.Rel w (long f) (long g)) :
    (s.tintWash w X).Follows (s.tintWash w Y) f g := by
  intro p
  apply (B.spread w _).le_iff_le.mp
  rw [spread_tintWash, spread_push, spread_tintWash, spread_push]
  exact h.push_le _

lemma covers_tintWash (h : s.Rel w (long f) (long g)) :
    s.Covers w (long f) ↔ g.range = s.tintWash w Y f.range := by
  rw [h.covers_iff_range, ← (B.spread w _).injective.eq_iff, spread_range,
    spread_tintWash, spread_range]

end Spree
end Cloud
end OAI.NumberTheory.Langlands
