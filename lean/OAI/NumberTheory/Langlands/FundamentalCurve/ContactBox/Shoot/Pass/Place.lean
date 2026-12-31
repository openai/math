module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Pass
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Placing a pair through Pass
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot

open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)


namespace Pass

open Ctx
variable {m} {e : Sector m.μ} {t : ℝ} {X Y : Ctx Cartridge}

local notation "W" => Reel.W m.reel
local notation "b" => leaf (e.rate.slot t)

variable {a : L.unary.pred ((X.pair (leaf (e.rate.slot t))).eval m.reel.W)} {p}
    (h : m.Pass e t a p)
include h

omit [T.Valid] in
lemma place_iso (i : X.Iso Y) :
    m.Pass e t (put W L.unary.ten (i.emb.pair (.refl b)) a)
      (fun x d => put W (x.read d).ten i.emb (p x d)) := by
  change m.Pass e t (put W L.unary.ten (i.pair (.refl b)).emb _) _
  simp_rw [put_iso,Iso.coh_pair,Iso.coh_refl,PP.map_hom]
  exact Pass.pre (i.coh W).inv h

lemma place_right (ht : 0 < t) :
    m.Pass e t (put W L.unary.ten ((Emb.inr Y X).pair (.refl b)) a)
      (fun x d => put W (x.read d).ten (.inr Y X) (p x d)) := by
  have eq : ((Emb.inr Y X).pair (.refl b)).trans (Iso.assoc ..).emb = .inr .. :=
    Emb.ext (by rintro (_|_) <;> rfl)
  have u := put_trans W L.unary.ten ((Emb.inr Y X).pair (.refl b)) (Iso.assoc ..).emb a
  rw [eq,put_right,put_iso,Iso.coh_assoc] at u
  have := h.spectator ht (Y.eval W)
  erw [u,← L.unary.map_inv,L.unary.map_inv_hom] at this
  simp_rw [put_right]
  exact this

lemma place (ht : 0 < t) (f : X.Emb Y) :
    m.Pass e t (put W L.unary.ten (f.pair (.refl b)) a)
      (fun x d => put W (x.read d).ten f (p x d)) := by
  obtain ⟨A,j,H⟩ := f.split
  let i := (Iso.braid A X).trans j
  have q : (Emb.inr A X).trans i.emb = f := Emb.ext H
  have z : ((Emb.inr A X).pair (.refl b)).trans (i.emb.pair (.refl _)) =
      f.pair (.refl _) := by
    rw [← q]
    exact Emb.ext (by rintro (_|_) <;> rfl)
  have u := (h.place_right ht).place_iso i
  simp_rw [← put_trans,z,q] at u
  exact u

end Pass
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
