module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Aboard
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Patch

/-!
# Comparing a Rose with a detector reading
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable [Db.Law]

variable {ρ : Jacquard a M} {Ω : M} {ℓ : Qty} {R R' : Row M a.br.C.Obj}
    {B b c : LotBatch a} {A : a.br.C.Obj} {s : Brine.Spot (value B) A}
    {u : R.src ⟶ A} {f : Tape a.bow.M B b}

theorem Rose.follow (h : Rose ρ Ω ℓ R s u f) (k : Tape a.bow.M b c)
    (hb : Mini b) (v : (medal ρ Ω ℓ b).Visa (medal ρ Ω ℓ c) (arrow k)) :
    Rose ρ Ω ℓ R s u (f.seq k) := by
  refine ⟨h.1, fun hc => ?_⟩
  obtain ⟨g,hg,w⟩ := h.2 hb
  refine ⟨g ≫ arrow k, Aboard.seq hg (arrow_aboard hb hc k), ?_⟩
  rw [← Category.assoc]
  exact Row.Visa.comp w v

theorem Rose.pay (h : Rose ρ Ω ℓ R s u f) (hb : Mini b)
    (i : R'.src ≅ receipt b)
    (v : R'.Visa (medal ρ Ω ℓ b) i.hom)
    {g : A ⟶ R'.src}
    (p : s.Seen ((report b).across i.inv) g f.fire) :
    R.Visa R' (u ≫ g) := by
  obtain ⟨l,hl,w⟩ := h.2 hb
  have q := hl.seq (Brine.Spot.seen_across (Brine.clear_report hb) i.inv)
  erw [p.eq q (by filter_upwards; simp) h.1, ← Category.assoc]
  exact Row.Visa.comp w (v.inv i.inv i.hom_inv_id)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
