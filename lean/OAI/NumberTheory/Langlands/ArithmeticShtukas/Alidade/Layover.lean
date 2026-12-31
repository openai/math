module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Gaze

/-!
# Layover of repeated rank patches through tips
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}

namespace Alidade
open AbsPlan

variable {p p' : AbsPlan g K} {x y : Ramp g.clock I}
    {t t' : Ray g d} {c : Face} {i j : R.Pad U}


namespace Ray

lemma Here.same (h : t.Here p U x) (j : t'.Here p' U x) (z) (hz : z ∈ x.shape) :
    t.X z = t'.X z :=
  let ⟨_,u,v⟩ := ((h.still z hz).and (j.still z hz)).exists
  u.symm.trans v

end Ray

lemma layover {q} (u : RUp R q)
    (v : t.Legal p c) (v' : t'.Legal p' c)
    (same : ∀ z ∈ c, t.X z = t'.X z)
    (tip : p' = p ∨ p'.Tip p)
    {Z : Deck U} {n} (under : Z.Under c)
    (ok : (p'.plate R (t'.copy c I)).OK Z n) :
    (p.plate R (t.copy c I)).OK Z n := by
  have wax : p.Wax c t'.X :=
    ⟨v.wax.ok,v.wax.ne,fun z hz => same z hz ▸ v.wax.fits z hz⟩
  have ext : (p.plate R (t'.copy c I)).OK Z n := by
    rcases tip with rfl|tip
    · exact ok
    · exact u.charter.tip tip (v'.wax.eligible U) (wax.eligible U) under ok
  have le : Ramp.LE U.f (t'.copy c I) (t.copy c I) :=
    ⟨le_rfl,.of_forall fun _ z hz => (same z hz).symm⟩
  exact ((p.noon u v.wax.ok U).settled.ext
    (wax.eligible U).toVariegated (v.wax.eligible U).toVariegated le under).mp ext

lemma repeatsTo {q} (u : RUp R q)
    (v : t.Legal p c) (v' : t'.Legal p' c)
    (same : ∀ z ∈ c, t.X z = t'.X z)
    (tip : p' = p ∨ p'.Tip p)
    {J} {V : UFrame J} (b : U.Branch (stage V)) :
    Film.RepeatsTo c b (p'.plate R (t'.copy c I)) (p.plate R (t.copy c I)) :=
  fun _ _ under ok => layover u v v' same tip under ok

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
