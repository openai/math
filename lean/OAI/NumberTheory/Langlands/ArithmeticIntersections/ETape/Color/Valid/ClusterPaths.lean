module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Lanes

/-!
## Cluster and scalar crossing paths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

namespace Color.Valid

variable {F : GField} {c : t.Color F} (hc : c.Valid) {a b : ℝ} {v : R.Place}
  {B C : Box L} {s r : Set F.G}
include hc

theorem cross_incl : (c.lane B s).Crosses (t.lane B) v a b
    (fun w => (v.reduce a b).map (c.sat B w s).incl) where
  ev _ := (AF.map_seq ..).symm
  rad p _ _ le := by rw [← AF.map_seq, ← AF.map_seq, hc.rad_incl p _ _ le]; rfl

/-- A scalar crossing restricts to cluster crossings, via any sector inclusion. -/
theorem scalar_restrict (ht : t.Valid)
    {p q : Nat.Primes} (hv : (P.place q).Coprime v) (ne : q ≠ p)
    {j} (h : Cross p j B C a b)
    {f} (hf : (c.lane C s).Crosses (c.lane B r) v a b f)
    (τ : AT (v.reduce a b) ((P.place p).reduce a b)) (w) :
    f w ≫ₐ (v.reduce a b).map (c.sat B w r).incl ≫ₐ τ.app _ =
      (v.reduce a b).map (c.sat C w s).incl ≫ₐ τ.app _ ≫ₐ t.cross p B C w a b := by
  conv_rhs => rw [← Mor.seq_assoc, τ.natural, Mor.seq_assoc]
  rw [← Mor.seq_assoc]
  exact (hf.comp hc.cross_incl).natural
    (hc.cross_incl.comp (ht.crosses_cross h)) (hc.lane_good ht.toLaws hv _ _)
    (ht.lane_good (ht.coprime ne) _) h.le h.le τ.app τ.natural w

end Color.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
