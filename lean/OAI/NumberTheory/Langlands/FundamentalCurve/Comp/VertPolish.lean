module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Polish
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt.Shed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Slip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.DeepFill
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.YardSea
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Hardy

/-! Dyadic packets on vertical slots, locally. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L} [Full B.R]
variable [Fintype G] {s : Shirt Y G} {ι : Type} [Fintype ι]

lemma Dot.dist {F : LField} {P Q : Site} (a : Dot P) (b : Dot Q)
    (p : P.Over F) (q : Q.Over F) (n : P ≠ Q)
    (v : FinPlace F) (o : v.p.val ≠ 2) :
    Site.dist v P Q = 1 := by
  rcases a with rfl|⟨ζ,rfl⟩ <;> rcases b with rfl|⟨η,rfl⟩
  · contradiction
  · simp [Site.dist,Site.det', show Site.den' F .infinity = 0 from rfl, show Site.num' F .infinity = 1 from rfl]
  · simp [Site.dist,Site.det', show Site.den' F .infinity = 0 from rfl, show Site.num' F .infinity = 1 from rfl]
  · exact Site.dist_dyad v o (Site.over_ofDyad.mp p) (Site.over_ofDyad.mp q)
      (fun e => n (congrArg _ e))

variable [B.Regular] [GroupingKit B.R] [∀ v : B.R.Place, v.canSpec.Good]

lemma Yard.polished (Y : Yard B L) (a I w i) {p : Nat.Primes} (big : 5 ≤ p.val) (x y) :
    (Y.axis a I w i).Polished ((B.prime p).canSpec.spMono x y _) := by
  intro κ _ r dot
  apply Facets.persists_of
  obtain ⟨n,k⟩ := (Filter.eventually_all.mpr (fun j => over_site (r.pt j))).exists
  simp only [Specialization.coe_spMono]
  rw [←Finset.sup_univ_eq_iSup]
  exact deep_fill (sea n) (fun v e => Y.clear a I w i v (e.symm ▸ big) r k (fun j l u =>
    (dot j).dist (dot l) (k j) (k l) (r.inj.ne u) v (by rw [e]; omega)) x y)

namespace Bobbin.Good
variable (d : s.Valid) {b : Bobbin s ι} (h : b.Good)
  {p} (a : p ∈ s.split) (big : 5 ≤ p.val) (x y : ℝ)
include h a

omit [B.Regular] [GroupingKit B.R] in
lemma saved {I w} (U) (V)
    (l : (s.active I w).incl.push U ≤ V) :
    (b.slip d p x y I w).push (B.P.sp p x y (b.fabric d I w) U) ≤
      B.P.sp p x y (Y.bolt.S I w) V := by
  rw [h.slip_sp d a]
  exact (B.prime p).canSpec.sp_mono _ _ _ l

include big

lemma polished (I w i) :
    (d.spindle I w i).Polished ((B.prime p).canSpec.spMono x y (b.fabric d I w)) := by
  intro κ _ r dot j
  refine (reflects (h.slip_monic d a x y I w) _
    (Y.polished 1 I w i big x y r dot j) _
    (h.saved d a x y _ _ (Mor.push_le_iff.mpr le_rfl))
    (h.saved d a x y _ _ ?_)).1
  rw [Facets.dim,Facets.dim,Mor.push_le_iff]
  exact iSup_le fun _ => Mor.pull_mono _ (le_iSup_of_le _ le_rfl)

lemma packet (I w i) {Q} (q : Dot Q) (z) :
    (b.slip d p x y I w).pull (B.P.sp p x y _ (Y.pkt 1 I w i Q z)) =
      B.P.sp p x y (b.fabric d I w) ((d.spindle I w i).pkt Q z) := by
  obtain ⟨P,t,n⟩ := q.partner
  have k := (Y.polished 1 I w i big x y).flip n q t z
  exact (reflects (h.slip_monic d a x y I w) _ k ((d.spindle I w i).flip n z)
    (u := (B.prime p).canSpec.spMono x y (b.fabric d I w))
    (h.saved d a x y _ _ (Mor.push_le_iff.mpr le_rfl))
    (h.saved d a x y _ _ (Mor.push_le_iff.mpr le_rfl))).2

lemma packet_cross {j I K} (c : Cross p j I K x y)
    (w i) {P Q} (q : Dot Q) (m : Site.Matched p j P Q) (z) :
    (b.cross d p x y I K w).push
      (B.P.sp p x y (b.fabric d K w) ((d.spindle K w i).pkt P z)) ≤
      B.P.sp p x y (b.fabric d I w) ((d.spindle I w i).pkt Q z) := by
  rw [←h.packet d a big x y I w i q,←Mor.push_le_iff, ←Mor.seq_push,h.crossing d a c,Mor.seq_push]
  refine le_trans ?_ (Y.laws.cross 1 w i z big c m)
  exact Mor.push_mono _ (h.saved d a x y _ _ (Mor.push_le_iff.mpr le_rfl))

end Bobbin.Good
end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
