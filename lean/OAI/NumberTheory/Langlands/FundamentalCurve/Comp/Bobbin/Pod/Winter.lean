module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod.Sail
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Underflow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistAway

/-!
# The option of a small prime

For p=2 or 3 use the slab argument at larger split primes.
To transfer, use the original untranslated slot lattice to
bound the specialization error. Both cuts are cheap there.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
open ArithmeticIntersections Arith ArithmeticIntersections.Toric FundamentalCurve.Toric Ripple
open scoped Ac

variable {B : Base} [Venue B] {L : ℝ} {G : Type} [Fintype G] {Y : Yard B L}
  {σ : Shirt Y G} {b : Bobbin σ Unit} {p q : Nat.Primes}
  (z : b.Pod p q) {I : Box L} {v : ℝ}
variable {H : Axes B.R} {w : ℝ} (h : Ferryboat H w)

local notation "X" => z.hull I v
local notation "A" => z.d.clean I I.age
local notation "M" => HB.E (H w)

variable [ETape.DepthAPI]

/-- Compare the cold slot (untranslated, width equal to slot age)
with the translated one at a large width, via r-radix. -/
def thaw (l : I.age ≤ b.base+v) : IsoA (A).gen (X).gen :=
  ⟨_,_,z.d.grow_erase σ.ray.r I l,z.d.erase_grow σ.ray.r I l⟩

/-- Locally an isometry: width change and translation leave lattice
unchanged away from the sector prime. -/
lemma thaw_ok (l : I.age ≤ b.base+v) {r} (t : r ∈ σ.split) :
    (B.prime r).Mirror A X (z.thaw l) := by
  have u : 0 ≤ I.upperDepth σ.ray.r (b.base+v-I.age) := by
    unfold Box.upperDepth
    have := I.band.upper_pos
    have := I.pos
    have := sub_nonneg.mpr l
    have : 0 < logPrime σ.ray.r := Real.log_pos (by exact_mod_cast σ.ray.r.prop.one_lt)
    positivity
  have d : (B.prime r).Mirror A (z.d.clean I (b.base+v)) (z.thaw l) :=
    ⟨((z.d.up _ l).plain z.d I).printable
      ((Venue.cop (z.d.away t)).twist_away u).split,
      ((z.d.damped_clean _ _ l).travels (quiet ..)).printable _⟩
  have k := z.good.mirror z.d t I (b.base+v)
  exact ⟨by simpa using! d.hom.seq k.inv, by simpa using! k.hom.seq d.inv⟩

local notation "frost" => I.band.upper*(I.age + σ.fare I.band.len * I.age)
local notation "y" => Canal.row (lag H w) 1 pocket

include h

variable {T : ℝ}

omit [ETape.DepthAPI] in
lemma cold_debit : Debit ((A).tensor M) :=
  have i : (A).Integral _ (σ.active I I.age).incl :=
    ⟨_,(z.d.rational ..).subbundle_map⟩
  Debit.of_mono (i.tensor (M).integral_aid)
    ((Sb.incl_monic _).tensor ((IsoA.refl _).hom_monic))
    (Y.debit_tensor 1 (mass_small Y I) h.law.neutral)

omit [ETape.DepthAPI] in
lemma cold_packet
    (x : frost ≤ tip*T/2) (s : w ≤ tip*T/2) :
    Bill ((A).tensor M) (.tensor ⊤ y) (σ.mass I * w * (tip*T)) := by
  have pkt : Bill M y ((M).rank*w) := by
    have k := h.origin (pocket*w)
      (mul_le_of_le_one_left h.pos.le (by norm_num [pocket]))
    rw [h.one] at k
    exact k
  refine ((z.d.clean_price I.pos.le).tensor pkt).weaken ?_
  have m : (A).rank = σ.mass I := z.d.rank ..
  rw [h.rank,show rk (⊤ : (A).Cut) = (A).rank from Sb.rk_top _,m]
  have mp : 0 ≤ σ.mass I := (z.tape.mass_pos I).le
  have k : frost*rk y ≤ (tip*T/2)*w :=
    mul_le_mul x ((rk_mono le_top).trans ((Sb.rk_top (M).gen).trans h.rank).le) (rk_nonneg _)
      (h.pos.le.trans s)
  linear_combination mul_le_mul_of_nonneg_left k mp +
    mul_le_mul_of_nonneg_left s (mul_nonneg h.pos.le mp)

variable [ETape.StructureAPI] [B.Regular] [GroupingKit B.R]

/-- Use local slab. If needed, transfer from an auxiliary prime.
Specialization errors controlled in the cold lattice give the two
extra tips in this estimate. -/
lemma spill_ok (f : Fit I w) (l : I.age ≤ v) {e} (d : e ≤ θ*w)
    (x : frost ≤ tip*T/2) (s : w ≤ tip*T/2)
    (cost : Bill ((A).tensor M) (h.sign.cut (z.d.shed I.age b.grid.index (Tax.tight I)) e)
      (σ.mass I*w*(tip*T)))
    {D} (g : BrLaw (B:=B) H D)
    (aux : ∃ r ∈ σ.split, 5 ≤ r.val) (n : 0 ≤ T) :
    spill ((X).tensor M) p T ((z.rig I v h).cone e)
        (.tensor ⊤ y) (.tensor ((z.keel I v).row 1 buoy) ⊤) ≤
      (72*τ + 2*tip)*(T*((X).rank*w)) := by
  have local_slab {r} (a : r ∈ σ.split) (big : 5 ≤ r.val) {U} (nn : 0 ≤ U) :
      spill ((X).tensor M) r U ((z.rig I v h).cone e)
          (.tensor ⊤ y) (.tensor ((z.keel I v).row 1 buoy) ⊤) ≤
        72*τ*(U*((X).rank*w)) :=
    (z.route v h f a big).slab g nn
      ((z.sound v h f).edge (z.locale v h a big nn) d)
  by_cases big : 5 ≤ p.val
  · exact (local_slab z.hp big n).trans
      (mul_le_mul_of_nonneg_right (by norm_num [tip])
        (mul_nonneg n (mul_nonneg (z.route v h f z.hp big).xpos.le h.pos.le)))
  obtain ⟨r,a,big⟩ := aux
  have k := l.trans (z.good.add v)
  have wall {r} (t : r ∈ σ.split) :=
    (z.thaw_ok k t).tensor (Place.Mirror.refl _ M)
  refine le_trans (widen_spill (e:=72*τ*((X).rank*w))
    (wall a) (wall z.hp) (z.cold_debit h) cost (z.cold_packet h x s)
    (((z.keel_law I v).rat ..).tensor (M).rational_top) ?_ ?_ ?_ n) ?_
  · exact (z.d.peel σ.ray.r k b.grid.index (Tax.tight I)).cut_push h.sign e
  · rw [IsoA.tensor,Sb.push_tensor,Mor.push_top,(z.thaw k).hom_epic.range,
      IsoA.refl_hom,Mor.aid_push]
  · exact fun _ nn => (local_slab a big nn).trans (by ring_nf; exact le_rfl)
  · rw [z.hull_rank]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
