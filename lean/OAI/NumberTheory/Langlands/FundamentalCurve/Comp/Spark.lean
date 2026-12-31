module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ribbon

/-! Lighting the vertical certificate. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L} [Full B.R]
variable [Fintype G] {s : Shirt Y G} {ι : Type}
variable [ETape.StructureAPI] {I : Box L} {w : ℝ} (d : s.Valid)
open Filter

lemma Shirt.Valid.clip (e : ι ↪ ℕ) (r : Tax I)
    {g : Glimpse (d.clean I w).gen} {x a b}
    (hx : g.Value (d.shed w e r).base.band.pre x)
    (l : a < x) (k : x < b) :
    ∃ K ≤ I, K.age = I.age ∧ a ≤ K.band.lower ∧ K.band.upper ≤ b ∧
      g.At (s.inc I K w).range := by
  let c : Strip := ⟨a,b,(l.trans k).le⟩
  have m : g.At ((d.shed w e r).base.band.bin c).lit :=
    (hx.high k).inf (hx.low l)
  rw [d.floor_bin] at m
  unfold Fresco.tile at m
  split at m
  · rename_i p
    have t := Fresco.index_le p.1 p.2 le_rfl
    exact ⟨_,t,rfl,(coord_span p.1).1,(coord_span p.1).2,d.inc_range w t ▸ m⟩
  · rw [Mor.pull_bot,(Sb.incl_monic _).ker] at m
    exact (g.bot m).elim

abbrev Tax.tight (I : Box L) : Tax I :=
  ⟨⟨_,_,(Real.exp_monotone I.band.lt.le)⟩, I.band.lower_pos,le_rfl,le_rfl⟩

lemma Shirt.Valid.bounds (e : ι ↪ ℕ) (r : Tax I)
    {g : Glimpse (d.clean I w).gen} {x}
    (hx : g.Value (d.shed w e r).base.band.pre x) :
    x ∈ Set.Icc I.band.lower I.band.upper :=
  (show g.Value (d.shed w e (Tax.tight I)).base.band.pre x from hx).bounds

omit [ETape.StructureAPI] in
lemma vote {C : Ac} [Abel C] {X : C}
    {g : Glimpse X} {m} {z} (a : g.Value m z)
    {t} (p : g.Reads (m t)) :
    ∃ b : Bool, (if b then z ≤ t else t ≤ z) ∧ g.At (side (m t) b) := by
  rcases p with l|r
  · exact ⟨true,le_of_not_gt fun k => Glimpse.exclusive l (a.low k),l⟩
  · exact ⟨false,le_of_not_gt fun k => Glimpse.exclusive (a.high k) r,r⟩

def Shirt.loss (s : Shirt Y G) (I : Box L) :=
  I.band.upper * (I.age * (2 * logPrime s.ray.r))

variable [Fintype ι]

omit [Full B.R] [Fintype G] [ETape.StructureAPI] in
lemma SectorRay.rate_mul (S : SectorRay B G) (c : ι → ℝ) (i) (z : ι → ℝ) (x : ℝ) :
    S.rate c i (fun j => x * z j) = x * S.rate c i z := by
  rw [rate,rate,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by unfold fee; ring

namespace Bobbin.Good
variable {b : Bobbin s ι} [SectorTwist] [ETape.DepthAPI]
  [∀ i, (s.ray.v i).canSpec.Good]

lemma shine (h : b.Good) (r : Tax I) {g : Glimpse (d.clean I w).gen} {x}
    (hx : g.Value (d.shed w b.grid.index r).base.band.pre x)
    (k : b.grid.Row)
    (m : ∀ j, g.At ((s.active I w).incl.pull (side ((b.grid.zip j).blade Y I w) (k j))))
    (i : G) :
    (h.ribbon d I w).Run i g (x * b.fee k i - s.loss I) := by
  intro t p
  let c := I.age * logPrime s.ray.r
  let f (e : ℝ) :=
    max 0 ((x-e) * (b.v k i - c)) - (b.base + c) * (x+e)
  have cp : 0 ≤ c := mul_nonneg I.pos.le (Real.log_pos
    (by exact_mod_cast s.ray.r.prop.one_lt)).le
  have xb := d.bounds _ _ hx
  have lo : 0 < x := I.band.lower_pos.trans_le xb.1
  have hi : x * c ≤ I.band.upper * c := mul_le_mul_of_nonneg_right xb.2 cp
  have lt : t < f 0 := by
    refine p.trans_le (le_trans ?_ (sub_le_sub_right (le_max_right ..) _))
    change x * _ - s.loss I ≤ (x-0) * (b.base + b.fee k i - c) - _
    unfold Shirt.loss c at *
    linarith only [hi]
  have n : ∀ᶠ e in nhdsWithin 0 (Set.Ioi (0:ℝ)), t < f e ∧ e < x :=
    eventually_nhdsWithin_of_eventually_nhds (((show Continuous f by unfold f; fun_prop).continuousAt.eventually
      (eventually_gt_nhds lt)).and (eventually_lt_nhds lo))
  obtain ⟨e,⟨p',k'⟩,z : 0 < _⟩ := (n.and self_mem_nhdsWithin).exists
  obtain ⟨K,l,a,L,U,key⟩ := d.clip _ r hx (sub_lt_self _ z) (lt_add_of_pos_right _ z)
  unfold Glimpse.At at m key
  filter_upwards [key,eventually_all.mpr m] with V o n
  refine (h.paid d l w k i o n).less (p'.le.trans ?_)
  unfold duration Box.upperDepth
  rw [a]
  refine sub_le_sub (max_le (le_max_left ..) ?_) (mul_le_mul_of_nonneg_left U (add_nonneg h.nn cp))
  rcases le_total 0 (b.v k i - c) with pos|neg
  · exact (mul_le_mul_of_nonneg_right L pos).trans (le_max_right ..)
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr k'.le) neg).trans (le_max_left ..)

lemma glow [Grouping B.R] (h : b.Good) (w) (r : Tax I) :
    Glow (h.ribbon d I w) (d.shed w b.grid.index r) b.center
      (s.loss I) (I.band.upper * b.mesh) where
  band x := d.stays_band _ _ _ _
  stays j t := d.stays_mono _ _ _ _ _
  pay {g x z} hx hz read := by
    let a := (d.shed w b.grid.index r).ax
    have z' (j) : z j ∈ Set.Icc 0 1 := by
      have H := (show g.Value ((a j).line Station.zero.finite).pre _ from hz j).bounds
      exact ⟨H.1,H.2.trans (show ((1 : ℚ):ℝ) ≤ _ by norm_num)⟩
    choose k agrees p using fun j : b.grid.test =>
      vote (hz j.1.1) (read j.1.1 (b.grid.zip j).r)
    refine ⟨fun j => x * b.grid.car k j,fun i => ?_,fun i g' l => ?_⟩
    · have xb := d.bounds _ _ hx
      rw [SectorRay.rate_mul,SectorRay.rate_mul]
      refine (mul_le_mul_of_nonneg_left (h.fits k z ⟨fun j => (z' j).1,fun j => (z' j).2⟩
        agrees i) (I.band.lower_pos.le.trans xb.1)).trans ?_
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right xb.2 h.size)
    · rw [SectorRay.rate_mul]
      refine h.shine d r (hx.refine l) k (fun j => l ?_) i
      specialize p j
      unfold side at *
      cases e : k j <;> rw [e] at p <;> exact p

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Good
