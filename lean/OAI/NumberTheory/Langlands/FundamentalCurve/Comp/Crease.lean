module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dazzle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Slip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt.Shed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PartOut
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Wink

/-! Persistence of band and monomial splits. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ}
open Shutter Toric

lemma Thread.persists {A D : B.R.Bundle} {v : B.R.Place} [v.canSpec.Good]
    {a : Shutter A.gen} {b : Shutter D.gen} {f} {x y}
    (t : Thread f a b) (p : v.Printable A D f)
    (m : (v.printMap x y A D f).Monic)
    (k : b.Persists (v.canSpec.spMono x y D)) :
    a.Persists (v.canSpec.spMono x y A) := by
  have l := v.canSpec.print_sp_le x y p t.1
  have r := v.canSpec.print_sp_le x y p t.2
  apply persists_of_inf
  rw [Specialization.coe_spMono]
  rw [←le_bot_iff, ←m.push_le_push, m.push_inf, Mor.push_bot]
  exact (inf_le_inf l r).trans k.disjoint.eq_bot.le

section
variable {R : Arith} [Grouping R] {u v : R.Place}

lemma split_range {X Y Z : R.C} (f : Mor X Z) (g : Mor Y Z) (h : v.SectorOf u) {x y}
    (k : ((u.reduce x y).map f).range ⊔ ((u.reduce x y).map g).range = ⊤) :
    ((v.reduce x y).map f).range ⊔ ((v.reduce x y).map g).range = ⊤ := by
  apply top_unique
  rw [←Mor.range_aid,←h.api.in_out]

  refine (Mor.range_seq_le ..).trans ?_
  rw [←Mor.push_top,←k,Mor.push_sup,←Mor.range_seq,←Mor.range_seq,
    Place.partOut_natural,Place.partOut_natural]
  exact sup_le_sup (Mor.range_seq_le ..) (Mor.range_seq_le ..)

end

namespace Yard
variable [ETape.StructureAPI] [Grouping B.R]
  (Y : Yard B L) {p : Nat.Primes} {v : B.R.Place} [v.canSpec.Good]
  (h : v.SectorOf (B.prime p)) {x y : ℝ}
  (I : Box L) (w : ℝ)
include h

lemma split_left (n : x ≤ y) (l r : FBand L)
    (a : l.lo = I.band.lo) (b : r.hi = I.band.hi) (c : l.hi = r.lo) :
    v.canSpec.sp x y _ ((Y.bolt.resG I (I.withBand l) w).range) ⊔
      v.canSpec.sp x y _ ((Y.bolt.resG I (I.withBand r) w).range) = ⊤ := by
  classical
  have q : FBand.Partition {l,r} I.band.lo I.band.hi :=
    a ▸ b ▸ partition_two l r c
  have t := ((Y.valid 1).structured.resR_subdivide w q p n).1
  rw [Finset.sup_insert,Finset.sup_singleton] at t
  have z K : ((v.reduce x y).map (Y.bolt.res I K w)).range ≤
      v.canSpec.sp x y _ ((Y.bolt.resG I K w).range) := by
    rw [←Mor.push_top, ←Mor.push_top]
    simpa using v.canSpec.push_sp_le x y (Y.bolt.S K w) (Y.bolt.S I w)
      (Y.bolt.res I K w) (X := ⊤) le_rfl
  exact top_unique ((split_range _ _ h t).ge.trans (sup_le_sup (z _) (z _)))


lemma band_persists (n : x ≤ y) (z) :
    ((SlotBand.panel (Y.valid 1) I w).pre z).Persists
      (v.canSpec.spMono x y (Y.bolt.S I w)) := by
  apply persists_of_sup
  rw [Specialization.coe_spMono]
  let f := SlotBand.panel (Y.valid 1) I w
  change v.canSpec.sp x y _ (f.tile I.band.lower z I.age) ⊔
    v.canSpec.sp x y _ (f.tile z I.band.upper I.age) = _
  have low : coord I I.band.lower = I.band.lo := coord_left le_rfl
  have high : coord I I.band.upper = I.band.hi := coord_right le_rfl
  rcases (coord_lo I z).eq_or_lt with e|a
  · rw [f.tile_cell I e.symm high,f.top,Specialization.sp_top,sup_top_eq]
  rcases (coord_hi I z).eq_or_lt with e|b
  · rw [f.tile_cell I low e,f.top,Specialization.sp_top,top_sup_eq]
  let l := (Fresco.index (low.trans_lt a) I.pos).band
  let r := (Fresco.index (b.trans_eq high.symm) I.pos).band
  erw [f.tile_cell (I.withBand l) (show coord I I.band.lower = _ from rfl)
      (show coord I z = _ from rfl),
    f.tile_cell (I.withBand r) (show coord I z = _ from rfl)
      (show coord I I.band.upper = _ from rfl)]
  exact Y.split_left h I w n l r low high rfl

end Yard

section
variable {C D : Ac} [Abel C] [Measured C] [LengthComplete C] [Abel D]
  {X : C} {Y : D} [Ranked (Sb Y)]

lemma MDS.flip_dense (a : MDS X) {P Q} (n : P ≠ Q)
    (f : RankMono (Sb X) (Sb Y))
    (k : ∀ r : ℚ, 0 < r → (r : ℝ) < a.w → (a.flip n r).Persists f)
    (x : ℝ) : (a.flip n x).Persists f := by
  apply persists_of_sup
  change f (a.pkt P x) ⊔ f (a.pkt Q (a.w-x)) = ⊤
  rcases le_or_gt x 0 with h|h
  · rw [a.top Q (by linarith), f.map_top, sup_top_eq]
  rcases le_or_gt a.w x with i|i
  · rw [a.top P i, f.map_top,top_sup_eq]
  let U := f (a.pkt P x) ⊔ f (a.pkt Q (a.w-x))
  apply eq_of_le_of_rk_ge le_top
  let g (y : ℝ) := f.scale * ((y / a.w + (a.w-x)/a.w) * rk (⊤ : Sb X))
  have e : g x = rk (⊤ : Sb Y) := by
    rw [←f.map_top,f.rk_apply]
    simp [g,←add_div,a.pos.ne']

  have b (r : ℚ) (p : (0 : ℝ) < r) (l : (r : ℝ) < x) : g r ≤ rk U := by
    have d := (k r (by exact_mod_cast p) (l.trans i)).disjoint
    have d' : Disjoint (f (a.pkt P r)) (f (a.pkt Q (a.w-x))) :=
      d.mono_right (f.monotone (a.mono Q (sub_le_sub_left l.le _)))
    have z := rk_sup_add_rk_inf (f (a.pkt P r)) (f (a.pkt Q (a.w-x)))
    have t : rk (⊥ : Sb Y) = 0 := by rw [←f.map_bot,f.rk_apply,Sb.rk_bot,mul_zero]
    rw [d'.eq_bot,t,add_zero,f.rk_apply,f.rk_apply,a.mass,a.mass,min_eq_right (l.trans i).le,
      max_eq_right p.le, min_eq_right (by linarith),max_eq_right (by linarith)] at z
    unfold g
    rw [add_mul,mul_add, ←z]
    exact rk_mono (sup_le_sup (f.monotone (a.mono P l.le)) le_rfl)
  by_contra! k
  have mem : {y | rk U < g y} ∈ nhds x :=
    (show Continuous g by unfold g; fun_prop).continuousAt
      (lt_mem_nhds (e.symm ▸ k))
  obtain ⟨t,u,⟨l,r⟩,m⟩ := mem_nhds_iff_exists_Ioo_subset.mp mem
  obtain ⟨q,p,j⟩ := exists_rat_btwn (max_lt h l)
  exact (b q ((max_lt_iff.mp p).1) j).not_gt (m ⟨(max_lt_iff.mp p).2,j.trans r⟩)
end

variable {Y : Yard B L} {G : Type} [Fintype G]

omit [Fintype G] in
lemma Yard.stays [Full B.R] (Y : Yard B L) (S : SectorRay B G)
    [∀ i, (S.v i).canSpec.Good] (z : Zip) (I w) :
    Stays S (z.blade Y I w) :=
  stays_of_integral ((z.arm Y).blade I w) (by simp)
    (by rw [←neg_iris]; simp)

variable [Full B.R] {s : Shirt Y G} (d : s.Valid)
  [∀ i, (s.ray.v i).canSpec.Good] {ι : Type} (e : ι ↪ ℕ)
  [ETape.StructureAPI] {I : Box L} (w : ℝ) (r : Tax I)

lemma Shirt.Valid.stays_band [Grouping B.R] (z) :
    Stays s.ray ((d.shed w e r).base.band.pre z) :=
  fun i x y l => ((d.closed w e r).peel.back.band z).persists
    (printable_incl _ (d.rational I w))
    (incl_monic_red _ (d.rational I w) x y)
    (Y.band_persists (d.ray.groups.sector i) I w l.le z)


lemma Shirt.Valid.stays_mono (j z) :
    Stays s.ray (((d.shed w e r).ax j).monoLine z) := by
  intro i x y l
  refine ((d.closed w e r).peel.back.flip _ _ _).persists
    (printable_incl _ (d.rational I w)) (incl_monic_red _ (d.rational I w) x y)
      (MDS.flip_dense _ _ _ (fun q p k => ?_) _)
  have k' : q < 1 := by
    change (q : ℝ) < (1 : ℚ) at k
    exact_mod_cast k
  exact Y.stays s.ray ⟨e j,q,p,k'⟩ I w i x y l

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
