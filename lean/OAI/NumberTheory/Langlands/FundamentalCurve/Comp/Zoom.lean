module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Rows
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt.Shed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Pickup
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Swan
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.RackPie

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Motif

/-! The loom at width zero, and zooming in with the same rates. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric
open scoped Ac

variable {B : Base} [Venue B] {L : ℝ} {G : Type} [Fintype G] {Y : Yard B L} {s : Shirt Y G}
  {ι : Type} [Fintype ι]

def Tax.zoom {I K : Box L} (j : Tax I) (l : K ≤ I) : Tax K :=
  ⟨j.freq,j.pos,j.lo.trans (Real.exp_le_exp.mpr l.1.1),
    (Real.exp_le_exp.mpr l.1.2).trans j.hi⟩


namespace Bobbin.Pod
variable {b : Bobbin s ι} {p q : Nat.Primes} (z : b.Pod p q)
  {I K : Box L}


variable [ETape.StructureAPI] (j : Tax I)

abbrev loom : Loom (z.tape.S I 0).gen ι :=
  z.d.shed (b.base + 0) b.grid.index j

lemma width (i) : (z.loom j).width i = 1 := Rat.cast_one

abbrev trim (I : Box L) {x : ℝ} (xp : 0 < x) : Box L := ⟨I.band,x,xp⟩

omit [ETape.StructureAPI] in
lemma short {u} (h : 0 < j.clock u) : trim I h ≤ I := ⟨le_refl I.band,j.le _⟩

lemma pad {u} (h : 0 < j.clock u) :
    (z.loom j).base.age u = z.tape.pad I (trim I h) := by
  rw [Cable.pad,z.inc _ (short j h)]
  exact z.d.age_cell _ _ _ (short j h) u rfl rfl rfl

lemma age_bot {u} (h : j.clock u = 0) : (z.loom j).base.age u = ⊥ := by
  change (s.active I _).incl.pull ((SlotBand.panel (Y.valid 1) I (b.base+0)).tile
    I.band.lower I.band.upper (j.clock u)) = _
  rw [h,Fresco.tile_zero,Mor.pull_bot,(Sb.incl_monic _).ker]

omit [ETape.StructureAPI] in
lemma mass_trim {x} (p : 0 < x) :
    z.tape.mass (trim I p) = z.tape.mass I * (x/I.age) := by
  change x * I.band.len / z.tape.g = I.age * I.band.len / z.tape.g * (x/I.age)
  field_simp [I.pos.ne']

variable [ETape.DepthAPI]

lemma area (u) :
    rk ((z.loom j).base.age u) = z.tape.mass I * (j.clock u / I.age) := by
  rcases (j.nn u).eq_or_lt with e|l
  · simp [z.age_bot j e.symm,e.symm]
  rw [z.pad j l,z.chords.pad_size (short j l),mass_trim,show z.tape.c=1 from rfl,one_mul]

lemma prelude {σ : Type} [Fintype σ] {k : Cable.Keys z.tape σ}
    {E U} (r : Cable.Trio k E U) (u) :
    r.Prelude I ((z.loom j).base.age u) (z.tape.mass I * (j.clock u / I.age)) := by
  rcases (j.nn u).eq_or_lt with e|l
  · simpa [z.age_bot j e.symm,e.symm] using (r.zero_pre (I:=I))
  rw [z.pad j l,←z.mass_trim l]
  exact r.pad_pre z.chords (short j l)

omit [ETape.StructureAPI] in
lemma res_comp {J : Box L} (l : K ≤ I) (k : J ≤ K) :
    z.tape.resG K J 0 ≫ₐ z.tape.resG I K 0 = z.tape.resG I J 0 := by
  have h := z.tape.mass_pos I
  have q : (z.tape.signal I _).Monic :=
    (z.tape.access I h.le).monic.seq (z.tape.inject I le_rfl)
  exact q.cancel.mp (by rw [Mor.seq_assoc, z.tape.signal_res z.chords l h.le,
    z.tape.signal_res z.chords k h.le,z.tape.signal_res z.chords (k.trans l) h.le])

lemma age_zoom (r : Rows I) (i u) :
    (z.tape.resG I (r.box i) 0).push ((z.loom (j.zoom (r.sub i))).base.age u) ≤
      (z.loom j).base.age u := by
  rcases (j.nn u).eq_or_lt with e|l
  · rw [z.age_bot (j.zoom (r.sub i)) e.symm,Mor.push_bot]; exact bot_le
  rw [z.pad j l,z.pad (j.zoom (r.sub i)) l,Cable.pad,←Mor.range_seq,
    z.res_comp (r.sub i) (short (j.zoom (r.sub i)) l)]
  exact z.chords.more (short j l) ⟨(r.sub i).1, le_refl _⟩

lemma foot_zoom (r : Rows I) (i u P y) :
    (z.tape.resG I (r.box i) 0).push ((z.loom (j.zoom (r.sub i))).foot u P y) ≤
      (z.loom j).foot u P y := by
  apply le_inf _ ((Mor.push_mono _ inf_le_right).trans (z.age_zoom j r i u))
  rw [z.inc _ (r.sub i)]
  refine le_iInf fun a => Mor.push_le_iff.mpr ?_

  exact le_trans (le_trans inf_le_left (iInf_le _ a)) (z.d.packet_res (r.sub i) _ (b.grid.index a) _ _).ge

lemma foot_size (u P y) :
    rk ((z.loom j).foot u P y) =
      z.tape.mass I * ((z.loom j).share y * (j.clock u/I.age)) := by
  rw [Loom.foot_rank,z.area,mul_left_comm]

lemma feet (r : Rows I) (u P y) :
    mix (fun i => z.tape.resG I (r.box i) 0)
      (fun i => (z.loom (j.zoom (r.sub i))).foot u P y) =
      (z.loom j).foot u P y := by
  apply eq_of_le_of_rk_ge (mix_le _ (fun i => z.foot_zoom j r i ..))
  rw [((z.staff r).plumb le_rfl).size,z.foot_size,(z.staff r).mass,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (z.foot_size (j.zoom (r.sub i)) ..).ge

lemma cut (r : Rows I) {U : B.R.Bundle} (m : Motif U ι) (e) :
    mix (fun i => z.tape.resG I (r.box i) 0 ⊗ₐ aid U.gen)
      (fun i => m.cut (z.loom (j.zoom (r.sub i))) e) = m.cut (z.loom j) e := by
  apply le_antisymm
  · refine mix_le _ fun i => Mor.push_le_iff.mpr (m.cut_le _ fun u hu P p y a l =>
      Mor.push_le_iff.mp ?_)
    rw [Sb.push_tensor,Mor.aid_push]
    exact (Sb.tensor_mono (z.foot_zoom ..) le_rfl).trans (m.add_cut _ hu p l)
  · apply m.cut_le
    intro u hu P p y a l
    rw [←z.feet j r,mix,Finset.sup_eq_iSup,iSup_tensor]
    refine iSup_le fun i => ?_
    rw [iSup_tensor]
    refine iSup_le fun _ => le_trans ?_ (le_mix _ _ i)
    refine le_trans ?_ (Mor.push_mono _ (m.add_cut _ hu p l))
    rw [Sb.push_tensor,Mor.aid_push]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
