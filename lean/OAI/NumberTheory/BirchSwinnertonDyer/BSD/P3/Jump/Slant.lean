module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Plane.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Buds


noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat Common.Hodge Marker Set
open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C}

/-- The aperture is tiled by sufficiently many jets as short as desired. -/
lemma Window.van_all (W : Window p C) (t : Track) {d : ℝ} (hd : 0 < d)
    {f : El W.room} (hv : ∀ b : TiltInt p, f ∈ (W.pad t).van (bud b).val d) : f = 0 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (t.A / d)
    (show (1 : ℝ) < p by exact_mod_cast p.prop.one_lt)
  let q : ℝ := Fintype.card (Net p k)
  have hq : 0 < q := by unfold q; positivity
  have he : q * (t.A / q) = t.A := mul_div_cancel₀ _ hq.ne'
  have hle : t.A / q ≤ d := by
    rw [div_le_iff₀ hq,mul_comm, ← div_le_iff₀ hd]
    simpa [q,net_card] using hk.le
  exact W.crt_same t node (fun _ _ => node_apart)
    (div_nonneg t.ori.aperture_pos.le hq.le) he.le
    (by rw [(W.pad t).deg_top he.ge]; exact mem_top _)
    (fun i => mem_of_le ((W.pad t).van_anti _ hle) (hv _))

namespace Plane

variable {ι : Type} [Fintype ι]

/-- Slant grid for interpolation along parallel lines. -/
structure Fan (P : Plane W) (c : ι → Center p) (r : ℝ) : Prop extends P.Cool where
  apart : Pairwise fun i j => Apart (c i) (c j)
  depth : 0 < r
  fit : Fintype.card ι * r ≤ P.x.A

namespace Fan

variable {P : Plane W} {c : ι → Center p} {r : ℝ} (h : P.Fan c r)
         {f : El W.room} {s : Center p}
include h

lemma strict {d : ℝ} (hd : 0 ≤ d) (hr : d < r)
    (hf : f ∈ P.padX.deg (Fintype.card ι * d))
    (hv : ∀ i, f ∈ P.order (line s (c i)) r) : f = 0 := by
  apply W.van_all P.y (sub_pos.mpr hr)
  intro c'
  let b := bud c'
  rw [Console.mem_van]
  let a i := c i + s * b
  have ha : Pairwise (fun i j => Apart (a i) (a j)) := by
    intro i j ne n
    simpa [a] using h.apart ne n
  refine W.crt_same P.x _ ha hd
    ((mul_le_mul_of_nonneg_left hr.le (by positivity)).trans h.fit)
    ((W.pad_separate P.sep.symm (P.padY.tay_mem _ _)).deg hf) (fun i => ?_)
  have hi : f ∈ P.point (a i) b r := h.toCool.point_of_order
    (Eventually.of_forall fun n => by simp [a]; exact Bound.zero) (hv i)
  simpa using P.tayY_of_point hi (r-d)

/-- Slant detection through exactly q r, by gap continuity. -/
lemma detect (hf : f ∈ P.padX.deg (Fintype.card ι * r))
    (hv : ∀ i, f ∈ P.order (line s (c i)) r) : f = 0 := by
  let ker d := P.padX.deg (Fintype.card ι * d) ⊓
    Finset.univ.inf fun i => P.order (line s (c i)) r
  have cont : Continuous ker :=
    ((W.pad_sized P.x).continuous_deg.comp (continuous_const.mul continuous_id)).inf
      continuous_const
  have bot : ker r = ⊥ := by
    refine tendsto_nhds_unique (cont.continuousWithinAt (s := Iio r))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [nhdsWithin_le_nhds (Ici_mem_nhds h.depth), self_mem_nhdsWithin]
      with d hd hr
    refine (bot_unique (FM.le_iff.mpr fun {g} hg => ?_)).symm
    simp only [ker,FM.mem_inf,FM.mem_finset_inf] at hg
    exact (FM.mem_bot g).mpr (h.strict hd hr hg.1 fun i => hg.2 i (Finset.mem_univ i))
  have : f ∈ ker r := by simp [ker,FM.mem_finset_inf,hf,hv]
  simpa [bot]

/-- Common complementary slices in all the parallel charts. Matching data
inside one slice forces the interpolant inside it too. -/
lemma preserve_blade (hf : f ∈ P.total 1 P.y.A)
    (hd : f ∈ P.padX.deg (Fintype.card ι * r))
    (g : ι → El W.room) (hg : ∀ i, g i ∈ P.total 1 P.y.A)
    (he : ∀ i, f - g i ∈ P.order (line s (c i)) r)
    {A B : Subobject W.room} (R : Rod p)
    (hb : ∀ b, ((h.toCool.valid s b).full R).chart.Blade A B)
    (ha : ∀ i, g i ∈ A) :
    f ∈ A := by
  obtain ⟨y,hy,hyb,ha'⟩ := (hb 0).symm.exists_part hf
  let l := (h.toCool.valid s 0).full R
  have hy0 : y = 0 := by
    refine h.detect ((l.degX _).take hy ((hb 0).symm.preserves hf hyb ha'
      ((l.degX _).gives hd))) (s := s) (fun i => ?_)
    let t := (h.toCool.valid s (c i)).full R
    have sub : f - g i - y ∈ A := by rw [sub_right_comm]; exact A.sub_mem ha' (ha i)
    exact (t.order _).take hy ((hb _).symm.preserves
      (Subobject.sub_mem _ hf (hg i)) hyb sub ((t.order _).gives (he i)))
  simpa [hy0] using ha'

end Fan

lemma Lens.bladeY {P : Plane W} {s b R} (l : P.Lens (line s b) R) (d) :
    l.chart.Blade (P.skinny s d) (W.order P.y R d) :=
  Chart.Face.blade_axis true d (l.skinny _) (l.orderY _)

/-- Remainder readings on a skinny rectangle. -/
def comb (P : Plane W) (c : ι → Center p) (r : ℝ) (s : Center p) (b : ℝ) :
    Readout ι W.room where
  source := P.strip s (Fintype.card ι * r) b
  read i := P.remainder (line s (c i)) 1 r

namespace Fan

variable {P : Plane W} {c : ι → Center p} {r : ℝ} (h : P.Fan c r)
         {f : El W.room} {s : Center p}
include h

lemma preserve_skinny (hf : f ∈ P.total 1 P.y.A)
    (hd : f ∈ P.padX.deg (Fintype.card ι * r))
    (g : ι → El W.room) (hg : ∀ i, g i ∈ P.total 1 P.y.A)
    (he : ∀ i, f - g i ∈ P.order (line s (c i)) r)
    {d} (ha : ∀ i, g i ∈ P.skinny s d) :
    f ∈ P.skinny s d :=
  h.preserve_blade hf hd g hg he (.root 0) (fun _ => Lens.bladeY ..) ha

lemma preserve_rod (hf : f ∈ P.total 1 P.y.A)
    (hd : f ∈ P.padX.deg (Fintype.card ι * r))
    (g : ι → El W.room) (hg : ∀ i, g i ∈ P.total 1 P.y.A)
    (he : ∀ i, f - g i ∈ P.order (line s (c i)) r)
    {R d} (ha : ∀ i, g i ∈ W.order P.y R d) :
    f ∈ W.order P.y R d :=
  h.preserve_blade hf hd g hg he R (fun _ => (Lens.bladeY ..).symm) ha

/-- Remainders give a bijection of the big skinny rectangle with
a tuple of small skinny rectangles. -/
lemma crt [Nonempty ι] (s) {b} (hb : 0 ≤ b)
    (hy : Fintype.card ι * r + b ≤ P.y.A) :
    (P.comb c r s b).Fits (fun _ => P.strip s r b) := by
  refine (P.comb ..).fits ?_
    (fun _ => (h.toCool.strip_read ..).mono le_rfl le_rfl) ?_
  · intro x hx hz
    simp only [comb,strip,FM.mem_inf] at hx
    exact h.detect hx.1.1 (fun i => ((h.toCool.valid _ _).remainder_zero hx.2).mp (hz i))
  have hr : r ≤ Fintype.card ι * r :=
    le_mul_of_one_le_left h.depth.le (by exact_mod_cast Fintype.card_pos (α := ι))
  unfold comb
  rw [h.toCool.strip_size s (h.depth.le.trans hr) hb h.fit hy,
    Finset.sum_const, Finset.card_univ,nsmul_eq_mul,
    h.toCool.strip_size s h.depth.le hb (hr.trans h.fit)
      ((add_le_add_left hr b).trans hy)]
  ring

end Fan
end Plane

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
