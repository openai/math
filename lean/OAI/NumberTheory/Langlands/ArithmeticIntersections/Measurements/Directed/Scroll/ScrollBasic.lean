module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathScroll
public import OAI.Probability.Langlands.CappedBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.KitBasic
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Old scroll calculus

API for `Scroll.Law`. Also bundles valid endpoints + free, clean arrow as
`Move` (resp. iso `Change`), for use with structural permutations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open _root_.MeasureTheory Filter
open scoped Ac NNReal Topology

variable {C : Ac.{0}} [Tensor C]

namespace Scroll

open Probability.Langlands

open Set

/-- A free, clean map with valid endpoints. -/
structure Move (s : Scroll C) (k : Kit C) (A B : Dress C)
    (f : Mor A.obj B.obj) : Prop where
  src : A.Valid k
  tgt : B.Valid k
  clean : s.clean A B f
  free : k.Free f

/-- A free, clean iso (both ways) with valid endpoints. -/
structure Change (s : Scroll C) (k : Kit C) (A B : Dress C)
    (f : IsoA A.obj B.obj) : Prop where
  hom : s.Move k A B f.hom
  inv : s.Move k B A f.inv

variable {s : Scroll C} {k : Kit C} {A B D E : Dress C}

theorem isometry.symm {f} (h : s.isometry A B f) : s.isometry B A f.symm := ⟨h.2, h.1⟩

theorem Change.symm {f} (h : s.Change k A B f) : s.Change k B A f.symm := ⟨h.inv, h.hom⟩

theorem Change.isometry {f} (h : s.Change k A B f) : s.isometry A B f :=
  ⟨h.hom.clean, h.inv.clean⟩

namespace Law

variable (h : s.Law k)
include h

theorem mass_src (ha : A.Valid k) (hb : B.Valid k) (f) :
    (s.law A B f).real univ ≤ k.rank A.obj := by
  simpa only [Mor.aid_seq] using h.mass ha hb (aid _) f

theorem mass_tgt (ha : A.Valid k) (hb : B.Valid k) (f) :
    (s.law A B f).real univ ≤ k.rank B.obj := by
  simpa only [Mor.seq_aid] using h.mass ha hb f (aid _)

theorem zero (ha : A.Valid k) (hb : B.Valid k) : s.law A B 0 = 0 := by
  have h0 := h.mass ha hb (M := 0) 0 0
  have := h.finite ha hb 0
  rw [Mor.zero_seq, k.rank_zero] at h0
  have he := h0.antisymm measureReal_nonneg
  simpa [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top] using he

theorem sum (ha : A.Valid k) (hb : B.Valid k)
    {ι : Type*} (l : Finset ι) (f : ι → Mor A.obj B.obj) (t : ℝ) :
    callPayoff (s.law A B (∑ i ∈ l, f i)) t ≤ ∑ i ∈ l, callPayoff (s.law A B (f i)) t := by
  classical
  induction l using Finset.induction_on with
  | empty => simp [h.zero ha hb, callPayoff]
  | @insert i l hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h.add ha hb ..).trans (add_le_add le_rfl ih)

theorem clean_id (ha : A.Valid k) : s.clean A A (aid _) := by
  simp [clean, h.id ha, callPayoff_smul_measure, callPayoff_dirac]

theorem pre (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k)
    {f} (hf : s.clean A B f) (g t) :
    callPayoff (s.law A D (f ≫ₐ g)) t ≤ callPayoff (s.law B D g) t := by
  simpa only [show callPayoff _ 0 = 0 from hf, zero_add] using h.seq ha hb hd f g 0 t

theorem post (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k)
    (f) {g} (hg : s.clean B D g) (t) :
    callPayoff (s.law A D (f ≫ₐ g)) t ≤ callPayoff (s.law A B f) t := by
  simpa only [show callPayoff _ 0 = 0 from hg, add_zero] using h.seq ha hb hd f g t 0

theorem clean_seq (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k)
    {f g} (hf : s.clean A B f) (hg : s.clean B D g) :
    s.clean A D (f ≫ₐ g) :=
  ((h.pre ha hb hd hf g 0).trans_eq hg).antisymm (callPayoff_nonneg ..)

theorem spectator_right (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k) (f) :
    s.law (A.pair D) (B.pair D) (f ▷ₐ D.obj) = ENNReal.ofReal (k.rank D.obj) • s.law A B f := by
  have := h.finite ha hb f
  have := h.finite hd hd (aid _)
  rw [h.tensor ha hd hb hd, Measure.conv_comm, h.id hd, Measure.conv_smul_left,
    Measure.dirac_zero_conv]

theorem spectator_left (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k) (f) :
    s.law (D.pair A) (D.pair B) (D.obj ◁ₐ f) = ENNReal.ofReal (k.rank D.obj) • s.law A B f := by
  have := h.finite ha hb f
  rw [h.tensor hd ha hd hb, h.id hd, Measure.conv_smul_left, Measure.dirac_zero_conv]

end Law

/-- Common cap across all reads. -/
theorem common_cap (ha : A.Valid k) (hb : B.Valid k) (f : Mor A.obj B.obj) :
    ∃ c, ∀ s : Scroll C, s.Law k → s.law A B f (Ioi c) = 0 := by
  obtain ⟨a,ha⟩ := ha.band
  obtain ⟨b,hb⟩ := hb.band
  obtain ⟨z,hz⟩ := k.exists_pays f
  exact ⟨_, fun _ h => h.ceiling ha hb hz⟩

namespace Law

open CategoryTheory.Langlands

open Dress

variable (h : s.Law k)
include h

theorem capped (ha : A.Valid k) (hb : B.Valid k) (f) : Capped (s.law A B f) :=
  ⟨h.finite ha hb f, let ⟨c,hc⟩ := common_cap ha hb f; ⟨c,hc _ h⟩⟩

theorem tensor_zero_atom (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k) (he : E.Valid k)
    (f g t) :
    (s.law B E g).real {0} * callPayoff (s.law A D f) t ≤
      callPayoff (s.law (A.pair B) (D.pair E) (f ⊗ₐ g)) t := by
  rw [h.tensor ha hb hd he]
  exact (h.capped ha hd f).conv_zero_atom (h.capped hb he g) _

theorem clean_tensor (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k) (he : E.Valid k)
    {f g} (hf : s.clean A D f) (hg : s.clean B E g) :
    s.clean (A.pair B) (D.pair E) (f ⊗ₐ g) := by
  have := h.finite ha hd f
  have := h.finite hb he g
  apply (h.capped (ha.pair hb) (hd.pair he) _).call_eq_zero.mpr
  rw [h.tensor ha hb hd he]
  simpa only [zero_add] using cap_conv ((h.capped ha hd f).call_eq_zero.mp hf)
    ((h.capped hb he g).call_eq_zero.mp hg)

theorem isometry_trans (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k)
    {f g} (hf : s.isometry A B f) (hg : s.isometry B D g) :
    s.isometry A D (f.trans g) :=
  ⟨h.clean_seq ha hb hd hf.1 hg.1, h.clean_seq hd hb ha hg.2 hf.2⟩

theorem isometry_tensor (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k) (he : E.Valid k)
    {f g} (hf : s.isometry A D f) (hg : s.isometry B E g) :
    s.isometry (A.pair B) (D.pair E) (f.tensor g) :=
  ⟨h.clean_tensor ha hb hd he hf.1 hg.1, h.clean_tensor hd he ha hb hf.2 hg.2⟩

theorem pre_iso (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k)
    {f} (hf : s.isometry A B f) (g) :
    s.law A D (f.hom ≫ₐ g) = s.law B D g := by
  refine (h.capped ha hd _).ext (h.capped hb hd _) fun t => (h.pre ha hb hd hf.1 g t).antisymm ?_
  simpa only [IsoA.inv_hom_seq] using h.pre hb ha hd hf.2 (f.hom ≫ₐ g) t

theorem post_iso (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k)
    (f) {g} (hg : s.isometry B D g) :
    s.law A D (f ≫ₐ g.hom) = s.law A B f := by
  refine (h.capped ha hd _).ext (h.capped ha hb _) fun t => (h.post ha hb hd f hg.1 t).antisymm ?_
  simpa only [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid] using h.post ha hd hb (f ≫ₐ g.hom) hg.2 t

theorem move_id (ha : A.Valid k) : s.Move k A A (aid _) :=
  ⟨ha,ha,h.clean_id ha,k.free_id _⟩

theorem move_seq {f g} (hf : s.Move k A B f) (hg : s.Move k B D g) :
    s.Move k A D (f ≫ₐ g) :=
  ⟨hf.src, hg.tgt, h.clean_seq hf.src hf.tgt hg.tgt hf.clean hg.clean, hf.free.seq hg.free⟩

theorem move_tensor {f g} (hf : s.Move k A D f) (hg : s.Move k B E g) :
    s.Move k (A.pair B) (D.pair E) (f ⊗ₐ g) :=
  ⟨hf.src.pair hg.src, hf.tgt.pair hg.tgt,
    h.clean_tensor hf.src hg.src hf.tgt hg.tgt hf.clean hg.clean, hf.free.tensor hg.free⟩

theorem move_leaf {X Y} (hX : k.good X) (hY : k.good Y) {f} (hf : k.Free f) (c) :
    s.Move k (.leaf X c) (.leaf Y c) f :=
  ⟨valid_leaf hX _, valid_leaf hY _, h.free hX hY hf _, hf⟩

theorem refl (ha : A.Valid k) : s.Change k A A (.refl _) :=
  ⟨h.move_id ha,h.move_id ha⟩

theorem trans {f g} (hf : s.Change k A B f) (hg : s.Change k B D g) :
    s.Change k A D (f.trans g) :=
  ⟨h.move_seq hf.hom hg.hom,h.move_seq hg.inv hf.inv⟩

theorem pair {f g} (hf : s.Change k A D f) (hg : s.Change k B E g) :
    s.Change k (A.pair B) (D.pair E) (f.tensor g) :=
  ⟨h.move_tensor hf.hom hg.hom,h.move_tensor hf.inv hg.inv⟩

omit h in
private theorem of_isometry (ha : A.Valid k) (hb : B.Valid k) {f} (hf : s.isometry A B f)
    (free : k.Free f.hom ∧ k.Free f.inv) : s.Change k A B f :=
  ⟨⟨ha,hb,hf.1,free.1⟩, ⟨hb,ha,hf.2,free.2⟩⟩

theorem fuse_one' (c) : s.Change k .one (.leaf (tUnit C) c) (.refl _) :=
  of_isometry (valid_one _) (valid_leaf k.good_unit _) (h.fuse_one c) ⟨k.free_id _, k.free_id _⟩

theorem fuse_pair' {X Y} (hX : k.good X) (hY : k.good Y) (c) :
    s.Change k (.pair (.leaf X c) (.leaf Y c)) (.leaf (X ⊗ₒ Y) c) (.refl _) :=
  of_isometry ((valid_leaf hX _).pair (valid_leaf hY _)) (valid_leaf (hX.tensor hY) _)
    (h.fuse_pair hX hY _) ⟨k.free_id _, k.free_id _⟩

theorem assoc' (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k) :
    s.Change k ((A.pair B).pair D) (A.pair (B.pair D)) (tAssoc ..) :=
  of_isometry ((ha.pair hb).pair hd) (ha.pair (hb.pair hd)) (h.assoc ha hb hd) (k.free_assoc ..)

theorem braid' (ha : A.Valid k) (hb : B.Valid k) :
    s.Change k (A.pair B) (B.pair A) (tBraid ..) :=
  of_isometry (ha.pair hb) (hb.pair ha) (h.braid ha hb) (k.free_braid ..)

theorem lunit' (ha : A.Valid k) : s.Change k (.pair .one A) A (tLUnit _) :=
  of_isometry ((valid_one _).pair ha) ha (h.lunit ha) (k.free_lunit _)

theorem runit' (ha : A.Valid k) : s.Change k (.pair A .one) A (tRUnit _) :=
  of_isometry (ha.pair (valid_one _)) ha (h.runit ha) (k.free_runit _)

theorem pre_change (hd : D.Valid k) {f} (hf : s.Change k A B f) (g) :
    s.law A D (f.hom ≫ₐ g) = s.law B D g :=
  h.pre_iso hf.hom.src hf.hom.tgt hd hf.isometry g

theorem post_change (ha : A.Valid k) (f) {g} (hg : s.Change k B D g) :
    s.law A D (f ≫ₐ g.hom) = s.law A B f :=
  h.post_iso ha hg.hom.src hg.hom.tgt f hg.isometry

theorem square {l r} (hl : s.Change k A B l) (hr : s.Change k D E r)
    {f g} (he : f ≫ₐ r.hom = l.hom ≫ₐ g) : s.law A D f = s.law B E g := by
  rw [← h.post_change hl.hom.src _ hr, he, h.pre_change hr.hom.tgt hl]

theorem move_neg_id (ha : A.Valid k) : s.Move k A A (-aid _) := by
  have q := h.fuse_one' 0
  have m := h.move_seq q.hom (h.move_seq
    (h.move_leaf k.good_unit k.good_unit (k.free_id _).neg _) q.inv)
  have z := h.lunit' ha
  have n := h.move_seq z.inv (h.move_seq (h.move_tensor m (h.move_id ha)) z.hom)
  simpa [neg_tMap] using n

theorem neg (ha : A.Valid k) (hb : B.Valid k) (f) :
    s.law A B (-f) = s.law A B f := by
  let n : IsoA A.obj A.obj := ⟨-aid _, -aid _, by simp, by simp⟩
  have hn : s.Change k A A n := ⟨h.move_neg_id ha,h.move_neg_id ha⟩
  simpa [n] using h.pre_change hb hn f

end Law
end Scroll
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
