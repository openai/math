module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Afterimage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Link
public import OAI.NumberTheory.Langlands.AF.AFProdSb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength

/-!
# Pairing-coefficient trick for common deletion

We work on saturated **and non-saturated** subobjects. Given two
section operations accurate at the same width and with suitable
kernel functoriality, pairs of sections at common inputs lie on a
partial lattice isomorphism. To describe the graph we use existential
witnesses on the coefficient side, in analogy with the PP
(positive-primitive, projection/meet) construction but without syntax.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

/-- H⁰-type operation with accuracy on seen inputs.
Coefficient object neutral throughout.
Intended also to apply with a common negative twist absorbed. -/
structure Camera (Y : R.Bundle) (w : ℝ) where
  read {X : R.C} : Sb X → Sb (Y.obj ⊗ₒ X)
  seen {X : R.C} : Sb X → Prop
  upper {X : R.C} (hx : NeutralObj X) (a : Sb X) :
    R.rk (read a).obj ≤ R.capacity w a.obj
  cost {X : R.C} (hx : NeutralObj X) {a : Sb X} :
    seen a → R.rk (read a).obj = R.capacity w a.obj
  read_inf {X : R.C} (hx : NeutralObj X) (a b : Sb X) :
    read (a ⊓ b) = read a ⊓ read b
  seen_inf {X : R.C} (hx : NeutralObj X) {a b : Sb X} :
    seen a → seen b → seen (a ⊓ b)

  read_prod {X X' : R.C} (hx : NeutralObj X) (hx' : NeutralObj X')
      (a : Sb X) (b : Sb X') :
    read (a.prod b) = (tLeft Y.obj).prodSb (read a) (read b)
  seen_prod {X X' : R.C} (hx : NeutralObj X) (hx' : NeutralObj X')
      {a : Sb X} {b : Sb X'} :
    seen a → seen b → seen (a.prod b)
  read_res {X X' : R.C} (hx : NeutralObj X) (hx' : NeutralObj X')
      (f : Mor X X') (a : Sb X) :
    read (a ⊓ f.ker) = read a ⊓ ((tLeft Y.obj).map f).ker
  seen_res {X X' : R.C} (hx : NeutralObj X) (hx' : NeutralObj X')
      (f : Mor X X') {a : Sb X} :
    seen a → seen (a ⊓ f.ker)

namespace Camera

variable {Y Y' : R.Bundle} {w w' : ℝ} (s : Camera Y w) (s' : Camera Y' w')

/-- Evaluation in the generic wire on X with tape second. -/
def project (Y A : R.Bundle) (u : Sb (Y.obj ⊗ₒ A.obj)) :
    Sb (A.gen ⊗ₒ Y.gen) :=
  (tBraid _ _).sub ((Y.tensor A).fiber u)

def wire (A : R.Bundle) (a : Sb A.obj) : Sb (A.gen ⊗ₒ Y.gen) :=
  project Y A (s.read a)

lemma project_rk (Y A : R.Bundle) (u : Sb (Y.obj ⊗ₒ A.obj)) :
    rk (project Y A u) = R.rk u.obj :=
  ((len _).sb_push_monic (tBraid _ _).hom_monic _).trans ((Y.tensor A).rank_fiber u)

lemma project_sup (Y A : R.Bundle) (u v : Sb (Y.obj ⊗ₒ A.obj)) :
    project Y A (u ⊔ v) = project Y A u ⊔ project Y A v := by
  rw [project, Bundle.fiber_sup, map_sup]
  rfl

lemma project_inf (Y A : R.Bundle) (u v : Sb (Y.obj ⊗ₒ A.obj)) :
    project Y A (u ⊓ v) = project Y A u ⊓ project Y A v := by
  rw [project, Bundle.fiber_inf, map_inf]
  rfl

variable {A : R.Bundle} (ha : NeutralObj A.obj)

include ha

lemma rank_le (a : Sb A.obj) : rk (s.wire A a) ≤ R.capacity w a.obj :=
  (project_rk ..).le.trans (s.upper ha a)

lemma rank {a : Sb A.obj} (h : s.seen a) : rk (s.wire A a) = R.capacity w a.obj :=
  (project_rk ..).trans (s.cost ha h)

lemma wire_inf (a b : Sb A.obj) : s.wire A (a ⊓ b) = s.wire A a ⊓ s.wire A b := by
  rw [wire, s.read_inf ha, project_inf]
  rfl

lemma mono : Monotone (s.wire A) :=
  fun _ _ h ↦ inf_eq_left.mp (((s.wire_inf ha ..).symm).trans (congrArg _ (inf_eq_left.mpr h)))

lemma wire_sup [R.Coherent] {a b : Sb A.obj} (h : s.seen a) (k : s.seen b)
    (hzero : afterimage w (a ⊓ b) = 0) :
    s.wire A (a ⊔ b) = s.wire A a ⊔ s.wire A b := by
  symm
  apply eq_of_le_of_rk_ge (sup_le (s.mono ha le_sup_left) (s.mono ha le_sup_right))
  refine (s.rank_le ha _).trans ?_
  have hr := rk_sup_add_rk_inf (s.wire A a) (s.wire A b)
  rw [← s.wire_inf ha, s.rank ha h, s.rank ha k] at hr
  unfold afterimage at hzero
  linarith only [hr, hzero, s.rank_le ha (a ⊓ b), afterimage.capacity_sup_le w a b]

lemma host [R.Coherent] {a b c : Sb A.obj} (h : s.seen a) (k : s.seen b)
    (hzero : afterimage w (a ⊓ b) = 0)
    (coherent : c ≤ a ⊔ b) :
    s.wire A c ≤ s.wire A a ⊔ s.wire A b :=
  (s.mono ha coherent).trans (s.wire_sup ha h k hzero).le

omit ha

/-- With coefficient witness. -/
def out (A : R.Bundle) {X : R.C} (f : Mor X A.obj) (a : Sb X) :
    Sb (A.gen ⊗ₒ Y.gen) :=
  project Y A (((tLeft Y.obj).map f).push (s.read a))

lemma identity (a : Sb A.obj) : s.out A (aid _) a = s.wire A a := by
  rw [out, AF.map_aid, Mor.aid_push]
  rfl

section
variable {X Z : R.C} (hx : NeutralObj X) (hz : NeutralObj Z)
  (f : Mor X A.obj) (g : Mor Z A.obj) (a : Sb X) (b : Sb Z)

include ha hx in
lemma out_rank (h : s.seen a) :
    rk (s.out A f a) = R.capacity w a.obj - R.capacity w (a ⊓ f.ker).obj := by
  rw [out, project_rk, R.rk_push, ← s.read_res hx ha, s.cost hx h,
    s.cost hx (s.seen_res hx ha _ h)]

include hx hz in
lemma out_sup :
    s.out A f a ⊔ s.out A g b = s.out A (bip.desc f g) (a.prod b) := by
  rw [out, out, ← project_sup, out, s.read_prod hx hz, AF.prodSb_eq_sup, Mor.push_sup]
  simp [← Mor.seq_push, ← AF.map_seq]

private lemma equalizer {C D : Ac} [Abel D] (F : AF C D) {X Y W : C} (f : Mor X W) (g : Mor Y W)
    (a : Sb (F X)) (b : Sb (F Y)) :
    (F.map f).push a ⊓ (F.map g).push b =
      (F.map (bip.fst ≫ₐ f)).push (F.prodSb a b ⊓ (F.map (bip.desc f (-g))).ker) := by
  ext z
  rw [Sb.mem_inf, Mor.mem_push, Mor.mem_push, Mor.mem_push, F.exists_pair]
  simp only [Sb.mem_inf, F.pair_mem_prodSb, Mor.mem_ker, AF.map_desc_apply, F.fst_pair, F.snd_pair,
    AF.map_neg, Mor.neg_apply, ← sub_eq_add_neg, sub_eq_zero,
    AF.map_seq, Mor.seq_apply]
  exact ⟨fun ⟨⟨_, h, e⟩, ⟨_, k, j⟩⟩ ↦ ⟨_, _, ⟨⟨h, k⟩, e.trans j.symm⟩, e⟩,
    fun ⟨_, _, ⟨⟨h, k⟩, e⟩, j⟩ ↦ ⟨⟨_, h, j⟩, ⟨_, k, e.symm.trans j⟩⟩⟩

include ha hx hz in
lemma out_inf :
    s.out A f a ⊓ s.out A g b =
      s.out A (bip.fst ≫ₐ f) (a.prod b ⊓ (bip.desc f (-g)).ker) := by
  rw [out, out, ← project_inf, out, s.read_res (hx.bip hz) ha, s.read_prod hx hz, equalizer]

end

include ha

/-- Link using common coefficient witnesses. -/
def link (ha : NeutralObj A.obj) (hw : w = w') :
    Link (Sb (A.gen ⊗ₒ Y.gen)) (Sb (A.gen ⊗ₒ Y'.gen)) where
  rel q q' := ∃ (X : R.C) (f : Mor X A.obj) (a : Sb X),
    NeutralObj X ∧ s.seen a ∧ s'.seen a ∧ q = s.out A f a ∧ q' = s'.out A f a
  rank_eq := by
    rintro _ _ ⟨_, _, _, hx, h, h', rfl, rfl⟩
    rw [s.out_rank ha hx _ _ h, s'.out_rank ha hx _ _ h', hw]
  pairSup := by
    rintro _ _ _ _ ⟨_, _, _, hx, h, h', rfl, rfl⟩ ⟨_, _, _, hz, k, k', rfl, rfl⟩
    exact ⟨_, _, _, hx.bip hz, s.seen_prod hx hz h k, s'.seen_prod hx hz h' k',
      s.out_sup hx hz .., s'.out_sup hx hz ..⟩
  pairInf := by
    rintro _ _ _ _ ⟨_, _, _, hx, h, h', rfl, rfl⟩ ⟨_, _, _, hz, k, k', rfl, rfl⟩
    exact ⟨_, _, _, hx.bip hz, s.seen_res (hx.bip hz) ha _ (s.seen_prod hx hz h k),
      s'.seen_res (hx.bip hz) ha _ (s'.seen_prod hx hz h' k'),
      s.out_inf ha hx hz .., s'.out_inf ha hx hz ..⟩

lemma pair (hw : w = w') {a : Sb A.obj} (h : s.seen a) (h' : s'.seen a) :
    (s.link s' ha hw).rel (s.wire A a) (s'.wire A a) :=
  ⟨_, _, _, ha, h, h', (s.identity ..).symm, (s'.identity ..).symm⟩

end Camera
end OAI.NumberTheory.Langlands.BlochKato.TP
