module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.PolarCompare

/-!
# Comparison along generically invertible arrows

A corollary of polarization. `Regular.shear` will be used to show
non-annihilation by nonzero integral scalars on the generic side of a flow,
even though scalar inverses needn't be admissible row arrows.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Polar

open Row Row.Proj Bin
open scoped Ac

variable {C : Ac} [Tensor C] [Rows C] {A B D E : Row C}

abbrev Endo (A : Row C) := Mor A.obj A.obj

def Inter (f : Endo A) (p : A.Proj B) (g : Endo B) : Prop :=
  f ≫ₐ p.hom = p.hom ≫ₐ g

lemma Inter.seq {f : Endo A} {g : Endo B} {h : Endo D} {p : A.Proj B} {q : B.Proj D}
    (hp : Inter f p g) (hq : Inter g q h) :
    Inter f (p ≫ₚ q) h := by
  change f ≫ₐ p.hom ≫ₐ q.hom = (p.hom ≫ₐ q.hom) ≫ₐ h
  rw [← Mor.seq_assoc, hp, Mor.seq_assoc, hq, Mor.seq_assoc]

lemma Inter.refl (f : Endo A) : Inter f (.refl _) f :=
  (Mor.seq_aid _).trans (Mor.aid_seq _).symm

lemma Inter.mul {f : Endo A} {g : Endo B} {f' : Endo D} {g' : Endo E}
    {p : A.Proj B} {q : D.Proj E} (hp : Inter f p g) (hq : Inter f' q g') :
    Inter (f ⊗ₐ f') (p.mul q) (g ⊗ₐ g') := by
  change _ ≫ₐ (p.hom ⊗ₐ q.hom) = (p.hom ⊗ₐ q.hom) ≫ₐ _
  erw [tMap_seq_tMap, tMap_seq_tMap, hp, hq]


lemma Inter.block (k : B.Same D) {f : Endo A} {p : A.Proj k.sum} {g : Endo B} {h : Endo D}
    (hg : Inter f (p ≫ₚ fst k) g) (hh : Inter f (p ≫ₚ snd k) h) :
    Inter f p (bip.map g h) := by
  unfold Inter
  apply bip.ext_in
  · erw [Mor.seq_assoc, Mor.seq_assoc, bip.map_fst, ← Mor.seq_assoc p.hom]
    exact hg
  · erw [Mor.seq_assoc, Mor.seq_assoc, bip.map_snd, ← Mor.seq_assoc p.hom]
    exact hh

/-- A class of generically invertible row endomorphisms. -/
structure Regular (C : Ac) [Tensor C] [Rows C] where
  ok (A : Row C) : Endo A → Prop
  sum {A B : Row C} (h : A.Same B) {f g} :
    ok A f → ok B g → ok h.sum (bip.map f g)
  mul {A B : Row C} {f g} :
    ok A f → ok B g → ok (A*B) (f ⊗ₐ g)

namespace Regular
variable (m : Regular C)

structure Diag (p : A.Fork) (f : Endo A) where
  l : Endo p.L
  r : Endo p.R
  all : m.ok A f
  left : m.ok p.L l
  right : m.ok p.R r
  il : Inter f p.proj l
  ir : Inter f p.second r

namespace Diag
variable {m} {p : A.Fork} {f : Endo A} (d : m.Diag p f)

def mulLeft {g : Endo B} (hg : m.ok B g) :
    m.Diag (p.mulLeft B) (g ⊗ₐ f) :=
  ⟨_, _, m.mul hg d.all, m.mul hg d.left, m.mul hg d.right,
   by rw [Fork.mulLeft_proj]; exact (Inter.refl _).mul d.il,
   by rw [Fork.mulLeft_second]; exact (Inter.refl _).mul d.ir⟩

def mulRight {g : Endo B} (hg : m.ok B g) :
    m.Diag (p.mulRight B) (f ⊗ₐ g) :=
  ⟨_, _, m.mul d.all hg, m.mul d.left hg, m.mul d.right hg,
   by rw [Fork.mulRight_proj]; exact d.il.mul (Inter.refl _),
   by rw [Fork.mulRight_second]; exact d.ir.mul (Inter.refl _)⟩

lemma graft_fst (q : p.L.Fork) :
    (p.graft q).second ≫ₚ fst (q.right.symm.trans p.same) = p.proj ≫ₚ q.second := by
  unfold Fork.graft Fork.second
  simp only [proj_trans, assoc, assoc_snd_fst, proj_sum, sum_fst_seq, Fork.proj]

lemma graft_snd (q : p.L.Fork) :
    (p.graft q).second ≫ₚ snd (q.right.symm.trans p.same) = p.second := by
  unfold Fork.graft Fork.second
  simp only [proj_trans, assoc, assoc_snd_snd, proj_sum, sum_snd, proj_refl, seq_refl]

lemma attach_second (q : p.R.Fork) :
    (p.attach q).second = p.second ≫ₚ q.second := by
  unfold Fork.attach Fork.second
  simp only [proj_trans, assoc, sym_assoc_snd, proj_sum, sum_snd_seq]

def graft {q : p.L.Fork} (e : m.Diag q d.l) : m.Diag (p.graft q) f :=
  ⟨_, _, d.all, e.left, m.sum (q.right.symm.trans p.same) e.right d.right,
   by rw [Fork.graft_proj]; exact d.il.seq e.il,
   by
    apply Inter.block (q.right.symm.trans p.same)
    · erw [graft_fst]; exact d.il.seq e.ir
    · erw [graft_snd]; exact d.ir⟩

def attach {q : p.R.Fork} (e : m.Diag q d.r) : m.Diag (p.attach q) f :=
  ⟨_, _, d.all, m.sum (p.same.trans q.left) d.left e.left, e.right,
   by
    apply Inter.block (p.same.trans q.left)
    · erw [Fork.attach_fst]; exact d.il
    · erw [Fork.attach_snd]; exact d.ir.seq e.il,
   by rw [attach_second]; exact d.ir.seq e.ir⟩

def both : m.Diag p.both (f ⊗ₐ f) :=
  (d.mulLeft d.all).graft (d.mulRight d.left)

def either : m.Diag p.either (f ⊗ₐ f) :=
  (d.mulLeft d.all).attach (d.mulRight d.right)

end Diag

variable {H : Charts C} {V : H.Volume}

/-- Pre-price monotonicity via a witness commuting square whose final arrow is
generically invertible. -/
def Mono (V : H.Volume) : Prop :=
  ∀ {A} (x y : H A) (p : A.Fork) (f : Endo A) (g : Endo p.L),
    m.ok p.L g → V.W x f y → Inter f p.proj g →
      V.val x p.proj ≤ V.val y p.proj

private lemma whole {x y : H A} (he : V.val x (.refl _) = V.val y (.refl _)) :
    V.val (H.mul x x) (.refl _) = V.val (H.mul y y) (.refl _) := by
  rw [← refl_mul, V.mul, V.mul, he]


private lemma square {x y : H A} {f} (h : V.W x f y) :
    V.W (H.mul x x) (f ⊗ₐ f) (H.mul y y) := by
  have z := V.theory.seq .rfl .rfl (V.theory.mul_left .rfl x h) (V.theory.mul_right .rfl y h)
  erw [tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid] at z
  exact z

/-- The comparison passes to repaired fork prices if the witness arrow is
block diagonal and there is no overall price change. -/
lemma mono_repaired (hm : m.Mono V)
    {v : ∀ {A}, H A → A.Fork → ℝ} (hv : Repaired V v)
    (x y : H A) (p : A.Fork) (f : Endo A) (d : m.Diag p f)
    (w : V.W x f y) (he : V.val x (.refl _) = V.val y (.refl _)) :
    v x p ≤ v y p := by
  let r {A} (x y : H A) (p : A.Fork) :=
    V.val x (.refl _) = V.val y (.refl _) ∧ ∃ f, V.W x f y ∧ Nonempty (m.Diag p f)
  have hr : Stable V V (fun _ => 0) r := by
    constructor
    · exact fun h => h.1
    · rintro A x y p ⟨e, f, h, ⟨d⟩⟩
      rw [add_zero]
      exact hm x y p f d.l d.left h d.il
    · rintro A x y p ⟨e, f, h, ⟨d⟩⟩
      exact ⟨whole e, _, square h, ⟨d.either⟩⟩
    · rintro A x y p ⟨e, f, h, ⟨d⟩⟩
      exact ⟨whole e, _, square h, ⟨d.both⟩⟩
  have hxy : r x y p := ⟨he, f, w, ⟨d⟩⟩
  simpa only [add_zero] using compare hv.toCandidate hv super_zero hr hxy

private lemma act_eq (e : A.Iso B) (x : H A) :
    V.val (H.act e x) (.refl _) = V.val x (.refl _) := by
  rw [← V.post x (.refl _) e, refl_seq]
  have h := V.theory.act e x
  exact le_antisymm (V.pre h.2 _ _ e.inv_hom.symm) (V.pre h.1 _ _ (Mor.seq_aid _).symm)

def rightFork (h : A.Same B) : h.sum.Fork :=
  ⟨_, _, h.symm, .sumComm h⟩

def rightDiag (h : A.Same B) {f g} (hf : m.ok A f) (hg : m.ok B g) :
    m.Diag (rightFork h) (bip.map f g) := by
  refine ⟨_, _, m.sum h hf hg, hg, hf, ?_, ?_⟩
  · change bip.map f g ≫ₐ (bip.lift bip.snd bip.fst ≫ₐ bip.fst) =
      (bip.lift bip.snd bip.fst ≫ₐ bip.fst) ≫ₐ g
    rw [bip.lift_fst, bip.map_snd]
  · change bip.map f g ≫ₐ (bip.lift bip.snd bip.fst ≫ₐ bip.snd) =
      (bip.lift bip.snd bip.fst ≫ₐ bip.snd) ≫ₐ f
    rw [bip.lift_snd, bip.map_fst]

private lemma square_act {x : H A} {f : Endo A} (w : V.W x f x)
    (e e' : A.Iso A) (h : f ≫ₐ e'.hom = e.hom ≫ₐ f) :
    V.W (H.act e x) f (H.act e' x) := by
  have z := V.theory.seq .rfl .rfl (V.theory.act e x).2
    (V.theory.seq .rfl .rfl w (V.theory.act e' x).1)
  rwa [h, ← Mor.seq_assoc, e.inv_hom, Mor.aid_seq] at z

lemma shear (hm : m.Mono V)
    {v : ∀ {A}, H A → A.Fork → ℝ} (hv : Repaired V v)
    (x : H A) (g : Endo A) (hg : m.ok A g) (hi : m.ok A (aid _)) :
    let y := H.sum .rfl x (H.origin A)
    v (H.act (.shear .rfl (aid _)) y) (rightFork .rfl) ≤
    v (H.act (.shear .rfl g) y) (rightFork .rfl) := by
  intro y
  refine m.mono_repaired hm hv _ _ _ _ (m.rightDiag .rfl hi hg) ?_ (by rw [act_eq, act_eq])
  have w : V.W y (bip.map (aid _) g) y :=
    V.theory.sum_right .rfl .rfl x (V.theory.origin .rfl _)
  apply square_act w
  change bip.map (aid _) g ≫ₐ (bip.shear g).hom =
    (bip.shear (aid _)).hom ≫ₐ bip.map (aid _) g
  apply bip.ext_in <;> simp [Mor.seq_add, bip.shear_hom_snd_seq]

end Regular
end Polar
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
