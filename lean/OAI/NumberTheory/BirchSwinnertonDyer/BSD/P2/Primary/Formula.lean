module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Kernel

/-!
# Matrix lemma: pp-formulas

Use a simple normal form, a kernel test with projection, as our
language. Closed under finite lattice operations. A place condition
too is a pp-formula via a scalar divisibility equation.

A formula defines a family of subspaces, one for each width and
anchor prior. Their size is given by the
no-prior test at correspondingly reduced width.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

variable {σ : Scale} {F : Level}
variable {a b c d : Coords σ} {u v : ℝ}


/-! ## Projection through a shared equation -/

lemma push_fst_kernel {C : Type*} [Category* C] [Abelian C] [Length C]
    {X Y Z : C} (s : BinSum X Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (U : Subobject X) (V : Subobject Y) :
    ((s.subobj U V) ⊓ kernelSubobject (s.desc f g)).push s.fst =
      U ⊓ (V.push g).pull f := by
  let k := kernelSubobject (s.desc f g)
  let x := U.push s.inl
  let y := V.push s.inr
  have mod : y ⊔ ((x ⊔ y) ⊓ k) = y ⊔ (x ⊓ (k ⊔ y)) := by
    rw [inf_comm _ k, ← sup_inf_assoc_of_le _ le_sup_right, sup_comm y k,
      ← sup_inf_assoc_of_le _ le_sup_right, inf_comm, sup_comm x]
  have pull : k ⊔ y = (V.push g).pull (s.desc f g) := by
    rw [show k ⊔ y = ((y.push (s.desc f g)).pull _) from (pull_push ..).symm]
    unfold y
    rw [← push_comp, s.inr_desc]
  have drop (t) : (y ⊔ t).push s.fst = t.push s.fst := by
    simp [push_sup, y, ← push_comp]
  change ((x ⊔ y) ⊓ k).push _ = _
  rw [← drop, mod, drop, pull]
  unfold x
  rw [← push_inf_pull, ← push_comp, s.inl_fst, push_id, ← pull_comp, s.inl_desc]

/-! ## The language -/

structure Formula (F : Level) (a : Coords σ) where
  c : Coords σ
  test : Test F c
  f : Mat c a
  ok : Allowed σ F 0 f

namespace Formula

variable (x y : Formula F a) (z : Formula F d) (w : World σ F)

lemma ok_self : Allowed σ F (u-u) x.f := by simpa using x.ok

def base (u : ℝ) (p : Pole) : Subobject (w.tape x.c u) :=
  x.test.ker w u ⊓ w.anchor x.c u p

def read (u : ℝ) (p : Pole) : Subobject (w.tape a u) :=
  (x.base w u p).push (w.through u u x.f)

def kernel (A : Test F a) : Formula F a := ⟨a,A,1,.one le_rfl⟩

lemma read_kernel (A : Test F a) (u p) :
    (kernel A).read w u p = A.ker w u ⊓ w.anchor a u p := by
  unfold kernel read base
  rw [World.through_one, push_id]

def all (F : Level) (a : Coords σ) := kernel (Test.full F a)
def zero (F : Level) (a : Coords σ) := kernel (Test.empty F a)

variable {p : Pole}
lemma read_all : (all F a).read w u p = w.anchor a u p := by
  rw [all, read_kernel, Test.ker_full, top_inf_eq]

lemma read_zero : (zero F a).read w u p = ⊥ := by
  rw [zero, read_kernel, Test.ker_empty, bot_inf_eq]

variable [w.Good]

lemma read_le (h : 0 ≤ u) : x.read w u p ≤ w.anchor a u p :=
  push_le_iff_le_pull.mpr (inf_le_right.trans (w.le_pull_anchor h le_rfl x.ok_self p))

section
variable (hp : Mark F p) (hu : p.width ≤ u)

def hidden : Test F x.c :=
  Test.both ⟨a,x.f,x.ok.moderate⟩ x.test

omit [w.Good] in
lemma ker_hidden (u : ℝ) :
    x.hidden.ker w u = kernelSubobject (w.through u u x.f) ⊓ x.test.ker w u := by
  rw [hidden, Test.ker_both, Test.ker_eq _ _ (v := u) x.ok_self]

include hp hu

lemma size_eq :
    size (x.read w u p) = size (x.read w (u-p.width) 0) := by
  unfold read base
  rw [w.anchor_zero, inf_top_eq]
  have h := size_inf_add_size_push (w.through u u x.f) (x.base w u p)
  unfold base at h
  have h' := size_inf_add_size_push (w.through _ (u-p.width) x.f) (x.test.ker w (u-p.width))
  rw [inf_comm, ← inf_assoc, ← ker_hidden, x.hidden.size_inf_anchor w hp hu,
    x.test.size_inf_anchor w hp hu] at h
  rw [inf_comm, ← ker_hidden] at h'
  exact add_left_cancel (h.trans h'.symm)

end

/-! ## Addition -/

def cross : Test F (pair x.c z.c) :=
  (x.test.pre (alFst (b := z.c) (u := 0)).moderate).both
    (z.test.pre (alSnd (u := 0)).moderate)

lemma base_cross (h : 0 ≤ u) :
    (x.cross z).ker w u ⊓ w.anchor (pair x.c z.c) u p =
      (w.binTape x.c z.c u).subobj (x.base w u p) (z.base w u p) := by
  unfold base
  rw [← inf_bin, w.binTape_anchor h, BinSum.subobj_eq_pull]
  unfold cross
  rw [Test.ker_both, Test.ker_pre _ _ (alFst (u := u)), Test.ker_pre _ _ (alSnd (u := u))]

abbrev join : Formula F a :=
  ⟨_, x.cross y, cols x.f y.f, x.ok.cols y.ok⟩

lemma read_join (h : 0 ≤ u) :
    (x.join y).read w u p = x.read w u p ⊔ y.read w u p := by
  unfold read join base
  rw [base_cross _ _ _ h]
  exact w.push_binTape x.ok_self y.ok_self _ _

/-! ## Matching -/

variable {M : Mat a b} {N : Mat d b}

abbrev matched (ok : ∃ s, Allowed σ F s M ∧ Allowed σ F s N) : Formula F a where
  c := pair x.c z.c
  test := (x.cross z).both {
    b := b
    M := cols (fun n ↦ M n * x.f n) (fun n ↦ N n * z.f n)
    ok := by
      obtain ⟨s,h,k⟩ := ok
      have hM : Allowed σ F (s-0) M := by simpa
      have hN : Allowed σ F (s-0) N := by simpa
      exact ((hM.comp x.ok_self).cols (hN.comp z.ok_self)).moderate
  }
  f := cols x.f 0
  ok := x.ok.cols .zero

lemma read_matched (h : 0 ≤ u) (hM : Allowed σ F (v-u) M) (hN : Allowed σ F (v-u) N) :
    (x.matched z ⟨_,hM,hN⟩).read w u p =
      x.read w u p ⊓
        (((z.read w u p).push (w.through u v N)).pull (w.through u v M)) := by
  let s := w.binTape x.c z.c u
  let m := w.through u u x.f ≫ w.through u v M
  let n := w.through u u z.f ≫ w.through u v N
  have xm := hM.comp (x.ok_self (u := u))
  have yn := hN.comp (z.ok_self (u := u))
  have hb : (x.matched z ⟨_,hM,hN⟩).base w u p =
      s.subobj (x.base w u p) (z.base w u p) ⊓ kernelSubobject (s.desc m n) := by
    rw [← base_cross _ _ _ h]
    unfold base matched m n
    rw [w.through_comp x.ok_self hM, w.through_comp z.ok_self hN, ← w.through_cols xm yn]
    rw [Test.ker_both, inf_right_comm]
    congr 1
    exact Test.ker_eq _ _ (xm.cols yn)
  have eq : w.through u u (x.matched z ⟨_,hM,hN⟩).f = s.fst ≫ w.through u u x.f := by
    change w.through _ _ (cols x.f _) = _
    rw [World.through_cols _ x.ok_self .zero, World.through_zero]
    simp [BinSum.desc, s]
  rw [read, hb, eq, push_comp, push_fst_kernel]
  unfold m n
  rw [pull_comp, push_comp, push_inf_pull]
  rfl

def meet : Formula F a :=
  x.matched y (M := (1 : Mat a a)) (N := 1)
    ⟨_, Allowed.one le_rfl, Allowed.one le_rfl⟩

lemma read_meet (h : 0 ≤ u) :
    (x.meet y).read w u p = x.read w u p ⊓ y.read w u p := by
  have i : Allowed σ F (u-u) (1 : Mat a a) := .one (by simp)
  rw [meet, read_matched _ _ _ h i i, World.through_one, push_id, pull_id]

/-! ## Pins in the language -/

-- Choose a disjoint support so that we can test x ∈ pin d by
--   scalar(q) x ∈ image-scalar(d).
-- As in the `Rect.Flexible Pole` instance, here keeping the pin valid at F.
lemma exists_pin (a : Coords σ) {d : Pole} (hd : Pin F d) :
    ∃ x : Formula F a, ∀ (u : ℝ) (_ : 0 ≤ u) (p : Pole),
      x.read w u p = w.pin a u d ⊓ w.anchor a u p := by
  obtain ⟨q,hq,he,h⟩ := Pin.fresh F hd.nn hd.width
  refine ⟨(all F a).matched (all F a) ⟨_, (hq.allowed a).mono he.le, hd.allowed a⟩, ?_⟩
  intro u hu p
  let v := u + d.width
  have huv : u ≤ v := le_add_of_nonneg_right hd.width
  have ed : v-u = d.width := by simp [v]
  have eq := ed.trans he.symm
  rw [read_matched _ _ _ hu (hq.at_gap a eq) (hd.at_gap a ed), read_all]
  change w.anchor a u p ⊓
    pull (w.slide a u v q) ((w.anchor a u p).push (w.slide a u v d)) = _
  have aq : (w.anchor a v p).pull (w.slide a u v q) = w.anchor a u p :=
    w.pull_anchor hu huv (hq.at_gap _ eq) (scalar_inj ..) _
  have ad : (w.anchor a v p).pull (w.slide a u v d) = w.anchor a u p :=
    w.pull_anchor hu huv (hd.at_gap _ ed) (scalar_inj ..) _
  have pin : (w.pin a v d).pull (w.slide a u v q) = w.pin a u d := by
    have := w.mono_slide a hq eq
    apply push_injective (w.slide a u v q)
    rw [push_pull, w.image_slide _ hq eq, w.push_slide_pin _ hq hd eq,
      ← w.pin_sup _ hq hd, h]
  have e : (w.anchor a u p).push (w.slide a u v d) = w.pin a v d ⊓ w.anchor a v p := by
    rw [← ad, push_pull, w.image_slide _ hd ed]
  rw [e, pull_inf, pin, aq, inf_comm, inf_assoc, inf_idem]


/-! ## Mixed-width images -/

variable {δ : ℝ}

omit [w.Good] in
private lemma flat (hu : u ≤ 0) (s t : Subobject (w.tape a u)) : s ≤ t := by
  have h : s = ⊥ := by
    rw [← size_eq_zero]
    refine le_antisymm ((size_le_len _).trans ?_) (size_nonneg _)
    rw [w.len_tape, posPart_of_nonpos hu, mul_zero]
  rw [h]
  exact bot_le

lemma exists_widen (a : Coords σ) (hd : 0 ≤ δ) :
    ∃ z : Formula F a, ∀ (u v : ℝ), v-u = δ → 0 ≤ v → ∀ p,
      z.read w v p = (w.anchor a u p).push (w.widen a u v) := by
  have hp : Pin F (δ • Pole.H) := ⟨smul_nonneg hd Pole.H_nonneg, valH _⟩
  have esc : scalar F a (δ • Pole.H) = 1 := by
    funext n
    simp [scalar, balance_zero]
  obtain ⟨z,hz⟩ := exists_pin w a hp
  refine ⟨z, ?_⟩
  intro u v e hv p
  rw [hz _ hv, ← w.image_slide a hp (by simpa using e), World.slide, esc, ← push_pull]
  congr 1
  rcases le_total u 0 with h|h
  · exact le_antisymm (flat w h ..) (flat w h ..)
  exact w.pull_widen_anchor a h (by linarith) p


/-- Matrix image of a narrower source is a formula too, uniformly as
widths vary with fixed difference. Widen the variable, force the pin,
and write a matrix equation at a sufficiently large width. -/
lemma exists_image (hd : 0 ≤ δ) (h : Allowed σ F δ N) :
    ∃ z : Formula F b, ∀ (u v : ℝ), v-u = δ → 0 ≤ v → ∀ p,
      z.read w v p = (w.anchor d u p).push (w.through u v N) := by
  obtain ⟨y,hy⟩ := exists_widen w d hd
  refine ⟨(all F b).matched y ⟨_, Allowed.one hd, h⟩, ?_⟩
  intro u v e hv p
  have uv : u ≤ v := by linarith
  have ht : v ≤ v+δ := by linarith
  have h1 : Allowed σ F (v+δ-v) (1 : Mat b b) := .one (by linarith)
  have h2 : Allowed σ F (v+δ-v) N := h.mono (by linarith)
  have h3 : Allowed σ F (v-u) N := h.mono (by linarith)
  have := w.mono_widen b ht
  rw [read_matched _ _ _ hv h1 h2, read_all, hy u v e hv p, ← push_comp, w.widen_through uv h2,
    ← w.through_widen h3 ht, push_comp]
  rw [show w.through v (v+δ) (1 : Mat b b) = w.widen b v (v+δ) from rfl,
    pull_push_of_mono, inf_eq_right, push_le_iff_le_pull]
  rcases le_total u 0 with hu|hu
  · exact flat w hu ..
  exact w.le_pull_anchor hu uv h3 p

end BSD.P2.Primary.Formula

end OAI.NumberTheory.BirchSwinnertonDyer
