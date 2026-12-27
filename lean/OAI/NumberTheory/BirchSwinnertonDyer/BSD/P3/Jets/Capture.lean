module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Run.RunAPI
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Inverse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Add
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Capture on widening wires

Work at a fixed Laurent pole, with a sequence of wires embedded in the
Laurent object and widening to its full size on every finite slot.
A flag there is captured when there are flags on the wires, increasing
from wire to wire and sitting in that flag, such that with arbitrarily
small threshold slack the union covers.

Call a sequence of wire cuts bounded if they contain their wire's
pulled tail at some fixed duration. Unions of increasing sequences
commute with meet if one of the sequences is bounded: check on all
sufficiently long finite slots, where that condition gives exact projection
of meets on each wire and we have continuity.

Captured flags, at least one bounded (wire cuts bounded at every level):
their convolution is boundedly captured too.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

section Flags

variable {L : Type*} [CompleteLattice L] {f g : ℝ → L}

theorem left_iff :
    Left f ↔ ∀ t, f t = ⨅ s : Set.Iio t, f s := by
  simp [Left, iInf_subtype]

theorem Left.iInf {ι : Sort*} {f : ι → ℝ → L} (h : ∀ i, Left (f i)) :
    Left (⨅ i, f i) := by
  apply left_iff.mpr; intro t; simp only [iInf_apply]
  rw [iInf_comm (ι := Set.Iio t)]
  exact iInf_congr fun i => left_iff.mp (h i) t

theorem Left.inf (hf : Left f) (hg : Left g) : Left (f ⊓ g) := by
  apply left_iff.mpr; intro t; simp only [Pi.inf_apply]
  rw [iInf_inf_eq, left_iff.mp hf t, left_iff.mp hg t]

theorem Left.affine (hf : Left f) (b : ℝ) {a : ℝ} (ha : 0 < a) :
    Left (fun t => f (b+a*t)) := by
  intro t
  apply le_antisymm
  · exact le_iInf₂ fun s h => hf.anti (by gcongr)
  · dsimp only
    rw [hf (b+a*t)]
    refine le_iInf₂ fun s h => iInf₂_le_of_le ((s-b)/a)
      ((div_lt_iff₀ ha).mpr (by linarith)) ?_
    apply hf.anti
    rw [mul_div_cancel₀ _ ha.ne']
    linarith

theorem combine_mono {f' g'} (hf : f ≤ f') (hg : g ≤ g') :
    combine f g ≤ combine f' g' :=
  fun _ => iInf_mono fun _ => sup_le_sup (hf _) (hg _)

theorem combine_anti (f) (hg : Antitone g) : Antitone (combine f g) :=
  fun _ _ h => iInf_mono fun _ => sup_le_sup le_rfl (hg (by gcongr))

/-- Staircase as in Score.strict_add_le_iff, with full levels to start
and end the induction (so no metric continuity is needed). -/
theorem combine_le_stairs [IsModularLattice L] (hf : Antitone f) (hg : Antitone g)
    {p q} (h₁ : f p = ⊤) (h₂ : g q = ⊤)
    {s t} (hst : s < t) {x} (h : ∀ a b, s < a+b → f a ⊓ g b ≤ x) :
    combine f g t ≤ x := by
  obtain ⟨d,hd,hslack⟩ := exists_between (sub_pos.mpr hst)
  let a (n : ℕ) := p + n • d
  have chain (n : ℕ) : combine f g t ≤ f (a n) ⊔ x ⊓ g (t - a n) := by
    induction n with
    | zero => simp [a, h₁]
    | succ n ih =>
      have e : a (n+1) = a n + d := by simp [a, add_mul, add_assoc]
      have le : a n ≤ a (n+1) := by rw [e]; linarith
      exact (le_inf (combine_le ..) ih).trans
        (P2.Score.staircase_step _ _ _ _ _ (hf le) (hg (sub_le_sub_left le _))
          (h _ _ (by rw [e]; linarith)))
  obtain ⟨n, hn⟩ := exists_lt_nsmul hd (s-q-p)
  have last := h (a n) q (by unfold a; linarith)
  rw [h₂, inf_top_eq] at last
  exact (chain n).trans (sup_le last inf_le_left)

end Flags

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {P : ProCompletion C}

theorem combine_left {X : P.D} (f : ℝ → Subobject X)
    {g : ℝ → Subobject X} (hg : Left g) : Left (combine f g) := by
  intro t
  apply le_antisymm
  · exact le_iInf₂ fun s h => combine_anti _ hg.anti h.le
  · refine le_combine_iff.mpr fun a => ?_
    rw [left_iff.mp hg (t-a), Subobject.sup_iInf_of_directed]
    · refine le_iInf fun b => iInf₂_le_of_le (b.val+a) (lt_sub_iff_add_lt.mp b.property) ?_
      simpa using combine_le f g (b.val+a) a
    · exact (hg.anti.comp_monotone (Subtype.mono_coe _)).directed_ge

theorem combine_iInf {X : P.D} {ι : Sort*} [Nonempty ι] (f : ℝ → Subobject X)
    {g : ι → ℝ → Subobject X} (hg : Directed (· ≥ ·) g) :
    combine f (⨅ i, g i) = ⨅ i, combine f (g i) := by
  funext t
  simp only [iInf_apply, combine]
  conv_rhs => rw [iInf_comm]
  refine iInf_congr fun a => Subobject.sup_iInf_of_directed _ ?_
  intro i j; obtain ⟨k,h,h'⟩ := hg i j; exact ⟨k,h _,h' _⟩

variable [Length C]

/-- Widening wires in a Laurent object. -/
structure Ladder (R : Run P) (h : ℝ) where
  wire : ℕ → C
  emb (n) : P.i.obj (wire n) ⟶ R.L h
  mono (n) : Mono (emb n)
  wider : Monotone (fun n => imageSubobject (emb n))
  read (n) (d : ℝ) : wire n ⟶ R.slot h d
  comm (n d) : emb n ≫ R.π h d = P.i.map (read n d)
  dense (d) : ∃ n, Epi (read n d)

namespace Ladder

attribute [instance] mono

variable {R : Run P} {h : ℝ} (W : Ladder R h)

open Subobject

abbrev Cuts := (n : ℕ) → Subobject (W.wire n)
abbrev Flags := (n : ℕ) → ℝ → Subobject (W.wire n)

@[expose] def view (n : ℕ) (x : Subobject (W.wire n)) :=
  (x.fmap P.i).push (W.emb n)

theorem view_top (n) : W.view n ⊤ = imageSubobject (W.emb n) := by
  rw [view, fmap_top, push_top]

theorem view_le_iff {n} {x y : Subobject (W.wire n)} :
    W.view n x ≤ W.view n y ↔ x ≤ y := by
  rw [view, view, push_le_push_iff]
  rw [← P.subIso_apply, ← P.subIso_apply, OrderIso.le_iff_le]

theorem view_mono (n) : Monotone (W.view n) := fun _ _ => W.view_le_iff.mpr

theorem view_inf (n x y) : W.view n (x ⊓ y) = W.view n x ⊓ W.view n y := by
  rw [view, fmap_inf, push_inf]; rfl

theorem view_sup (n x y) : W.view n (x ⊔ y) = W.view n x ⊔ W.view n y := by
  rw [view, fmap_sup, push_sup]; rfl

theorem image_view (n x d) :
    R.image d (W.view n x) = x.push (W.read n d) := by
  apply (P.subIso _).injective
  rw [P.subIso_apply, P.subIso_apply, R.fmap_image, view, ← push_comp, W.comm, fmap_push]

@[expose] def depth (n : ℕ) (d : ℝ) := kernelSubobject (W.read n d)

theorem view_depth (n d) : W.view n (W.depth n d) = W.view n ⊤ ⊓ R.tail h d := by
  rw [view_top, ← push_pull, Run.tail, ← kernel_comp, W.comm, view, depth, fmap_kernel]

theorem depth_anti (n) : Antitone (W.depth n) := by
  intro s t le
  rw [← W.view_le_iff, view_depth, view_depth]
  exact inf_le_inf le_rfl (R.tail_anti _ le)

theorem depth_zero (n) : W.depth n 0 = ⊤ := by
  apply top_unique
  rw [← W.view_le_iff, view_depth, R.tail_eq_top _ le_rfl, inf_top_eq]

theorem size_image_view (n x d) :
    size (R.image d (W.view n x)) = size x - size (x ⊓ W.depth n d) := by
  rw [image_view, size_push_eq_dirDist]; rfl

/-- Laurent union. -/
@[expose] def join (X : W.Cuts) := ⨆ n, W.view n (X n)

theorem join_mono : Monotone W.join :=
  fun _ _ h => iSup_mono fun n => W.view_mono n (h n)

theorem view_le_join (X : W.Cuts) (n) : W.view n (X n) ≤ W.join X := le_iSup (fun n => W.view n (X n)) n

theorem join_depth (t) : W.join (fun n => W.depth n t) = R.tail h t := by
  apply le_antisymm
  · exact iSup_le fun n => by rw [view_depth]; exact inf_le_right
  · refine R.le_of_long fun s => ⟨max t s, le_max_right _ _, ?_⟩
    obtain ⟨n,epi⟩ := W.dense (max t s)
    refine le_trans ?_ (R.image_mono _ (W.view_le_join _ n))
    rw [view_depth, R.image_inf_of_le _ (R.tail_anti _ (le_max_left t s)),
      image_view, push_top, image_eq_top_iff.mpr epi, top_inf_eq]

theorem join_top : W.join ⊤ = ⊤ := by
  have := W.join_depth 0
  simp only [depth_zero, R.tail_eq_top _ le_rfl] at this
  exact this

@[expose] def Grows (X : W.Cuts) : Prop := Monotone (fun n => W.view n (X n))

@[expose] def Bounded (X : W.Cuts) : Prop := ∃ d, ∀ n, W.depth n d ≤ X n

theorem grows_top : W.Grows ⊤ := by
  unfold Grows; simpa only [Pi.top_apply, view_top] using W.wider

theorem grows_depth (t) : W.Grows (fun n => W.depth n t) := by
  intro i j le
  simp only [view_depth]
  exact inf_le_inf (W.grows_top le) le_rfl

section

variable {W} {X Y : W.Cuts}

theorem Grows.inf (hx : W.Grows X) (hy : W.Grows Y) : W.Grows (X ⊓ Y) := by
  intro i j le
  simp only [Pi.inf_apply, view_inf]
  exact inf_le_inf (hx le) (hy le)

theorem Bounded.mono (hx : W.Bounded X) (le : X ≤ Y) : W.Bounded Y :=
  hx.imp fun _ h n => (h n).trans (le n)

theorem Bounded.inf (hx : W.Bounded X) (hy : W.Bounded Y) : W.Bounded (X ⊓ Y) := by
  obtain ⟨s,h⟩ := hx; obtain ⟨t,h'⟩ := hy
  exact ⟨max s t, fun n =>
    le_inf ((W.depth_anti n (le_max_left ..)).trans (h n))
      ((W.depth_anti n (le_max_right ..)).trans (h' n))⟩

end

section
variable [Length.Complete C]

theorem view_iSup {ι : Sort*} (n : ℕ) (x : ι → Subobject (W.wire n)) :
    W.view n (⨆ i, x i) = ⨆ i, W.view n (x i) := by
  rw [view, P.fmap_iSup, push_iSup]; rfl

theorem view_combine (n f g t) :
    W.view n (combine f g t) =
      combine (fun s => W.view n (f s)) (fun s => W.view n (g s)) t := by
  rw [combine, view, P.fmap_iInf, push_iInf]
  exact iInf_congr fun _ => W.view_sup ..

private theorem diag {Z : C} {f g : ℕ → Subobject Z}
    (hf : Monotone f) (hg : Monotone g) :
    (⨆ n, f n) ⊓ (⨆ n, g n) ≤ ⨆ n, f n ⊓ g n := by
  rw [LengthLattice.inf_iSup _ hg.directed_le]
  refine iSup_le fun i => ?_
  rw [inf_comm, LengthLattice.inf_iSup _ hf.directed_le]
  refine iSup_le fun j => le_iSup_of_le (max i j) ?_
  rw [inf_comm]
  exact inf_le_inf (hf (le_max_right ..)) (hg (le_max_left ..))

/-- Meet with a bounded sequence commutes with increasing joins. -/
theorem join_inf {X Y : W.Cuts} (hx : W.Grows X) (hy : W.Grows Y) (hb : W.Bounded Y) :
    W.join (X ⊓ Y) = W.join X ⊓ W.join Y := by
  apply le_antisymm (le_inf (W.join_mono inf_le_left) (W.join_mono inf_le_right))
  obtain ⟨t,b⟩ := hb
  suffices H : ∀ d, t ≤ d →
      R.image d (W.join X) ⊓ R.image d (W.join Y) ≤ R.image d (W.join (X ⊓ Y)) by
    refine R.le_of_long fun s => ⟨max t s, le_max_right _ _, le_trans ?_ (H _ (le_max_left ..))⟩
    exact le_inf (R.image_mono _ inf_le_left) (R.image_mono _ inf_le_right)
  intro d le
  simp only [join, R.image_iSup]
  refine le_trans (diag (fun _ _ h => R.image_mono _ (hx h))
    (fun _ _ h => R.image_mono _ (hy h))) (iSup_mono fun n => ?_)
  rw [Pi.inf_apply, image_view, image_view, image_view,
    push_inf_of_le _ ((W.depth_anti n le).trans (b n))]

end

structure Captures (f : W.Flags) (F : ℝ → Subobject (R.L h)) : Prop where
  left : Left F
  anti (n) : Antitone (f n)
  low : ∃ t, ∀ n, f n t = ⊤
  grows (t) : W.Grows (fun n => f n t)
  le (t) : W.join (fun n => f n t) ≤ F t
  cover {s t} (st : s < t) : F t ≤ W.join (fun n => f n s)

@[expose] def Tailed (f : W.Flags) : Prop := ∀ t, W.Bounded (fun n => f n t)

lemma captures_depth : W.Captures W.depth (R.tail h) where
  left := R.left_tail h
  anti := W.depth_anti
  low := ⟨0,W.depth_zero⟩
  grows := W.grows_depth
  le t := (W.join_depth t).le
  cover st := (R.tail_anti _ st.le).trans (W.join_depth _).ge

lemma tailed_depth : W.Tailed W.depth := fun t => ⟨t,fun _ => le_rfl⟩

variable {W} {f g : W.Flags} {F G : ℝ → Subobject (R.L h)}

namespace Captures
variable (hf : W.Captures f F) (hg : W.Captures g G)
include hf

theorem full : ∃ t, F t = ⊤ := by
  obtain ⟨t,h⟩ := hf.low
  refine ⟨t,top_unique (le_trans ?_ (hf.le t))⟩
  exact W.join_top.ge.trans (W.join_mono fun n => (h n).ge)

theorem view_le (n t) : W.view n (f n t) ≤ F t :=
  (W.view_le_join (fun n => f n t) n).trans (hf.le t)

theorem eq (t) :
    F t = ⨅ s : Set.Iio t, W.join (fun n => f n s) := by
  apply le_antisymm (le_iInf fun s => hf.cover s.property)
  rw [left_iff.mp hf.left t]
  exact iInf_mono fun _ => hf.le _

theorem affine (b : ℝ) {a : ℝ} (ha : 0 < a) :
    W.Captures (fun n t => f n (b+a*t)) (fun t => F (b+a*t)) where
  left := hf.left.affine b ha
  anti n _ _ h := hf.anti n (by gcongr)
  low := by
    obtain ⟨t,h⟩ := hf.low
    refine ⟨(t-b)/a, fun n => ?_⟩
    rw [mul_div_cancel₀ _ ha.ne', add_sub_cancel, h]
  grows _ := hf.grows _
  le _ := hf.le _
  cover st := hf.cover (by gcongr)

theorem scale {a : ℝ} (ha : 0 < a) :
    W.Captures (fun n t => f n (a*t)) (fun t => F (a*t)) := by
  simpa only [zero_add] using hf.affine 0 ha

include hg
variable [Length.Complete C]

theorem conv_tailed (hb : W.Tailed g) :
    W.Tailed (fun n => combine (f n) (g n)) := by
  obtain ⟨a,h⟩ := hf.low
  intro t
  refine (hb (t-a)).mono fun n => ?_
  have le := le_combine (hf.anti n) (hg.anti n) (show t ≤ a + (t-a) by linarith)
  rwa [h, top_inf_eq] at le

theorem inf (hb : W.Tailed g) :
    W.Captures (f ⊓ g) (F ⊓ G) where
  left := hf.left.inf hg.left
  anti n _ _ h := inf_le_inf (hf.anti n h) (hg.anti n h)
  low := by
    obtain ⟨a,h⟩ := hf.low; obtain ⟨b,h'⟩ := hg.low
    exact ⟨min a b, fun n => top_unique (le_inf
      ((h n).ge.trans (hf.anti n (min_le_left ..)))
      ((h' n).ge.trans (hg.anti n (min_le_right ..))))⟩
  grows t := (hf.grows t).inf (hg.grows t)
  le t := (W.join_inf (hf.grows t) (hg.grows t) (hb t)).le.trans
    (inf_le_inf (hf.le t) (hg.le t))
  cover st := (inf_le_inf (hf.cover st) (hg.cover st)).trans
    (W.join_inf (hf.grows _) (hg.grows _) (hb _)).ge

theorem conv (hb : W.Tailed g) :
    W.Captures (fun n => combine (f n) (g n)) (combine F G) where
  left := combine_left _ hg.left
  anti n := combine_anti _ (hg.anti n)
  low := by
    obtain ⟨a,h⟩ := hf.low; obtain ⟨b,h'⟩ := hg.low
    refine ⟨a+b, fun n => top_unique (le_trans ?_ (le_combine (hf.anti n) (hg.anti n) le_rfl))⟩
    rw [h, h', inf_idem]
  grows t := by
    intro i j le
    simp only [W.view_combine]
    exact combine_mono (fun s => hf.grows s le) (fun s => hg.grows s le) t
  le t := by
    refine iSup_le fun n => ?_
    rw [W.view_combine]
    exact combine_mono (hf.view_le n) (hg.view_le n) t
  cover {s t} st := by
    obtain ⟨p,h⟩ := hf.full; obtain ⟨q,h'⟩ := hg.full
    refine combine_le_stairs hf.left.anti hg.left.anti h h' st fun a b hab => ?_
    obtain ⟨l,hl,hla⟩ := exists_between (show s-b < a by linarith)
    refine (inf_le_inf (hf.cover hla) (hg.cover (show s-l < b by linarith))).trans ?_
    rw [← W.join_inf (hf.grows _) (hg.grows _) (hb _)]
    exact W.join_mono fun n => le_combine (hf.anti n) (hg.anti n) (by linarith)

end Captures

/-! ### Computing on an initial wire

When pulling boundedly captured flags to an initial wire, boundedness
is again needed to preserve the increasing limits. -/

variable (W)
variable {A : C} {k : ∀ n, A ⟶ W.wire n}
variable (l : P.i.obj A ⟶ R.L h)
variable (sq : ∀ n, P.i.map (k n) ≫ W.emb n = l)

include sq

theorem pull_view (n x) :
    (W.view n x).pull l = (x.pull (k n)).fmap P.i := by
  rw [← sq n, view, pull_comp, pull_push_of_mono, fmap_pull]

theorem pull_mono_of_grows {X : W.Cuts} (hx : W.Grows X) :
    Monotone (fun n => (X n).pull (k n)) := by
  intro i j h
  dsimp only
  rw [← (P.subIso _).le_iff_le, P.subIso_apply, P.subIso_apply,
    ← W.pull_view l sq, ← W.pull_view l sq]
  exact pull_mono _ (hx h)

variable [Mono l] [Length.Complete C]

theorem pull_join {X : W.Cuts} (hx : W.Grows X) (hb : W.Bounded X) :
    (W.join X).pull l = (⨆ n, (X n).pull (k n)).fmap P.i := by
  let Y : W.Cuts := fun n => (⊤ : Subobject A).push (k n)
  have e (n) : W.view n (Y n) = imageSubobject l := by
    rw [view, fmap_push, fmap_top, ← push_comp, sq, push_top]
  have ee : W.join Y = imageSubobject l := by simp [join, e]
  have hy : W.Grows Y := by intro i j _; simp [e]
  apply push_injective l
  rw [push_pull, ← ee, ← W.join_inf hy hx hb, P.fmap_iSup, push_iSup]
  refine iSup_congr fun n => ?_
  rw [Pi.inf_apply, view_inf, e, ← W.pull_view l sq, push_pull]

theorem pull_flag (hf : W.Captures f F) (hb : W.Tailed f) (t) :
    (F t).pull l =
      (⨅ s : Set.Iio t, ⨆ n, (f n s).pull (k n)).fmap P.i := by
  rw [hf.eq, pull_iInf, P.fmap_iInf]
  exact iInf_congr fun s => W.pull_join l sq (hf.grows s) (hb s)

theorem pull_image_flag (hf : W.Captures f F) (hb : W.Tailed f)
    {t d} (ht : R.tail h d ≤ F t) {r : A ⟶ R.slot h d}
    (e : l ≫ R.π h d = P.i.map r) :
    (R.image d (F t)).pull r =
      ⨅ s : Set.Iio t, ⨆ n, (f n s).pull (k n) := by
  apply (P.subIso _).injective
  rw [P.subIso_apply, P.subIso_apply, fmap_pull, ← e, pull_comp, ← Run.cyl,
    R.cyl_image_of_le ht, W.pull_flag l sq hf hb]

end Ladder
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets
