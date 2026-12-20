module

public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.Cat.Diag
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The interpolation loom

A system of cuts on finite samples, compatible under restriction by inclusion.
If we have each rank determined by detection on subsamples for projected cuts,
we obtain actual global tuples interpolating.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.C11.Weave

open ShaFiniteness Stage Obj HeckeWeil.AR Function Finset

variable {C : Stage} {W : C.Obj} {ℓ : Type} {e : ℓ → W.End}

abbrev spray (ι : Type) [Finite ι] (a : W.End) : (C.copies ι W).End :=
  Hom.piMap (fun _ => a)

lemma diag_spray [Finite ℓ] (he : Diag e) (ι : Type) [Finite ι] :
    Diag (fun l => spray ι (e l)) :=
  he.map { toFun := spray ι, map_zero' := rfl, map_add' := fun _ _ => rfl,
           map_one' := rfl, map_mul' := fun _ _ => rfl }

lemma diag_len [Finite ℓ] (he : Diag e) {U : W.Cut} (h : ∀ l, (e l).Stable U) :
    len U = ∑ᶠ l, len ((e l).map U) := by
  cases nonempty_fintype ℓ
  rw [finsum_eq_sum_of_fintype]
  exact Ortho.len_eq_sum ⟨he.idem, fun h => he.orth h⟩ he.sum_univ h

lemma diag_vol [Finite ℓ] (he : Diag e) :
    W.vol = ∑ᶠ l, len (e l).range :=
  diag_len he (fun _ => Hom.Stable.top)

lemma fixed_if_mem {ι : Type} [Finite ι] {a : W.End} (ha : a*a=a)
    {U : (C.copies ι W).Cut} {x : C.copies ι W}
    (hx : x ∈ (spray ι a).map U) (j : ι) : a (x j) = x j := by
  obtain ⟨y,-,rfl⟩ := Hom.mem_map.mp hx
  change (a*a) (y j) = a (y j)
  rw [ha]

lemma tight [Finite ℓ] {p q : ℓ → ℝ} (le : ∀ l, p l ≤ q l)
    (eq : ∑ᶠ l, p l = ∑ᶠ l, q l) (l) : p l = q l := by
  cases nonempty_fintype ℓ
  simp only [finsum_eq_sum_of_fintype] at eq
  exact (sum_eq_sum_iff_of_le (fun i _ => le i)).mp eq l (mem_univ _)

variable {X : Type} {A B : Finset X}

def readOff (W : C.Obj) (h : B ⊆ A) : C.copies A W ⟶ₒ C.copies B W :=
  Hom.pi fun i => eval _ ⟨i, h i.property⟩

lemma readOff_apply (h : B ⊆ A) (x : C.copies A W) (i : B) :
    readOff W h x i = x ⟨_,h i.property⟩ := rfl

def Detects (U : (C.copies A W).Cut) (h : B ⊆ A) : Prop :=
  ∀ x ∈ U, (∀ i hi, x ⟨i, h hi⟩ = 0) → x = 0

lemma Detects.ext {U : (C.copies A W).Cut} {h : B ⊆ A} (hd : Detects U h)
    {x y : C.copies A W} (hx : x ∈ U) (hy : y ∈ U)
    (he : ∀ i hi, x ⟨i,h hi⟩ = y ⟨i,h hi⟩) : x = y :=
  sub_eq_zero.mp (hd _ (U.sub_mem hx hy) (fun i hi => sub_eq_zero.mpr (he i hi)))

lemma Detects.len_eq {U : (C.copies A W).Cut} {h : B ⊆ A} (hd : Detects U h) :
    len ((readOff W h).map U) = len U := by
  have hk : U ⊓ (readOff W h).ker = ⊥ := eq_bot_iff.mpr (fun _ hx => Cut.mem_bot.mpr <|
    hd _ hx.1 (fun i hi => congrFun (Hom.mem_ker.mp hx.2) ⟨i,hi⟩))
  simpa only [hk, Cut.len_bot, add_zero] using (readOff W h).rank U

lemma readOff_proj_le (U : (C.copies A W).Cut) (a : W.End) (h : B ⊆ A) :
    (readOff W h).map ((spray A a).map U) ≤ Cut.pi (fun _ => a.range) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_map.mp hx
  obtain ⟨z,-,rfl⟩ := Hom.mem_map.mp hy
  exact Cut.mem_pi.mpr fun i => Hom.mem_range.mpr ⟨z ⟨i,h i.property⟩,rfl⟩

lemma len_copy_cut (U : W.Cut) (A : Finset X) :
    len (Cut.pi (fun _ : A => U)) = len U * #A := by
  rw [Cut.len_pi]; simp [mul_comm]

/-- Finite sample rank and detection test. -/
structure Sharp (U : (C.copies A W).Cut) (e : ℓ → W.End)
    (S : ℓ → Finset X) : Prop where
  sub : ∀ l, S l ⊆ A
  detect : ∀ l, Detects ((spray A (e l)).map U) (sub l)
  len_eq : len U = ∑ᶠ l, len (e l).range * #(S l)
  stable : ∀ l, (spray A (e l)).Stable U

lemma Sharp.len_proj [Finite ℓ] {U : (C.copies A W).Cut} {S} (h : Sharp U e S)
    (he : Diag e) (l) :
    len ((spray A (e l)).map U) = len (e l).range * #(S l) := by
  refine tight ?_ ((diag_len (diag_spray he A) h.stable).symm.trans h.len_eq) l
  intro i
  rw [← len_copy_cut, ← (h.detect i).len_eq]
  exact len_mono (readOff_proj_le ..)

lemma Sharp.finite_lift [C.Strict] [Finite ℓ] {U : (C.copies A W).Cut} {S}
    (h : Sharp U e S) (he : Diag e) (l) (f : X → W) (hf : ∀ i, e l (f i) = f i) :
    ∃ x ∈ (spray A (e l)).map U, ∀ i hi, x ⟨i,h.sub l hi⟩ = f i := by
  have hm : (fun i : S l => f i) ∈
      (readOff W (h.sub l)).map ((spray A (e l)).map U) := by
    rw [eq_of_len_eq (readOff_proj_le ..)]
    · exact Cut.mem_pi.mpr fun i => Hom.mem_range.mpr ⟨f i, hf i⟩
    · rw [len_copy_cut, (h.detect l).len_eq, h.len_proj he]
  obtain ⟨x,hx,eq⟩ := Hom.mem_map.mp hm
  exact ⟨x,hx,fun i hi => congrFun eq ⟨i,hi⟩⟩

abbrev Loom (X : Type) (W : C.Obj) :=
  (A : Finset X) → (C.copies A W).Cut

namespace Loom

def threads (U : Loom X W) : AddSubgroup (X → W) where
  carrier := {x | ∀ A, (fun i : A => x i) ∈ U A}
  add_mem' hx hy A := (U A).add_mem (hx A) (hy A)
  neg_mem' hx A := (U A).neg_mem (hx A)
  zero_mem' A := (U A).zero_mem

lemma mem_threads {U : Loom X W} {x : X → W} :
    x ∈ U.threads ↔ ∀ A, (fun i : A => x i) ∈ U A := Iff.rfl

def Compat (U : Loom X W) : Prop :=
  ∀ ⦃A B⦄ (h : B ⊆ A), (readOff W h).map (U A) ≤ U B

lemma Compat.proj {U : Loom X W} (hc : Compat U) (a : W.End) (h : B ⊆ A)
    {x : C.copies A W} (hx : x ∈ (spray A a).map (U A)) :
    readOff W h x ∈ (spray B a).map (U B) := by
  obtain ⟨y,hy,rfl⟩ := Hom.mem_map.mp hx
  exact Hom.mem_map.mpr ⟨readOff W h y, hc h ((readOff W h).map_mem hy), rfl⟩

/-- Given cofinally many sharp finite samples, interpolate data on
a single label by a global thread pure of that label. -/
theorem interpolate [C.Strict] [Finite ℓ] {U : Loom X W} (hc : Compat U) (he : Diag e)
    (S : ℓ → Finset X) (many : ∀ B, ∃ A, B ⊆ A ∧ Sharp (U A) e S)
    (l : ℓ) (f : X → W) (hf : ∀ i, e l (f i) = f i) :
    ∃ x ∈ U.threads, (∀ i, e l (x i) = x i) ∧ ∀ i ∈ S l, x i = f i := by
  classical
  let Good (A) := Sharp (U A) e S
  choose v mem val using fun A (h : Good A) => h.finite_lift he l f hf
  have cmp {A D} (ha : Good A) (hd : Good D) (had : A ⊆ D) :
      v A ha = readOff W had (v D hd) :=
    (ha.detect l).ext (mem A ha) (hc.proj _ had (mem D hd)) fun i hi =>
      (val A ha i hi).trans (val D hd i hi).symm
  choose A ha ga using fun i => many {i}
  let x i := v (A i) (ga i) ⟨i,ha i (mem_singleton_self _)⟩
  have hx (i B) (hb : Good B) (hi : i ∈ B) : x i = v B hb ⟨i,hi⟩ := by
    obtain ⟨D,hD,gD⟩ := many (A i ∪ B)
    obtain ⟨hl,hr⟩ := union_subset_iff.mp hD
    dsimp only [x]
    rw [cmp (ga i) gD hl, cmp hb gD hr]
    rfl
  refine ⟨x, mem_threads.mpr fun B => ?_, fun i => ?_, fun i hi => ?_⟩
  · obtain ⟨D,hD,gD⟩ := many B
    have ve : v D gD ∈ U D := gD.stable l (mem D gD)
    have eq : (fun i : B => x i) = readOff W hD (v D gD) := by
      funext i; exact hx _ D gD (hD i.property)
    rw [eq]
    exact hc hD ((readOff W hD).map_mem ve)
  · exact fixed_if_mem (he.idem l) (mem (A i) (ga i)) _
  · exact val (A i) (ga i) i hi

/-! Combining looms, one for each label (we keep only its own label). -/

/-- Patch over the labels. -/
def patch (U : ℓ → Loom X W) (e : ℓ → W.End) : AddSubgroup (X → W) where
  carrier := {x | ∀ l, (fun i => e l (x i)) ∈ (U l).threads}
  add_mem' := by
    intro x y hx hy l
    simpa only [Pi.add_apply, map_add] using! (U l).threads.add_mem (hx l) (hy l)
  neg_mem' := by
    intro x hx l
    simpa only [Pi.neg_apply, map_neg] using! (U l).threads.neg_mem (hx l)
  zero_mem' := by
    intro l
    simpa only [Pi.zero_apply, map_zero] using! (U l).threads.zero_mem

/-- Ready to interpolate on T, with other-label detectors chosen too. -/
def Ready (U : Loom X W) (e : ℓ → W.End) (l : ℓ) (T : Finset X) : Prop :=
  ∃ S : ℓ → Finset X, S l = T ∧ ∀ B, ∃ A, B ⊆ A ∧ Sharp (U A) e S

structure ReadyPatch (U : ℓ → Loom X W) (e : ℓ → W.End) (T : Finset X) : Prop where
  diag : Diag e
  compat : ∀ l, (U l).Compat
  ready : ∀ l, (U l).Ready e l T


variable {U : ℓ → Loom X W} {T : Finset X}

lemma mem_patch {x : X → W} :
    x ∈ patch U e ↔ ∀ l A, (fun i : A => e l (x i)) ∈ U l A := Iff.rfl

variable [Finite ℓ]

def localPatch (U : ℓ → Loom X W) (e : ℓ → W.End) : Loom X W :=
  fun D => (Hom.pi fun l => spray D (e l)).comap <| Cut.pi (fun l => U l D)

lemma mem_localPatch {x : C.copies A W} :
    x ∈ localPatch U e A ↔ ∀ l, spray A (e l) x ∈ U l A := by
  unfold localPatch
  rw [Hom.mem_comap, Cut.mem_pi]; rfl

lemma patch_local {x : X → W} (hx : x ∈ patch U e) (A : Finset X) :
    (fun i : A => x i) ∈ localPatch U e A :=
  mem_localPatch.mpr fun l => mem_patch.mp hx l A

namespace ReadyPatch

variable (hr : ReadyPatch U e T)
include hr

lemma local_detect (B : Finset X) :
    ∃ D, ∃ hb : B ⊆ D, ∃ ht : T ⊆ D,
      ∀ x ∈ localPatch U e D, ∀ y ∈ localPatch U e D,
        readOff W ht x = readOff W ht y → readOff W hb x = readOff W hb y := by
  classical
  cases nonempty_fintype ℓ
  choose S he hS using hr.ready
  choose A ha hs using fun l => hS l B
  let D := B ∪ T ∪ univ.biUnion A
  have haD (l) : A l ⊆ D :=
    (subset_biUnion_of_mem A (mem_univ l)).trans subset_union_right
  have hb : B ⊆ D := subset_union_left.trans subset_union_left
  have ht : T ⊆ D := subset_union_right.trans subset_union_left
  refine ⟨D,hb,ht,?_⟩
  intro x hx y hy hxy
  have hp (l) {z} (hz : z ∈ localPatch U e D) :
      readOff W (haD l) (spray D (e l) z) ∈ (spray (A l) (e l)).map (U l (A l)) := by
    apply (hr.compat l).proj
    refine Hom.mem_map.mpr ⟨_,mem_localPatch.mp hz l, ?_⟩
    exact congrArg (fun a : W.End => spray D a z) (hr.diag.idem l)
  funext i
  have sum_id (z : W) : z = ∑ l, e l z := by
    rw [← Hom.sum_apply, hr.diag.sum_univ]; rfl
  rw [sum_id (readOff W hb x i), sum_id (readOff W hb y i)]
  apply sum_congr rfl
  intro l _
  exact congrFun (((hs l).detect l).ext (hp l hx) (hp l hy) fun j hj =>
    congrArg (e l) (congrFun hxy ⟨j,he l ▸ hj⟩)) ⟨_,ha l i.property⟩

lemma unique {x y : X → W} (hx : x ∈ patch U e) (hy : y ∈ patch U e)
    (h : ∀ i ∈ T, x i = y i) : x = y := by
  funext i
  obtain ⟨D,_,_,cmp⟩ := hr.local_detect {i}
  exact congrFun (cmp _ (patch_local hx D) _ (patch_local hy D)
    (by funext j; exact h j j.property)) ⟨i,mem_singleton_self _⟩

variable [C.Strict]

lemma fill (f : T → W) : ∃! x : X → W, x ∈ patch U e ∧ ∀ i : T, x i = f i := by
  classical
  cases nonempty_fintype ℓ
  let g (i) := if hi : i ∈ T then f ⟨i,hi⟩ else 0
  have aux (l) : ∃ x ∈ (U l).threads, (∀ i, e l (x i) = x i) ∧
      ∀ i ∈ T, x i = e l (g i) := by
    obtain ⟨S,h,hm⟩ := hr.ready l
    simpa only [h] using interpolate (hr.compat l) hr.diag S hm l
      (fun i => e l (g i)) (fun i => congrArg (· (g i)) (hr.diag.idem l))
  choose x hx fix val using aux
  let y i := ∑ l, x l i
  have hy : y ∈ patch U e := by
    intro l
    have : (fun i => e l (y i)) = x l := by
      funext i
      simp only [y, map_sum]
      exact (sum_eq_single_of_mem l (mem_univ _) fun l' _ h => by
        rw [← fix l' i]
        exact congrArg (· (x l' i)) (hr.diag.orth (Ne.symm h))).trans (fix l i)
    rw [this]
    exact hx l
  have v (i : T) : y i = f i := by
    simp_rw [y, fun l => val l i i.property]
    rw [← Hom.sum_apply, hr.diag.sum_univ]; exact dite_eq_left i.property
  exact ⟨y,⟨hy,v⟩,fun z hz => hr.unique hz.1 hy
    (fun i hi => (hz.2 ⟨i,hi⟩).trans (v _).symm)⟩

lemma admissible (B : Finset X) :
    ∃ V : (C.copies B W).Cut, ∀ z, z ∈ V ↔ ∃ y ∈ patch U e, ∀ i : B, y i = z i := by
  obtain ⟨D,hb,ht,cmp⟩ := hr.local_detect B
  refine ⟨(readOff W hb).map (localPatch U e D), fun z => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨x,hx,rfl⟩ := Hom.mem_map.mp hz
    obtain ⟨y,hy,v⟩ := (hr.fill (readOff W ht x)).exists
    exact ⟨y,hy,congrFun (cmp _ (patch_local hy D) _ hx (funext v))⟩
  · rintro ⟨y,hy,v⟩
    exact Hom.mem_map.mpr ⟨_,patch_local hy D,funext v⟩

end ReadyPatch
end Loom
end OAI.NumberTheory.BSD.C11.Weave
