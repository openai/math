module
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedDetPen
import OAI.NumberTheory.BSD.RADCOM.C13.MixedProduct
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.C13.MixedBasic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Rank
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Doubling

/-!
# Mixed ranks: slicing and monicity

* We use a variant `MixedEx` of `IsMixed` with no linearity or assumptions
  on the descriptors of the mixed domain. We still have the marker
  dependence result of `MixedDetPen`.
* With strict length, order comparisons of lex cuts then depend only
  on marker block, and we can test flatness of lex cuts on any marker slice.
* On a full mixed domain under the determinant rank law, one-section
  maps for steps touching markers are monic (with strict length).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet}

structure MixedEx (F : Pen T C) (m u : Finset ℕ) (t : HMat ℕ) : Prop extends F.Ex where
  supp : F.supp = m ∪ u
  dom : F.dom = mixedDom m u t

variable {F : Pen T C} {m u : Finset ℕ} {t A B d : HMat ℕ}
variable {ℓ : C.LocLen} {X Y : HMat ℕ → C.Cut}

lemma IsMixed.mixedEx [C.Linear KB] (h : F.IsMixed m u t) : F.MixedEx m u t :=
  ⟨h.toEx,h.supp,h.dom⟩

namespace MixedEx

variable (hf : F.MixedEx m u t) (hl : F.IsLocal ℓ)
include hf

lemma mem (ha : A ∈ mixedDom m u t) : A ∈ F.dom := hf.dom.symm.subset ha
lemma mixed (ha : A ∈ F.dom) : A ∈ mixedDom m u t := hf.dom.subset ha

lemma slice_ex (B : HMat ℕ) : (F.slice m B).Ex :=
  hf.toEx.slice (by rw [hf.supp]; exact Finset.subset_union_left) B

omit hf in
private lemma adjust (m : Finset ℕ) (A B : HMat ℕ) :
    ((A-B).onSet m + B).onSet m = A.onSet m := by
  rw [HMat.onSet_add, HMat.onSet_idem, HMat.onSet_sub, sub_add_cancel]

lemma mem_slice (ha : A ∈ F.dom) (hb : B.Width (m ∪ u)) :
    (A-B).onSet m ∈ (F.slice m B).dom := by
  have hw := ((hf.mixed ha).1.sub hb).allowed.onSet_width m
  exact ⟨hw, hf.mem (mixedDom.change (hf.mixed ha)
    ((hw.mono Finset.subset_union_left).add hb) (adjust ..))⟩

include hl
variable [T.Laws]

lemma sqConcave :
    SqConcave (m ∪ u) (mixedDom m u t) (fun A => ℓ.obj (F.obj A)) := by
  simpa only [hf.supp,hf.dom] using hf.toEx.sqConcave hl

lemma sqConcave_corank [C.Reg] (hx : F.LexCut X) :
    SqConcave (m ∪ u) (mixedDom m u t) (fun A => ℓ.obj (F.obj A) - ℓ (X A)) := by
  simpa only [hf.supp,hf.dom] using hx.sqConcave_corank hf.toEx hl

variable [Steps]

lemma rank_eq (ha : A ∈ F.dom) (hb : B ∈ F.dom) (hab : A.onSet m = B.onSet m) :
    ℓ.obj (F.obj A) = ℓ.obj (F.obj B) :=
  (hf.sqConcave hl).eq (hf.mixed ha) (hf.mixed hb) hab

section
variable [C.Reg] (hx : F.LexCut X)
include hx

lemma cut_eq (ha : A ∈ F.dom) (hb : B ∈ F.dom) (hab : A.onSet m = B.onSet m) :
    ℓ (X A) = ℓ (X B) := by
  have h := (hf.sqConcave_corank hl hx).eq (hf.mixed ha) (hf.mixed hb) hab
  rwa [hf.rank_eq hl ha hb hab, sub_right_inj] at h

lemma cut_slice (ha : A ∈ F.dom) (hb : B.Width (m ∪ u)) :
    ℓ (X ((A-B).onSet m + B)) = ℓ (X A) :=
  hf.cut_eq hl hx (hf.mem_slice ha hb).2 ha (adjust ..)

variable [ℓ.Strict]

lemma flat_of_slice (hb : B.Width (m ∪ u))
    (h : (F.slice m B).FlatCut (fun a => X (a+B))) :
    F.FlatCut X := by
  apply hx.flatCut_of_rank hf.toLex hl
  intro w hw d hon hd
  have hv := hf.add_step hw hon hd
  rw [← hf.cut_slice hl hx hw hb, ← hf.cut_slice hl hx hv hb,
    ← hf.cut_slice hl hx (hf.add_step hv hon hd) hb,
    add_sub_right_comm (w+d), add_sub_right_comm w,
    HMat.onSet_add, HMat.onSet_add]
  exact (h.rank_affine (hf.slice_ex B).toLex (hl.slice ..) (hf.mem_slice hw hb)
    (HMat.on_onSet_coe ..) (hd.onSet _)).le

lemma flat_of_slice_zero (h : (F.slice m 0).FlatCut X) :
    F.FlatCut X :=
  hf.flat_of_slice hl hx .zero (by simpa using h)

lemma le_iff (hy : F.LexCut Y) (ha : A ∈ F.dom) (hb : B ∈ F.dom)
    (hab : A.onSet m = B.onSet m) :
    X A ≤ Y A ↔ X B ≤ Y B := by
  rw [← ℓ.gap_eq_zero (hl.cut hx.toStable ha), ← ℓ.gap_eq_zero (hl.cut hx.toStable hb),
    LocLen.gap_eq, LocLen.gap_eq, hf.cut_eq hl hx ha hb hab]
  rw [show ℓ (X A ⊓ Y A) = ℓ (X B ⊓ Y B) from hf.cut_eq hl (hx.inf hy) ha hb hab]

end

end MixedEx

namespace MixedEx

variable [T.Laws] [Steps]
variable (hf : F.MixedEx m u 0) (hl : F.IsLocal ℓ) {c : ℝ}
variable (det : ∀ ⦃A⦄, A ∈ F.dom → ℓ.obj (F.obj A) = c * (A.restr m).det)
variable {s t' : T.A}
include hf hl det

/-- Monicity test for one section, when step touches the marker block. -/
lemma map_ker_det (ha : A ∈ F.dom) (hon : d.On (m ∪ u)) (hd : d.Step)
    (hne : d.onSet m ≠ 0) (hp : T.Pencil d s t') :
    ℓ (F.map A (A+d) s).ker = 0 := by
  apply hf.toLex.map_ker_zero hl (by rwa [hf.supp]) hd hp ha
  intro ε hε
  obtain ⟨_,hb,h,q,e⟩ := mixedDom.back_small (hf.mixed ha) hon hd hne c hε
  exact ⟨_, hf.mem hb, by rwa [det (hf.mem hb)], q, e.ge⟩

lemma mono_map_det [ℓ.Strict]
    (ha : A ∈ F.dom) (hon : d.On (m ∪ u)) (hd : d.Step)
    (hne : d.onSet m ≠ 0) (hp : T.Pencil d s t') :
    (F.map A (A+d) s).Mono := by
  have loc : ℓ.Local (F.map A (A+d) s).src.full := by simpa using hl ha
  exact ℓ.eq_bot loc.ker (hf.map_ker_det hl det ha hon hd hne hp).le

end MixedEx

/-! ## No markers -/

lemma Ex.mixedEx_empty (hf : F.Ex) (hd : F.dom = Pen.all F.supp) :
    F.MixedEx ∅ F.supp 0 :=
  ⟨hf, (Finset.empty_union _).symm, by rwa [mixedDom.empty_left]⟩

variable [T.Laws] [Steps]

lemma Ex.rank_eq_all (hf : F.Ex) (hl : F.IsLocal ℓ) (hd : F.dom = Pen.all F.supp)
    (ha : A ∈ F.dom) (hb : B ∈ F.dom) :
    ℓ.obj (F.obj A) = ℓ.obj (F.obj B) :=
  (hf.mixedEx_empty hd).rank_eq hl ha hb (by simp)

lemma LexCut.rank_eq_all [C.Reg] (hx : F.LexCut X) (hf : F.Ex)
    (hl : F.IsLocal ℓ) (hd : F.dom = Pen.all F.supp)
    (ha : A ∈ F.dom) (hb : B ∈ F.dom) :
    ℓ (X A) = ℓ (X B) :=
  (hf.mixedEx_empty hd).cut_eq hl hx ha hb (by simp)

lemma LexCut.flatCut_all [C.Reg] [ℓ.Strict] (hx : F.LexCut X) (hf : F.Ex)
    (hl : F.IsLocal ℓ) (hd : F.dom = Pen.all F.supp) : F.FlatCut X := by
  apply hx.flatCut_of_rank hf.toLex hl
  intro A ha d hon hs
  have hb := hf.add_step ha hon hs
  rw [hx.rank_eq_all hf hl hd ha hb,
    hx.rank_eq_all hf hl hd (hf.add_step hb hon hs) hb, two_mul]

end OAI.NumberTheory.BSD.RADCOM.Pen
