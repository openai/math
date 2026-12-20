module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Gram
import OAI.NumberTheory.BSD.RADCOM.Pencil.JointPull
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
import OAI.NumberTheory.BSD.RADCOM.Pencil.Product

/-!
# Scaling Gram by a tensor factor

* `Pen.Scaler P ν X r` if tensoring with X exact on P, scales ν by r.
* `Tuned.gram_tensL`, `gram_tensR`: scaling rule.
* `Tuned.gram_left`, `gram_right`: slice rule for joints.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Eul
variable {T : Tower} {C : Sheet} [C.Tensor]
variable {F G H : Pen T C} {P : C.Ob → Prop} {ν : C.Ob → ℝ}
  {X : C.Ob} {r : ℝ}

namespace Pen

structure Scaler (P : C.Ob → Prop) (ν : C.Ob → ℝ) (X : C.Ob) (r : ℝ) : Prop where
  closed {A} : P A → P (X*A)
  scale {A} : P A → ν (X*A) = r * ν A
  ses {f g : C.Arr} : ShortExact f g → P f.src → P f.tgt → P g.tgt →
    ShortExact (X.id * f) (X.id * g)

namespace Scaler

lemma of_flat (hx : X.Flat) (hc : ∀ ⦃A⦄, P A → P (X*A))
    (hs : ∀ ⦃A⦄, P A → ν (X*A) = r * ν A) :
    Scaler P ν X r :=
  ⟨@hc, @hs, fun h _ _ _ => hx.shortExact_id_mul h⟩

variable [C.Linear KB] [C.Compatible KB]
variable (x : Scaler P ν X r)
include x

lemma sound_tensL (hp : KClosed P) (hf : F.Sound P) :
    (F.tensL X).Sound P := by
  refine ⟨⟨.mk' hf.domain (hf.act.tensL X) ?_, hf.linear.tensL X, hf.nonempty⟩,
    fun _ hu => x.closed (hf.all hu)⟩
  intro u d s t hu ho hs hp'
  change u ∈ F.dom at hu
  have hv := hf.add_step hu ho hs
  have hw := hf.add_step hv ho hs
  rw [tensL_eq, push_exAt_iff _ trivial trivial trivial]
  exact x.ses (hf.exAt hu ho hs hp') (by rw [src_col]; exact hf.all hu)
    (by rw [tgt_col]; exact hp.plus (hf.all hv) (hf.all hv))
    (by rw [tgt_row]; exact hf.all hw)

lemma sound_tensR [T.BasicLaws] (hp : KClosed P) (hf : F.Sound P) :
    (F.tensR X).Sound P := by
  refine ⟨⟨tens_ex.mp (x.sound_tensL hp hf).ex, hf.linear.tensR X, hf.nonempty⟩, ?_⟩
  intro u hu
  have hx := x.closed (hf.all hu)
  rw [tensR_obj]
  simpa using hp.iso (Ob.iso_swap X (F.obj u)) (by simpa)

lemma ep_tensL [T.Laws] (hν : AdditiveOn P ν) (hf : F.Sound P) :
    (F.tensL X).ep ν = r • F.ep ν :=
  (x.sound_tensL hν.toKClosed hf).ep_eq_of hν ((hf.pins_ep hν).smul r) (by
    intro u hu
    rw [tensL_obj, x.scale (hf.all hu), Poly.smul_apply, hf.ep_eq hν hu])

end Scaler
end Pen

namespace Tests.Tuned
variable [T.Laws] [Pen.Laws] [C.Reg] [C.Linear KB] [C.Compatible KB]
variable {J : PSys} {Y : Tests T C} (h : Y.Tuned J P ν) {S : Finset Edge}
include h

lemma ext_eq_tensL (hf : F.Fine) (hs : Fresh F.supp S)
    (hb : (F.tensL X).Sound P) (hc : ((F.prod (Y S)).tensL X).Sound P) :
    (F.tensL X).extSys Y ν S = ((F.prod (Y S)).tensL X).ep ν :=
  h.ext_joint hb hs ((h.prod_joint hf hs).vary_tens X) hc

lemma gram_tens_iso (hl : (F.tensL X).Sound P) (hr : (F.tensR X).Sound P) (W) :
    (F.tensR X).gram Y ν W = (F.tensL X).gram Y ν W :=
  (h.gram_iso hl hr rfl (F.tens_iso X) W).symm

section
variable (hf : F.Sound P) (x : Pen.Scaler P ν X r)
include hf x

lemma ext_tensL (hs : Fresh F.supp S) :
    (F.tensL X).extSys Y ν S = r • F.extSys Y ν S := by
  have p := h.prod_sound hf hs
  exact (h.ext_eq_tensL hf.fine hs (x.sound_tensL h.kClosed hf) (x.sound_tensL h.kClosed p)).trans
    (x.ep_tensL h.additiveOn p)

lemma ext_tensR (hs : Fresh F.supp S) :
    (F.tensR X).extSys Y ν S = r • F.extSys Y ν S :=
  (h.ext_iso (x.sound_tensL h.kClosed hf) (x.sound_tensR h.kClosed hf)
    rfl (F.tens_iso X) hs).symm.trans (h.ext_tensL hf x hs)

lemma gram_tensL (W) : (F.tensL X).gram Y ν W = r • F.gram Y ν W :=
  gram_smul (fun _ => h.ext_tensL hf x) _

lemma gram_tensR (W) : (F.tensR X).gram Y ν W = r • F.gram Y ν W :=
  gram_smul (fun _ => h.ext_tensR hf x) _

end

/-! ## Slicing -/

variable [GramTheory] (j : H.Joint F G) (hh : H.Sound P) {W U : HMat ℕ}
include j hh

lemma gram_left_tens (hg : G.Act) (hu : U ∈ G.dom)
    (ht : (F.tensR (G.obj U)).Sound P) (hw : W.On F.supp) :
    (H.gram Y ν (W+U)).onSet F.supp = (F.tensR (G.obj U)).gram Y ν W := by
  have n := ht.nonempty.mono (j.subset_slice_left ht.toWidths hu)
  rw [← h.gram_slice hh j.supp_left n hw]
  exact h.gram_iso (hh.slice j.supp_left n) ht rfl
    ((j.slice_left hg hu).isoOn.iso Set.inter_subset_right) W

lemma gram_right_tens (hf : F.Act) (hw : W ∈ F.dom)
    (ht : (G.tensL (F.obj W)).Sound P) (hu : U.On G.supp) :
    (H.gram Y ν (W+U)).onSet G.supp = (G.tensL (F.obj W)).gram Y ν U := by
  have n := ht.nonempty.mono (j.subset_slice_right ht.toWidths hw)
  rw [add_comm, ← h.gram_slice hh j.supp_right n hu]
  exact h.gram_iso (hh.slice j.supp_right n) ht rfl
    ((j.slice_right hf hw).isoOn.iso Set.inter_subset_right) U

lemma gram_left (hf : F.Sound P) (hg : G.Act) (hw : W.On F.supp) (hu : U ∈ G.dom)
    (x : Pen.Scaler P ν (G.obj U) r) :
    (H.gram Y ν (W+U)).onSet F.supp = r • F.gram Y ν W := by
  rw [h.gram_left_tens j hh hg hu (x.sound_tensR h.kClosed hf) hw, h.gram_tensR hf x]

lemma gram_right (hf : F.Act) (hg : G.Sound P) (hw : W ∈ F.dom) (hu : U.On G.supp)
    (x : Pen.Scaler P ν (F.obj W) r) :
    (H.gram Y ν (W+U)).onSet G.supp = r • G.gram Y ν U := by
  rw [h.gram_right_tens j hh hf hw (x.sound_tensL h.kClosed hg) hu, h.gram_tensL hg x]

end Tests.Tuned
end OAI.NumberTheory.BSD.RADCOM
