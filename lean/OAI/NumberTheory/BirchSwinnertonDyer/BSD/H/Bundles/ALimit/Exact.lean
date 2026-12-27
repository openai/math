module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Receipt
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum.BinSum

/-!
# Arithmetic category limit: passing short exact sequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open SharedCat P2.H
open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open Filter Topology

universe v
variable {I : Type v} {A : I → Arith.{v}} {u : Ultrafilter I}

/-! The "conversely" direction of the attainment argument in H.
For an input sequence, test the inequality comparing an arbitrary cut to
the cut of the first piece (H uses supermodularity then computes in
subbundle and quotient; same inequality here by additivity then saturating).
It passes to relaxation using endpoint and general convergence; this gives
recovery for that first cut, so first image in the limit remains saturated.
Last step degree comparison as in H. -/

lemma imker {C : Type*} [Category* C] [Abelian C]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    ExactPair f g ↔ imageSubobject f = kernelSubobject g := by
  refine ⟨fun h => h.sc.exact_iff_image_eq_kernel.mp h.exact, fun h => ?_⟩
  refine ⟨Subobject.image_le_kernel_iff.mp h.le, ?_⟩
  exact (ShortComplex.exact_iff_image_eq_kernel _).mpr h

section Test

variable {B : Arith} {X Y Z : B.C} {f : X ⟶ Y} {g : Y ⟶ Z}

private def Test (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∀ P : Cut Y, Rational P → cutDeg P ≤ cutDeg (pullCut f P) + cutDeg (pushCut g P)

private lemma test_of_isSES (h : IsSES f g) : Test f g := by
  have := h.mono
  intro P hP
  calc
    cutDeg P = subdeg ((sat P).pull f) + subdeg ((sat P).push g) := by
      rw [subdeg_push g, ← subdeg_push_mono f, Subobject.push_pull,
        imker.mp h.toExactPair, inf_comm, add_sub_cancel, subdeg_sat]
    _ ≤ _ := by
      have h' := add_le_add (subdeg_le_cutDeg ((sat P).pull f))
        (subdeg_le_cutDeg ((sat P).push g))
      rwa [liftCut_pull, liftCut_push, hP.liftCut_sat] at h'

private lemma isSES_of_test [Bundle X] [Bundle Z] (t : Test f g)
    (h : IsSES (B.η.map f) (B.η.map g)) (d : deg Y = deg X + deg Z) :
    IsSES f g := by
  have hf := (mono_generic_iff f).mp h.mono
  have w : f ≫ g = 0 := generic_map_injective (by rw [Functor.map_comp, h.zero, Functor.map_zero])
  have hd : subdeg (imageSubobject f) = deg X := by rw [imageSubobject_mono, subdeg_mk]
  have e : liftCut (imageSubobject f) = liftCut (kernelSubobject g) := by
    rw [liftCut_image, liftCut_kernel, imker.mp h.toExactPair]
  have p : pullCut f (liftCut (kernelSubobject g)) = ⊤ := by
    rw [← e, liftCut_image, pullCut, ← Subobject.push_top, Subobject.pull_push, sup_top_eq]
  have q : pushCut g (liftCut (kernelSubobject g)) = ⊥ := by
    rw [liftCut_kernel, pushCut, ← Subobject.pull_bot, Subobject.push_pull, inf_bot_eq]
  have he : imageSubobject f = kernelSubobject g := by
    refine eq_of_subdeg_le (Subobject.image_le_kernel_iff.mpr w) e
      ((subdeg_le_cutDeg _).trans ((t _ (rational_liftCut _)).trans ?_))
    rw [p,q,cutDeg_top,cutDeg_bot,hd,add_zero]
  refine ⟨imker.mpr he, hf, Subobject.image_eq_top_iff.mp (eq_of_subdeg_le le_top ?_ ?_)⟩
  · rw [liftCut_image, liftCut_top]
    exact Subobject.image_eq_top_iff.mpr h.epi
  · rw [subdeg_image, ← subdeg_kernelSubobject, ← he, hd, d, subdeg_top, add_sub_cancel_left]

end Test

namespace Receipt

variable [CountablyIncomplete u] [∀ i, FrameCompat (A i)] (r : Receipt A u)
  {X Y Z : Fam A u}

private lemma below_deg (X : Fam A u) (P : ∀ i, Cut (X.rep i))
    (h : ∀ᶠ i in u, Rational (P i)) :
    Relaxed.Below u (fun i => cutDeg (P i)) (cutDeg (r.cut X P)) :=
  .of_le fun _ ha => WithBot.coe_le_coe.mpr (r.le_cut X P tendsto_const_nhds (h.and ha)).2

private lemma test_map (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ᶠ i in u, Test (f.rep i) (g.rep i)) :
    Test (r.F.map f) (r.F.map g) := by
  intro Q hQ
  obtain ⟨P,rfl,hP,t⟩ := r.recover Y Q hQ
  rw [← cut_pullCut, ← cut_pushCut, ← WithBot.coe_le_coe, WithBot.coe_add]
  exact ((r.below_deg X _ (hP.mono fun _ hi => hi.pull _)).add
    (r.below_deg Z _ (hP.mono fun _ hi => hi.push _))).le t
      ((h.and hP).mono fun _ hi => hi.1 _ hi.2)

lemma isSES_map (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ᶠ i in u, IsSES (f.rep i) (g.rep i)) :
    IsSES (r.F.map f) (r.F.map g) := by
  refine isSES_of_test (r.test_map _ _ (h.mono fun _ => test_of_isSES)) ?_ ?_
  · have h' := h.mono fun i hi => hi.map (A i).η
    rw [generic_map, generic_map]
    refine ⟨imker.mpr ?_, (U A u).mono_arrow _ _ (h'.mono fun _ hi => hi.mono),
      (U A u).epi_arrow _ _ (h'.mono fun _ hi => hi.epi)⟩
    erw [← Ultra.cut_image, ← Ultra.cut_kernel]
    exact (U A u).cut_congr _ (h'.mono fun _ hi => imker.mp hi.toExactPair)
  · refine tendsto_nhds_unique ?_ ((r.tendsto_deg X).add (r.tendsto_deg Z))
    exact (r.tendsto_deg Y).congr' (h.mono fun _ hi => deg_shortExact hi.shortExact)

end Receipt

/-! ## Meet and join of lifted subbundles -/

section Diamond
variable {B : Arith} {X Y Z W T : B.C}
open Subobject

private lemma cmp {f : X ⟶ T} {g : Y ⟶ T} (p : X ⟶ Y) (h : p ≫ g = f) :
    imageSubobject f ≤ imageSubobject g := by
  rw [← h, image_comp, ← push_top g]
  exact push_mono g le_top

private lemma size_img (f : X ⟶ Y) [Mono f] :
    B.weight.size (imageSubobject f) = B.weight X := by
  rw [Len.size_imageSubobject, Len.rk_of_mono]

private lemma eq_weight {P Q : Subobject T} (h : P ≤ Q) :
    P = Q ↔ B.weight.size P = B.weight.size Q :=
  ⟨congrArg _, fun e => B.weight.eq_of_le_of_size_le B.weight_faithful h
    e.ge Contravariant.AddLECancellable⟩

private lemma exact_weight (f : X ⟶ Y) (g : Y ⟶ Z)
    [Mono f] [Epi g] (w : f ≫ g = 0) :
    ExactPair f g ↔ B.weight X + B.weight Z = B.weight Y := by
  rw [imker, eq_weight (image_le_kernel_iff.mpr w), size_img,
    ← B.weight.size_kernel_add_rk g, Len.rk_of_epi, add_left_inj]

private lemma diamond (s : BinSum X Y)
    (x : X ⟶ T) (y : Y ⟶ T) (w : W ⟶ T) (z : Z ⟶ T)
    [Mono x] [Mono y] [Mono w] [Mono z]
    (a : W ⟶ X) (b : W ⟶ Y) (c : X ⟶ Z) (d : Y ⟶ Z)
    (ha : a ≫ x = w) (hb : b ≫ y = w) (hc : c ≫ z = x) (hd : d ≫ z = y) :
    IsSES (s.lift a (-b)) (s.desc c d) ↔
      imageSubobject w = imageSubobject x ⊓ imageSubobject y ∧
      imageSubobject z = imageSubobject x ⊔ imageSubobject y := by
  have : Mono (s.lift a (-b) ≫ s.fst ≫ x) := by
    rw [s.lift_fst_assoc, ha]
    infer_instance
  have := mono_of_mono (s.lift a (-b)) (s.fst ≫ x)
  have hz : s.lift a (-b) ≫ s.desc c d = 0 := by
    rw [s.lift_desc, ← cancel_mono z]
    simp [ha,hb,hc,hd]
  have e : imageSubobject z = imageSubobject x ⊔ imageSubobject y ↔ Epi (s.desc c d) := by
    rw [← image_eq_top_iff, ← (push_injective z).eq_iff, push_top, eq_comm,
      ← image_comp, ← push_top (s.desc c d ≫ z), ← s.subobj_top, BinSum.subobj,
      push_sup, ← push_comp, ← push_comp, s.inl_desc_assoc, s.inr_desc_assoc, hc,hd,
      push_top,push_top]
  have h : IsSES (s.lift a (-b)) (s.desc c d) ↔
      ExactPair (s.lift a (-b)) (s.desc c d) ∧ Epi (s.desc c d) :=
    ⟨fun h => ⟨h.toExactPair,h.epi⟩, fun h => ⟨h.1,inferInstance,h.2⟩⟩
  rw [h,e]
  apply and_congr_left
  intro he
  have hs : B.weight s.pt = B.weight X + B.weight Y :=
    (B.weight.len_iso (s.iso (BinSum.std ..))).trans (B.weight.len_biprod ..)
  have hm := B.weight.size_inf_add_size_sup (imageSubobject x) (imageSubobject y)
  rw [← e.mpr he, size_img, size_img, size_img] at hm
  rw [exact_weight _ _ hz, hs, ← hm, add_left_inj,
    eq_weight (le_inf (cmp a ha) (cmp b hb)), size_img]

end Diamond

namespace Receipt

variable [CountablyIncomplete u] [∀ i, FrameCompat (A i)] (r : Receipt A u)

/-- Realization of a family of integral subobjects, via a family of monomorphisms. -/
def Realizes (X : Fam A u) (S : ∀ i, Subobject (X.rep i)) (s : Subobject (r.F.obj X)) :
    Prop :=
  ∃ (Y : Fam A u) (f : Y ⟶ X),
    (∀ᶠ i in u, Mono (f.rep i) ∧ imageSubobject (f.rep i) = S i) ∧
    imageSubobject (r.F.map f) = s

variable {r} {X Y Z : Fam A u}
variable {S T : ∀ i, Subobject (X.rep i)} {s t : Subobject (r.F.obj X)}

omit [CountablyIncomplete u] [∀ i, FrameCompat (A i)] in
private lemma factor {f : Y ⟶ X} {g : Z ⟶ X}
    (hf : ∀ᶠ i in u, Mono (f.rep i) ∧ imageSubobject (f.rep i) = S i)
    (hg : ∀ᶠ i in u, Mono (g.rep i) ∧ imageSubobject (g.rep i) = T i)
    (h : ∀ᶠ i in u, S i ≤ T i) :
    ∃ k : Y ⟶ Z, ∀ᶠ i in u, k.rep i ≫ g.rep i = f.rep i := by
  classical
  let P (i) := ∃ k, k ≫ g.rep i = f.rep i
  have hp : ∀ᶠ i in u, P i := by
    filter_upwards [hf,hg,h] with i ⟨_,h₁⟩ ⟨_,h₂⟩ hi
    rw [← h₁, ← h₂, imageSubobject_mono, imageSubobject_mono] at hi
    exact ⟨_, Subobject.ofMkLEMk_comp hi⟩
  refine ⟨⟨fun i => if h : P i then h.choose else 0⟩, ?_⟩
  filter_upwards [hp] with i hi
  simpa only [_root_.dite_eq_left hi] using hi.choose_spec

private lemma square {f : Y ⟶ X} {g : Z ⟶ X} {k : Y ⟶ Z}
    (h : ∀ᶠ i in u, k.rep i ≫ g.rep i = f.rep i) :
    r.F.map k ≫ r.F.map g = r.F.map f := by
  rw [← r.F.map_comp]
  exact r.map_congr h

lemma Realizes.le (hs : r.Realizes X S s) (ht : r.Realizes X T t)
    (h : ∀ᶠ i in u, S i ≤ T i) :
    s ≤ t := by
  obtain ⟨Y,f,hf,rfl⟩ := hs
  obtain ⟨Z,g,hg,rfl⟩ := ht
  obtain ⟨k,hk⟩ := factor hf hg h
  exact cmp _ (square hk)

lemma Realizes.eq (hs : r.Realizes X S s) (ht : r.Realizes X T t)
    (h : ∀ᶠ i in u, S i = T i) :
    s = t :=
  (hs.le ht (h.mono fun _ => Eq.le)).antisymm (ht.le hs (h.mono fun _ => Eq.ge))

lemma realizes_top (r : Receipt A u) (X : Fam A u) : r.Realizes X (fun _ => ⊤) ⊤ := by
  refine ⟨X, 𝟙 X, .of_forall fun i => ?_, ?_⟩
  · change Mono (𝟙 (X.rep i)) ∧ imageSubobject (𝟙 (X.rep i)) = ⊤
    exact ⟨inferInstance, Subobject.image_eq_top_iff.mpr inferInstance⟩
  · rw [Subobject.image_eq_top_iff, r.F.map_id]
    infer_instance

lemma Realizes.tendsto_deg (hs : r.Realizes X S s) :
    Tendsto (fun i => deg (S i : (A i).C)) u (𝓝 (deg (s : r.arith.C))) := by
  obtain ⟨Y,f,hf,rfl⟩ := hs
  have := r.mono_map f (hf.mono fun _ hi => hi.1)
  rw [imageSubobject_mono]
  change Tendsto _ _ (𝓝 (subdeg _))
  rw [subdeg_mk]
  refine (r.tendsto_deg Y).congr' ?_
  filter_upwards [hf] with i ⟨_,hi⟩
  rw [← hi, imageSubobject_mono]
  exact (subdeg_mk _).symm

lemma inf_sup {P Q : ∀ i, Subobject (X.rep i)} {p q : Subobject (r.F.obj X)}
    (hs : r.Realizes X S s) (ht : r.Realizes X T t)
    (hp : r.Realizes X P p) (hq : r.Realizes X Q q)
    (hi : ∀ᶠ i in u, P i = S i ⊓ T i) (hu : ∀ᶠ i in u, Q i = S i ⊔ T i) :
    p = s ⊓ t ∧ q = s ⊔ t := by
  obtain ⟨Y,f,hf,rfl⟩ := hs
  obtain ⟨Z,g,hg,rfl⟩ := ht
  obtain ⟨W,w,hw,rfl⟩ := hp
  obtain ⟨V,v,hv,rfl⟩ := hq
  obtain ⟨a,ha⟩ := factor hw hf (hi.mono fun _ h => h.le.trans inf_le_left)
  obtain ⟨b,hb⟩ := factor hw hg (hi.mono fun _ h => h.le.trans inf_le_right)
  obtain ⟨c,hc⟩ := factor hf hv (hu.mono fun _ h => le_sup_left.trans h.ge)
  obtain ⟨d,hd⟩ := factor hg hv (hu.mono fun _ h => le_sup_right.trans h.ge)
  have := r.mono_map f (hf.mono fun _ h => h.1)
  have := r.mono_map g (hg.mono fun _ h => h.1)
  have := r.mono_map w (hw.mono fun _ h => h.1)
  have := r.mono_map v (hv.mono fun _ h => h.1)
  let e := BinSum.std Y Z
  refine (diamond (e.image r.F) _ _ _ _ _ _ _ _
    (square ha) (square hb) (square hc) (square hd)).mp ?_
  rw [← r.F.map_neg, ← e.image_lift, ← e.image_desc]
  apply isSES_map
  filter_upwards [hf,hg,hw,hv,ha,hb,hc,hd,hi,hu] with i ⟨_,i₁⟩ ⟨_,i₂⟩ ⟨_,i₃⟩ ⟨_,i₄⟩
    ha hb hc hd hi hu
  exact (diamond (e.image (Fam.ev A u i)) _ _ _ _ _ _ _ _ ha hb hc hd).mpr
    (by rw [i₁,i₂,i₃,i₄,hi,hu]; exact ⟨rfl,rfl⟩)

/-- Realizability of an integral subbundle persists upon enlargement when
already generically everything. -/
lemma Realizes.exists_ge (hs : r.Realizes X S s)
    (hfull : ∀ᶠ i in u, liftCut (S i) = ⊤) (ht : ∀ᶠ i in u, S i ≤ T i) :
    ∃ t, r.Realizes X T t := by
  obtain ⟨Y,f,hf,-⟩ := hs
  let W : Fam A u := {
    rep := fun i => T i
    bundle := fun i => by infer_instance
    bound := by
      obtain ⟨m,h⟩ := X.bound
      exact ⟨m, h.mono fun i hi => (mass_le_of_mono (T i).arrow).trans hi⟩
    h0 := X.h0.of_le (fun _ => .of_forall fun _ => H0_sub_le ..)
    h1 := by
      refine Y.h1.of_le (fun a => ?_)
      filter_upwards [hf,hfull,ht] with i ⟨_,he⟩ hs hi
      have hmk : Subobject.mk (f.rep i) ≤ Subobject.mk (T i).arrow := by
        rw [← imageSubobject_mono (f.rep i), he, Subobject.mk_arrow]
        exact hi
      let k := Subobject.ofMkLEMk _ _ hmk
      let G := (A i).η
      have hk : Epi (G.map k) := by
        have htop : imageSubobject (G.map (f.rep i)) = ⊤ := by
          rw [← liftCut_image, he, hs]
        rw [← Subobject.ofMkLEMk_comp hmk, G.map_comp, Subobject.image_comp] at htop
        rw [← Subobject.image_eq_top_iff]
        exact (Subobject.push_injective (G.map (T i).arrow))
          (le_antisymm (Subobject.push_mono _ le_top) (le_top.trans_eq htop.symm))
      exact H1_le_of_genEpi k a }
  let g : W ⟶ X := ⟨fun i => (T i).arrow⟩
  refine ⟨_,W,g,.of_forall fun i => ?_,rfl⟩
  change Mono (T i).arrow ∧ imageSubobject (T i).arrow = T i
  rw [imageSubobject_mono, Subobject.mk_arrow]
  exact ⟨inferInstance, rfl⟩

lemma Realizes.inf_sup_of_lower {D : ∀ i, Subobject (X.rep i)}
    {d : Subobject (r.F.obj X)}
    (hd : r.Realizes X D d) (hfull : ∀ᶠ i in u, liftCut (D i) = ⊤)
    (hs : r.Realizes X S s) (ht : r.Realizes X T t)
    (hds : ∀ᶠ i in u, D i ≤ S i) (hdt : ∀ᶠ i in u, D i ≤ T i) :
    r.Realizes X (fun i => S i ⊓ T i) (s ⊓ t) ∧
    r.Realizes X (fun i => S i ⊔ T i) (s ⊔ t) := by
  obtain ⟨p,hp⟩ := hd.exists_ge (T := fun i => S i ⊓ T i) hfull
    ((hds.and hdt).mono fun _ h => le_inf h.1 h.2)
  obtain ⟨q,hq⟩ := hd.exists_ge (T := fun i => S i ⊔ T i) hfull
    (hds.mono fun _ h => h.trans le_sup_left)
  obtain ⟨rfl,rfl⟩ := inf_sup hs ht hp hq (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)
  exact ⟨hp,hq⟩

lemma Realizes.congr (hs : r.Realizes X S s) (h : ∀ᶠ i in u, S i = T i) :
    r.Realizes X T s := by
  obtain ⟨Y,f,hf,he⟩ := hs
  exact ⟨Y,f,(hf.and h).mono fun _ hi => ⟨hi.1.1, hi.1.2.trans hi.2⟩, he⟩

end Receipt
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit
