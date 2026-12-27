module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Booth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.ReaderTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeightWeight

/-!
# Detection and size

Unary effective words have sections detected by a sufficiently long
reading. Their length follows from concentration and sensory Euler.
Also prove exactness down a tail and a lattice meet law. Finally the
sections are represented at sufficient width, enabling exact capture
through reduction.

The main lemmas here are used through `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Sheet`.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P3.Odd Log SharedCat

namespace Sense

variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p Unit)
variable (w : Wrd Unit) {D : Pole}

@[simp] lemma path_width :
    (STw.path p D).twist.width () = D.width := by simp [STw.path_apply]

@[simp] lemma path_leg : (STw.path p D).leg = 0 := rfl

lemma conc_path (hw : -(w.margin Letter.lo ()) ≤ D.width) :
    Concentrated (S.X w) (STw.path p D) := by
  rw [concentrated_iff]
  simpa using (S.flex w).upper (D := STw.path p D) (U := {()}) (by simpa)

lemma zero_path (hw : D.width ≤ -(w.margin Letter.hi ())) :
    IsZero ((Γ (S.X w)).obj (STw.path p D)) := by
  rw [Γ_zero_iff]
  simpa using (S.flex w).lower (D := STw.path p D) (U := {()}) (by simp; linarith)

lemma len_screen
    (c : Concentrated (S.X w) (STw.path p D)) :
    elen (S.screen (S.X w) D) =
    ENNReal.ofReal (S.n * Real.log p.val *
      (Fintype.card w.ι / R.b * (D.width + w.margin (Letter.mean p) ()))) := by
  have hu := Realization.eyeUnit_pos p S.n
  have l := (S.len_sections_of_concentrated w c).trans
    ((S.eye_quoted_ite w).rr_nil SimpleGraph.IsAcyclic.of_subsingleton)
  have h := S.len_sections_finite w (STw.path p D)
  rw [← ENNReal.mul_div_cancel (b := elen _) (ENNReal.ofReal_pos.mpr hu).ne' ENNReal.ofReal_ne_top]
  rw [screen,← S.len_eq, ← ENNReal.ofReal_toReal h,l, ← ENNReal.ofReal_mul hu.le]
  congr 1
  split_ifs with n
  · simp [n]
  · simp [Realization.eyeUnit_log p n,Real.log_pow,Matrix.det_unique, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]
    ring

variable {s t : ℝ}


lemma ap_sub : STw.path p D - (APcut p s t).val =
    STw.path p (D - (AP s t).depth) := (map_sub ..).symm

lemma ap_width : (D - (AP s t).depth).width = D.width - (t-s)⁺ := by
  simp [AP,Pane.band_depth]

lemma mono_roll (hd : D.Loads s)
    (hw : D.width + w.margin Letter.hi () ≤ (t-s)⁺) :
    Mono (S.roll w D s t) := by
  have : Mono ((Γmap (QSlot.π (S.X w) [APcut p s t])).app (STw.path p D)) := by
    apply (S.reg w _).mono_sections
    rw [ap_sub]
    exact S.zero_path w (by rw [ap_width]; linarith)
  have := S.isIso_reader_impl w (hd.files (p := p) t)
  rw [roll,slide,screenπ]
  infer_instance

lemma epi_roll (hd : D.Loads s)
    (hw : (t-s)⁺ ≤ D.width + w.margin Letter.lo ()) :
    Epi (S.roll w D s t) := by
  have : Epi ((Γmap (QSlot.π (S.X w) [APcut p s t])).app (STw.path p D)) := by
    exact ((S.reg w _).ses_sections (by
      rw [ap_sub]
      exact S.conc_path w (by rw [ap_width]; linarith))).epi
  have := S.isIso_reader_impl w (hd.files (p := p) t)
  rw [roll,slide,screenπ]
  infer_instance

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Backdrop.loads (b : Backdrop) (s : ℝ) : (b.atDepth s).Loads s := by
  intro x
  simp [Backdrop.atDepth,Backdrop.pole]
  rw [PlaceOver.lab,Pole.uniform_inl,x.property,b.finite]

lemma eye_size (m : BSD.Shape) :
    elen (S.eyeL m s t) =
      ENNReal.ofReal (S.n * Real.log p.val * (Fintype.card m / R.b * (t-s)⁺)) := by
  let b := (0:Backdrop).bump ((t-s)⁺ + s)
  have hw : (b.atDepth s).width = (t-s)⁺ := by
    simp [b,Backdrop.mass,Backdrop.bump,Backdrop.pin_pole]
    change (Pole.uniform 0).width + _ - _ = _
    simp
  let f := S.roll (.base m) (b.atDepth s) s t
  have : Mono f := S.mono_roll _ (b.loads s) (by simp [hw])
  have : Epi f := S.epi_roll _ (b.loads s) (by simp [hw])
  have : IsIso f := isIso_of_mono_of_epi _
  have c := S.conc_path (.base m) (D := b.atDepth s) (by simp [hw])
  erw [← elen_iso (asIso f), S.len_screen (.base m) c]
  simp [hw]
  rfl

abbrev singleW (P : Primary) (a : ℝ) : Wrd Unit :=
  Wrd.ins (.plus P) () (Real.log a)

abbrev post (P : Primary) (b : Backdrop) (a s t : ℝ) :
    S.screen (S.X (singleW P a)) (b.atDepth s) ⟶ S.eyeL P.obj.ι s t :=
  S.roll (singleW P a) (b.atDepth s) s t

variable (P : Primary) {a : ℝ}

lemma conc_single (ha : 0 < a) (hw : 0 ≤ D.width) :
    Concentrated (S.X (singleW P a)) (STw.path p D) := by
  apply S.conc_path
  simp [singleW,Real.exp_log ha]
  exact (neg_nonpos.mpr (mul_nonneg (by exact_mod_cast P.lo_nonneg) ha.le)).trans hw

variable {b : Backdrop}

lemma conc_depth (ha : 0 < a) (hs : s ≤ b.mass) :
    Concentrated (S.X (singleW P a)) (STw.path p (b.atDepth s)) :=
  S.conc_single P ha (by simpa)

lemma mono_post (lo : P.obj.DRWeights 0 1) (ha : 0 < a) (hw : b.mass + a ≤ t) :
    Mono (S.post P b a s t) := by
  apply S.mono_roll _ (b.loads s)
  simp [singleW,Real.exp_log ha]
  have hi := P.hi_le_height
  rw [P.height_eq_one.mpr lo, Nat.cast_one] at hi
  have : (P.hi:ℝ)*a ≤ a :=
    mul_le_of_le_one_left ha.le (by exact_mod_cast hi)
  linarith [le_posPart (t-s)]

lemma mono_post_zero (ha : 0 < a) (zero : P.obj.DRWeights 0 0) (hw : b.mass ≤ t) :
    Mono (S.post P b a s t) := by
  apply S.mono_roll _ (b.loads s)
  simp [singleW,Real.exp_log ha,(P.zero_of_pure p zero).2.1]
  linarith [le_posPart (t-s)]

lemma post_size (lo : P.obj.DRWeights 0 1) (ha : 0 < a) (hs : s ≤ b.mass) (ht : b.mass + a ≤ t) :
    esize (imageSubobject (S.post P b a s t)) =
      ENNReal.ofReal (S.n * Real.log p.val *
        (Fintype.card P.obj.ι / R.b * (b.mass - s + a * P.mean p))) := by
  have := S.mono_post (s := s) P lo ha ht
  rw [esize_imageSubobject,erk_of_mono, S.len_screen _ (S.conc_depth P ha hs)]
  simp [singleW,Real.exp_log ha,mul_comm a]
  rfl

@[reassoc]
lemma post_shorten {u : ℝ} (l : t ≤ u) :
    S.post P b a s u ≫ S.beam _ ((AP s u).move (AP s t) _) = S.post P b a s t :=
  S.roll_shrink (singleW P a) (b.loads s) l

lemma post_red (ha : 0 < a) (hs : s ≤ b.mass) {m : ℕ} (h : m ≤ S.n) :
    (imageSubobject (S.post P b a s t)).push ((S.eyeRed h).app _) =
      imageSubobject ((S.withN m).post P b a s t) :=
  S.imprint_red (singleW P a) h ((b.loads s).files _) ((S.isPMat _).repr (S.conc_depth P ha hs))

end Sense
end BSD.P4

namespace BSD.P2.Realization
open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P3 P3.Odd P4

variable (R : Realization) [R.World]
    (x : ℝ) (P : Primary) {b c : Backdrop} {a s t : ℝ}
    (p : Nat.Primes) (n : ℕ)

abbrev write (b : Backdrop) (a s t : ℝ) :
    (R.booth x p n).screen ((R.booth x p n).X (Sense.singleW P a)) (b.atDepth s) ⟶
    (R.eye p n).obj (R.archL x P.obj.ι s t) :=
  (R.booth x p n).post P b a s t

lemma sheet_post :
    R.sheet x P b a s t p n =
      imageSubobject (R.write x P p n b a s t) :=
  R.plate_booth x _ _ _ _ _ _

lemma eye_archL_core (m : BSD.Shape) :
    elen ((R.eye p n).obj (R.archL x m s t)) =
      ENNReal.ofReal (n * Real.log p.val * (Fintype.card m / R.b * (t-s)⁺)) :=
  (R.booth x p n).eye_size m

lemma eye_crop_move (m : BSD.Shape) {s' t' : ℝ} (k : s' ≤ s) :
    (R.eye p n).map (R.cropL x m s t s' t') =
      (R.booth x p n).beam m ((AP s t).move (AP s' t') _) := by
  rw [cropL,Pane.crop_move _ (R.binary_sWire _) k]
  rfl

@[reassoc]
lemma write_crop {u : ℝ} (h : t ≤ u) :
    R.write x P p n b a s u ≫ (R.eye p n).map (R.cropL x _ s u s t) =
      R.write x P p n b a s t := by
  rw [R.eye_crop_move x p n _ le_rfl]
  exact (R.booth x p n).post_shorten (a := a) (b := b) (s := s) P h

lemma sheet_shorten_core {u : ℝ} (h : t ≤ u) :
    (R.sheet x P b a s u p n).push ((R.eye p n).map (R.cropL x _ s u s t)) =
    R.sheet x P b a s t p n := by
  rw [R.sheet_post, R.sheet_post, ← Subobject.image_comp]
  rw [R.write_crop x P p n h]

lemma sheet_detect_of {u : ℝ} (h : t ≤ u) (m : Mono (R.write x P p n b a s t)) :
    Mono ((R.sheet x P b a s u p n).arrow ≫ (R.eye p n).map (R.cropL x _ s u s t)) := by
  rw [← R.write_crop _ _ _ _ h] at m
  have := @mono_of_mono _ _ _ _ _ _ _ m
  rw [R.sheet_post,imageSubobject_mono,← Subobject.underlyingIso_hom_comp_eq_mk,Category.assoc]
  infer_instance

lemma sheet_detect_core (lo : P.obj.DRWeights 0 1) (ha : 0 < a) {u : ℝ}
    (h : b.mass + a ≤ t) (htu : t ≤ u) :
    Mono ((R.sheet x P b a s u p n).arrow ≫ (R.eye p n).map (R.cropL x _ s u s t)) :=
  R.sheet_detect_of x P p n htu ((R.booth x p n).mono_post P lo ha h)

lemma sheet_detect_zero_core (ha : 0 < a)
    (hw : P.obj.DRWeights 0 0) (h : b.mass ≤ t) :
    Mono ((R.sheet x P b a s t p n).arrow ≫ (R.eye p n).map (R.cropL x _ s t s b.mass)) :=
  R.sheet_detect_of x P p n h ((R.booth x p n).mono_post_zero P ha hw le_rfl)

lemma sheet_size_core (lo : P.obj.DRWeights 0 1) (ha : 0 < a) (hs : s ≤ b.mass) (ht : b.mass + a ≤ t) :
    esize (R.sheet x P b a s t p n) =
      ENNReal.ofReal (n * Real.log p.val *
        (Fintype.card P.obj.ι / R.b * (b.mass - s + a * P.mean p))) := by
  rw [R.sheet_post]
  exact (R.booth x p n).post_size P lo ha hs ht

lemma sheet_red_core (ha : 0 < a) (hs : s ≤ b.mass) {m : ℕ} (h : m ≤ n) :
    (R.sheet x P b a s t p n).push
      ((R.eval.map (CoeffMod.cast (pow_dvd_pow p.val h))).app _) =
    R.sheet x P b a s t p m := by
  rw [R.sheet_post, R.sheet_post]
  exact (R.booth x p n).post_red P ha hs h

end BSD.P2.Realization

namespace BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat

lemma P3.Odd.pull_image_eq {C : Type*} [Category* C] [Abelian C] {A B X Y Z : C}
    {a : A ⟶ X} {b : B ⟶ Y} (f : X ⟶ Y) {i : A ⟶ B} {g : Y ⟶ Z}
    (ex : ExactPair i (b ≫ g)) (k : f ≫ g = 0) (sq : i ≫ b = a ≫ f)
    (mono : Mono f) :
    (imageSubobject b).pull f = imageSubobject a := by
  apply Subobject.push_injective f
  rw [Subobject.push_pull, ← Subobject.image_comp, ← sq]
  have e : imageSubobject i = kernelSubobject (b ≫ g) :=
    ex.sc.exact_iff_image_eq_kernel.mp ex.exact
  apply le_antisymm
  · rw [Subobject.image_comp,e,Subobject.kernel_comp, Subobject.push_pull, inf_comm]
    exact inf_le_inf_left _ (Subobject.image_le_kernel_iff.mpr k)
  · exact le_inf (by rw [sq,Subobject.image_comp]; exact Subobject.push_le_image ..)
      (by rw [Subobject.image_comp]; exact Subobject.push_le_image ..)

lemma P3.Odd.image_bridge {C : Type*} [Category* C] [Abelian C] {A B X Y : C}
    {a : A ⟶ X} {b : B ⟶ Y} {f : X ⟶ Y} {i : A ⟶ B}
    (sq : i ≫ b = a ≫ f) :
    (imageSubobject a).push f ≤ imageSubobject b := by
  rw [← Subobject.image_comp, ← sq, Subobject.image_comp]
  exact Subobject.push_le_image ..

namespace P4.Sense
open P2 P3 P3.Odd

private lemma exact_file_aux {R : Realization} [R.World] {p : Nat.Primes}
    (S : Sense R p Unit) (w : Wrd Unit)
    {D : Pole} {s t : ℝ} {z : Cut (STw p Unit)}
    (h : STw.Files p (AP s t) D z)
    {e} (k : e ≤ STw.path p D) (he : e = STw.path p D - z.val) :
    ExactPair (S.apply.map ((Γ (S.X w)).go k)) (S.slide w s t D z) := by
  subst e
  rw [slide]
  have := S.isIso_reader_impl w h
  rw [exactPair_comp_mono_iff]
  exact ((S.reg w _).exact_sections _).map S.apply

lemma exact_roll {R : Realization} [R.World] {p : Nat.Primes}
    (S : Sense R p Unit) (w : Wrd Unit)
    {D D' : Pole} {s t : ℝ} (hd : D.Loads s) (k : D' ≤ D)
    (he : D' = D - (AP s t).depth) :
    ExactPair (S.screenGo _ k) (S.roll w D s t) :=
  S.exact_file_aux w (hd.files t) _ (by rw [ap_sub,he])

end P4.Sense

namespace P3.Odd.Backdrop
open P2 P4

lemma atDepth_le {b c : Backdrop} (s : ℝ) (h : b.vals ≤ c.vals) :
    b.atDepth s ≤ c.atDepth s :=
  sub_le_sub_right (Pole.uniform_le.mpr h) _

lemma antitone_atDepth (b : Backdrop) : Antitone b.atDepth := by
  intro s t h
  exact sub_le_sub_left (smul_le_smul_of_nonneg_right h (Pole.atBase_nonneg _)) _

lemma atDepth_sub (b : Backdrop) {s t : ℝ} (h : s ≤ t) :
    b.atDepth t = b.atDepth s - (AP s t).depth := by
  rw [AP,Pane.band_depth,posPart_eq_self.mpr (sub_nonneg.mpr h),sub_smul]
  unfold atDepth; abel

end P3.Odd.Backdrop

namespace P2.Realization
open Log P3 P3.Odd P4

variable (R : Realization) [R.World]
    (x : ℝ) (P : Primary) {b c : Backdrop} {a s t : ℝ}
    (p : Nat.Primes) (n : ℕ)

abbrev up {r : ℝ} (l : b.atDepth s ≤ c.atDepth r) (a : ℝ) :=
  (R.booth x p n).screenGo ((R.booth x p n).X (Sense.singleW P a)) l

lemma write_go {r : ℝ} (hr : r ≤ s) (l : b.atDepth s ≤ c.atDepth r) :
    R.up x P p n l a ≫ R.write x P p n c a r t =
    R.write x P p n b a s t ≫ (R.eye p n).map (R.cropL x P.obj.ι s t r t) := by
  rw [R.eye_crop_move _ _ _ _ hr]
  exact ((R.booth x p n).roll_go (w := Sense.singleW P a)
    (b.loads s) (c.loads r) l (le_refl t) hr).symm

lemma write_up (h : b.vals ≤ c.vals) :
    R.up x P p n (Backdrop.atDepth_le s h) a ≫ R.write x P p n c a s t =
    R.write x P p n b a s t := by
  rw [R.write_go _ _ _ _ le_rfl,cropL_id,(R.eye p n).map_id,Category.comp_id]

lemma sheet_mono_core (h : b.vals ≤ c.vals) :
    R.sheet x P b a s t p n ≤ R.sheet x P c a s t p n := by
  rw [R.sheet_post,R.sheet_post,← R.write_up _ _ _ _ h,Subobject.image_comp]
  exact Subobject.push_le_image ..

lemma sheet_tail_core {r : ℝ} (hr : r ≤ s) :
    (R.sheet x P b a r t p n).pull ((R.eye p n).map (R.cropL x _ s t r t)) =
    R.sheet x P b a s t p n := by
  let B := (R.archBands x P.obj.ι).map (R.eye p n)
  rcases le_total s t with h|h
  · rw [R.sheet_post,R.sheet_post]
    refine pull_image_eq _ (g := (R.eye p n).map (R.cropL x _ r t r s)) ?_ ?_
      (R.write_go _ _ _ _ hr (b.antitone_atDepth hr)) ?_
    · rw [R.write_crop _ _ _ _ h]
      exact (R.booth x p n).exact_roll (Sense.singleW P a) (b.loads _)
        (b.antitone_atDepth hr) (b.atDepth_sub hr)
    · exact B.crop_comp_zero (by ext; simp; grind)
    · exact (IsSplitMono.mk'
        ⟨_,B.crop_comp_id (Set.Ico_subset_Ico hr le_rfl)⟩).mono
  · have z : IsZero ((R.eye p n).obj (R.archL x P.obj.ι s t)) := B.isZero h
    exact (Subobject.subsingleton_of_isZero z).allEq ..

end P2.Realization

namespace P4.Sense
open P2 P3

variable {R : Realization} [R.World] {p : Nat.Primes}
    (S : Sense R p Unit) (w : Wrd Unit)

lemma cart_Γ_path {c d : Cut Pole} (h : apart c.val d.val) :
    CartSq (Γ (S.X w)) ((TMap.ofHom (STw.path p)).cut c) ((TMap.ofHom (STw.path p)).cut d) := by
  apply CartSq.map (G := P2.sections _ _)
  apply (S.isPMat w).toIsSheaf.cartSq
  have e (q : Cut Pole) : (TMap.ofHom (STw.path p)).cut q =
      LegTwist.pinCut () (⟨ordinary (RefinedPole p) q, map_nonneg _ q.2⟩) := by
    apply Subtype.ext
    exact STw.ofTT_unary ..
  rw [e,e]
  exact ((S.sliceFrame w).sliced.cr () (RefinesPole.apart_ordinary h)).nonneg

lemma pullback_screen {A B C D : Pole} (ha : B ⊓ C = A) (hd : B ⊔ C = D)
    (ab : A ≤ B) (ac : A ≤ C) (bd : B ≤ D) (cd : C ≤ D) :
    IsPullback (S.screenGo (S.X w) ab) (S.screenGo (S.X w) ac)
      (S.screenGo (S.X w) bd) (S.screenGo (S.X w) cd) := by
  let ψ := TMap.ofHom (STw.path p)
  let b : Cut Pole := ⟨_,sub_nonneg.mpr ab⟩
  let c : Cut Pole := ⟨_,sub_nonneg.mpr ac⟩
  have h : apart b.val c.val := by
    rw [Pole.apart_iff b.2 c.2]
    change (B-A) ⊓ (C-A) = 0
    rw [← inf_sub,ha, sub_self]
  have crt : CartSq (ψ.functor ⋙ Γ (S.X w) ⋙ S.apply) b c :=
    CartSq.precomp ψ ((S.cart_Γ_path w h).map S.apply)
  have eb : A + b.val = B := add_sub_cancel _ _
  have ec : A + c.val = C := add_sub_cancel _ _
  have ed : B + c.val = D := by
    change B + (C - A) = D
    have eq : (B ⊔ C) + (B ⊓ C) = B + C := by
      ext z
      exact max_add_min (B z) (C z)
    rw [← add_sub_assoc, ← eq, ha, hd, add_sub_cancel_right]
  exact crt.at' eb ec ed (homOfLE ab) (homOfLE ac) (homOfLE bd) (homOfLE cd)

end P4.Sense

namespace P3.Odd.Backdrop
open P2

lemma atDepth_inf {b c d : Backdrop} (h : b.vals ⊓ c.vals = d.vals) (s : ℝ) :
    b.atDepth s ⊓ c.atDepth s = d.atDepth s := by
  rw [atDepth,atDepth,atDepth,← inf_sub]
  congr 1
  rw [pole,pole,pole,← h]
  ext z
  cases z <;> simp

lemma atDepth_sup {b c d : Backdrop} (h : b.vals ⊔ c.vals = d.vals) (s : ℝ) :
    b.atDepth s ⊔ c.atDepth s = d.atDepth s := by
  rw [atDepth,atDepth,atDepth,← sup_sub]
  congr 1
  rw [pole,pole,pole,← h]
  ext z
  cases z <;> simp
end P3.Odd.Backdrop

namespace P3.Odd

lemma image_inter {C : Type*} [Category* C] [Abelian C]
    {X Y Z U V : C}
    {f : X ⟶ Y} {g : X ⟶ Z} {i : Y ⟶ U} {j : Z ⟶ U}
    (h : IsPullback f g i j)
    (r : U ⟶ V) [Mono r] :
    imageSubobject (i ≫ r) ⊓ imageSubobject (j ≫ r) =
    imageSubobject (f ≫ i ≫ r) := by
  have e := Subobject.push_pull_of_isPullback h.flip ⊤
  simp only [Subobject.push_top,Subobject.pull_top] at e
  rw [← Category.assoc, Subobject.image_comp,Subobject.image_comp,
    ← Subobject.push_inf,Subobject.image_comp, Subobject.image_comp,
    e,Subobject.push_pull]

end P3.Odd

namespace P2.Realization
open Log P3 P3.Odd P4

lemma sheet_meet_eq (R : Realization) [R.World]
    (x : ℝ) (P : Primary) {b c d e : Backdrop} {a s t : ℝ}
    (p : Nat.Primes) (n : ℕ)
    (lo : P.obj.DRWeights 0 1) (ha : 0 < a)
    (h : b.vals ⊓ c.vals = d.vals) (k : b.vals ⊔ c.vals = e.vals)
    (ht : e.mass + a ≤ t) :
    R.sheet x P b a s t p n ⊓ R.sheet x P c a s t p n =
    R.sheet x P d a s t p n := by
  have db : d.vals ≤ b.vals := h.ge.trans inf_le_left
  have dc : d.vals ≤ c.vals := h.ge.trans inf_le_right
  have be : b.vals ≤ e.vals := le_sup_left.trans k.le
  have ce : c.vals ≤ e.vals := le_sup_right.trans k.le
  have : Mono (R.write x P p n e a s t) := (R.booth x p n).mono_post P lo ha ht
  have pb := (R.booth x p n).pullback_screen (Sense.singleW P a)
    (Backdrop.atDepth_inf h s) (Backdrop.atDepth_sup k s)
    (Backdrop.atDepth_le s db) (Backdrop.atDepth_le s dc)
    (Backdrop.atDepth_le s be) (Backdrop.atDepth_le s ce)
  have inter := image_inter pb (R.write x P p n e a s t)
  rw [R.write_up x P p n be, R.write_up x P p n ce, R.write_up x P p n db] at inter
  rw [R.sheet_post, R.sheet_post, R.sheet_post]
  exact inter

end P2.Realization
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
