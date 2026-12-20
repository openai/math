module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Extras
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Ten
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets
import Mathlib.Data.Fintype.Option

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP
open Filter Topology OAI.NumberTheory.HeckeWeil.AR
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]

structure RepOb (x : ∀ i, (C i).Ob) (X : (UP U C).Ob) : Prop where
  fits : Fits U x
  eq : ob U x = X

structure RepArr (f : ∀ i, (C i).Arr) (F : (UP U C).Arr) : Prop where
  fits : FitsArr U f
  eq : arr U f = F

structure RepCut (a : ∀ i, (C i).Cut) (A : (UP U C).Cut) : Prop where
  fits : FitsCut U a
  eq : cut U a = A

variable {x y : ∀ i, (C i).Ob} {X Y : (UP U C).Ob}
variable {f g : ∀ i, (C i).Arr} {F G : (UP U C).Arr}
variable {a b : ∀ i, (C i).Cut} {A B : (UP U C).Cut}

lemma Fits.rep (h : Fits U x) : RepOb x (ob U x) := ⟨h, rfl⟩

lemma RepOb.congr (hx : RepOb x X) (h : ∀ᶠ i in (U : Filter ι), x i = y i) : RepOb y X :=
  ⟨hx.fits.congr h, (ob_congr h).symm.trans hx.eq⟩

lemma RepOb.eq_of_eq (hx : RepOb x X) (hy : RepOb y Y)
    (h : ∀ᶠ i in (U : Filter ι), x i = y i) : X = Y := by
  rw [← hx.eq, ← hy.eq]
  exact ob_congr h

lemma FitsArr.rep (h : FitsArr U f) : RepArr f (arr U f) := ⟨h, rfl⟩

lemma RepArr.congr (hx : RepArr f F) (h : ∀ᶠ i in (U : Filter ι), f i = g i) : RepArr g F :=
  ⟨hx.fits.congr h, (arr_congr h).symm.trans hx.eq⟩

lemma RepArr.eq_of_eq (hx : RepArr f F) (hy : RepArr g G)
    (h : ∀ᶠ i in (U : Filter ι), f i = g i) : F = G := by
  rw [← hx.eq, ← hy.eq]
  exact arr_congr h

lemma FitsCut.rep (h : FitsCut U a) : RepCut a (cut U a) := ⟨h, rfl⟩

lemma RepCut.congr (hx : RepCut a A) (h : ∀ᶠ i in (U : Filter ι), a i = b i) : RepCut b A :=
  ⟨hx.fits.congr h, (cut_congr h).symm.trans hx.eq⟩

lemma RepCut.eq_of_eq (hx : RepCut a A) (hy : RepCut b B)
    (h : ∀ᶠ i in (U : Filter ι), a i = b i) : A = B := by
  rw [← hx.eq, ← hy.eq]
  exact cut_congr h

lemma RepOb.id (hx : RepOb x X) :
    RepArr (fun i => (x i).id) X.id :=
  ⟨hx.fits.id, by rw [← hx.eq, arr_id hx.fits]⟩

lemma RepOb.full (hx : RepOb x X) :
    RepCut (fun i => (x i).full) X.full :=
  ⟨hx.fits.full, by rw [← hx.eq, cut_full hx.fits]⟩

lemma RepArr.im (hf : RepArr f F) :
    RepCut (fun i => (f i).im) F.im :=
  ⟨hf.fits.im, by rw [← hf.eq, cut_im hf.fits]⟩

lemma RepArr.ker (hf : RepArr f F) :
    RepCut (fun i => (f i).ker) F.ker :=
  ⟨hf.fits.ker, by rw [← hf.eq, cut_ker hf.fits]⟩

lemma RepArr.map (hf : RepArr f F) (ha : RepCut a A) :
    RepCut (fun i => (f i).map (a i)) (F.map A) :=
  ⟨hf.fits.map, by rw [← hf.eq, ← ha.eq, cut_map hf.fits ha.fits]⟩

lemma RepArr.comap (hf : RepArr f F) (ha : RepCut a A) :
    RepCut (fun i => (f i).comap (a i)) (F.comap A) :=
  ⟨hf.fits.comap, by rw [← hf.eq, ← ha.eq, cut_comap hf.fits ha.fits]⟩

lemma RepCut.inf (ha : RepCut a A) (hb : RepCut b B) :
    RepCut (fun i => a i ⊓ b i) (A ⊓ B) :=
  ⟨ha.fits.inf_right, by rw [← ha.eq, ← hb.eq, cut_inf ha.fits hb.fits]⟩

lemma RepCut.sup (ha : RepCut a A) (hb : RepCut b B) :
    RepCut (fun i => a i ⊔ b i) (A ⊔ B) :=
  ⟨ha.fits.sup hb.fits, by rw [← ha.eq, ← hb.eq, cut_sup ha.fits hb.fits]⟩

lemma RepArr.comp (hg : RepArr g G) (hf : RepArr f F) :
    RepArr (fun i => g i ⊚ f i) (G ⊚ F) :=
  ⟨hg.fits.comp hf.fits, by rw [← hg.eq, ← hf.eq, arr_comp hg.fits hf.fits]⟩

lemma RepOb.exists_rep (X : (UP U C).Ob) : ∃ x, RepOb x X := by
  obtain ⟨x, h, e⟩ := ob_lift X
  exact ⟨x, h, e⟩

lemma RepCut.exists_rep (A : (UP U C).Cut) : ∃ a, RepCut a A := by
  obtain ⟨a, h, e⟩ := cut_lift A
  exact ⟨a, h, e⟩

lemma RepCut.lift_le (ha : RepCut a A) (h : B ≤ A) :
    ∃ b, (∀ i, b i ≤ a i) ∧ RepCut b B := by
  obtain ⟨b, hb, e⟩ := cut_lift_le ha.fits (h.trans_eq ha.eq.symm)
  exact ⟨b, hb, ha.fits.mono (.of_forall hb), e⟩

lemma RepArr.src (hf : RepArr f F) : RepOb (fun i => (f i).src) F.src :=
  ⟨hf.fits.src, by rw [← hf.eq, src_arr]⟩

lemma RepArr.tgt (hf : RepArr f F) : RepOb (fun i => (f i).tgt) F.tgt :=
  ⟨hf.fits.tgt, by rw [← hf.eq, tgt_arr]⟩

lemma RepOb.rk (hx : RepOb x X) :
    Tendsto (fun i => (x i).rk) U (𝓝 X.rk) := by
  rw [← hx.eq]; exact ob_rk hx.fits

lemma RepCut.len (ha : RepCut a A) :
    Tendsto (fun i => len (a i)) U (𝓝 (len A)) := by
  rw [← ha.eq]; exact cut_len ha.fits

lemma RepCut.le (ha : RepCut a A) (hb : RepCut b B)
    (h : ∀ᶠ i in (U : Filter ι), a i ≤ b i) : A ≤ B := by
  rw [← ha.eq, ← hb.eq]; exact cut_mono hb.fits h

lemma RepCut.bot : RepCut (U := U) (C := C) (fun _ => ⊥) ⊥ :=
  ⟨.bot, cut_bot ..⟩

lemma RepArr.on (hf : RepArr f F) (hx : RepOb x X) (hy : RepOb y Y)
    (h : ∀ᶠ i in (U : Filter ι), f i :ₒ x i ⟶ y i) :
    F :ₒ X ⟶ Y := by
  rw [← hf.eq, ← hx.eq, ← hy.eq]; exact arr_on h

lemma RepArr.epi (hf : RepArr f F) (h : ∀ᶠ i in (U : Filter ι), (f i).Epi) :
    F.Epi := by
  rw [← hf.eq]; exact arr_epi hf.fits h

variable {κ : Type*}

lemma RepCut.meets [∀ i, (C i).Complete] [(UP U C).Complete] [Finite κ]
    {b : ∀ i, κ → (C i).Cut} {B : κ → (UP U C).Cut}
    (ha : RepCut a A) (h : ∀ j, RepCut (fun i => b i j) (B j)) :
    RepCut (fun i => meets (a i) (b i)) (meets A B) := by
  induction κ using Finite.induction_empty_option generalizing a A with
  | of_equiv e ih =>
    have ih' := ih (b := fun i j => b i (e j)) ha (fun j => h (e j))
    simpa only [meets_comp_surjective _ _ e.surjective] using ih'
  | h_empty => simpa only [meets_empty] using ha
  | h_option ih =>
    simp only [meets_option]
    exact ih (ha.inf (h none)) (fun j => h (some j))

variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [∀ i, (C i).Reg]

lemma RepOb.one : RepOb (U := U) (C := C) (fun _ => 1) 1 :=
  ⟨fits_one, ob_one ..⟩

lemma RepArr.one : RepArr (U := U) (C := C) (fun _ => 1) 1 :=
  ⟨.one, arr_one ..⟩

lemma RepOb.apart (hx : RepOb x X) (hy : RepOb y Y)
    (h : ∀ᶠ i in (U : Filter ι), (x i).Apart (y i)) : X.Apart Y := by
  rw [← hx.eq, ← hy.eq]; exact ob_apart hx.fits hy.fits h

lemma RepOb.mul (hx : RepOb x X) (hy : RepOb y Y) :
    RepOb (fun i => x i * y i) (X * Y) :=
  ⟨hx.fits.mul hy.fits, by rw [← hx.eq, ← hy.eq, ob_mul hx.fits hy.fits]⟩

lemma RepArr.mul (hf : RepArr f F) (hg : RepArr g G) :
    RepArr (fun i => f i * g i) (F * G) :=
  ⟨hf.fits.mul hg.fits, by rw [← hf.eq, ← hg.eq, arr_mul hf.fits hg.fits]⟩

lemma RepCut.mul (ha : RepCut a A) (hb : RepCut b B) :
    RepCut (fun i => a i * b i) (A * B) :=
  ⟨ha.fits.mul hb.fits, by rw [← ha.eq, ← hb.eq, cut_mul ha.fits hb.fits]⟩

lemma RepOb.swap (hx : RepOb x X) (hy : RepOb y Y) :
    RepArr (fun i => (x i).swap (y i)) (X.swap Y) :=
  ⟨hx.fits.swap hy.fits, by rw [← hx.eq, ← hy.eq, arr_swap hx.fits hy.fits]⟩

lemma RepOb.ten {s : Finset κ} {w : ∀ i, κ → (C i).Ob} {v : κ → (UP U C).Ob}
    (h : ∀ j ∈ s, RepOb (fun i => w i j) (v j)) :
    RepOb (fun i => s.ten (w i)) (s.ten v) := by
  unfold Finset.ten
  refine s.toList_induction _ .one ?_
  intro j hj _ _ _ ih
  simp only [List.map_cons, List.prod_cons]
  exact (h j hj).mul ih

lemma RepArr.ten {s : Finset κ} {w : ∀ i, κ → (C i).Arr} {v : κ → (UP U C).Arr}
    (h : ∀ j ∈ s, RepArr (fun i => w i j) (v j)) :
    RepArr (fun i => s.ten (w i)) (s.ten v) := by
  unfold Finset.ten
  refine s.toList_induction _ .one ?_
  intro j hj _ _ _ ih
  simp only [List.map_cons, List.prod_cons]
  exact (h j hj).mul ih

lemma RepOb.tag [∀ i, (C i).Tag] (hx : RepOb x X) (r : ℝ) :
    RepOb (fun i => (x i).tag r) (X.tag r) :=
  ⟨hx.fits.tag r, by rw [← hx.eq, ob_tag hx.fits]⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
