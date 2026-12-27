module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Afloat.Atlantic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Pages
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Sill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Bounds

/-!
# Page expansions in reduction

Use E on a high width supported on the punctures. Its reductions
expand into all the tapes. Here is the image property of those expansions:
kernel of π restricted by pole bounds. Also compatibility for widening and
for Atlantic movements.

At high width n we furthermore prove detection in the sense of
`Detect`: integral window expansion is split injective with
joint tameness. Forward by literal entries of the Laurent expansion
(reduction compatibility verified via `beat`); backward using band
coordinates and the frame's low-pole detection retraction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Manifest
open _root_.CategoryTheory CategoryTheory Limits Preadditive P4 P4.Spec BSDSpec.Ports

private lemma present_kernel {C : Type*} [Category* C] [Abelian C]
    {V : Type} [Fintype V] {L : V → C} [HasBiproduct L]
    {M Y : C} {r : ∀ v, M ⟶ L v} {q : ∀ v, L v ⟶ Y}
    (h : Presents r q) (w : V) [Mono (r w)]
    {U} (x : ∀ v, U ⟶ L v) (hx : ∑ v, x v ≫ q v = 0) :
    ∃ f, ∀ v, f ≫ r v = x v := by
  let a := biproduct.lift r
  have : Mono a := mono_of_mono_fac (biproduct.lift_π r w)
  obtain ⟨g,hg,_⟩ := h.2 (fun v => biproduct.ι L v ≫ cokernel.π a) (by
    simp only [← Category.assoc, ← sum_comp, ← biproduct.lift_eq]
    exact cokernel.condition a)
  have e : biproduct.lift x ≫ cokernel.π a = 0 := by
    simp only [biproduct.lift_eq,sum_comp,Category.assoc,← hg]
    simp only [← Category.assoc, ← sum_comp,hx,zero_comp]
  refine ⟨Abelian.monoLift a _ e, fun v => ?_⟩
  rw [← biproduct.lift_π r v, Abelian.monoLift_comp_assoc,biproduct.lift_π]

open Afloat

open OpenPort Subobject
variable (C : Context) (A : Ocean C.R.W) {a b : Wide.Pole (Place ℚ)}

/-- Expansion of one page, in reduction. -/
abbrev entry (ha : A.wide.High a) (v : Place ℚ) (p : Nat.Primes) (m : ℕ) :=
  ((lake C A p m).intoTotal ha ≫ (lake C A p m).expand v) ≫
    (gust C A v p m).hom

lemma inc (ha : A.wide.High a) (hab : a ≤ b) (v p m) :
    (tapeEval C p m).map (A.wide.inc ha hab) ≫ entry C A (ha.mono hab) v p m =
      entry C A ha v p m := by
  simp only [entry, Category.assoc]
  exact (lake C A p m).inc_intoTotal_assoc ha hab _

lemma move (B : Ocean C.R.W) (f : A.wide ⟶ B.wide) (hf : A.Lifts B f)
    (ha : A.wide.High a) (hb : B.wide.High b) (ok : f.Allows a b)
    (v p m) :
    (tapeEval C p m).map (f.onE ha hb ok) ≫ entry C B hb v p m =
      entry C A ha v p m ≫ (lmove C A B f hf v).map p m := by
  have : Nonempty (Place ℚ) := ⟨.infinite ()⟩
  rw [← f.push_onE _ (canPush C A p m) (canPush C B p m)]
  simp only [entry, Category.assoc, gust_lmove]
  erw [Wide.Hom.onE_intoTotal_assoc, Wide.Hom.mapTotal_expand_assoc]

/-- The page determined in every reduction by expansion into tapes:
its image is recognized by tails at all places and joint projection zero. -/
lemma visible {V : Type} [Fintype V]
    (s : Finset (Place ℚ)) (hs : Place.infinite () ∈ s) (e : V ≃ s)
    (ha : A.wide.High a) (sup : Wide.Supported (↑s : Set (Place ℚ)) a)
    (l : V → ℤ) (hl : ∀ v, (l v : ℝ) = -a (e v))
    (p : Nat.Primes) (m : ℕ) {U}
    (x : ∀ v, U ⟶ (L C A (e v)).tape p m) :
    (∃ f, ∀ v, f ≫ entry C A ha (e v) p m = x v) ↔
    (∀ v, ((L C A (e v)).depth p m (l v)).Factors (x v)) ∧
      (∑ v, x v ≫ (π C A s hs (e v)).map p m) = 0 := by
  have : Nonempty (Place ℚ) := ⟨.infinite ()⟩
  let X := lake C A p m
  let r (v) := X.loc s (e v) ≫ (gust C A (e v) p m).hom
  let i := X.ofE s ha sup.allowed
  have h (v) : entry C A ha (e v) p m = i ≫ r v := by
    simp only [entry,i,r,Wide.loc, Category.assoc,Wide.ofE_arrow_assoc,X]
  have pr : Presents r _ := (presents C A s hs p m).reindex e
  have dep (g : U ⟶ X.M s) :
      (∃ f, f ≫ i = g) ↔
      ∀ v, ((L C A (e v)).depth p m (l v)).Factors (g ≫ r v) := by
    have d : imageSubobject i = Subobject.mk i := imageSubobject_mono _
    change (MonoOver.mk i).Factors g ↔ _
    rw [← mk_factors_iff, ← image_le_iff, ← d, ← X.window_high ha sup,
      Wide.window, le_iInf_iff]
    erw [← e.forall_congr_right]
    refine forall_congr' fun v => ?_
    rw [← push_le_iff_le_pull, ← image_comp, ← depth_gust, ← image_le_iff]
    dsimp only [r]
    rw [← Category.assoc, image_comp (g ≫ _), push_le_push_iff, hl]
  constructor
  · rintro ⟨f,hf⟩
    have hh (v) : x v = (f ≫ i) ≫ r v := by rw [← hf,h,Category.assoc]
    refine ⟨fun v => hh v ▸ (dep _).mp ⟨_,rfl⟩ v, ?_⟩
    simp only [hh, Category.assoc, ← comp_sum, pr.1, comp_zero]
  · rintro ⟨tail,Z⟩
    obtain ⟨g,hg⟩ := present_kernel pr (e.symm ⟨_,hs⟩) x Z
    obtain ⟨f,hf⟩ := (dep g).mpr (fun v => by rw [hg]; exact tail v)
    exact ⟨f,fun v => by rw [h, ← Category.assoc,hf,hg]⟩

open Sound

open scoped SharedCat.ERankMetric

lemma matches_reduction (ha : A.wide.High a) (v p m) (j : ℤ) :
    (dust C (A.coords.expand v ha j ())).red p m =
      entry C A ha v p m ≫ (L C A v).read p m j := by
  have e : entry C A ha v p m = beat ((pond C A p m).expand v ha) := by
    exact ((la ((pond C A p m).band v)).comp_inv_eq).mpr (expand_la ha v).symm
  rw [e]
  refine Eq.trans ?_ (beat_pin ((pond C A p m).expand v ha) j).symm
  rw [pond, Wide.Coords.push_expand]
  rfl

open Depth.DSeq

/-- Reading to one band is just taking the literal expansion
in those coordinates, under the given pole bound. -/
lemma read_window (ha : A.wide.High a) (v : Place ℚ) (k l : ℤ)
    (h : (k:ℝ) ≤ -a v) :
    (∑ j : Set.Ico k l, A.coords.expand v ha j.val () ≫
      (A.coords.band v).proj k l () j.val) =
      A.wide.read v l ha h := by
  have eqn := ent_congr (A.coords.expand_proj v ha h l) () ()
  rw [Depth.DSeq.comp_apply] at eqn
  let f (j : ℤ) := A.coords.expand v ha j () ≫ (A.coords.band v).proj k l () j
  have hs : Function.support f ⊆ Set.Ico k l := by
    intro j hj
    exact (A.coords.band v).proj_mid (u := ()) (fun hz => hj (by dsimp only [f];rw [hz,comp_zero]))
  exact (tsum_fintype _).symm.trans ((tsum_subtype_eq_of_support_subset hs).trans eqn)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound BSDSpec.Libra
local notation "o" => (Place.infinite () : Place ℚ)

abbrev inner (n) := (width n).update o (-(2*(n:ℝ)))

variable {n : ℕ}

lemma bump : Wide.Bump o (inner n) (width n) :=
  Wide.Bump.of_update (by rw [width_arch]; exact neg_nonpos.mpr (by positivity))

lemma left : ((0:ℤ):ℝ) = -(width n) o := by simp
lemma right : (((2*n:ℤ)):ℝ) = -(inner n) o := by simp [inner,Wide.update_self_apply]

def restore (h : Far A.wide n) :
    (A.wide.band o).B (0:ℤ) ((2*n:ℤ) : ℝ) ⟶ A.wide.E (width n) :=
  (A.wide.band o).tr left.ge right.ge ≫
    (A.frame.detect h.low h.high bump).retraction

lemma read_restore (h : Far A.wide n) :
    A.wide.read o _ h.high left.le ≫ restore C A h = 𝟙 _ := by
  unfold restore
  erw [Wide.Data.read_tr_assoc]
  exact (A.frame.detect h.low h.high bump).id

local notation "T" => C.R.W.tameA
variable {I : Type} {u : I → ℝ}

lemma weigh {X Y : I → Log.Raw C.R.A} {f : ∀ i, X i ⟶ Y i}
    (hf : (T).GoodMap u f) :
    (board C ℝ).Weigh u (fun _ => 0) (fun i => (dust C (f i)).arch) :=
  (weigh_iff C).mpr (C.R.W.preservesArchA.map_all hf)

lemma width_small {n : I → ℕ} (hn : Moderate u (fun i => (n i : ℝ))) :
    Wide.SmallPole Place.sizeR u (fun i => width (n i)) :=
  Wide.SmallPole.single (.const ..) hn

lemma endpoint {n : I → ℕ} (hn : Moderate u (fun i => (n i:ℝ))) :
    Moderate u (fun i => ((2*n i:ℤ):ℝ)) := by
  push_cast
  exact (Moderate.const ..).mul hn

lemma restore_good {n : I → ℕ} (h : ∀ i, Far A.wide (n i))
    (hn : Moderate u (fun i => (n i : ℝ))) :
    (T).GoodMap u (fun i => restore C A (h i)) := by
  have tm := A.tame (w := u) (fun _ => ()) (.const ..)
  have wo : Moderate u (fun _ => (o).sizeR) := .const ..
  have sw := width_small hn
  have si := sw.update wo ((Moderate.const _ (2:ℝ)).mul hn).neg
  exact ((tm.obj.band wo).tr (.const ..) (endpoint hn)
    (sw.eval (fun _ => o)).neg (si.eval (fun _ => o)).neg
    (fun _ => left.ge) (fun _ => right.ge)).comp
    (tm.detect wo si sw (fun i => (h i).low) (fun i => (h i).high) (fun _ => bump))

lemma dust_total {J : Type} [Fintype J] {X : Log.Raw C.R.A} {Y : J → Log.Raw C.R.A}
    (f : ∀ j, X ⟶ Y j) (g : ∀ j, Y j ⟶ X)
    (h : (∑ j, f j ≫ g j) = 𝟙 _) :
    (∑ᶠ j, (dust C (f j)).arch ≫ (dust C (g j)).arch) = 𝟙 _ := by
  let F := P3.Vol.Ban.evalRaw C.R.W.actArchA
  rw [finsum_eq_sum_of_fintype]
  change (∑ j, F.map _ ≫ F.map _) = 𝟙 _
  simp_rw [← F.map_comp, ← F.map_sum, h, F.map_id]

lemma detect {N : ℕ} (h : ∀ n : Set.Ici N, Far A.wide n.val) :
    Detect (L C A o)
      (fun n : Set.Ici N => sand C (A.wide.E (width n.val)))
      (fun n => entry C A (h n).high o) := by
  let I := Σ n : Set.Ici N, Set.Ico (0:ℤ) (2*n.val)
  let u (i : I) := ell i.1.val
  have ec : Moderate u (fun _ => (o).sizeR) := .const ..
  have tm := (A.tame_coords.reindex (fun _ => ())).mono (Poly.const u _)
  have hn : Moderate u (fun i => (i.1.val:ℝ)) := Poly.refl _
  have hj : Moderate u (fun i => (i.2.val:ℝ)) := by
    apply (endpoint hn).of_le
    intro i
    rw [abs_of_nonneg (show (0:ℝ) ≤ i.2.val from by exact_mod_cast i.2.property.1)]
    exact le_trans (Int.cast_le.mpr i.2.property.2.le) (le_abs_self _)
  refine ⟨fun n j => dust C (A.coords.expand o (h n).high j.val ()),
    fun n j => dust C ((A.coords.band o).proj 0 (2*n.val) () j.val ≫ restore C A (h n)),
    fun _ _ _ _ => matches_reduction .., ?_, ?_, ?_⟩
  · intro n
    refine dust_total C (J := Set.Ico (0:ℤ) (2*n.val)) _ _ ?_
    simp only [← Category.assoc, ← sum_comp, read_window C A _ o 0 _ left.le, read_restore]
  · have fw := tm.expand_entry ec (width_small hn) (fun i => (h i.1).high) _ hj
    have := weigh C fw
    exact this
  · have proj := (tm.band ec).proj (k := fun _ => 0) (.const ..) (endpoint hn)
    have back_piece := restore_good C A (n := fun i : I => i.1.val) (fun i => h i.1) hn
    have back := (proj.get (fun _ => ()) (fun i => i.2.val) (Moderate.const u ((0:ℤ):ℝ)) hj).comp back_piece
    have := weigh C back
    exact this

lemma weigh_inc (k : ℕ) (h : A.wide.High (width k)) :
    (board C ℝ).Weigh (fun i : Set.Ici k => lg i.val)
      (fun _ => 0) (fun i => (dust C (A.wide.inc h (width_mono i.property))).arch) := by
  let u (i : Set.Ici k) := lg i.val
  have tm := A.tame (w := u) (fun _ => ()) (.const ..)
  have hn : Moderate u (fun i => (i.val:ℝ)) := Poly.refl _
  have fw := tm.obj.inc (.const ..) (width_small hn) (fun _ => h) (fun i => width_mono i.property)
  exact weigh C fw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Manifest
