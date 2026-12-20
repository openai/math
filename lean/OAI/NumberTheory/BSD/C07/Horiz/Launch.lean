module

public import OAI.NumberTheory.BSD.C07.Horiz.Plain
public import OAI.NumberTheory.BSD.C07.Horiz.Track
public import OAI.NumberTheory.BSD.C07.Horiz.Folio.API
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.C03.Coord.Global
import OAI.NumberTheory.BSD.C03.Lit.Cost
import OAI.NumberTheory.BSD.Cat.Arrow.Rank
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.C03.Coord.Twist
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable

public section
noncomputable section
set_option autoImplicit false

-- Local: no need here for restriction of scalars along intermediate
-- fields as a fallback (can make failed typeclass searches expensive).
attribute [-instance]
  IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

namespace OAI.NumberTheory.BSD.Horiz

open Lit ShaFiniteness Stage Obj HeckeWeil.AR Filter Function RankCircuits.EC
open scoped ComplexOrder Topology

variable {A : AC} [A.Tensor] (C : A.Coord ⊤)
    {E : Geo} {J : Scope} {U V W D D' : Width}
    {B B' : Book} {X : Space} {v : ∀ n, X.idx n → MarkVal}
    {f g : ℕ+ → MarkVal} {d e : Budget ⊤}

/-! ### Multiplication -/

section
variable [PageAPI]

theorem Page.good_mat (hv : Page E J W v d) (h : B.Good E J W) :
    (B.mat v).Good ⊤ :=
  h.mat_good hv

theorem mul_page (h : B.Good E J U)
    (hs : Step J U V D) (hf : OK E D f d) :
    Page E J V (fun n i => f n * B.vec n i) d := by
  simpa only [add_zero] using h.page.mul hs hf

theorem map_mulMat_comp (h : B.Good E J U) (h' : B'.Good E J V)
    (hs : Step J U V D) (hf : OK E D f d) (hv : Page E J U v e) :
    C.map (B.mulMat B' f) ∘ₒ C.map (B.mat v) =
    C.map (B'.mat (fun n i => f n * v n i)) :=
  Book.map_opMat_comp C h.basis (fun n => LinearMap.mul _ _ (f n))
    ((mul_page h hs hf).good_mat h') (hv.good_mat h) hv.mem

theorem rawMul_comp (h₁ : Step J U V D) (h₂ : Step J V W D')
    (hf : OK E D f d) (hg : OK E D' g e) :
    rawMul C E J V W g ∘ₒ rawMul C E J U V f = rawMul C E J U W (f * g) := by
  unfold rawMul
  have hu := canon_good E h₁.src
  have hv := canon_good E h₂.src
  have hw := canon_good E h₂.tgt
  refine (map_mulMat_comp C hv hw h₂ hg (mul_page hu h₁ hf)).trans ?_
  rw [mul_comm f, Book.mulMat, Book.opMat]
  simp only [Pi.mul_apply, mul_assoc]

theorem rawMul_integral (hs : Step J U V D) (hf : OK E D f d) :
    (raw C E J U).Integral (C.tw d (raw C E J V)) (rawMul C E J U V f) := by
  have hu := canon_good E hs.src
  have hv := canon_good E hs.tgt
  exact C.integral (hu.page.grade.trans hv.page.grade.symm) (hv.mat_cost (mul_page hu hs hf))

theorem rawMul_integral_zero (hs : Step J U V D) (hf : OK E D f 0) :
    (raw C E J U).Integral (raw C E J V) (rawMul C E J U V f) := by
  have hu := canon_good E hs.src
  have hv := canon_good E hs.tgt
  exact C.integral_map (hu.page.grade.trans hv.page.grade.symm) (hv.mat_cost (mul_page hu hs hf))

theorem rawMul_zero (E : Geo) (h : Valid J U) (h' : Valid J V) : rawMul C E J U V 0 = 0 := by
  rw [rawMul, Book.mulMat_zero]
  exact C.map_zero ((canon_good E h).page.grade.trans (canon_good E h').page.grade.symm)

theorem rawMul_one (E : Geo) (h : Valid J U) :
    rawMul C E J U U 1 = (raw C E J U).fiber.id := by
  rw [rawMul, Book.mulMat, Book.opMat]
  simp only [Pi.one_apply, one_mul]
  exact Book.map_mat_vec C (canon_good E h).basis

theorem rawMul_add (hs : Step J U V D) (hf : OK E D f d) (hg : OK E D g e) :
    rawMul C E J U V (f + g) = rawMul C E J U V f + rawMul C E J U V g := by
  unfold rawMul
  rw [Book.mulMat_add]
  have hu := canon_good E hs.src
  have hv := canon_good E hs.tgt
  exact C.map_add ((mul_page hu hs hf).good_mat hv) ((mul_page hu hs hg).good_mat hv)

theorem rawMul_congr (hs : Step J U V D) (hf : OK E D f d) (he : f =ᶠ[dlarge] g) :
    rawMul C E J U V f = rawMul C E J U V g :=
  Book.map_mat_congr C ((mul_page (canon_good E hs.src) hs hf).good_mat (canon_good E hs.tgt))
    (he.mono fun _ e _ => congrArg (· * _) e)

theorem rawMul_injective [MarkAPI] (hs : Step J U V D)
    (hf : OK E D f d) (hne : ∀ᶠ n in dlarge, f n ≠ 0) :
    Injective (rawMul C E J U V f) := by
  have hu := canon_good E hs.src
  have hv := canon_good E hs.tgt
  have hm := mul_page hu hs hf
  refine Book.injective_map_opMat C hu.basis hv.basis (fun n => LinearMap.mul _ _ (f n))
    (hm.good_mat hv) hm.mem ?_
  filter_upwards [hf.mem, hne] with n hf hne x y e
  exact Subtype.ext <| mul_left_cancel_sections hf (trunc_le x.prop) (trunc_le y.prop) hne e

theorem rawMul_tracks (hs : Step J U V D) (hf : OK E D f d) :
    (canon E J V).Tracks C
      (fun n => (trunc E J U n).map (LinearMap.mul _ _ (f n)))
      (rawMul C E J U V f).range := by
  have hu := canon_good E hs.src
  have hv := canon_good E hs.tgt
  have hm := mul_page hu hs hf
  refine Book.tracks_map_mat C hv.basis (hm.good_mat hv) hm.mem ?_
  filter_upwards [hu.basis] with n hn
  rw [← hn.span_vec]
  exact Book.span_map (LinearMap.mul _ _ (f n)) ((canon E J U).vec n)

theorem raw_rank (E : Geo) (h : Valid J U) :
    (raw C E J U).rank = posDet J U := by
  rw [raw, C.rank_obj]
  exact (canon_good E h).rank C.large

end

/-! ### A kernel bound -/

private theorem finrank_kernel_bound
    (S T : Submodule Kalg MarkVal) [Module.Finite Kalg S] [Module.Finite Kalg T]
    (a b : MarkVal)
    (hker : ∀ x ∈ T, ∀ y ∈ T, b*x = a*y →
      ∃ z ∈ S, x = a*z ∧ y = b*z) :
    Module.finrank Kalg T + Module.finrank Kalg T ≤
      Module.finrank Kalg ↥(T.map (LinearMap.mul _ _ (-b)) ⊔ T.map (LinearMap.mul _ _ a)) +
      Module.finrank Kalg S := by
  let f := ((LinearMap.mul _ _ (-b)).domRestrict T).coprod ((LinearMap.mul _ _ a).domRestrict T)
  rw [← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict, ← LinearMap.range_coprod,
    ← Module.finrank_prod, ← f.finrank_range_add_finrank_ker]
  refine Nat.add_le_add_left ?_ _
  let g := ((LinearMap.mul _ _ a).prod (LinearMap.mul _ _ b)).domRestrict S
  let i := (T.subtype.prodMap T.subtype).domRestrict f.ker
  have hi (z : f.ker) : i z ∈ g.range := by
    rcases z with ⟨⟨x,y⟩,h⟩
    change -b * x.val + a * y.val = 0 at h
    rw [neg_mul, neg_add_eq_zero] at h
    obtain ⟨w, hw, hx, hy⟩ := hker x x.prop y y.prop h
    exact ⟨⟨w, hw⟩, Prod.ext hx.symm hy.symm⟩
  refine LE.le.trans ?_ g.finrank_range_le
  refine LinearMap.finrank_le_finrank_of_injective (f := i.codRestrict _ hi) ?_
  intro x y e
  have e' : i x = i y := congrArg Subtype.val e
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst e'))
    (Subtype.ext (congrArg Prod.snd e')))

section
variable [MarkAPI] [MarkRR]

private theorem pencil_dim (h₁ : Step J U V D) (h₂ : Step J V W D)
    {n : ℕ+} (hd : RawWidth false (K n • D)) (hw : RawWidth false (K n • W))
    {a b : MarkVal} (ha : a ∈ sections E false (K n • D)) (hb : b ∈ sections E false (K n • D))
    (hn : NoBase a b) :
    Module.finrank Kalg (trunc E J V n) + Module.finrank Kalg (trunc E J V n) ≤
      Module.finrank Kalg ↥((trunc E J V n).map (LinearMap.mul _ _ (-b)) ⊔
        (trunc E J V n).map (LinearMap.mul _ _ a)) +
      Module.finrank Kalg (sections E false (K n • U)) := by
  have := MarkAPI.finite_sections E (K n • U)
  have : Module.Finite Kalg (trunc E J V n) := by
    by_cases h : V.PD J
    · rw [trunc_pd h]
      exact MarkAPI.finite_sections ..
    · rw [trunc_not_pd h]
      infer_instance
  refine finrank_kernel_bound _ _ _ _ ?_
  intro x hx y hy e
  have e₁ : K n • V - K n • D = K n • U := by
    rw [← h₁.add_eq, smul_add, add_sub_cancel_right]
  have e₂ : K n • W - K n • D = K n • V := by
    rw [← h₂.add_eq, smul_add, add_sub_cancel_right]
  rw [← e₁, ← e₂]
  exact NoBase_kernel hd hd hw hn.symm hb ha (by rw [e₂]; exact trunc_le hx)
    (by rw [e₂]; exact trunc_le hy) e

variable [PageAPI] [OKAPI]

private theorem pencil_len (h₁ : Step J U V D) (h₂ : Step J V W D)
    (hf : OK E D f d) (hg : OK E D g e) (hn : ∀ᶠ n in dlarge, NoBase (f n) (g n)) :
    (raw C E J V).rank + (raw C E J V).rank ≤
      len ((rawMul C E J V W (-g)).range ⊔ (rawMul C E J V W f).range)
        + (raw C E J U).rank := by
  have hm : Tendsto (fun n => Module.finrank Kalg (trunc E J V n) / (K n : ℝ) ^ J.card)
      (C.U : Filter ℕ+) (𝓝 (posDet J V)) := by
    refine tendsto_const_nhds.congr' (Eventually.filter_mono C.large ?_)
    filter_upwards [trunc_finrank E h₁.tgt] with n e
    exact e.symm
  have hu := (tendsto_sections_finrank E h₁.src).mono_left C.large
  have ht := ((rawMul_tracks C h₂ hg.neg).sup (rawMul_tracks C h₂ hf)).tendsto
  rw [(canon_good E h₂.tgt).page.grade] at ht
  rw [raw_rank C E h₁.src, raw_rank C E h₁.tgt]
  apply le_of_tendsto_of_tendsto (hm.add hm) (ht.add hu)
  apply Eventually.filter_mono C.large
  filter_upwards [hf.raw, h₂.tgt.ag_scaled, hf.mem, hg.mem, hn] with n hd hw ha hb hn
  rw [Pi.sup_apply, Pi.neg_apply, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast pencil_dim h₁ h₂ hd hw.toRawWidth ha hb hn

/-- Generic pencil trick. Here we take a nonzero hypothesis on the
second marker to make column injectivity immediate. -/
theorem rawMul_lexact (h₁ : Step J U V D) (h₂ : Step J V W D)
    (hf : OK E D f d) (hg : OK E D g e) (hn : ∀ᶠ n in dlarge, NoBase (f n) (g n))
    (hne : ∀ᶠ n in dlarge, g n ≠ 0) :
    ((rawMul C E J U V f).prod (rawMul C E J U V g)).LExact
      ((rawMul C E J V W (-g)).desc (rawMul C E J V W f)) := by
  let col := (rawMul C E J U V f).prod (rawMul C E J U V g)
  let row := (rawMul C E J V W (-g)).desc (rawMul C E J V W f)
  have hi : Injective col := fun _ _ e =>
    rawMul_injective C h₁ hg hne (congrArg Prod.snd e)
  have hle : col.range ≤ row.ker := by
    unfold col row
    rw [Hom.range_le_ker, Hom.desc_prod, rawMul_comp C h₁ h₂ hf hg.neg,
      rawMul_comp C h₁ h₂ hg hf,
      ← rawMul_add C (h₁.trans h₂) (hf.mul hg.neg) (hg.mul hf),
      mul_neg, mul_comm g, neg_add_cancel, rawMul_zero C E h₁.src h₂.tgt]
  refine ⟨hi, eq_of_len_eq hle (le_antisymm (len_mono hle) ?_)⟩
  rw [Hom.len_ker_eq_sub, ← Hom.rk_eq, Hom.rk_of_injective hi, Hom.rk_eq, vol_prod]
  rw [Book.range_desc]
  exact sub_le_iff_le_add'.mpr (pencil_len C h₁ h₂ hf hg hn)

end

end OAI.NumberTheory.BSD.Horiz

/-!
## Matching the literal and the Lex realizations

We factor the proof of the plain laws. The `Plant` interface here
expresses that we have constructed the plain BLex realization
satisfying `Model`, and that this BLex is good in positive widths.
Thus its values at valid widths are identified with the canonical
books (via `launch`), and actions agree.

In this file:

* Consequences of `Plant`.
* Interpreting column arrows into the plain objects.
* The plain laws for multiplication and change of variables.
-/

namespace OAI.NumberTheory.BSD.Horiz

open Lit ShaFiniteness Stage Obj Filter Function RankCircuits.EC AC
open scoped ComplexOrder

class Plant : Prop where
  model {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo) {J} (h : UniformDiv J) :
    Model C E J (plain C E J) (launch C E J)
  good {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo) {J} (h : UniformDiv J) :
    (plain C E J).over.GoodPD

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)
  {I J : Scope} {U V W D D' : Width}
  {X Y : Lit.Space} {v v' : ∀ n, X.idx n → MarkVal}
  {f g : ℕ+ → MarkVal} {d e : Budget ⊤}

/-! ### Identification with canonical books -/

section
variable [Plant]

theorem launch_bijective (h : Valid J U) : Bijective (launch C E J U).obj :=
  (Plant.model C E h.unif).bijective _ h

abbrev launchIso (h : Valid J U) :=
  (launch C E J U).toIso (launch_bijective C E h)

theorem launch_bijective' (h : Valid J U) : Bijective (launch C E J U).fiber :=
  (launchIso C E h).fiber.bijective

theorem receive_bijective' (h : Valid J U) : Bijective (receive C E J U).fiber :=
  (receive C E J U).bijective_fiber (bijective_reverse (launch_bijective C E h))

theorem receive_launch (h : Valid J U) :
    (receive C E J U).fiber ∘ₒ (launch C E J U).fiber = (raw C E J U).fiber.id :=
  congrArg Bundle.Hom.fiber (reverse_comp (launch_bijective C E h))

theorem receive_launch_assoc (h : Valid J U) {Z : A.G.Obj} (p : Z ⟶ₒ (raw C E J U).fiber) :
    (receive C E J U).fiber ∘ₒ (launch C E J U).fiber ∘ₒ p = p := by
  rw [← Hom.assoc, receive_launch C E h, Hom.id_comp]

theorem launch_receive (h : Valid J U) :
    (launch C E J U).fiber ∘ₒ (receive C E J U).fiber = (obj C E J U).fiber.id :=
  congrArg Bundle.Hom.fiber (comp_reverse (launch_bijective C E h))

theorem obj_neutral (h : Valid J U) : (obj C E J U).Neutral :=
  (C.neutral _).iso (launchIso C E h)

theorem obj_mass (h : Valid J U) : (obj C E J U).mass = 0 :=
  (obj_neutral C E h).mass_zero

theorem obj_rank [PageAPI] (h : Valid J U) : (obj C E J U).rank = posDet J U :=
  (Hom.vol_eq (receive_bijective' C E h)).trans (raw_rank C E h)

theorem receive_leaf (h : Valid J U) (v : ∀ n, X.idx n → MarkVal) :
    (receive C E J U).fiber ∘ₒ leaf C E J U v = C.map ((canon E J U).mat v) := by
  rw [leaf_def, receive_launch_assoc C E h]

end

theorem leaf_canon [PageAPI] (h : Valid J U) :
    leaf C E J U (canon E J U).vec = (launch C E J U).fiber := by
  rw [leaf_def, Book.map_mat_vec C (canon_good E h).basis, Hom.comp_id]

theorem leaf_bijective [PageAPI] [Plant] (h : Valid J U) :
    Bijective (leaf C E J U (canon E J U).vec) := by
  rw [leaf_canon C E h]
  exact launch_bijective' C E h

section
variable {E} [PageAPI]

theorem leaf_congr (hv : Page E J U v d) (he : ∀ᶠ n in dlarge, ∀ i, v n i = v' n i) :
    leaf C E J U v = leaf C E J U v' := by
  rw [leaf_def, leaf_def, Book.map_mat_congr C (hv.good_mat (canon_good E hv.valid)) he]

theorem leaf_integral (hv : Page E J U v 0) :
    (C.obj X).Integral (obj C E J U) (leaf C E J U v) := by
  have h := canon_good E hv.valid
  rw [leaf_def]
  exact (launch C E J U).integral.comp (C.integral_map (hv.grade.trans h.page.grade.symm)
    (h.mat_cost hv))

theorem leaf_reindex (hv : Page E J U v d) (hg : Y.grade = X.grade)
    (r : ∀ n, Y.idx n ≃ X.idx n) :
    leaf C E J U v ∘ₒ C.map (.reindex r) =
    leaf C E J U (fun n i => v n (r n i)) := by
  rw [leaf_def, leaf_def, Hom.assoc, Book.map_mat_reindex C
    (hv.good_mat (canon_good E hv.valid)) hg]

theorem leaf_surjective [Plant] (hv : Page E J U v d)
    (hs : ∀ᶠ n in dlarge, Book.span (v n) = trunc E J U n) :
    Surjective (leaf C E J U v) := by
  rw [leaf_def]
  have h := canon_good E hv.valid
  exact (launch_bijective' C E hv.valid).2.comp
    (Book.surjective_map_mat C h.basis (hv.good_mat h) hs)

end

/-! ### Multiplication -/

theorem mul_launch [Plant] (h : Valid J U) (V) (f) :
    mul C E J U V f ∘ₒ (launch C E J U).fiber =
    (launch C E J V).fiber ∘ₒ rawMul C E J U V f := by
  rw [mul_def, Hom.assoc, Hom.assoc, receive_launch C E h, Hom.comp_id]

theorem mul_pluck_eq [Plant] (h : Step J U V D) {s} (hs : s ∈ marks E D) :
    mul C E J U V (pluck s) = (plain C E J).gen.act U V s := by
  rw [← h.diff] at hs
  rw [mul_def, ← Hom.assoc, ← (Plant.model C E h.src.unif).act _ _ h.src h.tgt _ hs,
    Hom.assoc, launch_receive C E h.src, Hom.comp_id]

section
variable [PageAPI]

theorem mul_zero_eq (h : Valid J U) (h' : Valid J V) :
    mul C E J U V 0 = 0 := by
  rw [mul_def, rawMul_zero C E h h', Hom.zero_comp, Hom.comp_zero]

theorem mul_one_eq [Plant] (h : Valid J U) :
    mul C E J U U 1 = (obj C E J U).fiber.id := by
  rw [mul_def, rawMul_one C E h, Hom.id_comp, launch_receive C E h]

variable {E}

theorem mul_add_eq (hs : Step J U V D) (hf : OK E D f d) (hg : OK E D g e) :
    mul C E J U V (f + g) = mul C E J U V f + mul C E J U V g := by
  rw [mul_def, mul_def, mul_def, rawMul_add C hs hf hg, Hom.add_comp, Hom.comp_add]

theorem mul_congr_eq (hs : Step J U V D) (hf : OK E D f d) (he : f =ᶠ[dlarge] g) :
    mul C E J U V f = mul C E J U V g := by
  rw [mul_def, mul_def, rawMul_congr C hs hf he]

theorem integral_mul (hs : Step J U V D) (hf : OK E D f d) :
    (obj C E J U).Integral (C.tw d (obj C E J V)) (mul C E J U V f) := by
  rw [mul_def]
  exact ((launch C E J V).integral.tw (C.line d)).comp
    ((rawMul_integral C hs hf).comp (receive C E J U).integral)

variable [Plant]

theorem mul_comp_eq (h₁ : Step J U V D) (h₂ : Step J V W D')
    (hf : OK E D f d) (hg : OK E D' g e) :
    mul C E J V W g ∘ₒ mul C E J U V f = mul C E J U W (f * g) := by
  rw [mul_def C E J U V, ← Hom.assoc, mul_launch C E h₁.tgt,
    mul_def, ← rawMul_comp C h₁ h₂ hf hg, Hom.assoc, Hom.assoc]

theorem injective_mul [MarkAPI] (hs : Step J U V D)
    (hf : OK E D f d) (hne : ∀ᶠ n in dlarge, f n ≠ 0) :
    Injective (mul C E J U V f) := by
  rw [mul_def]
  exact (launch_bijective' C E hs.tgt).1.comp ((rawMul_injective C hs hf hne).comp
    (receive_bijective' C E hs.src).1)

theorem mul_leaf (hs : Step J U V D) (hf : OK E D f d) (hv : Page E J U v e) :
    mul C E J U V f ∘ₒ leaf C E J U v =
    leaf C E J V (fun n i => f n * v n i) := by
  rw [leaf_def, ← Hom.assoc, mul_launch C E hs.src,
    leaf_def, Hom.assoc, rawMul, map_mulMat_comp C
      (canon_good E hs.src) (canon_good E hs.tgt) hs hf hv]

end

/-! ### Change of variables -/

variable [PageAPI] {M N : Width}

theorem change_fiber (h : Changed I J U V M) :
    (change C E I J U V M).fiber =
    leaf C E J V (fun n i => pullM M ((canon E I U).vec n i)) ∘ₒ (receive C E I U).fiber := by
  rw [change_def, run]
  exact wrap_fiber ((leaf_integral C ((canon_good E h.src).page.pull h)).comp
    (receive C E I U).integral)

variable [Plant]

theorem change_leaf {E : Geo} (h : Changed I J U V M) (hv : Page E I U v d) :
    (change C E I J U V M).fiber ∘ₒ leaf C E I U v =
    leaf C E J V (fun n i => pullM M (v n i)) := by
  rw [change_fiber C E h, Hom.assoc, receive_leaf C E h.src, leaf_def, leaf_def, Hom.assoc]
  have hu := canon_good E h.src
  exact congrArg (_ ∘ₒ ·) (Book.map_opMat_comp C hu.basis
    (fun _ => (pullM M).toLinearMap)
    ((hu.page.pull h).good_mat (canon_good E h.tgt)) (hv.good_mat hu) hv.mem)

theorem change_proj_eq [MarkAPI] (h : Valid I U) :
    change C E I I U U (projW I) = (obj C E I U).id := by
  apply Bundle.Hom.ext_fiber
  apply (Hom.cancel_right (leaf_bijective C E h).2).mp
  have hv := (canon_good E h).page
  rw [change_leaf C (.proj h) hv, Bundle.id_fiber, Hom.id_comp]
  refine (leaf_congr C hv ?_).symm
  filter_upwards [hv.mem] with n hn i
  exact (pullM_proj_of_mem_sections (trunc_le (hn i)) (h.good.2.smul _)).symm

theorem change_comp_eq {K} (h : Changed I J U V M) (h' : Changed J K V W N) :
    change C E J K V W N ∘ᵦ change C E I J U V M = change C E I K U W (M * N) := by
  apply Bundle.Hom.ext_fiber
  apply (Hom.cancel_right (leaf_bijective C E h.src).2).mp
  have hv := (canon_good E h.src).page
  rw [Bundle.Hom.comp_fiber, Hom.assoc, change_leaf C h hv, change_leaf C h' (hv.pull h),
    change_leaf C (h.trans h') hv]
  simp only [pullM_pullM h.good.toRatBlock h'.good.toRatBlock]

theorem bijective_change [MarkAPI] (h : Changed I J U V M) :
    Bijective (change C E I J U V M).obj := by
  obtain ⟨N,g⟩ := h.change
  have hl : LeftInverse (change C E J I V U N).obj (change C E I J U V M).obj := by
    have e := change_comp_eq C E h (h.symm g)
    rw [g.mul_inv, change_proj_eq C E h.src] at e
    exact DFunLike.congr_fun (congrArg Bundle.Hom.obj e)
  have hr : LeftInverse (change C E I J U V M).obj (change C E J I V U N).obj := by
    have e := change_comp_eq C E (h.symm g) h
    rw [g.inv_mul, change_proj_eq C E h.tgt] at e
    exact DFunLike.congr_fun (congrArg Bundle.Hom.obj e)
  exact ⟨hl.injective, hr.surjective⟩

variable {E}

theorem change_mul_eq [OKAPI] {U' V'} (h : Changed I J U V M)
    (h' : Changed I J U' V' M) (hf : OK E (U' - U) f d) :
    (change C E I J U' V' M).fiber ∘ₒ mul C E I U U' f =
    mul C E J V V' (fun n => pullM M (f n)) ∘ₒ (change C E I J U V M).fiber := by
  apply (Hom.cancel_right (leaf_bijective C E h.src).2).mp
  have hv := (canon_good E h.src).page
  have hf' := hf.pull h.change.sub
  rw [(h'.sub h).pull] at hf'
  rw [Hom.assoc, Hom.assoc, mul_leaf C (h.src.step h'.src) hf hv,
    change_leaf C h' (hv.mul (h.src.step h'.src) hf), change_leaf C h hv,
    mul_leaf C (h.tgt.step h'.tgt) hf' (hv.pull h)]
  simp only [map_mul]

end OAI.NumberTheory.BSD.Horiz
