module

public import OAI.NumberTheory.BSD.C07.Horiz.Diag
public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.AG.Marks.API
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.C03.Faithful

/-!
# Action laws of horizontal modules

Consequences of the main interfaces in Plain and Diag:

* comparison iso abbreviations;
* naturality for marker actions;
* multiplication and marker laws on unary literal bundles;
* the one-axis operation `C07.horizOp` intertwined by `diag`.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open RankCircuits.EC ShaFiniteness ShaFiniteness.Stage AC Function Lit

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)
  {ι : Type} {i j : Axis} {I J : Scope} {U V W D : Width}

namespace Horiz

/-! ## Comparison isomorphisms -/

abbrev split₂Iso [PlainAPI] {I' U'} (h : Parts₂ I I' J U U' V) :=
  (split₂ C E I I' J U U' V).toIso ((plainLaws C E).split₂_bijective h)

abbrev changeIso [PlainAPI] {M} (h : Changed I J U V M) :=
  (change C E I J U V M).toIso ((plainLaws C E).change_bijective h)

abbrev unaryIso [UnaryAPI] {w} (h : Unary i U w) :=
  (unary C E i U w).toIso (unary_bijective C E h)

abbrev splitIso [DiagAPI] [Fintype ι] {s : ι → Scope} {u} (h : Parts s J u W) :=
  (split C E s J u W).toIso (split_bijective C E h)

abbrev diagIso [DiagAPI] [Finite ι] {z : ι → Axis} {c} (h : Diag z J c W) :=
  (diag C E z J c W).toIso (diag_bijective C E h)

theorem plain_goodPD [PlainAPI] (h : UniformDiv J) : (plain C E J).GoodPD :=
  fun _ hw hp => (plainLaws C E).good ⟨⟨h, hw⟩, hp⟩

variable {E}

/-! ## Naturality -/

theorem Valid.raw (h : Valid J U) : RawWidth true U :=
  h.good.1.toAGWidth.toRawWidth

theorem Valid.ok_pluck [OKAPI] (h : Valid J U) {s} (hs : s ∈ marks E U) :
    OK E U (pluck s) 0 :=
  Horiz.ok_pluck h.raw hs

section
variable [PlainAPI]

theorem act_fiber (h : Step J U V D) {s} (hs : s ∈ marks E D) :
    ((plain C E J).act U V s).fiber = mul C E J U V (pluck s) :=
  ((plainLaws C E).mul_pluck h hs).symm

variable [OKAPI]

theorem unary_act [UnaryAPI] {a b} (h : Unary i U a) (h' : Unary i V b)
    {s} (hs : s ∈ marks E ((b - a) • i.sq)) :
    unary C E i V b ∘ᵦ (plain C E {i}).act U V s =
      Zop C E i a b s ∘ᵦ unary C E i U a := by
  apply Bundle.Hom.ext_fiber
  rw [Bundle.Hom.comp_fiber, Bundle.Hom.comp_fiber, act_fiber C (h.step h') hs,
    Zop_fiber C h.div hs]
  exact unary_mul C h h' ((h.step h').valid.ok_pluck hs)

variable [MarkAPI]

theorem change_act {M U' V'} (h : Changed I J U V M) (h' : Changed I J U' V' M)
    {s} (hs : s ∈ marks E (U' - U)) :
    change C E I J U' V' M ∘ᵦ (plain C E I).act U U' s =
      (plain C E J).act V V' (pullM M s) ∘ᵦ change C E I J U V M := by
  have g := h'.sub h
  have hm : pullM M s ∈ marks E (V' - V) :=
    g.pull ▸ pullM_mem_marks g.good g.src.good.1 hs
  have he : pluck (pullM M s) = fun n => pullM M (pluck s n) :=
    funext (pluck_pullM h.good.toRatBlock s)
  apply Bundle.Hom.ext_fiber
  rw [Bundle.Hom.comp_fiber, Bundle.Hom.comp_fiber, act_fiber C (h.src.step h'.src) hs,
    act_fiber C (h.tgt.step h'.tgt) hm, he]
  exact (plainLaws C E).change_mul h h' (g.src.ok_pluck hs)

theorem split₂_act {I' U₁ U₁' V₁ U₂ U₂' V₂}
    (h₁ : Parts₂ I I' J U₁ U₁' V₁) (h₂ : Parts₂ I I' J U₂ U₂' V₂)
    {s t} (hs : s ∈ marks E (U₂ - U₁)) (ht : t ∈ marks E (U₂' - U₁')) :
    split₂ C E I I' J U₂ U₂' V₂ ∘ᵦ (plain C E J).act V₁ V₂ (s * t) =
      (plain C E I).act U₁ U₂ s ⊗ₕᵦ (plain C E I').act U₁' U₂' t ∘ᵦ
      split₂ C E I I' J U₁ U₁' V₁ := by
  have g := h₂.sub h₁
  have hm : s * t ∈ marks E (V₂ - V₁) := g.add ▸ mul_mem_sections hs ht
  apply Bundle.Hom.ext_fiber
  rw [Bundle.Hom.comp_fiber, Bundle.Hom.comp_fiber, Bundle.Hom.tens_fiber,
    act_fiber C (h₁.valid.step h₂.valid) hm, act_fiber C (h₁.left.step h₂.left) hs,
    act_fiber C (h₁.right.step h₂.right) ht, map_mul]
  exact (plainLaws C E).split₂_mul h₁ h₂ (g.left.ok_pluck hs) (g.right.ok_pluck ht)

variable [DiagAPI] [Fintype ι]

theorem split_act {s : ι → Scope} {u v}
    (h : Parts s J u U) (h' : Parts s J v V)
    {t : ι → MarkVal} (ht : ∀ i, t i ∈ marks E (v i - u i)) :
    split C E s J v V ∘ᵦ (plain C E J).act U V (∏ i, t i) =
      Bundle.Hom.tensor (fun i => (plain C E (s i)).act (u i) (v i) (t i)) ∘ᵦ
        split C E s J u U := by
  have g := h'.sub h
  have hm : ∏ i, t i ∈ marks E (V - U) :=
    g.sum ▸ prod_mem_sections (fun i _ => ht i)
  have he := fun i => act_fiber C ((h.validAt i).step (h'.validAt i)) (ht i)
  apply Bundle.Hom.ext_fiber
  rw [Bundle.Hom.comp_fiber, Bundle.Hom.comp_fiber, Bundle.Hom.tensor_fiber,
    act_fiber C (h.valid.step h'.valid) hm, funext he, map_prod]
  exact split_mul C h h' fun i => (g.validAt i).ok_pluck (ht i)

theorem diag_act [UnaryAPI] {z : ι → Axis} {a b}
    (h : Diag z J a U) (h' : Diag z J b V)
    {t : ι → MarkVal} (ht : ∀ i, t i ∈ marks E ((b i - a i) • (z i).sq)) :
    diag C E z J b V ∘ᵦ (plain C E J).act U V (∏ i, t i) =
      Bundle.Hom.tensor (fun i => Zop C E (z i) (a i) (b i) (t i)) ∘ᵦ
        diag C E z J a U := by
  have g := (h'.sub h).parts
  have hm : ∏ i, t i ∈ marks E (V - U) :=
    g.sum ▸ prod_mem_sections (fun i _ => ht i)
  apply Bundle.Hom.ext_fiber
  rw [Bundle.Hom.comp_fiber, Bundle.Hom.comp_fiber, Bundle.Hom.tensor_fiber,
    act_fiber C (h.valid.step h'.valid) hm,
    funext (fun i => Zop_fiber C (h.div i) (ht i)), map_prod]
  exact diag_mul C h h' fun i => (g.validAt i).ok_pluck (ht i)

end

/-! ## Unary multiplication -/

theorem unary_sq (hi : i.div = true) (a : ℚ) : Unary i (a • i.sq) a := ⟨hi, rfl⟩

theorem valid_sq (hi : i.div = true) (a : ℚ) : Valid {i} (a • i.sq) := (unary_sq hi a).valid

theorem step_sq (hi : i.div = true) (a b : ℚ) :
    Step {i} (a • i.sq) (b • i.sq) ((b - a) • i.sq) := (unary_sq hi a).step (unary_sq hi b)

section
open Obj Filter

variable {a b c : ℚ} {f g : ℕ+ → MarkVal} {d e : Budget ⊤}

theorem OK.mul_sq [OKAPI] (hf : OK E ((b - a) • i.sq) f d)
    (hg : OK E ((c - b) • i.sq) g e) :
    OK E ((c - a) • i.sq) (f * g) (d + e) := by
  rw [← sub_add_sub_cancel c b a, add_comm (c - b), add_smul]
  exact hf.mul hg

variable [UnaryAPI]

theorem Zmul_integral (hi : i.div = true) (hf : OK E ((b - a) • i.sq) f d) :
    (Z C a).Integral (C.tw d (Z C b)) (Zmul C E i a b f) := by
  rw [Zmul_def]
  exact C.integral rfl (Zmat_cost hi hf)

private theorem Zmul_sq (hi : i.div = true) (hf : OK E ((b - a) • i.sq) f d) :
    Zmul C E i a b f ∘ₒ (unary C E i (a • i.sq) a).fiber =
      (unary C E i (b • i.sq) b).fiber ∘ₒ mul C E {i} (a • i.sq) (b • i.sq) f :=
  (unary_mul C (unary_sq hi _) (unary_sq hi _) hf).symm

private theorem cancel_sq (E : Geo) (hi : i.div = true) (a : ℚ)
    {b : ℚ} {s t : (Z C a).fiber ⟶ₒ (Z C b).fiber}
    (he : s ∘ₒ (unary C E i (a • i.sq) a).fiber =
          t ∘ₒ (unary C E i (a • i.sq) a).fiber) : s = t :=
  (Hom.cancel_right
    ((unary C E i _ _).bijective_fiber (unary_bijective C E (unary_sq hi a))).2).mp he

variable [PlainAPI]

theorem Zmul_congr (hi : i.div = true) (hf : OK E ((b - a) • i.sq) f d)
    (he : f =ᶠ[dlarge] g) :
    Zmul C E i a b f = Zmul C E i a b g := by
  apply cancel_sq C E hi a
  rw [Zmul_sq C hi hf, Zmul_sq C hi (hf.congr he),
    (plainLaws C E).mul_congr (step_sq hi a b) hf he]

variable [OKAPI]

theorem Zmul_zero (E : Geo) (hi : i.div = true) (a b : ℚ) :
    Zmul C E i a b 0 = 0 := by
  have hf : OK E ((b - a) • i.sq) 0 0 := .zero (valid_sq hi _).raw
  apply cancel_sq C E hi a
  rw [Zmul_sq C hi hf, Hom.zero_comp,
    (plainLaws C E).mul_zero (valid_sq hi _) (valid_sq hi _), Hom.comp_zero]

theorem Zmul_one (E : Geo) (hi : i.div = true) (a : ℚ) :
    Zmul C E i a a 1 = (Z C a).fiber.id := by
  have hf : OK E ((a - a) • i.sq) 1 0 := by
    rw [sub_self, zero_smul]
    exact ok_one E
  apply cancel_sq C E hi a
  rw [Zmul_sq C hi hf, (plainLaws C E).mul_one (valid_sq hi a), Hom.comp_id, Hom.id_comp]

theorem Zmul_add (hi : i.div = true) (hf : OK E ((b - a) • i.sq) f d)
    (hg : OK E ((b - a) • i.sq) g e) :
    Zmul C E i a b (f + g) = Zmul C E i a b f + Zmul C E i a b g := by
  apply cancel_sq C E hi a
  rw [Hom.add_comp,
    Zmul_sq C hi ((hf.mono le_sup_left).add (hg.mono le_sup_right)),
    Zmul_sq C hi hf, Zmul_sq C hi hg, (plainLaws C E).mul_add (step_sq hi a b) hf hg,
    Hom.comp_add]

theorem Zmul_comp (hi : i.div = true) (hf : OK E ((b - a) • i.sq) f d)
    (hg : OK E ((c - b) • i.sq) g e) :
    Zmul C E i b c g ∘ₒ Zmul C E i a b f = Zmul C E i a c (f * g) := by
  apply cancel_sq C E hi a
  rw [Hom.assoc, Zmul_sq C hi hf, ← Hom.assoc, Zmul_sq C hi hg, Hom.assoc,
    (plainLaws C E).mul_comp (step_sq hi a b) (step_sq hi b c) hf hg,
    Zmul_sq C hi (hf.mul_sq hg)]

theorem Zop_zero (E : Geo) (hi : i.div = true) (a b : ℚ) :
    Zop C E i a b 0 = 0 := by
  apply Bundle.Hom.ext_fiber
  rw [Zop_fiber C hi (Submodule.zero_mem _), map_zero, Zmul_zero C E hi, Bundle.Hom.zero_fiber]

theorem Zop_add (hi : i.div = true)
    {s t} (hs : s ∈ marks E ((b - a) • i.sq)) (ht : t ∈ marks E ((b - a) • i.sq)) :
    Zop C E i a b (s + t) = Zop C E i a b s + Zop C E i a b t := by
  apply Bundle.Hom.ext_fiber
  rw [Zop_fiber C hi (Submodule.add_mem _ hs ht), Bundle.Hom.add_fiber, map_add,
    Zop_fiber C hi hs, Zop_fiber C hi ht]
  exact Zmul_add C hi ((valid_sq hi _).ok_pluck hs) ((valid_sq hi _).ok_pluck ht)

variable [MarkAPI]

theorem Zop_one (E : Geo) (hi : i.div = true) (a : ℚ) :
    Zop C E i a a 1 = (Z C a).id := by
  have hs : (1 : MarkVal) ∈ marks E ((a - a) • i.sq) := by
    rw [sub_self, zero_smul]
    exact one_mem_sections E true
  apply Bundle.Hom.ext_fiber
  rw [Zop_fiber C hi hs, map_one, Zmul_one C E hi, Bundle.id_fiber]

theorem Zop_comp (hi : i.div = true)
    {s t} (hs : s ∈ marks E ((b - a) • i.sq)) (ht : t ∈ marks E ((c - b) • i.sq)) :
    Zop C E i b c t ∘ᵦ Zop C E i a b s = Zop C E i a c (s * t) := by
  have hm : s * t ∈ marks E ((c - a) • i.sq) := by
    rw [← sub_add_sub_cancel c b a, add_comm (c - b), add_smul]
    exact mul_mem_sections hs ht
  apply Bundle.Hom.ext_fiber
  rw [Bundle.Hom.comp_fiber, Zop_fiber C hi hs, Zop_fiber C hi ht,
    Zop_fiber C hi hm, map_mul]
  exact Zmul_comp C hi ((valid_sq hi _).ok_pluck hs) ((valid_sq hi _).ok_pluck ht)

theorem Zop_one_heq (E : Geo) (hi : i.div = true) {u v} (he : u = v) :
    HEq (Zop C E i u v 1) (Z C u).id := by
  subst he
  exact heq_of_eq (Zop_one C E hi _)

end
end Horiz

/-! ## The one-axis operation -/

namespace C07

open Horiz
variable [Finite ι]

open Classical in
/-- The axis `i` is the geometric label, acting on variable `k`. -/
def horizOp (i : Axis) (k : ι) (a b : ι → ℚ) (s : MarkVal) :
    horizObj C a ⟶ᵦ horizObj C b :=
  Bundle.Hom.tensor (fun l => Zop C E i (a l) (b l) (if l = k then s else 1))

theorem horizOp_def [dec : DecidableEq ι] (i : Axis) (k : ι) (a b : ι → ℚ) (s : MarkVal) :
    horizOp C E i k a b s =
    Bundle.Hom.tensor (fun l => Zop C E i (a l) (b l) (if l = k then s else 1)) := by
  rw [Subsingleton.elim dec (Classical.typeDecidableEq ι)]
  rfl

variable [PlainAPI] [UnaryAPI] [MarkAPI] [OKAPI]
variable {E} {k : ι} {a b : ι → ℚ}

theorem horizOp_eq_tensor (hi : i.div = true) (he : ∀ l, l ≠ k → a l = b l)
    {s : MarkVal} {f : ∀ l, Z C (a l) ⟶ᵦ Z C (b l)}
    (hk : f k = Zop C E i (a k) (b k) s)
    (h : ∀ l, l ≠ k → HEq (f l) (Z C (a l)).id) :
    horizOp C E i k a b s = Bundle.Hom.tensor f := by
  classical
  rw [horizOp_def]
  refine congrArg Bundle.Hom.tensor (funext fun l => ?_)
  by_cases hl : l = k
  · subst l
    rw [ite_eq_left rfl, hk]
  rw [ite_eq_right hl]
  exact eq_of_heq ((Zop_one_heq C E hi (he _ hl)).trans (h l hl).symm)

theorem horizOp_rename (hi : i.div = true) (hj : j.div = true)
    (hc : i.color = j.color) (he : ∀ l, l ≠ k → a l = b l)
    {s} (hs : s ∈ marks E ((b k - a k) • i.sq)) :
    horizOp C E j k a b (pullM (FMat.single i j 1) s) = horizOp C E i k a b s := by
  classical
  rw [horizOp_def C E i]
  apply horizOp_eq_tensor C hj he
  · rw [ite_eq_left rfl]
    exact (Zop_rename C hi hj hc hs).symm
  · intro l hl
    rw [ite_eq_right hl]
    exact Zop_one_heq C E hi (he l hl)

end C07

namespace Horiz

open C07

theorem diag_act_single [PlainAPI] [UnaryAPI] [DiagAPI] [MarkAPI] [OKAPI]
    [Finite ι] {z : ι → Axis} {a b} {E : Geo}
    (h : Diag z J a U) (h' : Diag z J b V)
    {k : ι} (he : ∀ l, l ≠ k → a l = b l)
    {s} (hs : s ∈ marks E ((b k - a k) • (z k).sq)) :
    diag C E z J b V ∘ᵦ (plain C E J).act U V s =
    horizOp C E (z k) k a b s ∘ᵦ diag C E z J a U := by
  classical
  let := Fintype.ofFinite ι
  have ht : ∀ l, (if l = k then s else 1) ∈ marks E ((b l - a l) • (z l).sq) := by
    intro l
    by_cases hl : l = k
    · subst l
      rwa [ite_eq_left rfl]
    rw [ite_eq_right hl, he l hl, sub_self, zero_smul]
    exact one_mem_sections E true
  have hm := diag_act C h h' ht
  have e : (∏ l, if l = k then s else 1) = s := by simp
  rw [e] at hm
  rw [hm]
  symm
  refine congrArg (· ∘ᵦ _) (horizOp_eq_tensor C (h.div k) he ?_ ?_)
  · rw [ite_eq_left rfl]
  · intro l hl
    rw [ite_eq_right hl]
    exact Zop_one_heq C E (h.div l) (he l hl)

end Horiz
end OAI.NumberTheory.BSD
