module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Stripe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Glow.Trim
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Span

/-!
# Prior-strip interpolation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ArithmeticIntersections FundamentalCurve TimeGroup Filter
open scoped NNReal _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [GalCompact K] [BorelSpace K] {q : LieQuotient K} {t u : ℝ}

namespace Stripe
variable (a : Stripe q t)

def anchor : Anchor K :=
  Anchor.ofProfile a.f (.of_forall fun _ => a.gentle.continuous.continuousAt)
    a.gentle.onLevel.cylindrical

lemma nonneg : 0 ≤ a.anchor := a.f.nonneg

def tag : Pole K := Pole.anchor a.anchor

lemma tag_valid : Pole.Valid q a.tag :=
  (Pole.valid_anchor _).mpr ⟨a.gentle.onLevel,a.nonneg⟩

lemma depth : a.tag.depth = a.f :=
  (Pole.depth_anchor a.nonneg).trans (by ext; rfl)

lemma width : Pole.width a.tag = t := (Pole.width_anchor _).trans a.mass

private lemma join {p : Pole K} (hp : Pole.Valid q p) (h : Apart p.depth a.f) :
    p ⊔ a.tag = p + a.tag := by
  apply Prod.ext
  · change p.1 ⊔ 0 = _ + 0
    exact (sup_eq_left.mpr hp.nonneg.1).trans (add_zero _).symm
  ext x
  change p.2 x ⊔ a.f x = p.2 x + a.f x
  rw [← Pole.depth_apply hp.nonneg x]
  rcases h x with hx|hx
  · rw [hx,zero_add]; exact sup_eq_right.mpr (a.f.nonneg x)
  · rw [hx,add_zero]; exact sup_eq_left.mpr (p.depth.nonneg x)

omit [Group K] [GalCompact K] [BorelSpace K] in
private lemma apart_sup {f g k : Profile K} (h : Apart f k) (j : Apart g k) :
    Apart (f ⊔ g) k := by
  intro x
  by_cases hz : k x = 0
  · right; exact hz
  left
  change f x ⊔ g x = 0
  rw [(h x).resolve_right hz,(j x).resolve_right hz,sup_idem]

end Stripe

open scoped Ac

namespace Stripe
variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K] [PriorAPI]
  {q : LieQuotient T.K} (X : Deck q) (hx : 0 ≤ X.w)
include hx

lemma prior_meet {p} (hp : Pole.Valid q p) (a : Stripe q t) :
    X.prior (p ⊔ a.tag) = X.prior p ⊓ X.ker a.f :=
  (X.prior_sup hx hp a.tag_valid).trans (congrArg _ (X.prior_anchor hx a.nonneg))

lemma extinct {p} (hp : Pole.Valid q p) (a : Stripe q t)
    (ha : Apart p.depth a.f) (size : X.w ≤ Pole.width p + t) :
    X.prior p ⊓ X.ker a.f = ⊥ := by
  rw [← a.prior_meet X hx hp]
  apply X.prior_bot hx (hp.sup a.tag_valid)
  rwa [a.join hp ha,map_add,a.width]

lemma extinguish {x : El X.space} {n : ℕ} (a : Fin n → Stripe q t)
    (sep : Pairwise (fun i j => Apart (a i).f (a j).f))
    (dead : ∀ i, x ∈ X.ker (a i).f)
    {p} (hp : Pole.Valid q p) (live : x ∈ X.prior p)
    (ha : ∀ i, Apart p.depth (a i).f)
    (size : X.w ≤ Pole.width p + n * t) : x = 0 := by
  induction n generalizing p with
  | zero =>
    rw [X.prior_bot hx hp (by simpa using size)] at live
    exact Sb.mem_bot.mp live
  | succ n ih =>
    refine ih (a ∘ Fin.succ)
      (fun _ _ e => sep (Fin.succ_injective _ |>.ne e))
      (fun _ => dead _) (hp.sup (a 0).tag_valid) ?_ (fun i => ?_) ?_
    · rw [prior_meet X hx hp]; exact ⟨live,dead _⟩
    · rw [Pole.depth_sup,depth]
      exact apart_sup (ha _) (sep (Ne.symm (Fin.succ_ne_zero _)))
    · rw [join _ hp (ha _),map_add,width]
      push_cast at size
      linarith

lemma pure {x : El X.space} {n : ℕ} (a : Fin n → Stripe q t)
    (sep : Pairwise (fun i j => Apart (a i).f (a j).f))
    (dead : ∀ i, x ∈ X.ker (a i).f) (size : X.w ≤ n * t) : x = 0 :=
  extinguish X hx a sep dead .zero (by rw [X.prior_zero hx]; trivial)
    (fun _ x => Or.inl (Pole.depth_apply (le_refl _) _)) (by simpa)

end Stripe

open ED ED.Torsion ArithmeticIntersections FundamentalCurve ArithmeticGeometry.Langlands.Script Filter
open scoped Ac _root_.Topology

attribute [local instance] scriptScalar tensorScalar stageSea openSea

variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {χ : Chime T.K d}

namespace Glow

variable {D : Desire T} (g : Glow D.q χ (Pole.width D.M))

variable [HaveManyScalars] [SecondCountableTopology T.K]

def Attached {Z} {t} (p : g.Port Z) (a : Stripe D.q t) : Prop :=
  p.slot = a.slot

variable [ParadeAPI]

omit [T.Valid] in
lemma Attached.len {Z t} {p : g.Port Z} {a : Stripe D.q t} (h : g.Attached p a) :
    Langlands.len B.R.G Z = t := by
  rw [p.len_eq, show p.slot = _ from h]
  exact a.gentle.onLevel.mass_drop.trans a.mass

variable [SetupPricesAPI] [PennantAPI]

omit [ParadeAPI] [SecondCountableTopology T.K] in
lemma Attached.ker {Z t} {p : g.Port Z} {a : Stripe D.q t} (h : g.Attached p a) (i) :
    (p.read i).ker = (g.deck i).ker a.f := by
  rw [p.ker_read, show p.slot = _ from h]
  rfl

variable [PriorAPI]

lemma split {n : ℕ} (hn : 0 < n) {Z : Fin n → B.R.G} (p : ∀ i, g.Port (Z i))
    {a : Fin n → Stripe D.q (Pole.width D.M/n)}
    (sep : Pairwise (fun i j => Apart (a i).f (a j).f))
    (h : ∀ i, g.Attached (p i) (a i)) :
    ∃ c : BiproData.On Z g.master.space, c.proj = fun i => (p i).read g.root := by
  have size : n * (Pole.width D.M/n) = g.master.w := by
    rw [g.width,mul_div_cancel₀ _ (by positivity)]
  apply cuts
  · intro x hx
    refine Stripe.pure g.master g.master_pos.le a sep (fun i => ?_) size.ge
    exact ((h i).ker g g.root) ▸ (Mor.mem_ker.mpr (hx i))
  · have e := fun i => (h i).len g
    rw [← Sb.rk_top, g.master.top_rk g.master_pos.le]
    simp only [e, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,size]

variable [Division.Laws] [PencilExtension.{0}] {R : Rates T.K}

omit [PriorAPI] [SecondCountableTopology T.K] [SetupPricesAPI] [PennantAPI] in
lemma attach (price : g.Prices R) {t} (a : Stripe D.q t) :
    ∃ (Z : B.R.G) (p : g.Port Z), g.Attached p a := by
  obtain ⟨p,h,-⟩ := g.port (price.ok a.gentle a.narrow) (.refl _)
  exact ⟨_,_,h⟩

lemma latched (price : g.Prices R) {t} (ht : 0 < t) (ho : t ≤ 1)
    (a : Stripe D.q t) (h : Apart (trim D t).depth a.f) :
    ∃ p : g.Port (g.strip t).obj, g.Attached p a ∧
      (g.strip t).incl ≫ₐ p.read g.root = aid _ := by
  have size : g.master.w ≤ Pole.width (trim D t) + t := by
    rw [g.width,width_trim,sub_add_cancel]
  have ok : g.OK a.slot := price.ok a.gentle a.narrow
  let l := g.strip t
  let k := g.eval g.root a.slot
  have ej : l ⊓ k.ker = ⊥ :=
    (congrArg _ (g.eval_ker ok g.root)).trans
      (a.extinct g.master g.master_pos.le (valid_trim ho) h size)
  have hm : (l.incl ≫ₐ k).Monic := by
    refine Mor.monic_iff.mpr fun x hx => ?_
    rw [Mor.seq_apply] at hx
    apply Mor.monic_iff.mp l.incl_monic
    apply Sb.mem_bot.mp
    rw [← ej]
    exact ⟨l.incl_mem x,Mor.mem_ker.mpr hx⟩
  have eq : len B.R.G (g.screen g.root a.slot) = len B.R.G l.obj :=
    (g.mass ok _).trans ((a.gentle.onLevel.mass_drop.trans a.mass).trans
      (g.strip_rk ht.le ho).symm)
  have iso : (l.incl ≫ₐ k).IsIso := by
    rw [(len_faithful _).isIso_iff,(len_faithful _).monic_iff.mp hm,eq]
    exact ⟨rfl,rfl⟩
  obtain ⟨p,hp,e⟩ := g.port ok iso.iso.symm
  refine ⟨_,hp,?_⟩
  rw [e, ← Mor.seq_assoc]
  exact iso.iso.hom_inv

end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
