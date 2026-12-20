module

public import OAI.NumberTheory.EllipticRank.ANG.Studio
public import OAI.NumberTheory.EllipticRank.ANG.Raw.Product
public import OAI.NumberTheory.EllipticRank.LEX.Join

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open LEX.Env Filter
variable {x : E.Ω → A} {y : E.Ω → B} {k l : Sector ι}

namespace Typed

lemma mono (h : Typed k x) (le : k ≤ l) : Typed l x :=
  ⟨h.on_, h.hue.mono fun _ m => m.mono le⟩

lemma by_eq (h : Typed k x) (e : ∀ u v, x u = x v → y u = y v) : Typed k y :=
  ⟨h.on_.of e, h.hue.mono fun _ m => m.by_eq (fun _ _ => e _ _)⟩

lemma map (h : Typed k x) (f : A → B) : Typed k (fun u => f (x u)) :=
  h.by_eq fun _ _ => congrArg f

lemma constant (a : A) : Typed k (fun _ : E.Ω => a) :=
  ⟨.const _, .of_forall fun _ => .const fun _ _ => rfl⟩

lemma const (e : ∀ u v, x u = x v) : Typed k x :=
  (constant ()).by_eq fun u v _ => e u v

lemma pair (h : Typed k x) (j : Typed k y) : Typed k (fun u => (x u,y u)) := by
  refine ⟨h.on_.map₂ j.on_ Prod.mk,?_⟩
  filter_upwards [h.hue,j.hue] with c h j
  exact h.by_pair j fun _ _ => congrArg₂ Prod.mk

lemma by_pair {z : E.Ω → D} (h : Typed k x) (j : Typed k y)
    (e : ∀ u v, x u = x v → y u = y v → z u = z v) : Typed k z :=
  (h.pair j).by_eq fun _ _ g => e _ _ (congrArg Prod.fst g) (congrArg Prod.snd g)

lemma zero [Zero A] : Typed k (0 : E.Ω → A) := constant 0

lemma neg [Neg A] (h : Typed k x) : Typed k (-x) := h.map _

lemma add [Add A] {y : E.Ω → A} (h : Typed k x) (j : Typed k y) : Typed k (x + y) :=
  h.by_pair j fun _ _ => congrArg₂ (·+·)

lemma sub [Sub A] {y : E.Ω → A} (h : Typed k x) (j : Typed k y) : Typed k (x - y) :=
  h.by_pair j fun _ _ => congrArg₂ (·-·)

lemma mul [Mul A] {y : E.Ω → A} (h : Typed k x) (j : Typed k y) : Typed k (x * y) :=
  h.by_pair j fun _ _ => congrArg₂ (·*·)

lemma sum {I : Type} [AddCommMonoid A] {s : Finset I} {x : I → E.Ω → A}
    (h : ∀ i ∈ s, Typed k (x i)) : Typed k (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma tuple {I : Type} [Finite I] {V : I → Type} (x : ∀ i, E.Ω → V i)
    (h : ∀ i, Typed k (x i)) : Typed k (fun u i => x i u) := by
  refine ⟨On.pi (fun i => (h i).on_), ?_⟩
  filter_upwards [eventually_all.mpr (fun i => (h i).hue)] with c g
  exact Hue.pi g

lemma pi {I : Type} [Finite I] {V : I → Type} {x : E.Ω → ∀ i, V i}
    (h : ∀ i, Typed k (fun u => x u i)) : Typed k x :=
  tuple (fun i u => x u i) h

end Typed

section Transfer
variable {F : LEX.Env} {c d : F.Chart}

private lemma hue_union [DecidableEq F.Spot] (a : Wind.Chart F.S ι)
    {x : F.Ω → A} (g : Disjoint c d) (m : Uses c x) :
    Hue a (gallery (c ∪ d)) k (x ∘ LEX.Env.Chart.emb (c ∪ d)) ↔
    Hue a (gallery c) k (x ∘ c.emb) := by
  have e : (x ∘ LEX.Env.Chart.emb (c ∪ d)) ∘ (LEX.Env.Chart.join g).send =
      (x ∘ c.emb) ∘ Prod.fst := by
    rw [← LEX.Env.Chart.join_fst g]
    exact funext fun z => (m.emb _).symm
  apply ((hue_rename a (c.ctx.prod d.ctx) (LEX.Env.Chart.ctx (c ∪ d))
    (LEX.Env.Chart.join g) (x ∘ LEX.Env.Chart.emb (c ∪ d))).symm).trans
  rw [e]
  exact (hue_prod a c.ctx d.ctx ((x ∘ c.emb) ∘ Prod.fst)).trans
    (hue_fst a (gallery c) (gallery d) (x ∘ c.emb))

lemma hue_superset (a : Wind.Chart F.S ι)
    {x : F.Ω → A} (m : Uses c x) (s : c ⊆ d) :
    Hue a (gallery d) k (x ∘ d.emb) ↔ Hue a (gallery c) k (x ∘ c.emb) := by
  classical
  rw [← Finset.union_sdiff_of_subset s]
  exact hue_union a Finset.disjoint_sdiff m

end Transfer

lemma Typed.every {c : E.lex.Chart} (h : Typed k x) (m : Uses c x) :
    Hue E.a (gallery c) k (x ∘ c.emb) := by
  classical
  obtain ⟨d,m',j⟩ := (h.on_.charts.and h.hue).exists
  exact (hue_superset _ m (Finset.subset_union_left (s₂ := d))).mp
    ((hue_superset _ m' Finset.subset_union_right).mpr j)

lemma hue_spot {F : LEX.Env} {c : F.Chart} {p : F.Spot}
    (a : Wind.Chart F.S ι) (m : p ∈ c) (f : p.Sym → A) :
    Hue a (gallery c) k ((f ∘ p.sym) ∘ c.emb) ↔ Hue a p.st k f := by
  rw [show (f ∘ p.sym) ∘ c.emb = f ∘ c.ctx.sym ⟨p,m⟩ from
    funext fun z => congrArg f (LEX.Env.Chart.emb_at m z)]
  exact hue_sym a c.ctx ⟨p,m⟩ f

lemma Typed.spot {p : E.lex.Spot} (g : ∀ᶠ c in E.lex.charts, p ∈ c)
    {f : p.Sym → A} (h : Hue E.a p.st k f) :
    Typed k (f ∘ p.sym) := by
  refine ⟨On.iff_canvas.mpr ?_, g.mono (fun _ m => (hue_spot _ m f).mpr h)⟩
  rw [canvas_univ]
  exact g.mono fun _ m => (Uses.spot m).map f

end OAI.NumberTheory.EllipticRank.ANG
