module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Regional
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellDress

/-!
# Strict estimates and support

Useful glue predicate for the bounded-arity step of sharp estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4
open Log

variable {I J : Type}

/-- Globalize a regional property using locality. -/
lemma Regional.locally {P : ∀ {J : Type}, (J → I) → Prop} (h : Regional P)
    (e : Locally P) : P id :=
  let ⟨_,_,p,g⟩ := e.on_fibers
  h.join id p g

variable (C : Context)

/-- Good matrix, plus support on (spread of) s. -/
structure Promo (b : Budget I) (s : I → Set ℝ)
    {X Y : I → Raw C.R.A} (f : ∀ i, X i ⟶ Y i) : Prop where
  good : C.R.plot.Good b (fun i => (f i).matrix)
  over (i) : (f i).over (C.inBlock (s i))

namespace Promo
variable {C} {b : Budget I} {s : I → Set ℝ}
variable {X Y Z : I → Raw C.R.A} {f g : ∀ i, X i ⟶ Y i}

lemma comp {g : ∀ i, Y i ⟶ Z i} (hf : Promo C b s f) (hg : Promo C b s g) :
    Promo C b s (fun i => f i ≫ g i) :=
  ⟨hg.good.mul hf.good,fun i => (hf.over i).comp (hg.over i)⟩

lemma add (hf : Promo C b s f) (hg : Promo C b s g) :
    Promo C b s (fun i => f i + g i) :=
  ⟨hf.good.add hg.good,fun i => (hf.over i).add (hg.over i)⟩

lemma neg (hf : Promo C b s f) :
    Promo C b s (fun i => -f i) :=
  ⟨hf.good.neg,fun i => (hf.over i).neg⟩

lemma sub (hf : Promo C b s f) (hg : Promo C b s g) :
    Promo C b s (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma congr (hf : Promo C b s f) (e : ∀ i, f i = g i) :
    Promo C b s g := funext e ▸ hf

lemma enlarge (hf : Promo C b s f) {t : I → Set ℝ} (e : ∀ i, s i ⊆ t i) :
    Promo C b t f :=
  ⟨hf.good,fun i _ _ => C.inBlock_mono (e i) (hf.over i _ _)⟩

lemma reindex (hf : Promo C b s f) (r : J → I) :
    Promo C (b.comp r) (s ∘ r) (fun j => f (r j)) :=
  ⟨hf.good.reindex r .rfl,fun _ => hf.over _⟩

lemma regional :
    Regional (fun r => Promo C (b.comp r) (s ∘ r) (fun j => f (r j))) where
  join r p e := ⟨(Regional.good _ b (fun i => (f i).matrix)).join r p (fun k => (e k).good),
    fun i => (e (p i)).over ⟨i,rfl⟩⟩

lemma locally (h : Locally (fun r => Promo C (b.comp r) (s ∘ r) (fun j => f (r j)))) :
    Promo C b s f :=
  regional.locally h

lemma vp {S : I → Set ℝ} (e : ∀ i, S i = C.model.spread (s i))
    {X Y : VP C.R.plot b (fun i => C.R.palette.live (S i))}
    (hx : X.IsConcrete) (hy : Y.IsConcrete) (f : X ⟶ Y) :
    Promo C b s f.raw := by
  refine ⟨(VP.good_iff_concrete hx hy _).mp f.good,fun i => ?_⟩
  simpa only [e] using f.over i

end Promo

namespace Ribbon

/-- Compact scalar family on the indicated support set. -/
structure Pocket (b : Budget I) (s : I → Set ℝ) (X : I → Ribbon) : Prop extends Ctrl C b.u X where
  scalar (i) : (X i).coeff = 1
  bounds : BoundedCard s
  axes (i) : (X i).axes C ⊆ s i
  support (i) : s i ⊆ C.model.axes

namespace Pocket
variable {C} {b : Budget I} {s : I → Set ℝ} {X Y : I → Ribbon}

lemma compact (h : Pocket C b s X) : Compact C X :=
  h.bounds.mono h.axes

lemma reindex (h : Pocket C b s X) (r : J → I) :
    Pocket C (b.comp r) (s ∘ r) (X ∘ r) :=
  ⟨h.toCtrl.comp _,fun _ => h.scalar _,h.bounds.pull _,fun _ => h.axes _,fun _ => h.support _⟩

lemma congr (h : Pocket C b s X) (e : ∀ i, X i = Y i) :
    Pocket C b s Y :=
  funext e ▸ h

lemma mono (h : Pocket C b s X) {t} (c : BoundedCard t) (w : ∀ i, t i ⊆ C.model.axes)
    (e : ∀ i, s i ⊆ t i) :
    Pocket C b t X :=
  ⟨h.toCtrl,h.scalar,c,fun i => (h.axes i).trans (e i),w⟩

variable {P : ∀ {J : Type}, (J → I) → Prop}

lemma locally₂ (hx : Pocket C b s X) (hy : Pocket C b s Y)
    (h : ∀ (V : WX C) (r : V.α → I), let W := V.pull id (b.comp r)
      ∀ [Nonempty W.α], (∀ i, W.range i = s (r i)) →
      (∀ i, W.support i = C.model.spread (s (r i))) →
      ∀ p q : W.Pose, p.Lays (X ∘ r) → q.Lays (Y ∘ r) → P r) :
    Locally P :=
  local_pose₂ hx.bounds hx.support hx.toCtrl hy.toCtrl
    (Or.inr (by simp [hx.scalar])) (Or.inr (by simp [hy.scalar])) hx.axes hy.axes h

lemma locally (hx : Pocket C b s X)
    (h : ∀ (V : WX C) (r : V.α → I), let W := V.pull id (b.comp r)
      ∀ [Nonempty W.α], (∀ i, W.range i = s (r i)) →
      (∀ i, W.support i = C.model.spread (s (r i))) →
      ∀ p : W.Pose, p.Lays (X ∘ r) → P r) :
    Locally P :=
  hx.locally₂ hx (fun V r _ ra su p _ a _ => h V r ra su p a)

end Pocket
end Ribbon
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
