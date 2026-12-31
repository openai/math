module

public import OAI.NumberTheory.Langlands.Fock.Palette.Print
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Comparisons on footprints

Approach: read wires and associativity high in the levels. For
constructing displayed comparison isomorphisms use line compatibility.
Hinges on `Ladder.Tests` (tail detection and tail lifting between diagrams
with footprints).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

open _root_.CategoryTheory DG Filter
open scoped Ac

variable {X : Type} {tick : X → X → Type} {K : Shape} {A : DGCat.{0}}

/-- Evaluation levels in a diagram category. -/
structure Ladder (tick : X → X → Type) (K : Shape) (A : DGCat.{0}) where
  v : X → K.Obj
  step : ∀ (T : Diag K A) {x y}, tick x y → (T.ob (v x) ⟶ T.ob (v y))

namespace Ladder

variable (l : Ladder tick K A) {E : Ac.{0}}

abbrev line (T : Diag K A) {x y} (e : tick x y) := cord (l.step T e)

/-- Binary operation compatible on levels and lines. -/
structure Mix (P : Bia A A A) (M : Bia A (K ⤇ A) (K ⤇ A)) : Prop where
  obj (i T x) : (M.obj i T).ob (l.v x) = P.obj i (T.ob (l.v x))
  tip (p t x) : (M.twin p t).tip (l.v x) = P.twin p (t.tip (l.v x))
  step (i T) {x y} (e : tick x y) :
    l.line (M.obj i T) e = P.twin (.id i) (l.line T e)

variable [Preorder X] (j : E ⥤ A.Obj)

/-- High evaluations in essential image. -/
def High (T : Diag K A) : Prop :=
  ∀ᶠ x in atTop, ∃ i p, Chart j i (T.ob (l.v x)) p

structure Tests : Prop where
  detect {T U} (t : l.High j T) (u : l.High j U)
      {p q : Cord (K ⤇ A)}
      (s : p.src = T) (s' : q.src = T) (g : p.tgt = U) (g' : q.tgt = U)
      (eq : ∀ᶠ x in atTop, p.tip (l.v x) = q.tip (l.v x)) : p = q
  lift {T U} (t : l.High j T) (u : l.High j U)
      (p : X → Cord A)
      (k : ∀ᶠ x in atTop, (p x).Links (T.ob (l.v x)) (U.ob (l.v x)))
      (h : ∀ᶠ z in atTop, ∀ ⦃x y⦄, z ≤ x → z ≤ y → ∀ e : tick x y,
        l.line T e ≫ₛ p y = p x ≫ₛ l.line U e) :
    ∃ a : Cord (K ⤇ A), a.Links T U ∧ ∀ᶠ x in atTop, a.tip (l.v x) = p x

variable {V : Type} {wire : V → V → Type}
    (b : Palette wire (K ⤇ A)) (w : Wallpaper E wire tick)

/-- Footprints. -/
structure Marks where
  ink : V → X → Cord A
  chart (s) : ∀ᶠ x in atTop, Chart j (w.row s x) ((b.obj s).ob (l.v x)) (ink s x)
  arrow {s t} (r : wire s t) : ∀ᶠ x in atTop,
    Plots j (ink s x) (ink t x) (w.here r x) ((b.line r).tip (l.v x))
  line (s) : ∀ᶠ z in atTop, ∀ ⦃x y⦄, z ≤ x → z ≤ y → ∀ e : tick x y,
    Plots j (ink s x) (ink s y) (w.line s e) (l.line (b.obj s) e)

variable {l j b w}

namespace Marks

variable (c : l.Marks j b w)
    {M : Bia A (K ⤇ A) (K ⤇ A)}
    {m} (P : Weft j m) (f : w.Move m)

include c in
lemma high (s) : l.High j (b.obj s) :=
  (c.chart s).mono fun _ h => ⟨_,_,h⟩

include c in
lemma high_mix (h : l.Mix P.prod M) (i s) :
    l.High j (M.obj (j.obj i) (b.obj s)) :=
  (c.chart s).mono fun _ k => by rw [h.obj]; exact ⟨_,_,P.mul (chart_plain _ _) k⟩

def Comparison (i : E) (s : V) (a : Cord (K ⤇ A)) : Prop :=
  ∀ᶠ x in atTop, Plots j
    (P.join i (w.row s x) (plain j i) (c.ink s x))
    (c.ink (f.dest i s) x)
    (f.cmp i s x)
    (a.tip (l.v x))

lemma compare
    (test : l.Tests j) (h : l.Mix P.prod M) (v : f.Valid) (i s) :
    ∃ a : Cord (K ⤇ A), a.Links (M.obj (j.obj i) (b.obj s)) (b.obj (f.dest i s)) ∧
      c.Comparison P f i s a := by
  let T := M.obj (j.obj i) (b.obj s)
  let U := b.obj (f.dest i s)
  let Ok x (p : Cord A) :=
    p.Links (T.ob (l.v x)) (U.ob (l.v x)) ∧
    Plots j (P.join i (w.row s x) (plain j i) (c.ink s x))
      (c.ink (f.dest i s) x) (f.cmp i s x) p
  have raw : ∀ᶠ x in atTop, ∃ p, Ok x p := by
    filter_upwards [v.isIso i s, c.chart s, c.chart (f.dest i s)] with x hx left right
    unfold Ok T
    rw [h.obj]
    exact (P.mul (chart_plain ..) left).lift right hx
  classical
  let p x := if e : ∃ p, Ok x p then e.choose else Cord.id (T.ob (l.v x))
  have ok : ∀ᶠ x in atTop, Ok x (p x) :=
    raw.mono fun x e => by unfold p; rw [dite_eq_left e]; exact e.choose_spec
  obtain ⟨a,u,g⟩ := test.lift (c.high_mix P h i s) (c.high (f.dest i s))
    p (ok.mono fun _ h => h.1) (by
      obtain ⟨z,e⟩ := v.line i s
      filter_upwards [eventually_ge_atTop z,
        c.line s, c.line (f.dest i s), eventually_forall_ge_atTop.mpr ok]
        with y hy r d k x x' hx hx' f
      rw [h.step]
      exact Plots.ext
        ((P.map (chart_plain ..).id (r hx hx' f)).seq (k x' hx').2)
        ((k x hx).2.seq (d hx hx' f))
        (e (hy.trans hx) (hy.trans hx') f))
  refine ⟨a,u,?_⟩
  unfold Comparison
  filter_upwards [ok,g] with x hx e
  rw [e]
  exact hx.2

variable {P f}

/-- Comparison satisfies footprints. -/
def Good (P : Weft j m) (t : b.Tint j f M) : Prop :=
  ∀ i s, c.Comparison P f i s (t.atWire i s)

lemma tint (test : l.Tests j) (h : l.Mix P.prod M) (v : f.Valid) :
    ∃ t : b.Tint j f M, c.Good P t := by
  choose a u g using c.compare P f test h v
  refine ⟨⟨a, u, ?_⟩, g⟩
  intro i k s t m r
  refine test.detect (c.high_mix P h i s) (c.high (f.dest k t))
    rfl (u i s).src (u k t).tgt rfl ?_
  filter_upwards [c.arrow r, c.arrow (f.send m r), g k t, g i s, v.send m r] with x hr ht hk hi eq
  rw [Cord.tip_seq (M.twin ..) _ (u k t).src.symm,
      Cord.tip_seq _ (b.line _) (u i s).tgt, h.tip]
  exact Plots.ext
    ((P.map (plots_plain j m) hr).seq hk)
    (hi.seq ht) eq

/-- The footprint associativity equation implies the displayed one. -/
lemma tinted (test : l.Tests j)
    {m₁ m₂ m₃ m₄} {P : Weft j m₁} {Q : Weft j m₂} {R : Weft j m₃} {S : Weft j m₄}
    {α : ∀ i k r : E, IsoA (m₂ (m₁ i k) r) (m₄ i (m₃ k r))}
    {a} (plot : P.AssocPlots Q R S α a)
    {f : w.Move m₂} {g : w.Move m₃} {h : w.Move m₄}
    (cmp : Wallpaper.Assoc (m₁ := m₁) f g h α)
    {F G H : Bia A (K ⤇ A) (K ⤇ A)}
    (mq : l.Mix Q.prod F) (ms : l.Mix S.prod H)
    {q : b.Tint j f F} {r : b.Tint j g G} {s : b.Tint j h H}
    (gq : c.Good Q q) (gr : c.Good R r) (gs : c.Good S s)
    {d : A.Obj → A.Obj → Diag K A → Cord (K ⤇ A)}
    (link : ∀ i k T, (d i k T).Links
      (F.obj (P.prod.obj i k) T) (H.obj i (G.obj k T)))
    (tip : ∀ i k T x, (d i k T).tip (l.v x) = a i k (T.ob (l.v x))) :
    b.Tinted P q r s d := by
  intro i k v
  obtain ⟨z,e⟩ := cmp i k v
  refine ⟨z, ?_⟩
  have p₁ := q.link (m₁ i k) v
  have p₂ := (P.chart i k).links.twin (Cord.links_id (b.obj v)) F
  have p₃ := link (j.obj i) (j.obj k) (b.obj v)
  have p₄ := (Cord.links_id (j.obj i)).twin (r.link k v) H
  have p₅ := s.link i (g.dest k v)
  refine test.detect (c.high_mix Q mq (m₁ i k) v) (c.high (h.dest i (g.dest k v)))
    p₁.src p₂.src rfl p₅.tgt ?_
  filter_upwards [gq (m₁ i k) v, gr k v, gs i (g.dest k v),
    c.chart v, c.arrow z, e] with x qx rx sx cx zx ex
  rw [Cord.tip_seq _ (b.line _) p₁.tgt,
    Cord.tip_seq _ _ (p₂.align (p₃.seq (p₄.seq p₅))),
    Cord.tip_seq _ _ (p₃.align (p₄.seq p₅)),
    Cord.tip_seq _ _ (p₄.align p₅),
    mq.tip, Cord.tip_id, tip, ms.tip]
  have dx := plot (chart_plain j i) (chart_plain j k) cx
  rw [P.join_plain] at dx
  exact Plots.ext (qx.seq zx)
    ((Q.map_id (P.chart i k).arrow cx.id).seq
      (dx.seq ((S.map (chart_plain j i).id rx).seq sx))) (by rw [Mor.aid_seq]; exact ex)

end Marks
end Ladder
end OAI.NumberTheory.Langlands.Fock
