module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Clauses

/-!
# Raw trace calculus

Closure under logical operations. Uniformly over environments.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

namespace Trace

open Filter Raw

universe u v

structure Env where
  X : World → Type u
  enc (w : World) : X w → w.raw.R

def Fn (Γ : Env) (f : ∀ w, Γ.X w → w.raw.R) : Prop :=
  ∃ s, ∀ᶠ w in World.sound, ∀ x, f w x = w.raw.act s (Γ.enc w x)

def Rel (Γ : Env) (p : ∀ w, Γ.X w → Prop) : Prop :=
  ∃ s, ∀ᶠ w in World.sound, ∀ x, p w x ↔ w.raw.act s (Γ.enc w x) = w.raw.unit

variable {Γ : Env.{u}} {Δ : Env.{v}}
variable {f g : ∀ w, Γ.X w → w.raw.R} {p q : ∀ w, Γ.X w → Prop}

lemma Fn.congr (hf : Fn Γ f) (e : ∀ᶠ w in World.sound, ∀ x, f w x = g w x) :
    Fn Γ g := by
  obtain ⟨s,h⟩ := hf
  refine ⟨s, ?_⟩
  filter_upwards [h, e] with _ h e x
  rw [← e, h]

lemma Rel.congr (h : Rel Γ p) (e : ∀ᶠ w in World.sound, ∀ x, p w x ↔ q w x) :
    Rel Γ q := by
  obtain ⟨s,h⟩ := h
  refine ⟨s, ?_⟩
  filter_upwards [h, e] with _ h e x
  rw [← e, h]

private lemma term_symbol (t : Tm Sym) :
    ∃ s, ∀ᶠ w in World.sound, ∀ z, w.raw.eval z z t = w.raw.act s z := by
  let s : Sym := fun z => standard.eval z z t
  let c : Clause Sym := ([(.x,.y)], [(t,.act s .x)])
  have h : standard.Has c := by
    intro x y
    simpa only [c, Model.ClauseAt, List.mem_singleton, forall_eq, exists_eq_left, Model.eval] using
      show x = y → standard.eval x y t = standard.act s x from by
        rintro rfl; rfl
  refine ⟨s, ?_⟩
  filter_upwards [World.clause c h] with w hw z
  have hz := hw z z
  simpa only [c, Model.ClauseAt, List.mem_singleton, forall_eq, exists_eq_left, Model.eval, true_implies] using hz

private lemma term_fn (t : Tm Sym) :
    Fn Γ (fun w x => w.raw.eval (Γ.enc w x) (Γ.enc w x) t) := by
  obtain ⟨s,h⟩ := term_symbol t
  exact ⟨s,h.mono fun _ hw _ => hw _⟩

lemma Fn.enc : Fn Γ Γ.enc := term_fn .x

lemma Fn.unit : Fn Γ (fun w _ => w.raw.unit) := term_fn .unit

lemma Fn.pair (hf : Fn Γ f) (hg : Fn Γ g) :
    Fn Γ (fun w x => w.raw.pair (f w x) (g w x)) := by
  obtain ⟨s,h⟩ := hf; obtain ⟨t,k⟩ := hg
  apply (term_fn (.pair (.act s .x) (.act t .x))).congr
  filter_upwards [h,k] with w h k x
  rw [h, k]; rfl

lemma Fn.fst (hf : Fn Γ f) :
    Fn Γ (fun w x => w.raw.fst (f w x)) := by
  obtain ⟨t,h⟩ := hf
  apply (term_fn (.fst (.act t .x))).congr
  filter_upwards [h] with w h x
  rw [h]; rfl

lemma Fn.snd (hf : Fn Γ f) :
    Fn Γ (fun w x => w.raw.snd (f w x)) := by
  obtain ⟨t,h⟩ := hf
  apply (term_fn (.snd (.act t .x))).congr
  filter_upwards [h] with w h x
  rw [h]; rfl

lemma Fn.act (s : Sym) (hf : Fn Γ f) :
    Fn Γ (fun w x => w.raw.act s (f w x)) := by
  obtain ⟨t,h⟩ := hf
  apply (term_fn (.act s (.act t .x))).congr
  filter_upwards [h] with w h x
  rw [h]; rfl

lemma Fn.pull {g : ∀ w, Δ.X w → Γ.X w} (hf : Fn Γ f)
    (hg : Fn Δ (fun w y => Γ.enc w (g w y))) :
    Fn Δ (fun w y => f w (g w y)) := by
  obtain ⟨s,h⟩ := hf
  exact (hg.act s).congr (h.mono fun _ hw _ => (hw _).symm)

lemma clauseImp (a b c d : Tm Sym)
    (h : ∀ x y, standard.eval x y a = standard.eval x y b →
                standard.eval x y c = standard.eval x y d) :
    ∀ᶠ w in World.sound, ∀ x y, w.raw.eval x y a = w.raw.eval x y b →
                w.raw.eval x y c = w.raw.eval x y d := by
  have e := World.clause ([(a,b)],[(c,d)])
  simp only [Model.Has, Model.ClauseAt, List.mem_singleton, forall_eq, exists_eq_left] at e
  exact e h

open Classical in
def bit (b : Prop) : Tree :=
  if b then .nil else .pair .nil .nil

lemma bit_spec (b : Prop) : bit b = Tree.nil ↔ b := by
  by_cases h : b <;> simp [bit, h]

lemma Fn.eq (hf : Fn Γ f) (hg : Fn Γ g) :
    Rel Γ (fun w x => f w x = g w x) := by
  obtain ⟨s,hs⟩ := hf; obtain ⟨t,ht⟩ := hg
  let u : Sym := fun z => bit (s z = t z)
  have h := clauseImp (.act s .x) (.act t .x) (.act u .x) .unit
    (fun _ _ => (bit_spec _).2)
  have h' := clauseImp (.act u .x) .unit (.act s .x) (.act t .x)
    (fun _ _ => (bit_spec _).1)
  refine ⟨u, ?_⟩
  filter_upwards [hs,ht,h,h'] with w hs ht h h' x
  rw [hs,ht]
  exact ⟨h (Γ.enc w x) default, h' (Γ.enc w x) default⟩

lemma Rel.pull {g : ∀ w, Δ.X w → Γ.X w} (hp : Rel Γ p)
    (hg : Fn Δ (fun w y => Γ.enc w (g w y))) :
    Rel Δ (fun w y => p w (g w y)) := by
  obtain ⟨s,h⟩ := hp
  exact ((hg.act s).eq .unit).congr (h.mono fun _ hw _ => (hw _).symm)

lemma Rel.top : Rel Γ (fun _ _ => True) :=
  (Fn.unit.eq .unit).congr (by simp)

lemma Rel.and (hp : Rel Γ p) (hq : Rel Γ q) :
    Rel Γ (fun w x => p w x ∧ q w x) := by
  obtain ⟨s,h⟩ := hp; obtain ⟨t,k⟩ := hq
  apply (((Fn.enc.act s).pair (Fn.enc.act t)).eq (Fn.unit.pair .unit)).congr

  filter_upwards [h,k] with w h k x
  rw [h,k]
  constructor
  · intro e
    exact ⟨(w.solid _ _).1.symm.trans ((congrArg w.raw.fst e).trans (w.solid _ _).1),
      (w.solid _ _).2.symm.trans ((congrArg w.raw.snd e).trans (w.solid _ _).2)⟩
  · exact fun ⟨e,e'⟩ => _root_.congr (congrArg _ e) e'

lemma Rel.not (hp : Rel Γ p) :
    Rel Γ (fun w x => ¬ p w x) := by
  obtain ⟨s,h⟩ := hp
  let u : Sym := fun z => bit (s z ≠ Tree.nil)
  let l : List (Tm Sym × Tm Sym) :=
    [(.act s .x, .unit), (.act u .x, .unit)]
  have k := World.clause ([],l)
  have k' := World.clause (l,[])
  simp only [Model.Has, Model.ClauseAt, l, List.mem_cons, List.not_mem_nil, or_false,
    IsEmpty.forall_iff, implies_true, true_implies, or_and_right, exists_or, exists_eq_left,
    false_and, exists_false, or_imp, forall_and, forall_eq, Model.eval] at k k'
  specialize k (fun z _ => (em (s z = Tree.nil)).imp id (bit_spec _).2)
  specialize k' (fun z _ e => ((bit_spec (s z ≠ Tree.nil)).1 e.2) e.1)
  refine ⟨u, ?_⟩
  filter_upwards [h,k,k'] with w h k k' x
  rw [h]
  exact ⟨fun e => (k (Γ.enc w x) default).resolve_left e,
    fun e e' => k' (Γ.enc w x) default ⟨e',e⟩⟩

lemma Rel.imp (hp : Rel Γ p) (hq : Rel Γ q) :
    Rel Γ (fun w x => p w x → q w x) :=
  (hp.and hq.not).not.congr (by simp)

lemma Rel.iff (hp : Rel Γ p) (hq : Rel Γ q) :
    Rel Γ (fun w x => p w x ↔ q w x) :=
  ((hp.imp hq).and (hq.imp hp)).congr (by simp only [← iff_iff_implies_and_implies]; simp)

lemma Rel.or (hp : Rel Γ p) (hq : Rel Γ q) :
    Rel Γ (fun w x => p w x ∨ q w x) :=
  (hp.not.imp hq).congr (by simp only [or_iff_not_imp_left]; simp)

lemma Rel.bot : Rel Γ (fun _ _ => False) :=
  Rel.top.not.congr (by simp)

lemma Rel.const (p : Prop) : Rel Γ (fun _ _ => p) := by
  by_cases h : p
  · exact Rel.top.congr (by simp [h])
  · exact Rel.bot.congr (by simp [h])

def Env.more (Γ : Env) : Env where
  X w := Γ.X w × w.raw.R
  enc w x := w.raw.pair (Γ.enc w x.1) x.2

lemma Rel.exRaw {p : ∀ w, Γ.X w → w.raw.R → Prop}
    (hp : Rel Γ.more (fun w x => p w x.1 x.2)) :
    Rel Γ (fun w x => ∃ y, p w x y) := by
  obtain ⟨s,h⟩ := hp
  let v : Sym := fun z =>
    (Classical.epsilon (α := standard.R) fun y => s (Tree.pair z y) = Tree.nil)
  let t : Sym := fun z => s (Tree.pair z (v z))

  refine ⟨t, ?_⟩
  have k := clauseImp (.act s (.pair .x .y)) .unit (.act t .x) .unit
  specialize k (fun z y e =>
    Classical.epsilon_spec (p := fun y : standard.R => s (Tree.pair z y) = Tree.nil) ⟨y,e⟩)
  have k' := clauseImp (.act t .x) .unit (.act s (.pair .x (.act v .x))) .unit
    (fun _ _ => id)
  filter_upwards [h,k,k'] with w h k k' x
  constructor
  · exact fun ⟨y,hy⟩ => k (Γ.enc w x) y ((h (x,y)).1 hy)
  · exact fun e => ⟨w.raw.act v _, (h (x,_)).2 (k' (Γ.enc w x) default e)⟩

lemma Fn.moreCtx : Fn Γ.more (fun w x => Γ.enc w x.1) :=
  Fn.enc.fst.congr (Eventually.of_forall fun w _ => (w.solid _ _).1)
lemma Fn.moreVar : Fn Γ.more (fun _ x => x.2) :=
  Fn.enc.snd.congr (Eventually.of_forall fun w _ => (w.solid _ _).2)

end Trace

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
