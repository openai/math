module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Arrows
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic

/-!
# Grid laws are equations

A typed grid over a closed domain satisfies `Laws` if every equation
of aligned edge expressions valid on all models passes over.
This allows generic proofs for ultralimits, images under a functor,
and descent through monomorphism and epimorphism criteria.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid
open Sheet Sheet.Arr Sheet.Ob

/-- A uniform arrow evaluator. -/
abbrev EdgeTerm (T : Tower) :=
  ∀ {C : Sheet}, [C.Linear KB] → Grid T C → C.Arr

variable {T : Tower} {C : Sheet}

/-- Expressions obtained by composing active edges, adding and using scalars.
Indexed by evaluator to simplify writing equations. -/
inductive Word (D : GridDom) : Face → HMat ℕ → Face → HMat ℕ → EdgeTerm T → Prop
  | edge {e : Edge T} : D.Active e →
      Word D e.srcF e.srcA e.tgtF e.tgtA (fun W => W.arrow e)
  | id {F A} : D.Node F → D.Valid A →
      Word D F A F A (fun W => (W.X F A).id)
  | sca {F A} : D.Node F → D.Valid A → (x : KB) →
      Word D F A F A (fun W => (W.X F A).sca x)
  | add {F A G B f g} : Word D F A G B @f → Word D F A G B @g →
      Word D F A G B (fun W => f W + g W)
  | comp {F A G B H R f g} : Word D G B H R @g → Word D F A G B @f →
      Word D F A H R (fun W => g W ⊚ f W)

variable {D : GridDom} {W V : Grid T C} {F G : Face} {A B : HMat ℕ} {f : EdgeTerm T}

namespace Word

theorem src (p : Word D F A G B @f) : D.Node F ∧ D.Valid A := by
  induction p with
  | edge e => exact ⟨e.srcF, e.srcA⟩
  | id n a | sca n a => exact ⟨n, a⟩
  | add _ _ _ ih | comp _ _ _ ih => exact ih

theorem tgt (p : Word D F A G B @f) (d : D.Closed) : D.Node G ∧ D.Valid B := by
  induction p with
  | edge e => exact ⟨e.tgtF, e.tgtA d⟩
  | id n a | sca n a => exact ⟨n, a⟩
  | add _ _ ih | comp _ _ ih => exact ih

theorem refines (p : Word D F A G B @f) : G.Refines F := by
  induction p with
  | edge e => cases e with
    | wall | mark => exact .refl _
    | res _ _ r => exact r
  | id | sca => exact .refl _
  | add _ _ ih => exact ih
  | comp _ _ k l => exact k.trans l

theorem on [C.Linear KB] (p : Word D F A G B @f) (w : W.Typed D) :
    f W :ₒ W.X F A ⟶ W.X G B := by
  induction p with
  | edge e => exact w e
  | id => wt
  | sca => exact sca_on ..
  | add _ _ k => exact ⟨k.src, k.tgt⟩
  | comp _ _ k l => exact k.comp l

theorem castTarget (p : Word D F A G B @f) {B'} (eq : B = B') : Word D F A G B' @f :=
  eq ▸ p

theorem wall (T : Tower) {p : Wall ℤ} (n : D.Node F) (a : D.Valid A) (s : D.Step p) :
    Word (T := T) D F A F (A + p.wt) (fun W => W.d F p A) :=
  .edge (.wall n a s)

theorem mark {t} (n : D.Node F) (a : D.Valid A) (b : D.Allows B) (ht : t ∈ T.H B) :
    Word (T := T) D F A F (A + B) (fun W => W.mark F B A t) :=
  .edge (.mark n a b ht)

theorem res (T : Tower) (n : D.Node F) (m : D.Node G) (r : G.Refines F)
    (a : D.Valid A) : Word (T := T) D F A G A (fun W => W.res F G A) :=
  .edge (.res n m r a)

variable [C.Linear KB]

/-- Naturality for local morphisms supported on a sieve of faces. -/
theorem natural_on (p : Word D F A G B @f) (w : W.Typed D) (v : V.Typed D)
    {s : Face → Prop} (down : ∀ ⦃I J : Face⦄, J.Refines I → s J → s I)
    (φ : Face → HMat ℕ → C.Arr)
    (ho : ∀ ⦃I H⦄, D.Node I → D.Valid H → s I → (φ I H :ₒ W.X I H ⟶ V.X I H))
    (he : ∀ ⦃e : Edge T⦄, D.Active e → s e.tgtF →
      φ e.tgtF e.tgtA ⊚ W.arrow e = V.arrow e ⊚ φ e.srcF e.srcA)
    (sg : s G) :
    φ G B ⊚ f W = f V ⊚ φ F A := by
  induction p with
  | edge e => exact he e sg
  | id n a =>
    have := ho n a sg
    rwₒ [id_comp, comp_id]
  | sca n a => rw [comp_sca _ (ho n a sg).src, sca_comp _ (ho n a sg).tgt]
  | add p q k l =>
    have := p.on w
    have := p.on v
    have := q.on w
    have := q.on v
    rwₒ [comp_add, add_comp, k sg, l sg]
  | comp p q k l =>
    rw [← comp_assoc, k sg, comp_assoc, l (down p.refines sg), comp_assoc]

theorem natural (p : Word D F A G B @f) (w : W.Typed D) (v : V.Typed D)
    {φ} (h : W.Hom D V φ) :
    φ G B ⊚ f W = f V ⊚ φ F A :=
  p.natural_on w v (s := fun _ => True) (fun _ _ _ _ => trivial)
    φ (fun _ _ n a _ => h.on n a) (fun _ e _ => h.comm e) trivial

end Word

variable [C.Linear KB] [T.BasicLaws]

theorem Laws.of_equations (d : D.Closed) (w : W.Typed D)
    (eqn : ∀ ⦃I A J B⦄ ⦃f g : EdgeTerm T⦄,
      Word D I A J B @f → Word D I A J B @g →
      (∀ {L : Sheet} [L.Linear KB] {Z : Grid T L}, Z.Laws D → f Z = g Z) →
      f W = g W) :
    W.Laws D where
  wall n := {
    on := fun a s => w.d n a s
    zero := fun a s h =>
      eqn ((Word.wall T n a s).castTarget (by rw [Wall.wt_zero h, add_zero])) (.id n a)
        (fun v => (v.wall n).zero a s h)
    add := fun a s t h =>
      eqn ((Word.wall T n a (d.wall.step_add s t)).castTarget (by rw [h.wt_add, add_assoc]))
        ((Word.wall T n (d.wall.step a s) t).comp (Word.wall T n a s))
        (fun v => (v.wall n).add a s t h)
    comm := fun a s t =>
      eqn ((Word.wall T n (d.wall.step a s) t).comp (Word.wall T n a s))
        (((Word.wall T n (d.wall.step a t) s).comp (Word.wall T n a t)).castTarget
          (add_right_comm ..))
        (fun v => (v.wall n).comm a s t)
  }
  mark n := {
    on := fun a b t => w.mark n a b t
    one := fun a =>
      eqn ((Word.mark n a d.zero T.one_mem).castTarget (add_zero _)) (.id n a)
        (fun v => (v.mark n).one a)
    add := fun a b s t =>
      eqn (Word.mark n a b (add_mem s t)) ((Word.mark n a b s).add (Word.mark n a b t))
        (fun v => (v.mark n).add a b s t)
    mul := fun {_ _ _ x y} a b c s t =>
      eqn ((Word.mark n a (d.add b c) (mul_comm x y ▸ T.mul_mem s t)).castTarget
          (add_assoc ..).symm)
        ((Word.mark n (d.valid_add a b) c t).comp (Word.mark n a b s))
        (fun v => (v.mark n).mul a b c s t)
    comm := fun a b s p =>
      eqn ((Word.mark n (d.wall.step a p) b s).comp (Word.wall T n a p))
        (((Word.wall T n (d.valid_add a b) p).comp (Word.mark n a b s)).castTarget
          (add_right_comm ..))
        (fun v => (v.mark n).comm a b s p)
  }
  linear n _ a x :=
    eqn ((Word.mark n a d.zero (T.scalar_mem x)).castTarget (add_zero _)) (.sca n a x)
      (fun v => v.linear n a x)
  res_on := w.res
  res_self n a :=
    eqn (Word.res T n n (.refl _) a) (.id n a) (fun v => v.res_self n a)
  res_trans n m k r s a :=
    eqn ((Word.res T m k s a).comp (Word.res T n m r a)) (Word.res T n k (s.trans r) a)
      (fun v => v.res_trans n m k r s a)
  res_d n m r a p :=
    eqn ((Word.res T n m r (d.wall.step a p)).comp (Word.wall T n a p))
      ((Word.wall T m a p).comp (Word.res T n m r a))
      (fun v => v.res_d n m r a p)
  res_mark n m r a b t :=
    eqn ((Word.res T n m r (d.valid_add a b)).comp (Word.mark n a b t))
      ((Word.mark m a b t).comp (Word.res T n m r a))
      (fun v => v.res_mark n m r a b t)

/-! ## Mono and epi criteria -/

/-- Outgoing maps into models jointly detect equality at each index. -/
theorem Laws.of_joint (d : D.Closed) (w : W.Typed D)
    (ext : ∀ ⦃F A⦄, D.Node F → D.Valid A →
      ∀ ⦃X f g⦄, (f :ₒ X ⟶ W.X F A) → (g :ₒ X ⟶ W.X F A) →
      (∀ ⦃V : Grid T C⦄, V.Laws D → ∀ ⦃φ⦄, W.Hom D V φ → φ F A ⊚ f = φ F A ⊚ g) →
      f = g) : W.Laws D := by
  apply Laws.of_equations d w
  intro I A J B f g p q eq
  apply ext (p.tgt d).1 (p.tgt d).2 (p.on w) (q.on w)
  intro V v φ h
  rw [p.natural w v.typed h, q.natural w v.typed h, eq v]

theorem Laws.of_mono (d : D.Closed) (w : W.Typed D) (v : V.Laws D)
    {φ} (h : W.Hom D V φ) (m : ∀ ⦃F A⦄, D.Node F → D.Valid A → (φ F A).Mono) :
    W.Laws D := by
  apply Laws.of_joint d w
  intro F A n a _ _ _ tf tg e
  have := h.on n a
  exact (m n a).cancel (by wt) (by wt) (e v h)

theorem Laws.of_epi (d : D.Closed) (w : W.Laws D) (v : V.Typed D)
    {φ} (h : W.Hom D V φ) (m : ∀ ⦃F A⦄, D.Node F → D.Valid A → (φ F A).Epi) :
    V.Laws D := by
  apply Laws.of_equations d v
  intro I A J B f g p q eq
  have := h.on p.src.1 p.src.2
  have := p.on v
  have := q.on v
  apply (m p.src.1 p.src.2).cancel (by wt) (by wt)
  rw [← p.natural w.typed v h, ← q.natural w.typed v h, eq w]

theorem Iso.laws {φ} (h : W.Iso D V φ) (d : D.Closed) (w : W.Laws D) (v : V.Typed D) :
    V.Laws D :=
  Laws.of_epi d w v h.toHom (fun _ _ n a => (h.iso n a).epi)

theorem Laws.sub [C.Reg] (w : W.Laws D) (d : D.Closed) {U} (u : W.Stable D U) :
    (W.sub U).Laws D :=
  Laws.of_mono d (w.typed.sub _) w (u.incl w.typed) (fun _ _ _ _ => incl_mono ..)

theorem Laws.quot [C.Coker] (w : W.Laws D) (d : D.Closed) {U} (u : W.Stable D U) :
    (W.quot U).Laws D :=
  Laws.of_epi d w (w.typed.quot _) (u.proj w.typed) (fun _ _ _ _ => proj_epi ..)

/-! ## Local criterion -/

/-- Constant at a face of a grid. -/
def atFace (W : Grid T C) (J : Face) : Grid T C :=
  W.reindex (fun _ => J) id

omit [T.BasicLaws] in
theorem Laws.atFace {N : Face → Prop} {J} (v : V.Laws { D with Node := N })
    (j : N J) : (V.atFace J).Laws D where
  wall _ := v.wall j
  mark _ := v.mark j
  linear _ := v.linear j
  res_on _ _ _ := v.res_on j j (.refl _)
  res_self _ := v.res_self j
  res_trans _ _ _ _ _ := v.res_trans j j j (.refl _) (.refl _)
  res_d _ _ _ := v.res_d j j (.refl _)
  res_mark _ _ _ := v.res_mark j j (.refl _)

/-- A typed grid satisfies the laws if projecting to anchor faces detects
arrows. Only compatibility with the projections has to be checked.
Intended for extension by sections; then choose `π` the evaluation family. -/
theorem Laws.of_anchor (d : D.Closed) (w : W.Typed D)
    {N : Face → Prop} (v : V.Laws { D with Node := N })
    (π : Face → Face → HMat ℕ → C.Arr)
    (on : ∀ ⦃F J A⦄, D.Node F → N J → J.Refines F → D.Valid A →
      (π F J A :ₒ W.X F A ⟶ V.X J A))
    (wall : ∀ ⦃F J A⦄ ⦃p : Wall ℤ⦄, D.Node F → N J → J.Refines F → D.Valid A → D.Step p →
      π F J (A + p.wt) ⊚ W.d F p A = V.d J p A ⊚ π F J A)
    (mark : ∀ ⦃F J A H t⦄, D.Node F → N J → J.Refines F → D.Valid A →
      D.Allows H → t ∈ T.H H →
      π F J (A + H) ⊚ W.mark F H A t = V.mark J H A t ⊚ π F J A)
    (res : ∀ ⦃F G J A⦄, D.Node F → D.Node G → N J → G.Refines F → J.Refines G → D.Valid A →
      π G J A ⊚ W.res F G A = π F J A)
    (ext : ∀ ⦃F A⦄, D.Node F → D.Valid A →
      ∀ ⦃X f g⦄, (f :ₒ X ⟶ W.X F A) → (g :ₒ X ⟶ W.X F A) →
      (∀ ⦃J⦄, N J → J.Refines F → π F J A ⊚ f = π F J A ⊚ g) → f = g) :
    W.Laws D := by
  apply Laws.of_equations d w
  intro F A G B f g p q eq
  apply ext (p.tgt d).1 (p.tgt d).2 (p.on w) (q.on w)
  intro J j r
  have vl : (V.atFace J).Laws D := v.atFace j
  have natural {f : EdgeTerm T} (p : Word D F A G B @f) :
      π G J B ⊚ f W = f (V.atFace J) ⊚ π F J A := by
    refine p.natural_on w vl.typed (s := J.Refines) (fun _ _ h k => k.trans h)
      (fun F => π F J) (fun _ _ n a s => on n j s a) ?_ r
    intro e h s
    cases h with
    | wall n a p => exact wall n j s a p
    | mark n a b t => exact mark n j s a b t
    | @res I K R n m l a =>
      change π K J R ⊚ W.res I K R = V.res J J R ⊚ π I J R
      rw [res n m j l s a, v.res_self j a, id_comp (on n j (s.trans l) a).tgt]
  rw [natural p, natural q, eq vl]

end OAI.NumberTheory.BSD.RADCOM.C05.Grid
