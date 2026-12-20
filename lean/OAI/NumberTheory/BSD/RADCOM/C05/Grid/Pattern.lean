module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Operations

/-!
# Exactness patterns in grid rigidity

Internal API. Package the three kinds of left-exactness columns required
for grids: wall pencils, marker pencils, cutting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet
open scoped Classical

/-- Test for grid left exactness, based at a given node and width. -/
inductive Pattern (T : Tower)
  | cut (w : Wall ℤ)
  | wall (w v : Wall ℤ)
  | mark (H : HMat ℕ) (x y : T.A)

variable {k : Kinds} {T : Tower} {C : Sheet}
variable {s : Shape k} {rw : Bool}

namespace Pattern

inductive Valid (s : Shape k) (rw : Bool) (F : Face) : Pattern T → Prop
  | cut {w} : s.Step rw w → s.Node (insert w F) → w ∉ F → Valid s rw F (.cut w)
  | wall {w v} : s.Step rw w → s.Step rw v → w.Alt v → Valid s rw F (.wall w v)
  | mark {H x y} : s.Allows H → H.Step → T.Pencil H x y → Valid s rw F (.mark H x y)

variable (p : Pattern T) (W : Grid T C) (F : Face) (A : HMat ℕ)

def left : C.Arr :=
  match p with
  | .cut w => W.d F w A
  | .wall w v => (W.d F w A).pair (W.d F v A)
  | .mark H x y => (W.mark F H A x).pair (W.mark F H A y)

def right : C.Arr :=
  match p with
  | .cut w => W.res F (insert w F) (A+w.wt)
  | .wall w v => (-W.d F v (A+w.wt)).copair (W.d F w (A+v.wt))
  | .mark H x y => (-W.mark F H (A+H) y).copair (W.mark F H (A+H) x)

def Lex : Prop :=
  (p.left W F A).Mono ∧ Exact (p.left W F A) (p.right W F A)

def tgtF : Face :=
  match p with
  | .cut w => insert w F
  | _ => F

def tgtA : HMat ℕ :=
  match p with
  | .cut w => A + w.wt
  | .wall w v => A + w.wt + v.wt
  | .mark H _ _ => A + H + H

def mid : C.Ob :=
  match p with
  | .cut w => W.X F (A+w.wt)
  | .wall w v => W.X F (A+w.wt) ⊞ W.X F (A+v.wt)
  | .mark H _ _ => W.X F (A+H) ⊞ W.X F (A+H)

def middle (f : Face → HMat ℕ → C.Arr) : C.Arr :=
  match p with
  | .cut w => f F (A+w.wt)
  | .wall w v => f F (A+w.wt) ⊞ f F (A+v.wt)
  | .mark H _ _ => f F (A+H) ⊞ f F (A+H)

theorem left_shift (B : HMat ℕ) :
    p.left (W.shift B) F A = p.left W F (B+A) := by cases p <;> rfl

theorem right_shift (B : HMat ℕ) :
    p.right (W.shift B) F A = p.right W F (B+A) := by
  cases p <;> simp [right, add_assoc]

variable {p W F A} {Z : Grid T C} {f g : Face → HMat ℕ → C.Arr}

theorem Valid.target (hp : p.Valid s rw F) (hf : s.Node F) (ha : s.Valid rw A) :
    s.Node (p.tgtF F) ∧ s.Valid rw (p.tgtA A) := by
  cases hp with
  | cut hs hn => exact ⟨hn, ha.add hs.valid_wt⟩
  | wall hs ht => exact ⟨hf, (ha.add hs.valid_wt).add ht.valid_wt⟩
  | mark hs => exact ⟨hf, (ha.add (hs.valid rw)).add (hs.valid rw)⟩

theorem Valid.middle_on (hp : p.Valid s rw F) (hf : s.Node F) (ha : s.Valid rw A)
    (h : W.Hom (s.dom rw) Z f) :
    p.middle F A f :ₒ p.mid W F A ⟶ p.mid Z F A := by
  cases hp with
  | cut hs => exact h.on hf (ha.add hs.valid_wt)
  | wall hs ht => exact (h.on hf (ha.add hs.valid_wt)).plus (h.on hf (ha.add ht.valid_wt))
  | mark hs => exact (h.on hf (ha.add (hs.valid rw))).plus (h.on hf (ha.add (hs.valid rw)))

theorem Valid.middle_mono (hp : p.Valid s rw F) (ha : s.Valid rw A)
    (h : ∀ ⦃B⦄, s.Valid rw B → (f F B).Mono) : (p.middle F A f).Mono := by
  cases hp with
  | cut hs => exact h (ha.add hs.valid_wt)
  | wall hs ht => exact (h (ha.add hs.valid_wt)).plus (h (ha.add ht.valid_wt))
  | mark hs => exact (h (ha.add (hs.valid rw))).plus (h (ha.add (hs.valid rw)))

theorem Valid.middle_short (hp : p.Valid s rw F) (ha : s.Valid rw A)
    (h : ∀ ⦃B⦄, s.Valid rw B → ShortExact (f F B) (g F B)) :
    ShortExact (p.middle F A f) (p.middle F A g) := by
  cases hp with
  | cut hs => exact h (ha.add hs.valid_wt)
  | wall hs ht => exact (h (ha.add hs.valid_wt)).plus (h (ha.add ht.valid_wt))
  | mark hs => exact (h (ha.add (hs.valid rw))).plus (h (ha.add (hs.valid rw)))

theorem Valid.middle_zero (hp : p.Valid s rw F) (ha : s.Valid rw A)
    (e : ∀ ⦃B⦄, s.Valid rw B → (g F B).src = (f F B).tgt)
    (h : ∀ ⦃B⦄, s.Valid rw B → ∀ x, g F B (f F B x) = 0)
    (x : C.El) : p.middle F A g (p.middle F A f x) = 0 := by
  have plus {B D} (hb : s.Valid rw B) (hd : s.Valid rw D) :
      (g F B ⊞ g F D) ((f F B ⊞ f F D) x) = 0 := by
    rw [Arr.plus_apply (f F B), Arr.plus_zip (e hb) (e hd), h hb, h hd]
    simp
  cases hp with
  | cut hs => exact h (ha.add hs.valid_wt) x
  | wall hs ht => exact plus (ha.add hs.valid_wt) (ha.add ht.valid_wt)
  | mark hs => exact plus (ha.add (hs.valid rw)) (ha.add (hs.valid rw))

theorem Valid.left_on (hp : p.Valid s rw F) (hf : s.Node F) (ha : s.Valid rw A)
    (t : W.Typed (s.dom rw)) :
    p.left W F A :ₒ W.X F A ⟶ p.mid W F A := by
  cases hp with
  | cut hs => exact t.d hf ha hs
  | wall hs ht => exact (t.d hf ha hs).pair (t.d hf ha ht)
  | mark hs _ P => exact (t.mark hf ha hs P.left).pair (t.mark hf ha hs P.right)

theorem Valid.right_on (hp : p.Valid s rw F) (hf : s.Node F) (ha : s.Valid rw A)
    (t : W.Typed (s.dom rw)) :
    p.right W F A :ₒ p.mid W F A ⟶ W.X (p.tgtF F) (p.tgtA A) := by
  cases hp with
  | cut hs hn =>
      exact t.res hf hn (.of_subset (Finset.subset_insert ..)) (ha.add hs.valid_wt)
  | @wall w v hs ht =>
      have u := t.d hf (ha.add ht.valid_wt) hs
      rw [add_right_comm] at u
      exact (t.d hf (ha.add hs.valid_wt) ht).neg.copair u
  | mark hs _ P =>
      exact (t.mark hf (ha.add (hs.valid rw)) hs P.right).neg.copair
        (t.mark hf (ha.add (hs.valid rw)) hs P.left)

theorem Valid.left_comm (hp : p.Valid s rw F) (hf : s.Node F) (ha : s.Valid rw A)
    (t : W.Typed (s.dom rw)) (u : Z.Typed (s.dom rw)) (h : W.Hom (s.dom rw) Z f) :
    p.middle F A f ⊚ p.left W F A = p.left Z F A ⊚ f F A := by
  cases hp with
  | cut hs => exact h.d hf ha hs
  | wall hs ht =>
      simp only [middle, left]
      rw [Arr.plus_pair
          ((t.d hf ha hs).tgt.trans (h.on hf (ha.add hs.valid_wt)).src.symm)
          ((t.d hf ha ht).tgt.trans (h.on hf (ha.add ht.valid_wt)).src.symm),
        h.d hf ha hs, h.d hf ha ht, Arr.pair_comp
          ((u.d hf ha hs).src.trans (u.d hf ha ht).src.symm)]
  | mark hs _ P =>
      simp only [middle, left]
      have ff := (h.on hf (ha.add (hs.valid rw))).src.symm
      rw [Arr.plus_pair ((t.mark hf ha hs P.left).tgt.trans ff)
          ((t.mark hf ha hs P.right).tgt.trans ff),
        h.mark hf ha hs P.left, h.mark hf ha hs P.right,
        Arr.pair_comp ((u.mark hf ha hs P.left).src.trans (u.mark hf ha hs P.right).src.symm)]

theorem Valid.right_comm (hp : p.Valid s rw F) (hf : s.Node F) (ha : s.Valid rw A)
    (t : W.Typed (s.dom rw)) (u : Z.Typed (s.dom rw)) (h : W.Hom (s.dom rw) Z f) :
    f (p.tgtF F) (p.tgtA A) ⊚ p.right W F A = p.right Z F A ⊚ p.middle F A f := by
  cases hp with
  | cut hs hn =>
      exact h.res hf hn (.of_subset (Finset.subset_insert ..)) (ha.add hs.valid_wt)
  | wall hs ht =>
      simp only [right, middle, tgtF, tgtA]
      have a := ha.add hs.valid_wt
      have b := ha.add ht.valid_wt
      have e := t.d hf b hs
      have n := h.d hf b hs
      rw [add_right_comm] at e n
      rw [Arr.comp_copair _ ((t.d hf a ht).neg.tgt.trans e.tgt.symm),
        Arr.copair_plus
          ((h.on hf a).tgt.trans (u.d hf a ht).neg.src.symm)
          ((h.on hf b).tgt.trans (u.d hf b hs).src.symm),
        Arr.comp_neg, Arr.neg_comp, h.d hf a ht, n]
  | mark hs _ P =>
      simp only [right, middle, tgtF, tgtA]
      have a := ha.add (hs.valid rw)
      rw [Arr.comp_copair _
          ((t.mark hf a hs P.right).neg.tgt.trans (t.mark hf a hs P.left).tgt.symm),
        Arr.copair_plus
          ((h.on hf a).tgt.trans (u.mark hf a hs P.right).neg.src.symm)
          ((h.on hf a).tgt.trans (u.mark hf a hs P.left).src.symm),
        Arr.comp_neg, Arr.neg_comp, h.mark hf a hs P.right, h.mark hf a hs P.left]

end Pattern

def RigLex (W : Grid T C) (s : Shape k) (rw : Bool) : Prop :=
  ∀ ⦃F A⦄ ⦃p : Pattern T⦄, s.Node F → s.Valid rw A → p.Valid s rw F → p.Lex W F A

variable {W : Grid T C}

theorem Regular.rigLex [C.Linear KB] (h : W.Regular (s.dom rw))
    (c : W.Cuts (s.dom rw)) : W.RigLex s rw := by
  intro F A p hf ha hp
  cases hp with
  | cut hs hn hw =>
      simpa [Pattern.Lex, Pattern.left, Pattern.right] using
        c hf hn (ha.add hs.valid_wt) hs hw
  | wall hs ht a =>
      exact ⟨(h.lex hf ha hs ht a).mono, (h.lex hf ha hs ht a).exact⟩
  | mark hs st P =>
      exact ⟨(h.markLex hf ha hs st P).mono, (h.markLex hf ha hs st P).exact⟩

theorem IsGrid.rigLex [C.Length] [C.Linear KB] {m}
    (g : W.IsGrid s rw m) : W.RigLex s rw :=
  g.toRegular.rigLex g.cuts

theorem RigLex.cuts (l : W.RigLex s rw) : W.Cuts (s.dom rw) := by
  intro F A w hf hn ha hs hw
  change s.Valid rw A at ha
  change s.Step rw w at hs
  simpa [Pattern.Lex, Pattern.left, Pattern.right] using
    l hf (ha.sub hs.valid_wt) (.cut hs hn hw)

theorem RigLex.lex (l : W.RigLex s rw) (t : W.Typed (s.dom rw))
    {F} (hf : s.Node F) : (W.wall F).Lex (s.wall rw) := by
  intro A w v ha hs ht a
  change s.Valid rw A at ha
  change s.Step rw w at hs
  change s.Step rw v at ht
  have i := t.d hf ha hs
  have j := t.d hf ha ht
  have u := t.d hf (ha.add hs.valid_wt) ht
  have z := t.d hf (ha.add ht.valid_wt) hs
  rw [add_right_comm] at z
  obtain ⟨m, e⟩ := l hf ha (.wall hs ht a)
  exact ⟨i.src.trans j.src.symm, u.tgt.trans z.tgt.symm, i.tgt.trans u.src.symm,
    j.tgt.trans z.src.symm, m, e⟩

theorem RigLex.markLex (l : W.RigLex s rw) (t : W.Typed (s.dom rw))
    {F} (hf : s.Node F) : MarkMap.Lex (T := T) (W.mark F) (s.wall rw) s.Allows := by
  intro A H x y ha hs st P
  change s.Valid rw A at ha
  have i := t.mark hf ha hs P.left
  have j := t.mark hf ha hs P.right
  have u := t.mark hf (ha.add (hs.valid rw)) hs P.right
  have z := t.mark hf (ha.add (hs.valid rw)) hs P.left
  obtain ⟨m, e⟩ := l hf ha (.mark hs st P)
  exact ⟨i.src.trans j.src.symm, u.tgt.trans z.tgt.symm, i.tgt.trans u.src.symm,
    j.tgt.trans z.src.symm, m, e⟩

/-- Member walls act by zero (element form). -/
def KillsMembers (W : Grid T C) (D : GridDom) : Prop :=
  ∀ ⦃F A⦄ ⦃w : Wall ℤ⦄, D.Node F → D.Valid A → D.Step w → w ∈ F → ∀ x, W.d F w A x = 0

variable [C.Linear KB] {D : GridDom}

theorem Regular.killsMembers (r : W.Regular D) : W.KillsMembers D :=
  fun _ _ _ hf ha hs hw x => by rw [r.mem hf ha hs hw, Ob.zero_apply]

theorem KillsMembers.regular (k : W.KillsMembers D) (d : D.Closed)
    (g : W.Laws D)
    (l : ∀ ⦃F⦄, D.Node F → (W.wall F).Lex D.toWallDom)
    (m : ∀ ⦃F⦄, D.Node F → MarkMap.Lex (T := T) (W.mark F) D.toWallDom D.Allows) :
    W.Regular D where
  toLaws := g
  lex hf := l hf
  markLex hf := m hf
  mem hf ha hs hw := (g.typed.d hf ha hs).ext (by wt)
    (fun x _ => (k hf ha hs hw x).trans (Ob.zero_apply ..).symm)
  alt {F A w v} hf ha hs hw ht a := by
    have p : IsPullback (W.d F w A) (W.d F v A) (W.d F v (A+w.wt)) (W.d F w (A+v.wt)) :=
      l hf ha hs ht a
    constructor
    · rw [Arr.mono_iff]
      intro x hx hz
      apply p.inj (by rwa [p.left]) (Cut.zero_mem _)
      · rw [k hf ha hs hw, map_zero]
      · rw [hz, map_zero]
    · rw [Arr.epi_iff]
      intro y hy
      rw [p.bot] at hy
      obtain ⟨x, hx, -, e⟩ := p.lift_el (Cut.zero_mem _) hy
        (by rw [map_zero, k hf (d.wall.step ha ht) hs hw])
      exact ⟨x, by rwa [← p.left], e⟩

theorem RigLex.regular (l : W.RigLex s rw) (g : W.Laws (s.dom rw))
    (k : W.KillsMembers (s.dom rw)) : W.Regular (s.dom rw) :=
  k.regular (s.dom_closed rw) g (fun _ => l.lex g.typed) (fun _ => l.markLex g.typed)

end OAI.NumberTheory.BSD.RADCOM.C05.Grid
