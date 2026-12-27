module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reading

/-!
# Coherence on dynamic points

The elementary equations for window growth and external products.
Proofs here can be imitated to work with other diagrams. There is no
need to verify that two composites of embeddings agree: producing
matching readings is enough.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open CategoryTheory Log SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {A I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {P S R : Type*} [Ring R]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Apart S] [Nulls S] [Mass P ℝ] [Mass S ℝ]
  [Controls P] [Controls S] [ControlsMass P] [ControlsMass S] [ControlsFlip S]
  [AtlasOf P]
variable {r : P} {hr : 0 ≤ mass r} {L : Plot R} {M : Support A R}

variable {K N I' J' : Type}
  [Finite K] [LinearOrder K] [Finite N] [LinearOrder N]
  [Finite I'] [LinearOrder I'] [Finite J'] [LinearOrder J']

section Point

variable [SeamSite S]
variable {B : AxBlock A I} {C : AxBlock A J}
  {D : AxBlock A K} {T : AxBlock A N}

namespace ScalarCore

variable (W : ScalarCore (WideLayout A S hr) L M) [W.Framed]

theorem grow_self {e} (h : B.Sub e B) (x : Pt (W.mat B)) :
    (W.grow e h).pt x = x :=
  (W.beacon B).test (W.beacon B) (W.flow_grow e h) (.id _) x fun _ _ p =>
    (p.grow e h).unique p

theorem grow_trans {e f g} (h : B.Sub e C) (k : C.Sub f D) (l : B.Sub g D)
    (x : Pt (W.mat B)) :
    (W.grow f k).pt ((W.grow e h).pt x) = (W.grow g l).pt x :=
  (W.beacon B).test (W.beacon D) ((W.flow_grow e h).trans (W.flow_grow f k))
    (W.flow_grow g l) x fun _ _ p =>
    ((p.grow e h).grow f k).unique (p.grow g l)

end ScalarCore

namespace Scalar

variable (W : Scalar (WideLayout A S hr) L M) [W.Framed]

theorem grow_unit {e} (h : B.Sub e C) :
    (W.grow e h).pt (W.unitPt B) = W.unitPt C :=
  ((W.read_unitPt B).grow e h).unique (W.read_unitPt C)

section
variable {e : I ↪ K} {f : J ↪ K} (h : B.Sub e D) (k : C.Sub f D) (hd : Disjoint B.s C.s)
variable (x : Pt (W.mat B)) (y : Pt (W.mat C))

theorem stack_comm :
    (W.stack e f h k hd).pt x y =
      (W.stack f e k h hd.symm).pt y x := by
  let P := W.combine e f h k hd
  let Q := W.combine f e k h hd.symm
  refine (W.beacon B).test (W.beacon D) (P.flow_right y) (Q.flow_left y) x ?_
  intro x _ p
  refine (W.beacon C).test (W.beacon D) (P.flow_left x) (Q.flow_right x) y ?_
  intro y _ q
  refine ((p.stack q e f h k hd).eq_iff (q.stack p f e k h hd.symm)).mpr ?_
  exact W.mulAtom_comm p.over q.over hd

theorem unit_stack :
    (W.stack e f h k hd).pt (W.unitPt B) y = (W.grow f k).pt y := by
  refine (W.beacon C).test (W.beacon D)
    ((W.combine e f h k hd).flow_left (W.unitPt B)) (W.flow_grow f k) y ?_
  intro y _ q
  refine (((W.read_unitPt B).stack q e f h k hd).eq_iff (q.grow f k)).mpr ?_
  exact W.unitAtom_mul q.over

theorem stack_unit :
    (W.stack e f h k hd).pt x (W.unitPt C) = (W.grow e h).pt x := by
  rw [stack_comm, unit_stack]

theorem grow_stack {g e' f'}
    (l : D.Sub g T) (h' : B.Sub e' T) (k' : C.Sub f' T) :
    (W.grow g l).pt ((W.stack e f h k hd).pt x y) = (W.stack e' f' h' k' hd).pt x y := by
  let P := W.combine e f h k hd
  let Q := W.combine e' f' h' k' hd
  refine (W.beacon B).test (W.beacon T)
    ((P.flow_right y).trans (W.flow_grow g l)) (Q.flow_right y) x ?_
  intro x _ p
  refine (W.beacon C).test (W.beacon T)
    ((P.flow_left x).trans (W.flow_grow g l)) (Q.flow_left x) y ?_
  intro y _ q
  exact ((p.stack q e f h k hd).grow g l).unique (p.stack q e' f' h' k' hd)

theorem stack_grow_left {e' g} (h' : T.Sub e' D) (hd' : Disjoint T.s C.s)
    (l : B.Sub g T) :
    (W.stack e' f h' k hd').pt ((W.grow g l).pt x) y = (W.stack e f h k hd).pt x y := by
  let P := W.combine e' f h' k hd'
  let Q := W.combine e f h k hd
  refine (W.beacon B).test (W.beacon D)
    ((W.flow_grow g l).trans (P.flow_right y)) (Q.flow_right y) x ?_
  intro x _ p
  refine (W.beacon C).test (W.beacon D)
    (P.flow_left _) (Q.flow_left x) y ?_
  intro y _ q
  exact ((p.grow g l).stack q e' f h' k hd').unique (p.stack q e f h k hd)

theorem stack_grow_right {f' g} (k' : T.Sub f' D) (hd' : Disjoint B.s T.s)
    (l : C.Sub g T) :
    (W.stack e f' h k' hd').pt x ((W.grow g l).pt y) = (W.stack e f h k hd).pt x y := by
  rw [stack_comm, stack_comm W h k]
  exact stack_grow_left ..

end

theorem stack_assoc
    {BC : AxBlock A I'} {CD : AxBlock A J'}
    {e f g n e' f' g' n'}
    (h₁ : B.Sub e BC) (h₂ : C.Sub f BC) (h₃ : Disjoint B.s C.s)
    (k₁ : BC.Sub g T) (k₂ : D.Sub n T) (k₃ : Disjoint BC.s D.s)
    (l₁ : C.Sub e' CD) (l₂ : D.Sub f' CD) (l₃ : Disjoint C.s D.s)
    (m₁ : B.Sub g' T) (m₂ : CD.Sub n' T) (m₃ : Disjoint B.s CD.s)
    (x : Pt (W.mat B)) (y : Pt (W.mat C)) (z : Pt (W.mat D)) :
    (W.stack g n k₁ k₂ k₃).pt ((W.stack e f h₁ h₂ h₃).pt x y) z =
      (W.stack g' n' m₁ m₂ m₃).pt x ((W.stack e' f' l₁ l₂ l₃).pt y z) := by
  let P := W.combine e f h₁ h₂ h₃
  let Q := W.combine g n k₁ k₂ k₃
  let P' := W.combine e' f' l₁ l₂ l₃
  let Q' := W.combine g' n' m₁ m₂ m₃
  refine (W.beacon B).test (W.beacon T)
    ((P.flow_right y).trans (Q.flow_right z)) (Q'.flow_right _) x ?_
  intro x _ p
  refine (W.beacon C).test (W.beacon T)
    ((P.flow_left x).trans (Q.flow_right z))
    ((P'.flow_right z).trans (Q'.flow_left x)) y ?_
  intro y _ q
  refine (W.beacon D).test (W.beacon T)
    (Q.flow_left _) ((P'.flow_left y).trans (Q'.flow_left x)) z ?_
  intro z _ u
  refine (((p.stack q e f h₁ h₂ h₃).stack u g n k₁ k₂ k₃).eq_iff
    (p.stack (q.stack u e' f' l₁ l₂ l₃) g' n' m₁ m₂ m₃)).mpr ?_
  exact W.mulAtom_assoc p.over q.over u.over h₃ (k₃.mono_left h₁.subset) l₃

end Scalar
end Point

section Family

variable [ControlsAtlas P] {ι : Type}
variable {B : ι → AxBlock A I} {C : ι → AxBlock A J}
  {D : ι → AxBlock A K} {T : ι → AxBlock A N}

namespace ScalarCore

variable (W : ScalarCore (WideLayout A S hr) L M) [W.Framed]
variable (b : Budget ι) [SeamSite (Ctrl b.u S)]

theorem fgrow_self {e} (h : ∀ i, (B i).Sub e (B i)) (x : Pt (W.fmat b B)) :
    (W.fgrow b e h).pt x = x :=
  (W.fbeacon b B).test (W.fbeacon b B) (W.flow_fgrow b e h) (.id _) x fun _ _ p =>
    (p.grow e h).unique p

theorem fgrow_trans {e f g} (h : ∀ i, (B i).Sub e (C i)) (k : ∀ i, (C i).Sub f (D i))
    (l : ∀ i, (B i).Sub g (D i))
    (x : Pt (W.fmat b B)) :
    (W.fgrow b f k).pt ((W.fgrow b e h).pt x) = (W.fgrow b g l).pt x :=
  (W.fbeacon b B).test (W.fbeacon b D) ((W.flow_fgrow b e h).trans (W.flow_fgrow b f k))
    (W.flow_fgrow b g l) x fun _ _ p =>
    ((p.grow e h).grow f k).unique (p.grow g l)

end ScalarCore

namespace Scalar

variable (W : Scalar (WideLayout A S hr) L M) [W.Framed]
variable (b : Budget ι) [SeamSite (Ctrl b.u S)]

theorem fgrow_unit {e} (h : ∀ i, (B i).Sub e (C i)) :
    (W.fgrow b e h).pt (W.funitPt b B) = W.funitPt b C :=
  ((W.read_funitPt b B).grow e h).unique (W.read_funitPt b C)

section
variable {e : I ↪ K} {f : J ↪ K} (h : ∀ i, (B i).Sub e (D i)) (k : ∀ i, (C i).Sub f (D i))
  (hd : ∀ i, Disjoint (B i).s (C i).s)
variable (x : Pt (W.fmat b B)) (y : Pt (W.fmat b C))

theorem fstack_comm :
    (W.fstack b e f h k hd).pt x y =
      (W.fstack b f e k h (fun i => (hd i).symm)).pt y x := by
  let P := W.fcombine b e f h k hd
  let Q := W.fcombine b f e k h (fun i => (hd i).symm)
  refine (W.fbeacon b B).test (W.fbeacon b D) (P.flow_right y) (Q.flow_left y) x ?_
  intro x _ p
  refine (W.fbeacon b C).test (W.fbeacon b D) (P.flow_left x) (Q.flow_right x) y ?_
  intro y _ q
  refine ((p.stack q e f h k hd).eq_iff (q.stack p f e k h (fun i => (hd i).symm))).mpr ?_
  funext i
  exact W.mulAtom_comm (p.over i) (q.over i) (hd i)

theorem funit_stack :
    (W.fstack b e f h k hd).pt (W.funitPt b B) y = (W.fgrow b f k).pt y := by
  refine (W.fbeacon b C).test (W.fbeacon b D)
    ((W.fcombine b e f h k hd).flow_left (W.funitPt b B)) (W.flow_fgrow b f k) y ?_
  intro y _ q
  refine (((W.read_funitPt b B).stack q e f h k hd).eq_iff (q.grow f k)).mpr ?_
  funext i
  exact W.unitAtom_mul (q.over i)

theorem fstack_unit :
    (W.fstack b e f h k hd).pt x (W.funitPt b C) = (W.fgrow b e h).pt x := by
  rw [fstack_comm, funit_stack]

theorem fgrow_stack {g e' f'}
    (l : ∀ i, (D i).Sub g (T i)) (h' : ∀ i, (B i).Sub e' (T i)) (k' : ∀ i, (C i).Sub f' (T i)) :
    (W.fgrow b g l).pt ((W.fstack b e f h k hd).pt x y) = (W.fstack b e' f' h' k' hd).pt x y := by
  let P := W.fcombine b e f h k hd
  let Q := W.fcombine b e' f' h' k' hd
  refine (W.fbeacon b B).test (W.fbeacon b T)
    ((P.flow_right y).trans (W.flow_fgrow b g l)) (Q.flow_right y) x ?_
  intro x _ p
  refine (W.fbeacon b C).test (W.fbeacon b T)
    ((P.flow_left x).trans (W.flow_fgrow b g l)) (Q.flow_left x) y ?_
  intro y _ q
  exact ((p.stack q e f h k hd).grow g l).unique (p.stack q e' f' h' k' hd)

theorem fstack_grow_left {e' g} (h' : ∀ i, (T i).Sub e' (D i)) (hd' : ∀ i, Disjoint (T i).s (C i).s)
    (l : ∀ i, (B i).Sub g (T i)) :
    (W.fstack b e' f h' k hd').pt ((W.fgrow b g l).pt x) y = (W.fstack b e f h k hd).pt x y := by
  let P := W.fcombine b e' f h' k hd'
  let Q := W.fcombine b e f h k hd
  refine (W.fbeacon b B).test (W.fbeacon b D)
    ((W.flow_fgrow b g l).trans (P.flow_right y)) (Q.flow_right y) x ?_
  intro x _ p
  refine (W.fbeacon b C).test (W.fbeacon b D)
    (P.flow_left _) (Q.flow_left x) y ?_
  intro y _ q
  exact ((p.grow g l).stack q e' f h' k hd').unique (p.stack q e f h k hd)

theorem fstack_grow_right {f' g} (k' : ∀ i, (T i).Sub f' (D i)) (hd' : ∀ i, Disjoint (B i).s (T i).s)
    (l : ∀ i, (C i).Sub g (T i)) :
    (W.fstack b e f' h k' hd').pt x ((W.fgrow b g l).pt y) = (W.fstack b e f h k hd).pt x y := by
  rw [fstack_comm, fstack_comm W b h k]
  exact fstack_grow_left ..

end

theorem fstack_assoc
    {BC : ι → AxBlock A I'} {CD : ι → AxBlock A J'}
    {e f g n e' f' g' n'}
    (h₁ : ∀ i, (B i).Sub e (BC i)) (h₂ : ∀ i, (C i).Sub f (BC i)) (h₃ : ∀ i, Disjoint (B i).s (C i).s)
    (k₁ : ∀ i, (BC i).Sub g (T i)) (k₂ : ∀ i, (D i).Sub n (T i)) (k₃ : ∀ i, Disjoint (BC i).s (D i).s)
    (l₁ : ∀ i, (C i).Sub e' (CD i)) (l₂ : ∀ i, (D i).Sub f' (CD i)) (l₃ : ∀ i, Disjoint (C i).s (D i).s)
    (m₁ : ∀ i, (B i).Sub g' (T i)) (m₂ : ∀ i, (CD i).Sub n' (T i)) (m₃ : ∀ i, Disjoint (B i).s (CD i).s)
    (x : Pt (W.fmat b B)) (y : Pt (W.fmat b C)) (z : Pt (W.fmat b D)) :
    (W.fstack b g n k₁ k₂ k₃).pt ((W.fstack b e f h₁ h₂ h₃).pt x y) z =
      (W.fstack b g' n' m₁ m₂ m₃).pt x ((W.fstack b e' f' l₁ l₂ l₃).pt y z) := by
  let P := W.fcombine b e f h₁ h₂ h₃
  let Q := W.fcombine b g n k₁ k₂ k₃
  let P' := W.fcombine b e' f' l₁ l₂ l₃
  let Q' := W.fcombine b g' n' m₁ m₂ m₃
  refine (W.fbeacon b B).test (W.fbeacon b T)
    ((P.flow_right y).trans (Q.flow_right z)) (Q'.flow_right _) x ?_
  intro x _ p
  refine (W.fbeacon b C).test (W.fbeacon b T)
    ((P.flow_left x).trans (Q.flow_right z))
    ((P'.flow_right z).trans (Q'.flow_left x)) y ?_
  intro y _ q
  refine (W.fbeacon b D).test (W.fbeacon b T)
    (Q.flow_left _) ((P'.flow_left y).trans (Q'.flow_left x)) z ?_
  intro z _ u
  refine (((p.stack q e f h₁ h₂ h₃).stack u g n k₁ k₂ k₃).eq_iff
    (p.stack (q.stack u e' f' l₁ l₂ l₃) g' n' m₁ m₂ m₃)).mpr ?_
  funext i
  exact W.mulAtom_assoc (p.over i) (q.over i) (u.over i) (h₃ i) ((k₃ i).mono_left (h₁ i).subset) (l₃ i)

end Scalar
end Family


variable [ControlsAtlas P] {ι κ : Type}
variable {B : ι → AxBlock A I} {C : ι → AxBlock A J} {T : ι → AxBlock A K}

namespace ScalarCore

variable (W : ScalarCore (WideLayout A S hr) L M) [W.Framed]
variable {b : Budget ι} [SeamSite (Ctrl b.u S)]
variable {c : Budget κ} [SeamSite (Ctrl c.u S)]
variable (f : κ → ι) (l : (b.comp f).Le c) (p : Lin c.u (b.u ∘ f))

theorem eval_reidx [SeamSite S] (x : Pt (W.fmat b B)) (i : κ) :
    (W.eval c (fun j => B (f j)) i).pt ((W.reidx B f l p).pt x) = (W.eval b B (f i)).pt x :=
  (W.fbeacon b B).test (W.beacon (B (f i)))
    ((W.flow_reidx B f l p).trans (W.flow_eval c (fun j => B (f j)) i))
    (W.flow_eval b B (f i)) x fun _ _ u =>
    ((u.reidx f l p).eval i).unique (u.eval (f i))

variable {e : I ↪ J} (h : ∀ i, (B i).Sub e (C i)) (x : Pt (W.fmat b B))

theorem eval_grow [SeamSite S] (i : ι) :
    (W.eval b C i).pt ((W.fgrow b e h).pt x) =
      (W.grow e (h i)).pt ((W.eval b B i).pt x) :=
  (W.fbeacon b B).test (W.beacon (C i))
    ((W.flow_fgrow b e h).trans (W.flow_eval b C i))
    ((W.flow_eval b B i).trans (W.flow_grow e (h i))) x fun _ _ u =>
    ((u.grow e h).eval i).unique ((u.eval i).grow e _)

theorem reidx_grow :
    (W.reidx C f l p).pt ((W.fgrow b e h).pt x) =
      (W.fgrow c e (fun i => h (f i))).pt ((W.reidx B f l p).pt x) :=
  (W.fbeacon b B).test (W.fbeacon c (fun i => C (f i)))
    ((W.flow_fgrow b e h).trans (W.flow_reidx C f l p))
    ((W.flow_reidx B f l p).trans (W.flow_fgrow c e _)) x fun _ _ u =>
    ((u.grow e h).reidx f l p).unique ((u.reidx f l p).grow e _)

theorem reidx_id (m : Lin b.u (b.u ∘ fun i => i)) :
    (W.reidx B (fun i => i) (.refl b) m).pt x = x :=
  (W.fbeacon b B).test (W.fbeacon b B)
    (W.flow_reidx B (fun i => i) (.refl b) m) (.id _) x fun _ _ u =>
    (u.reidx _ _ m).unique u

theorem reidx_trans {ν : Type} {d : Budget ν} [SeamSite (Ctrl d.u S)]
    (g : ν → κ) (m : (c.comp g).Le d) (q : Lin d.u (c.u ∘ g))
    (n : (b.comp (fun i => f (g i))).Le d) (r' : Lin d.u (b.u ∘ fun i => f (g i))) :
    (W.reidx _ g m q).pt ((W.reidx B f l p).pt x) =
      (W.reidx B (fun i => f (g i)) n r').pt x :=
  (W.fbeacon b B).test (W.fbeacon d _)
    ((W.flow_reidx B f l p).trans (W.flow_reidx _ g m q))
    (W.flow_reidx B _ n r') x fun _ _ u =>
    ((u.reidx f l p).reidx g m q).unique (u.reidx _ n r')

end ScalarCore

namespace Scalar

variable (W : Scalar (WideLayout A S hr) L M) [W.Framed]
variable (b : Budget ι) [SeamSite (Ctrl b.u S)]
variable {c : Budget κ} [SeamSite (Ctrl c.u S)]
variable (g : κ → ι) (l : (b.comp g).Le c) (m : Lin c.u (b.u ∘ g))

theorem eval_unit [SeamSite S] (B : ι → AxBlock A I) (i : ι) :
    (W.eval b B i).pt (W.funitPt b B) = W.unitPt (B i) :=
  ((W.read_funitPt b B).eval i).unique (W.read_unitPt _)

theorem reidx_unit (B : ι → AxBlock A I) :
    (W.reidx B g l m).pt (W.funitPt b B) = W.funitPt c (fun i => B (g i)) :=
  ((W.read_funitPt b B).reidx g l m).unique (W.read_funitPt _ _)

variable {e : I ↪ K} {f : J ↪ K}
  (h : ∀ i, (B i).Sub e (T i)) (k : ∀ i, (C i).Sub f (T i))
  (hd : ∀ i, Disjoint (B i).s (C i).s)
  (x : Pt (W.fmat b B)) (y : Pt (W.fmat b C))

theorem eval_stack [SeamSite S] (i : ι) :
    (W.eval b T i).pt ((W.fstack b e f h k hd).pt x y) =
      (W.stack e f (h i) (k i) (hd i)).pt ((W.eval b B i).pt x) ((W.eval b C i).pt y) := by
  let P := W.fcombine b e f h k hd
  let Q := W.combine e f (h i) (k i) (hd i)
  have z := W.beacon (T i)
  refine (W.fbeacon b B).test z
    ((P.flow_right y).trans (W.flow_eval b T i))
    ((W.flow_eval b B i).trans (Q.flow_right _)) x ?_
  intro x _ p
  refine (W.fbeacon b C).test z
    ((P.flow_left x).trans (W.flow_eval b T i))
    ((W.flow_eval b C i).trans (Q.flow_left _)) y ?_
  intro y _ q
  exact ((p.stack q e f h k hd).eval i).unique
    ((p.eval i).stack (q.eval i) e f (h i) (k i) (hd i))

theorem reidx_stack :
    (W.reidx T g l m).pt ((W.fstack b e f h k hd).pt x y) =
      (W.fstack c e f (fun i => h (g i)) (fun i => k (g i)) (fun i => hd (g i))).pt
        ((W.reidx B g l m).pt x) ((W.reidx C g l m).pt y) := by
  let P := W.fcombine b e f h k hd
  let Q := W.fcombine c e f (fun i => h (g i)) (fun i => k (g i)) (fun i => hd (g i))
  have z := W.fbeacon c (fun i => T (g i))
  refine (W.fbeacon b B).test z
    ((P.flow_right y).trans (W.flow_reidx T g l m))
    ((W.flow_reidx B g l m).trans (Q.flow_right _)) x ?_
  intro x _ p
  refine (W.fbeacon b C).test z
    ((P.flow_left x).trans (W.flow_reidx T g l m))
    ((W.flow_reidx C g l m).trans (Q.flow_left _)) y ?_
  intro y _ q
  exact ((p.stack q e f h k hd).reidx g l m).unique
    ((p.reidx g l m).stack (q.reidx g l m) e f (fun i => h (g i)) (fun i => k (g i)) (fun i => hd (g i)))

end Scalar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
