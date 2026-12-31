module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Sheet.Glaze
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect

/-!
# Positive grid realization at a master mint

A grid drawn at any good mint can be drawn at its heart's master
mint. Indeed, a common display diagram lifts there by detection.
Conversely a grid drawn at the master mint can be drawn at any good
mint. Any such pair of drawings agrees up to a display zigzag.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open _root_.CategoryTheory DG LatticeModifications

namespace Sheet
open DG.Graph.Rep

variable {G : DG.Graph} {T : Type} [SmallCategory T] [Preadditive T]
  {K : Shape} (p : Sheet G T) (r : Rees.Curtain T K)
  {C D : DGCat.{0}}

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false


variable {p r}

def Pale (M : Metal) (z : p.grid.Rep M.C.Obj) : Prop :=
  ∀ v, M.price.Ioc (-1/2) (-1/2+1) (z.obj v)

section

variable {M N : Metal} {z z' : p.grid.Rep M.C.Obj}
omit [Preadditive T]

lemma Pale.iso (h : Pale M z) (a : z ≅ z') : Pale M z' :=
  fun v => ⟨M.price.high_iso (h v).1 (isoAt a v),
    M.price.low_iso (h v).2 (isoAt a v)⟩

private lemma strip_quiet {X Y : M.C.Obj} {p : ℝ}
    (x : M.price.High p X) (y : M.price.Low (p+1) Y) : M.C.NoNeg X Y := by
  have low (n : ℤ) : n < 0 → M.price.Low p (M.C.triCat.shift Y n) := by
    induction n using Int.inductionOn' (b := -1) with
    | zero => exact fun _ => M.price.low_shift (M.C.triCat.shift_neg_one Y) y le_rfl
    | succ n ge _ => omega
    | pred n le ih =>
      exact fun _ => M.price.low_shift (M.C.triCat.susp_shift' Y n) (ih (by omega)) (by linarith)
  refine (M.C.noNeg_shift).mpr fun n hn => ⟨fun f g => ?_⟩
  exact (M.price.orth x (low n hn) f).trans (M.price.orth x (low n hn) g).symm

lemma Pale.quiet (h : Pale M z) (h' : Pale M z') : Quiet z z' :=
  fun v w => strip_quiet (h v).1 (h' w).2

variable {F : M.C ⟶ N.C} {u : ℝ}

lemma Pale.post (h : Pale M z) (s : F.Shows M.price N.price u) :
    Pale N (z.post F.h) :=
  fun v => ⟨s.high (h v).1, s.low (h v).2⟩

lemma Pale.detects (h : Pale M z) (s : F.Shows M.price N.price u) : Detects F.rep z where
  quiet := h.quiet h
  post := (h.post s).quiet (h.post s)
  faith v w := by
    intro f g e
    suffices f - g = 0 from sub_eq_zero.mp this
    apply s.display.short_zero (a := -1/2)
    · rw [Price.scale_high, sub_zero]
      exact (h v).1
    · rw [Price.scale_low, sub_zero]
      exact (h w).2
    · exact F.h.map_sub.trans (sub_eq_zero.mpr e)
  zero _ := s.display.isZero_iff.mp

end

variable {H : Heart} {Y : p.Q.cat H.C} {A B : Mint H}
  {x : G.Rep (Diag K A.metal.C)} {y : G.Rep (Diag K B.metal.C)}

omit [Preadditive T] in
lemma plot_pale (Y : p.Q.cat H.C) (A : Mint H) : Pale A.metal ((p.plot Y).post A.up) :=
  fun v => (A.lift ((p.plot Y).obj v)).2

lemma Draw.pale (d : p.Draw r Y A x) : Pale A.metal ((p.window r _).obj x) :=
  (plot_pale Y A).iso d.some.symm

lemma Draw.iso (d : p.Draw r Y A x) {Z : p.Q.cat H.C} (i : IsoA Y Z) : p.Draw r Z A x :=
  ⟨d.some ≪≫ isoPost (p.plotIso i) A.up⟩

private lemma Draw.baseChange (d : p.Draw r Y A x)
    {N : Metal} {f : A.metal.C ⟶ N.C} {g : B.metal.C ⟶ N.C}
    (e : A.up ⋙ f.h ≅ B.up ⋙ g.h) :
    Nonempty ((p.window r _).obj (x.post (f.rep.post K).h) ≅
      ((p.plot Y).post B.up).post g.h) :=
  ⟨p.windowPost r x f.rep ≪≫ isoPost d.some f.h ≪≫ (p.plot Y).postIso e⟩

variable [Linear ℚ T] (c : p.Clear r) {u : ℝ}
include c

private lemma Draw.change [MoritaLaw] (d : p.Draw r Y A x)
    {N : Metal} {f : A.metal.C ⟶ N.C} {g : B.metal.C ⟶ N.C}
    (s : g.Shows B.metal.price N.price u)
    (e : A.up ⋙ f.h ≅ B.up ⋙ g.h) : ∃ y, p.Draw r Y B y :=
  c.descend ((plot_pale Y B).detects s) (d.baseChange e).some

lemma Draw.promote [MoritaLaw] (d : p.Draw r Y B y) (a : A.Master) (b : B.Good u) :
    ∃ x, p.Draw r Y A x := by
  obtain ⟨_,_,_,_,s,_,⟨e⟩⟩ := a.common b
  exact d.change c s e.symm

lemma Draw.release [MoritaLaw] (d : p.Draw r Y A x) (a : A.Master) (b : B.Good u) :
    ∃ y, p.Draw r Y B y := by
  obtain ⟨_,_,_,_,_,s,⟨e⟩⟩ := a.common b
  exact d.change c s e

lemma Draw.agrees (d : p.Draw r Y A x) (d' : p.Draw r Y B y) (a : A.Master) (b : B.Good u) :
    Agrees u A.metal x B.metal y := by
  obtain ⟨N,n,f,g,t,s,⟨e⟩⟩ := a.common b
  obtain ⟨i⟩ := d.baseChange e
  obtain ⟨j⟩ := d'.baseChange (f := g) (g := g) (.refl _)
  have q := (plot_pale Y B).post s
  exact ⟨N,n,f.rep,g.rep,(by rwa [DMap.mk_rep]),(by rwa [DMap.mk_rep]),
    c.iso ((q.iso i.symm).quiet (q.iso j.symm)) (i ≪≫ j.symm)⟩


omit c [Linear ℚ T]

variable {H' : Heart}

/-- Mint after change in abelian category. -/
abbrev stamp (F : AF H'.C H.C) (A : Mint H) : Mint H' where
  metal := A.metal
  lift := F.seq A.lift

lemma stamp_good {F : AF H'.C H.C} {s : ℝ} (h : F.Scales s) (hs : 0 < s)
    (a : A.Good u) : (stamp F A).Good (u*s) where
  metal := a.metal
  exact := by intro _ _ _ _ _ v; exact a.exact (h.exact v)
  pos := mul_pos a.pos hs
  mass Z := (a.mass (F Z)).trans (by rw [h.len_mul, mul_assoc])

lemma draw_stamp (Y : p.Q.cat H'.C) (F : AF H'.C H.C) :
    p.Draw r Y (stamp F A) x ↔ p.Draw r (p.Q.map F Y) A x :=
  Iff.rfl

end Sheet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
