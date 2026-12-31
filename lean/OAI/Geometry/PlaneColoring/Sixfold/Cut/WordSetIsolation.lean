module

public import OAI.Geometry.PlaneColoring.Sixfold.Cut.Context

/-!
# Isolating word sets

We will make cuts which isolate a set either

* globally: for any fitting World, the actual words are either entirely
  inside the set or entirely outside;
* locally: likewise, but for each one-sided cluster separately.

Partitions into locally isolated sets ("blocks") tighten the tests used
to prove isolation, creating an effective refinement loop. Mathematically,
no loop assumption is needed: all the steps are sound individually.
These lemmas relate isolation and ban tests. See `Sixfold.Cut.ForcedExits`
for the proof of isolation.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Sixfold.Cut.Db
open Words

variable (d : Db)

/-- The arena on which to test isolation. -/
abbrev arena (W : World) (θ : ℝ) (t : Bool) (o : Bool) : Set Word :=
  if o then W.plot.cl θ t else W.actual

/-- Isolation. -/
def Iso (k : K) (o : Bool) (s : S) : Prop :=
  ∀ W θ t, d.fits k W →
    d.hit (arena W θ t o) s → arena W θ t o ⊆ d.words s

lemma cl_actual (W : World) (θ t) : W.plot.cl θ t ⊆ W.actual :=
  fun _ => W.plot.exists_of_mem_cl

lemma Iso.global {d : Db} {k s} (i : d.Iso k false s)
    {W} (h : d.fits k W) (u : d.hit W.actual s) : W.actual ⊆ d.words s :=
  i W 0 false h u

theorem isoTop (k s) (t : d.Top k s) : d.Iso k false s :=
  fun W _ _ h _ => t W h

theorem isoLocal (k s) (i : d.Iso k false s) : d.Iso k true s := by
  rintro W θ t h ⟨u,hu,us⟩
  have sub := cl_actual W θ t
  exact sub.trans (i.global h ⟨u,sub hu,us⟩)

theorem isoMeet (k o s x y)
    (i : d.Iso k o s) (j : d.Iso k o x) (m : d.Meet s x y) : d.Iso k o y := by
  rintro W θ t h ⟨u,hu,uy⟩
  rw [m] at uy ⊢
  exact Set.subset_inter (i W θ t h ⟨u,hu,uy.1⟩) (j W θ t h ⟨u,hu,uy.2⟩)

theorem isoDiff (k o s x y)
    (i : d.Iso k o s) (j : d.Iso k o x) (m : d.Split s x y) : d.Iso k o y := by
  rintro W θ t h ⟨u,hu,uy⟩ v hv
  have vs := i W θ t h ⟨u,hu,m.1.symm ▸ Or.inr uy⟩ hv
  rw [m.1] at vs
  refine vs.resolve_left fun vx => ?_
  have ux := j W θ t h ⟨v,hv,vx⟩ hu
  exact Set.disjoint_left.mp m.2 ux uy

theorem isoMove (k o s z x)
    (f : d.Maps z k k) (m : d.Moves z s x) (i : d.Iso k o x) : d.Iso k o s := by
  rintro W θ t h ⟨u,hu,us⟩ v hv
  have zc (w) : w ∈ arena W θ t o →
      z.wordPerm w ∈ arena (z.world W) (z.angle θ) (z.side t) o := by
    cases o
    · exact (z.actual W w).mpr
    · exact (z.cl W θ t w).mpr
  exact (m v).mpr (i _ _ _ (f W h) ⟨_,zc u hu,(m u).mp us⟩ (zc v hv))

theorem banMissing (k s)
    (i : d.Iso k false s) (m : d.Missing k s) : d.Ban k s :=
  fun W h u => m W h (i.global h u)

/-- Symmetry code 2 rotates by one slot. -/
lemma moves_rot {x y} (h : d.Moves 2 x y) {w} (hw : w ∈ d.words x) :
    rho 1 w ∈ d.words y := by
  have e : (2 : Sy).wordPerm w = rho 1 w := by
    have rev : (2 : Sy).rev = false := rfl
    have off : (2 : Sy).offset = 1 := rfl
    have perm : (2 : Sy).perm = Equiv.refl _ := by
      ext a; rfl
    funext k
    rw [Sy.wordPerm_apply, Sy.source_apply, rev, off, perm]
    simp
  rw [← e]
  exact (h w).mp hw

theorem banRotate (k s x)
    (i : d.Iso k false s) (m : d.Moves 2 s x) (a : d.Apart s x) : d.Ban k s := by
  intro W h
  rintro ⟨w,hw,ws⟩
  have sub := i.global h ⟨w,hw,ws⟩
  exact Set.disjoint_left.mp a (sub ((W.actual_rho 1 w).mpr hw)) (d.moves_rot m ws)
