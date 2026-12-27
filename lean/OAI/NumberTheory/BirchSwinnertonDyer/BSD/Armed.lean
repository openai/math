module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Whisker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PackPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Support

/-!
# Packing on pools

An armed family of windows is ready to pack from trial support to
pool support. Also ready with any disjoint spectator support added.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Log CategoryTheory

variable {C : Context}

abbrev Pool.trialSet (P : Pool C) (n : ℕ) : Set ℝ :=
  C.model.pool (P.root n)

namespace Pack

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.Light.ordinary {I : Type} {b : Budget I} (h : b.Light) :
    Ordinary b :=
  ⟨b.u, b.linLe_basic_u.le, h.basic_linLe.le⟩

lemma zero_le {I : Type} {b : Budget I} (h : b.Light) :
    (Budget.basic 0).Le b :=
  h.le_iff.mpr ((Bound.Poly.const b.u 1).congr (fun _ => by simp [Budget.basic_u]))

variable {R : Type*} [Ring R] {I : Type}

/-- Armed windows for a palette (of live supports). -/
structure Armed (L : Plot R) (M : Support ℝ R)
    (W : Pool C → Window R) : Prop where
  builds : Builds L (rows W)
  e (P c n) : ((W P).cut c).e n ∈ M P.supp
  d (P n) : (W P).d n ∈ M (P.supp \ P.trialSet n)
  closed (P A) : P.supp ⊆ A → ∀ c, ((W P).cut c).Closed (M A)

variable {L : Plot R} {M : Support ℝ R} {W : Pool C → Window R}

namespace Armed

variable (h : Armed L M W)
include h

lemma sep (P) : (W P).Separates := h.builds.separates P

lemma readyFor (P : I → Pool C) (s : I × ℕ → Set ℝ) (t : I → Set ℝ)
    (le : ∀ j, s j ⊆ t j.1) (ht : ∀ i, (P i).supp ⊆ t i)
    (hs : ∀ i n, Disjoint ((P i).supp \ (P i).trialSet n) (s (i,n))) :
    Ready L (fun i => W (P i)) (fun j => M (s j)) (fun i => M (t i)) where
  le j := M.mono (le j)
  builds := h.builds.comp (fun i : I × Tint => (P i.1,i.2))
  cut_mem i _ _ := M.mono (ht i) (h.e ..)
  d_comm i n := M.commute (hs i n) _ (h.d ..)
  closed i := h.closed _ _ (ht i)

lemma ready (P : I → Pool C) :
    Ready L (fun i => W (P i)) (fun j => M ((P j.1).trialSet j.2))
      (fun i => M (P i).supp) :=
  h.readyFor _ _ _ (fun _ => (P _).root_subset _) (fun _ => subset_rfl)
    (fun _ _ => Set.disjoint_sdiff_left)

lemma readyAll :
    Ready L W (fun j => M (j.1.trialSet j.2)) (fun P => M P.supp) :=
  h.ready id

lemma away (P : Pool C) (S : Set ℝ) (hs : Disjoint S P.supp) :
    (W P).Away (M S) where
  e _ _ := M.commute hs.symm _ (h.e ..)
  d _ := M.commute (hs.symm.mono_left Set.sdiff_subset) _ (h.d ..)

variable (P : I → Pool C) (S : I → Set ℝ) (hs : ∀ i, Disjoint (S i) (P i).supp)
include hs

lemma readyLeft :
    Ready L (fun i => W (P i)) (fun j => M (S j.1 ∪ (P j.1).trialSet j.2))
      (fun i => M (S i ∪ (P i).supp)) :=
  h.readyFor _ _ _ (fun _ => Set.union_subset_union subset_rfl ((P _).root_subset _))
    (fun _ => Set.subset_union_right)
    (fun i _ => Set.disjoint_union_right.mpr
      ⟨(hs i).symm.mono_left Set.sdiff_subset, Set.disjoint_sdiff_left⟩)

lemma side :
    Side (fun i => W (P i)) (fun i => M (S i)) (fun j => M ((P j.1).trialSet j.2))
      (fun i => M (P i).supp)
      (fun j => M (S j.1 ∪ (P j.1).trialSet j.2)) (fun i => M (S i ∪ (P i).supp)) where
  loc j := ⟨M.mono Set.subset_union_left, M.mono Set.subset_union_right,
    M.commute ((hs j.1).mono_right ((P _).root_subset _))⟩
  glob i := ⟨M.mono Set.subset_union_left, M.mono Set.subset_union_right, M.commute (hs i)⟩
  away i := h.away _ _ (hs i)
  source_le := (h.ready P).le
  target_le := (h.readyLeft P S hs).le

end Armed

/-- Alignment over all pools, at standard supports. -/
abbrev Aligned (L : Plot R) (M : Support ℝ R) (W : Pool C → Window R)
    (x : Pool C → ℕ → Raw R) (X : Pool C → Raw R)
    (p : ∀ P, Patch (W P) (x P) (X P)) :=
  Align L (.basic 0) (fun j => M (j.1.trialSet j.2)) (fun P => M P.supp)
    (fun j => x j.1 j.2) X (W := W) p

namespace Aligned
variable {x : Pool C → ℕ → Raw R} {X : Pool C → Raw R}
  {p : ∀ P, Patch (W P) (x P) (X P)}

lemma atPools (hp : Aligned L M W x X p)
    (P : I → Pool C) {b : Budget I} (hb : b.Light) :
    Align L b (fun j => M ((P j.1).trialSet j.2)) (fun i => M (P i).supp)
      (fun j => x (P j.1) j.2) (fun i => X (P i)) (W := fun i => W (P i)) (fun i => p (P i)) :=
  hp.pull P (zero_le hb) (fun _ => le_rfl) (fun _ => le_rfl)

lemma baseChange (hp : Aligned L M W x X p)
    {R' : Type*} [Ring R'] {L' : Plot R'} {M' : Support ℝ R'}
    (f : PlotHom L L') (h : ∀ S x, x ∈ M S → f.f x ∈ M' S) :
    Aligned L' M' (fun P => (W P).map f.f)
      (fun P n => (Raw.baseChange f.f).obj (x P n)) (fun P => (Raw.baseChange f.f).obj (X P))
      (fun P => (p P).map f.f) :=
  hp.map f (fun _ => h _) (fun _ => h _)

end Aligned

/-- The packed data for one local family. -/
structure BlockData (L : Plot R) (M : Support ℝ R) (W : Pool C → Window R)
    (x : Pool C → ℕ → Raw R) where
  obj : Pool C → Raw R
  patch : ∀ P, Patch (W P) (x P) (obj P)
  aligned : Aligned L M W x obj patch

abbrev TrialObj (L : Plot R) (M : Support ℝ R) (x : Pool C → ℕ → Raw R) :=
  L.ShowsObj (.basic 0) (fun j => M (j.1.trialSet j.2)) (fun j : Pool C × ℕ => x j.1 j.2)

abbrev TrialGood (L : Plot R) (M : Support ℝ R) {x y : Pool C → ℕ → Raw R}
    (f : ∀ P n, x P n ⟶ y P n) :=
  L.Shows (.basic 0) (fun j => M (j.1.trialSet j.2)) (fun j : Pool C × ℕ => f j.1 j.2)

/-- Can pack arbitrary supported good local families. -/
structure Creates (L : Plot R) (M : Support ℝ R) (W : Pool C → Window R) where
  block (x) : TrialObj L M x → BlockData L M W x

variable {x y : Pool C → ℕ → Raw R} {X Y : Pool C → Raw R}
    {p : ∀ P, Patch (W P) (x P) (X P)} {q : ∀ P, Patch (W P) (y P) (Y P)}
    (h : Armed L M W)
    (hp : Aligned L M W x X p) (hq : Aligned L M W y Y q)
    {f : ∀ P n, x P n ⟶ y P n}
    (hf : TrialGood L M f)

include h hp hq hf

lemma Armed.shows :
    L.Shows (.basic 0) (fun P => M P.supp)
      (fun P => (p P).pack (q P) (f P)) :=
  h.readyAll.shows (.basic _) hp hq hf

lemma Armed.has (P) :
    (p P).Has (q P) (f P) ((p P).pack (q P) (f P)) :=
  h.readyAll.has (.basic _) hp hq hf P

end Pack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
