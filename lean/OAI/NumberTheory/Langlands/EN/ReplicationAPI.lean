module

public import OAI.NumberTheory.Langlands.EN.Flips.Flip
public import OAI.NumberTheory.Langlands.EN.Replication
public import OAI.NumberTheory.Langlands.EN.GoodWorld

/-!
# Replication theorems

`[ReplicationResults]` serves as the interface between these theorems and
their consumers. In particular:

* The flip criterion yields replication.
* Even the approximation condition alone (without compatibility of disjoint
  actions) suffices to infer `Split` and `SplitCost`.

Compare Wflag:lem:EN1-projection, Wflag:lem:G5-split, and in Paper 1
realization:En:split, realization:gates.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab Filter

class ReplicationResults : Prop where
  repCenter_min {K V} {W : World K V} (R : RepGroup W) (p : RefSite V)
      {A B : Lab K} (x y : State (W.geo p) (A.prod B)) :
    ∑ g : R, dist (R.center p x) ((R.act g p).left x) ^ 2 ≤
      ∑ g : R, dist y ((R.act g p).left x) ^ 2

  split_of_repApprox {K V} {W : World K V} {s b F}
      (h : RepApprox W s b F) (p : RefSite V) (hp : p ∈ s) :
    Split (W.geo p)
  splitCost_of_repApprox {K V} {W : World K V} [WorldLaw W] {s b F}
      (h : RepApprox W s b F) (hgen : .gen ∈ s) :
    SplitCost W

  repFamily_of_flips {K V ι} (W : World K V) (b : Prop) (l : Filter ι)
      (m : ι → Motions W) (hp : ∀ i, Preserves W (m i))
      (hf : ∀ p, Flips l (fun i => m i p))
      (he : b → ∀ p (A : Lab K) (x : State (W.geo p) A),
        ∀ᶠ i in l, (m i p).whole x = x) :
    ∃ F, RepFamily W Set.univ b F ∧ ∀ R ∈ F, ∀ g : R, g * g = 1
  split_of_flips {K ι} {G : Geo K} {l : Filter ι} {m : ι → Motion G}
      (hf : Flips l m) : Split G

export ReplicationResults (repCenter_min split_of_repApprox splitCost_of_repApprox
  repFamily_of_flips split_of_flips)

variable [ReplicationResults] {K : LabelKit} {V ι : Type}

theorem replicates_of_flips (W : World K V) (l : Filter ι) (m : ι → Motions W)
    (hp : ∀ i, Preserves W (m i)) (hf : ∀ p, Flips l (fun i => m i p)) :
    Replicates W := by
  obtain ⟨F, hF, _⟩ := repFamily_of_flips W False l m hp hf False.elim
  exact ⟨F, hF⟩

variable {W : World K V}

theorem Replicates.split (h : Replicates W) (p : RefSite V) : Split (W.geo p) := by
  obtain ⟨_, hF⟩ := h
  exact split_of_repApprox hF.approx p trivial

theorem Replicates.splitCost [WorldLaw W] (h : Replicates W) : SplitCost W := by
  obtain ⟨_, hF⟩ := h
  exact splitCost_of_repApprox hF.approx trivial

theorem Replicates.goodWorld [WorldLaw W] (h : Replicates W)
    (hg : Control W.gen) (hl : ∀ v, Control (W.loc v)) :
    GoodWorld W where
  toSplitCost := h.splitCost
  splitGen := h.split .gen
  splitLoc v := h.split (.loc v)
  controlGen := hg
  controlLoc := hl

end OAI.NumberTheory.Langlands.EN
