import OAI.Geometry.Skein.EnhancedSewing.Excision
import OAI.Geometry.Skein.FramedFamily.RegularFamilies
import OAI.Geometry.Skein.SeparatingCut.PermutationSign

/-!
Reordering a family of insertion balls with the same chart germs changes evaluation by the graded
permutation sign.
-/

namespace OAI.Geometry.Skein.BallReparametrization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter _root_.Topology
open Skein SeparatingCut
open TangleCategory EnhancedSewing FramedFamily

variable {K : BallOperations} {W : OrientedAmbient} {h : PhaseMode}

def parity (i : LabelledBall K W) := i.lbl.g.1

inductive SignedEquivalence : List (LabelledBall K W) → List (LabelledBall K W) → ℂ → Prop where
  | perm {l r c} : SignedPerm parity l r c → SignedEquivalence l r c
  | germ {l r} : List.Forall₂ (LabelledBall.Reparametrization id) l r → SignedEquivalence l r 1
  | trans {l m r c d} : SignedEquivalence l m c → SignedEquivalence m r d → SignedEquivalence l r (c*d)

def Equivalent (l r : List (LabelledBall K W)) := ∃ c, SignedEquivalence l r c

variable {l m r : List (LabelledBall K W)} {c d : ℂ}

lemma by_id (i : LabelledBall K W) : LabelledBall.Reparametrization id i i := ⟨rfl, fun _ _ => .rfl⟩

namespace SignedEquivalence

lemma equivalent (e : SignedEquivalence l r c) : Equivalent l r := ⟨_, e⟩

lemma refl (l : List (LabelledBall K W)) : SignedEquivalence l l 1 := .perm (.refl l)

lemma symm (e : SignedEquivalence l r c) : SignedEquivalence r l c := by
  induction e with
  | perm e => exact .perm e.symm
  | germ e =>
    apply SignedEquivalence.germ
    induction e with
    | nil => exact .nil
    | cons h _ ih => exact .cons ⟨h.1.symm,fun x hx => (h.2 x hx).symm⟩ ih
  | trans _ _ ih ik => rw [mul_comm]; exact ik.trans ih

lemma prefixWith (e : SignedEquivalence l r c) (m) : SignedEquivalence (m ++ l) (m ++ r) c := by
  induction e with
  | perm e => exact .perm (e.prefixWith m)
  | germ e => exact .germ (List.rel_append
      (List.forall₂_same.mpr fun _ _ => by_id _) e)
  | trans _ _ ih ik => exact ih.trans ik

lemma block (l r : List (LabelledBall K W)) :
    SignedEquivalence (l ++ r) (r ++ l) (koszulSign (weight parity l) (weight parity r)) :=
  .perm (.block ..)

end SignedEquivalence

namespace Equivalent

lemma gaps_eq (h : Equivalent l r) : openings l = openings r := by
  obtain ⟨_, e⟩ := h
  induction e with
  | perm v => simp [openings,v.perm.mem_iff]
  | germ e => simpa using openings_map e
  | trans _ _ v w => exact v.trans w

lemma pair (h : Equivalent l r) :
    l.Pairwise LabelledBall.Disjoint → r.Pairwise LabelledBall.Disjoint := by
  obtain ⟨_, e⟩ := h
  induction e with
  | perm v => exact (v.perm.pairwise_iff (fun {_ _} h => Disjoint.symm h)).mp
  | germ e =>
    induction e with
    | nil => exact id
    | cons h e ih =>
      rw [pair_cons, pair_cons, ← h.body, image_id, ← balls_map e, image_id]
      exact fun ⟨u, v⟩ => ⟨u, ih v⟩
  | trans _ _ v w => exact w ∘ v

lemma all (h : Equivalent l r) (P : LabelledBall K W → Prop)
    (mono : ∀ {i j}, LabelledBall.Reparametrization id i j → P i → P j) :
    (∀ i ∈ l, P i) → ∀ j ∈ r, P j := by
  obtain ⟨_, e⟩ := h
  induction e with
  | perm v => exact fun p _ hi => p _ (v.perm.mem_iff.mpr hi)
  | germ e =>
    induction e with
    | nil => exact id
    | cons h _ ih =>
      intro p j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact mono h (p _ (.head ..))
      · exact ih (fun _ hi => p _ (.tail _ hi)) j hj
  | trans _ _ v w => exact w ∘ v

end Equivalent

def underlyingDiagram (b : TangleCategory.Filling K W) (e : Equivalent b.list r) :
    TangleCategory.Filling K W :=
  { b with
    list := r
    pair := e.pair b.pair
    collar := e.all _ (fun h p x hx => by
        rw [← h.1]; exact (pullFrame_congr (A := TangleCategory.Euclidean 4) b.w (h.2 x hx).symm).trans (p x hx)) b.collar }

lemma exterior (b : TangleCategory.Filling K W) (e : Equivalent b.list r) :
    (underlyingDiagram b e).exterior = b.exterior :=
  congrArg (·ᶜ) e.gaps_eq.symm

lemma sheetSupport (b : TangleCategory.Filling K W) (e : Equivalent b.list r) :
    (underlyingDiagram b e).exteriorSurface = b.exteriorSurface :=
  congrArg (· ∩ TangleCategory.support b.w) (BallReparametrization.exterior b e)

def diagram (p : PhasedDiagram h K W) (e : Equivalent p.diagram.list r) : PhasedDiagram h K W :=
  ⟨underlyingDiagram p.diagram e, p.phase, by rw [BallReparametrization.exterior]; exact p.compatiblePhase⟩

def filling {N : Manifold.Collars.CompactPiece 3} {x : PhasedTangle (boundarySite h N)}
    (p : PhasedFilling K N x) {l}
    (e : Equivalent p.diagram.list l) : PhasedFilling K N x where
  toPhasedDiagram := diagram p.toPhasedDiagram e
  collar := p.collar
  tight := by erw [sheetSupport _ e]; exact p.tight
  ends := p.ends

lemma moved_id {a b : PhasedDiagram h K W} (w : a.diagram.w = b.diagram.w)
    (u : a.PhaseEqOnExterior b)
    (g : List.Forall₂ (LabelledBall.Reparametrization id) a.diagram.list b.diagram.list) :
    a.AmbientIsotopic b := by
  exact ⟨fun _ => Diffeomorph.refl .., rfl, contMDiff_snd,
    ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩,
    w.trans (pullFrame_id b.diagram.w).symm, g, fun _ hx => (u hx).symm⟩

variable {I V : Type} [AddCommGroup V] [Module ℂ V]

lemma SignedEquivalence.induct (P : List (LabelledBall K W) → List (LabelledBall K W) → ℂ → Prop)
    (germ : ∀ {l r}, List.Forall₂ (LabelledBall.Reparametrization id) l r → P l r 1)
    (swap : ∀ p i j s, P (p ++ i :: j :: s) (p ++ j :: i :: s) (koszulSign (parity i) (parity j)))
    (trans : ∀ {l m r c d}, SignedEquivalence l m c → SignedEquivalence m r d →
      P l m c → P m r d → P l r (c*d)) (e : SignedEquivalence l r c) :
    P l r c := by
  induction e with
  | perm v =>
    induction v with
    | refl => exact germ (List.forall₂_same.mpr fun _ _ => by_id _)
    | swap => exact swap ..
    | trans a b x y => exact trans (.perm a) (.perm b) x y
  | germ g => exact germ g
  | trans a b x y => exact trans a b x y

lemma eval_eq_smul {f : I → PhasedDiagram h K W} {v : I → V}
    (hv : RespectsRelations f v)
    (lift : ∀ i l (e : Equivalent (f i).diagram.list l), ∃ k, f k = diagram (f i) e)
    {i j} (e : SignedEquivalence (f i).diagram.list (f j).diagram.list c)
    (w : (f i).diagram.w = (f j).diagram.w) (u : (f i).PhaseEqOnExterior (f j)) :
    v i = c • v j := by
  let P (l r : List (LabelledBall K W)) (a : ℂ) :=
    ∀ i j, (f i).diagram.list = l → (f j).diagram.list = r →
    (f i).diagram.w = (f j).diagram.w → (f i).PhaseEqOnExterior (f j) → v i = a • v j
  refine e.induct P ?_ ?_ ?_ i j rfl rfl w u
  · rintro _ _ g i j rfl rfl w u
    rw [one_smul]
    exact hv.isotopy _ _ (moved_id w u g)
  · intro p i j s x y hx hy w u
    exact hv.gradedSwap x y p s i j u w hx hy
  · rintro _ m _ a b g _ h₁ h₂ i j rfl rfl w u
    obtain ⟨k, hk⟩ := lift i _ g.equivalent
    have hm : (f k).diagram.list = m := by rw [hk]; rfl
    rw [h₁ i k rfl hm (by rw [hk];rfl) (by rw [hk];exact fun _ _ => rfl),
        h₂ k j hm rfl (by rw [hk];exact w),mul_smul]
    rw [hk]
    exact fun _ hx => u ((BallReparametrization.exterior _ g.equivalent).le hx)

lemma evalEqSmul_filling {N : Manifold.Collars.CompactPiece 3} {x : PhasedTangle (boundarySite h N)}
    {v : PhasedFilling K N x → V} (hv : RespectsRelations PhasedFilling.toPhasedDiagram v)
    {p q : PhasedFilling K N x} (e : SignedEquivalence p.diagram.list q.diagram.list c)
    (w : p.diagram.w = q.diagram.w) (u : p.toPhasedDiagram.PhaseEqOnExterior q.toPhasedDiagram) :
    v p = c • v q :=
  eval_eq_smul hv (fun p _ g => ⟨filling p g, rfl⟩) e w u

end

end OAI.Geometry.Skein.BallReparametrization
