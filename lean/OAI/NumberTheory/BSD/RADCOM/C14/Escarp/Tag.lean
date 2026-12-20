module
public import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Optic

/-!
# Ridge scores and one-tag inequality

`Ridge.crown` gives a flag on the slots. `Ridge.score` combines a ridge
and an offer on an external register. `RidgePack` supplies coherence
and mean.

`OneTag` controls the price given by tape comparison in presence
of a placement.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet Coh Drum OAI.NumberTheory.HeckeWeil.AR Filter OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

variable {W : Coh} {R : Type*}

namespace Ridge

variable [Fintype R] [W.Here] (Z : Ridge W R)

def crown : ℝ → Thread W :=
  fun s => Finset.univ.sup fun r => Z.tier r s

/-- External sum in one sector. -/
def branch (r : R) (x : W.G.Back.NFlag) : ℝ → Thread W :=
  fun s => (jumps (Z.tier r)).sup fun t => rect (Z.tier r t) (x.cut (s-t))

/-- External sum. -/
def score (x : R → W.G.Back.NFlag) : ℝ → Thread W :=
  fun s => Finset.univ.sup fun r => Z.branch r (x r) s

omit [W.Here] in
theorem crown_apply (s B w) :
    Z.crown s B w = Finset.univ.sup (fun r => Z.tier r s B w) := by
  simp only [crown, Finset.sup_apply]

omit [Fintype R] in
theorem branch_apply (r x s B w) :
    Z.branch r x s B w = (jumps (Z.tier r)).sup (fun t => Z.tier r t B w * x.cut (s-t)) := by
  simp only [branch, Finset.sup_apply, rect_apply]

theorem score_apply (x s B w) :
    Z.score x s B w = Finset.univ.sup (fun r => Z.branch r (x r) s B w) := by
  simp only [score, Finset.sup_apply]

variable {Z} {D : Drum W} {rel : Setoid R} (z : Z.Good D rel)

namespace Good

include z

theorem ladder (r) : Ladder (Z.sector r) (Z.tier r) where
  step := by
    obtain ⟨m,h⟩ := z.mesh r
    have l (x y) (a : ∀ t ∈ m, x ≤ t → y ≤ t) :
        Z.tier r x ≤ Z.tier r y := by
      rcases le_or_gt x Z.M with hx|hx
      · obtain ⟨t,ht,hxt,e⟩ := h x hx
        exact e.trans_le (z.anti r (a t ht hxt))
      · rw [z.ceil r hx]
        exact bot_le
    exact ⟨m, fun x y i => le_antisymm (l x y fun t ht => (i t ht).mp)
      (l y x fun t ht => (i t ht).mpr)⟩
  anti := z.anti r
  full := (eventually_le_atBot _).mono (fun _ => z.floor r)
  nil := (eventually_gt_atTop _).mono (fun _ => z.ceil r)

theorem crown_floor : Z.crown (-Z.M) = D.full := by
  funext B w
  rw [crown_apply]
  exact (z.direct B w).sup_eq

theorem crown_ceil : Ceil Z.crown Z.M := by
  intro t ht
  exact bot_unique (Finset.sup_le fun r _ => (z.ceil r ht).le)

variable {r : R} {x : W.G.Back.NFlag} {X : W.G.Back.Cut}
variable {s t w : ℝ} {B : Box}

theorem le_branch (t) :
    Z.tier r t B w * x.cut (s-t) ≤ Z.branch r x s B w := by
  by_cases e : Z.tier r t = ⊥
  · simp [e]
  obtain ⟨u,hu,l,h⟩ := (z.ladder r).pick e
  rw [branch_apply, h]
  refine le_trans ?_ (Finset.le_sup hu)
  exact mul_le_mul' le_rfl (x.anti (sub_le_sub_left l _))

theorem branch_le :
    Z.branch r x s B w ≤ X ↔ ∀ t, Z.tier r t B w * x.cut (s-t) ≤ X := by
  refine ⟨fun h t => (z.le_branch t).trans h, fun h => ?_⟩
  rw [branch_apply]
  exact Finset.sup_le fun t _ => h t

variable {y : R → W.G.Back.NFlag}

theorem score_le :
    Z.score y s B w ≤ X ↔ ∀ r t, Z.tier r t B w * (y r).cut (s-t) ≤ X := by
  simp [score_apply, Finset.sup_le_iff, z.branch_le]

theorem le_score (r t) :
    Z.tier r t B w * (y r).cut (s-t) ≤ Z.score y s B w :=
  z.score_le.mp le_rfl r t

end Good

structure Scores (Z : Ridge W R) (D : Drum W) (rel : Setoid R) : Prop where
  crown : D.Song Z.crown
  score {A x} : Offer rel A x → (D.extend A).Song (Z.score x)
  mean {A x} : Offer rel A x →
    (D.extend A).mean (Z.score x) = D.mean Z.crown + 𝔼 r, (x r).mean

end Ridge

class RidgePack : Prop where
  scores {W : Coh} [W.Here] {R : Type} [Fintype R] [Nonempty R] {Z : Ridge W R}
    {D : Drum W} {rel : Setoid R} (h : D.Good) (z : Z.Good D rel) : Z.Scores D rel

/-- One coefficient at one ridge. -/
structure Note (W : Coh) [W.Here] (R : Type*) where
  L : Lodge W R
  D : Drum W
  Z : Ridge W R
  P : Placement W R
  p : Param
  c : ℝ
  ρ : ℝ
  H : R → W.G.Back.NFlag
  d : ℝ
  budget : ℝ

namespace Note
variable [W.Here] (n : Note W R)

def y (r : R) : W.G.Back.NFlag := (n.c * n.p.alpha) • n.H r

def A : ℝ := n.c * n.p.T * n.p.L ^ 3

variable [Fintype R]

/-- Price before rescaling. -/
def raw : W.G.Back.NFlag :=
  (n.D.extend n.L.pkt).wave (n.Z.score n.y) n.d

variable [AddCommGroup R]

structure Good : Prop where
  lodge : n.L.Good n.D.v
  drum : n.D.Good
  log_le : logPrime n.D.p ≤ n.p.T*n.p.P
  ridge : n.Z.Good n.D n.L.rel
  placement : n.P.Good n.L n.p n.D n.Z n.c n.budget
  tags : n.L.Tags n.p n.ρ n.H
  c : 0 < n.c
  ρ : 0 ≤ n.ρ
  d : 0 < n.d
  small : n.d ≤ n.c / n.p.P ^ 2
  budget : n.Z.M + 3 * n.A ≤ n.budget

end Note

class OneTag : Prop where
  bound {W : Coh} [W.Here] {R : Type} [Fintype R] [AddCommGroup R] {n : Note W R}
    (g : n.Good) (k : ℝ) :
    n.L.due n.D.v n.p.T (n.D.T n.d)
        ((n.p.P / (0.1*n.c)) • n.raw.shift k)
      ≤ W.fee n.p.T n.L.sep n.L.X + 10*n.ρ + 1/n.p.L

end OAI.NumberTheory.BSD.RADCOM.C14
