module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldBase
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission.Shadow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalHorizon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalMaximalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Glue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueTile
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldCrossing

/-!
# Hidden patches

Basic concepts, interfaces, and shared causal geometry. In particular:
the sheet calculus for combining patches (even mixed future/past).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public noncomputable section

open SmoothBranching

open Set Filter
open scoped Topology ContDiff

/-!
## Model crossings

Input patches from the model collapse. Only the data on E need match.
Signals near the face serve later to exclude second endpoints at gluing,
and for the first-reception result.
-/

structure Patch (X : Mission) where
  P : Set X.M
  signal : ℕ → X.M

/-- One-sided region of development depending only on E. -/
def zone (X : Mission) (s : Dir) (E : Set (V 3)) :=
  (s.orient X.g).chronFuture X.U X.slice ∩ X.domain E

namespace Patch
variable {X : Mission} (a : Patch X)

def face := a.P ∩ frontier X.U

structure Raw (s : Dir) (E : Set (V 3)) : Prop where
  sub : X.U ⊆ a.P
  ricciFlat : X.g.RicciFlat ∞ a.P
  strong : X.g.StronglyCausal a.P
  nonempty : a.face.Nonempty
  panels : (s.orient X.g).Panels X.U a.face
  blowup : Tendsto (fun n => |X.g.kretsch (a.signal n)|) atTop atTop
  mem (n) : a.signal n ∈ zone X s E
  near (n) : ∀ z ∈ a.face, ∀ᶠ y in 𝓝 z, y ∈ X.U →
    y ∈ zone X s E ∧ (s.orient X.g).Causal X.U (a.signal n) y

end Patch

def model : Test :=
  fun B s d => ∃ E ⊆ B.disk, IsOpen E ∧ IsConnected E ∧
    ∃ X : Mission, X.Valid ∧ EqOn X.data d E ∧ ∃ a : Patch X, a.Raw s E

class ModelAPI : Prop where
  stable : Stable model

/-- Given any catalogue of hidden patches, with pairwise overlap only on
the development itself, get the joint conclusions. -/
class DisplayAPI : Prop where
  display {X : Mission} {ι : Type} [Nonempty ι] {s : ι → Dir} {E : ι → Set (V 3)}
      {a : ι → Patch X} (vx : X.Valid)
      (op : ∀ i, IsOpen (E i)) (dis : Pairwise fun i j => Disjoint (E i) (E j))
      (raw : ∀ i, (a i).Raw (s i) (E i))
      (meet : Pairwise fun i j => (a i).P ∩ (a j).P ⊆ X.U)
      {W} (out : ∀ i, W ⊆ X.domain (E i)ᶜ) :
    Success X W s

/-! ## Joint readings contract -/

/-- We have a Kretschmann witness. -/
def KretschWitness (X : Mission) : Prop := ∃ x ∈ X.U, X.g.kretsch x ≠ 0

/-- The measurement results in any valid reference attachment. -/
class ReportAPI : Prop where
  readout : Readout
  records {X : Mission} : X.Valid → KretschWitness X → ∀ A : Attachment X, A.Valid → A.Free
  samples {ι : Type} [Nonempty ι] {X : Mission} {A : Attachment X}
      (vx : X.Valid) (w : KretschWitness X) (va : A.Valid)
      (s : ι → Dir) (z : ι → X.M) (hz : ∀ i, z i ∈ A.horizon (s i))
      (sep : ∀ i, ∀ᶠ x in 𝓝 (z i), ∀ j, z j = x → j = i) :
    ∃ U : ι → Set X.M, (∀ i, IsOpen (U i)) ∧ (∀ i, z i ∈ U i) ∧
      ∀ a : ι → Site X,
        (∀ i, ∀ l ∈ (a i).launches, A.Cross ⟨s i, l⟩) →
        (∀ i, (a i).patch (s i) A ⊆ U i) →
        Samples s A a

open SmoothBranching.Lor

/-! ## Changing direction -/

variable {N : Mfd 4} {g h : Lor N} {M D S : Set N} {k : ℕ∞ω} {X : Mission}

lemma reverse_depend [LimitAPI] : g.reverse.depend D S = g.depend D S := by
  have aux (g : Lor N) : g.reverse.depend D S ⊆ g.depend D S := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    rintro p hp ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := hx.2 _ hp.reverse ⟨-t, congrArg p (neg_neg _)⟩
    exact ⟨-u, hu⟩
  exact Subset.antisymm (aux _) (by simpa only [reverse_reverse] using aux g.reverse)

namespace Dir
variable (s : Dir)

lemma agree (e : EqOn g.cone h.cone D) : EqOn (s.orient g).cone (s.orient h).cone D :=
  fun _ hx => congrArg s.cone (e hx)

lemma twice (g : Lor N) : s.orient (s.orient g) = g := by
  cases s
  · rfl
  exact g.reverse_reverse

lemma disagree {s t : Dir} (hne : s ≠ t) :
    (s.orient g).reverse = t.orient g := by
  cases s <;> cases t
  · exact (hne rfl).elim
  · rfl
  · exact g.reverse_reverse
  · exact (hne rfl).elim

lemma depend [LimitAPI] : (s.orient g).depend D S = g.depend D S := by
  cases s
  · rfl
  exact reverse_depend

lemma acausal [PathTheory] (h : g.Acausal D S) : (s.orient g).Acausal D S := by
  cases s
  · exact h
  · exact h.reverse

lemma cauchy [PathTheory] [LimitAPI] (h : g.Cauchy D S) : (s.orient g).Cauchy D S := by
  cases s
  · exact h
  · exact h.reverse

lemma good (h : g.GoodOn D) : (s.orient g).GoodOn D := by
  cases s
  · exact h
  · exact h.reverse

lemma ricciFlat (h : g.RicciFlat k D) : (s.orient g).RicciFlat k D := by
  cases s
  · exact h
  · exact h.reverse

lemma vacuum (h : g.Vacuum k D) : (s.orient g).Vacuum k D := by
  cases s
  · exact h
  · exact h.reverse

lemma strong [LimitAPI] (h : g.StronglyCausal D) : (s.orient g).StronglyCausal D := by
  cases s
  · exact h
  · exact h.reverse

lemma iso {L : Mfd 4} {g' : Lor L} {E : Set L} {f} (hf : g.IsoEmb g' k D E f) :
    (s.orient g).IsoEmb (s.orient g') k D E f := by
  cases s
  · exact hf
  · exact hf.reverse

lemma convex [PathTheory] (hc : g.CausallyConvex D S) :
    (s.orient g).CausallyConvex D S := by
  cases s
  · exact hc
  · intro x z y a b hx hy
    exact hc (Causal.of_reverse b) (Causal.of_reverse a) hy hx

end Dir

lemma initial_slice (vx : X.Valid) (s : Dir) : (s.orient X.g).InitialSlice X.σ :=
  ⟨vx.toDev.initialSlice.cd, vx.toDev.initialSlice.spacelike⟩

lemma Attachment.Valid.regular {A : Attachment X} (va : A.Valid) (s : Dir) :
    (s.orient A.g).Regular ∞ A.D :=
  (s.vacuum va.vacuum).toRegular

/-! ## Zones and escape -/

section

variable {s : Dir} {x y : X.M} {E : Set (V 3)}

lemma zone_sub : zone X s E ⊆ X.U := fun _ hx => hx.2.1

lemma apart [PathTheory] [LimitAPI] (vx : X.Valid)
    {Q R : Set X.M} {E F : Set (V 3)}
    (hq : Q ⊆ X.domain E) (hr : R ⊆ X.domain F) (d : Disjoint E F) :
    ∀ a ∈ Q, ∀ b ∈ R, ¬ X.g.Causal X.U a b ∧ ¬ X.g.Causal X.U b a := by
  intro a ha b hb
  constructor
  · intro c
    obtain ⟨_, e, f⟩ := vx.shadow_overlap c
    exact disjoint_left.mp d ((hq ha).2 e) ((hr hb).2 f)
  · intro c
    obtain ⟨_, f, e⟩ := vx.shadow_overlap c
    exact disjoint_left.mp d ((hq ha).2 e) ((hr hb).2 f)

section
variable [PathTheory] [LimitAPI] (vx : X.Valid)
include vx

lemma open_zone (h : IsOpen E) : IsOpen (zone X s E) :=
  ((s.good vx.toGoodOn).isOpen_chronFuture vx.isOpen).inter (vx.open_domain h)

lemma strict_forward (hx : x ∈ (s.orient X.g).chronFuture X.U X.slice)
    (c : (s.orient X.g).Causal X.U x y) :
    y ∈ (s.orient X.g).chronFuture X.U X.slice := by
  have e := (s.cauchy vx.cauchy).past_eq_diff (s.good vx.toGoodOn) vx.isOpen
  exact by_contra fun hy =>
    (e.subset (c.mem_past (e.symm.subset ⟨c.right_mem, hy⟩))).2 hx

omit [LimitAPI] in
lemma zone_prior (hx : x ∈ (s.orient X.g).chronFuture X.U X.slice)
    (c : (s.orient X.g).Causal X.U x y) (hy : y ∈ zone X s E) :
    x ∈ zone X s E := by
  refine ⟨hx, c.left_mem, subset_trans ?_ hy.2.2⟩
  have hf := (s.good vx.toGoodOn).chronFuture_subset_future hx
  cases s
  · exact vx.shadow_sub_after hf c
  · obtain ⟨z, hz, k⟩ := hf
    exact vx.shadow_sub_before ⟨z, hz, k.of_reverse⟩ c.of_reverse

lemma convex_zone : (s.orient X.g).CausallyConvex X.U (zone X s E) :=
  fun _ _ _ a b hx => zone_prior vx (strict_forward vx hx.1 a) b

end

/-! ## Signals run out of reach of every fixed compact set -/

variable [KAPI]

lemma escapes {N : Mfd 4} {g : Lor N} {P K : Set N} (hg : g.Regular 2 P) {x : ℕ → N}
    (blowup : Tendsto (fun n => |g.kretsch (x n)|) atTop atTop)
    (hk : IsCompact K) (sub : K ⊆ P) :
    ∀ᶠ n in atTop, x n ∉ K := by
  obtain ⟨c, hc⟩ := (hk.image_of_continuousOn (f := fun z => |g.kretsch z|)
    (fun _ hz => (hg.kretsch_continuousAt (sub hz)).abs.continuousWithinAt)).bddAbove
  exact (blowup.eventually (eventually_gt_atTop c)).mono
    fun n gt hn => gt.not_ge (hc (mem_image_of_mem _ hn))

lemma late [PathTheory] [LimitAPI] (vx : X.Valid) {sig : ℕ → X.M}
    (blowup : Tendsto (fun n => |X.g.kretsch (sig n)|) atTop atTop)
    (mem : ∀ n, sig n ∈ zone X s E)
    {K} (hk : IsCompact K) (sub : K ⊆ X.U) :
    ∀ᶠ n in atTop, sig n ∉ (s.orient X.g).past X.U K := by
  have gd := s.good vx.toGoodOn
  have cap := (s.cauchy vx.cauchy).isCompact_past_inter_future gd vx.isOpen hk sub
  exact (escapes vx.toRegular.two blowup cap (inter_subset_left.trans past_subset)).mono
    fun n hn hp => hn ⟨hp, gd.chronFuture_subset_future (mem n).1⟩

end

/-!
## One-sided sheets

The part of a mixed-direction attachment belonging to a single patch.
The frontier panel is oriented to the future here. There is no need to assume
global hyperbolicity, nor even connectedness, of this extension set.

We also give an endless-curve lemma, used to compute dependence domains when
these sheets are combined.
-/

variable {x : N}

section
variable {P : Set N}

structure Sheet (g : Lor N) (M P : Set N) : Prop where
  open_M : IsOpen M
  sub : M ⊆ P
  ricciFlat : g.RicciFlat ∞ P
  panels : g.Panels M (P ∩ frontier M)

lemma Sheet.isOpen (h : Sheet g M P) : IsOpen P := h.ricciFlat.isOpen

/-- Consequences of the local optical geometry. -/
class SheetAPI : Prop where
  past {N : Mfd 4} {g : Lor N} {M P : Set N} : Sheet g M P → g.PastSet P M
  step {N : Mfd 4} {g : Lor N} {M P V : Set N} {x : N} :
    Sheet g M P → x ∈ P ∩ frontier M → V ∈ 𝓝 x →
    ∃ y, y ≠ x ∧ g.Causal (V ∩ (P ∩ frontier M)) y x

namespace Sheet
export SheetAPI (past step)
end Sheet

private lemma panels_local' {H : Set N}
    (get : ∀ x ∈ H, ∃ (g' : Lor N) (M' H' : Set N), g'.Panels M' H' ∧
      (∀ᶠ y in 𝓝 x, g.cone y = g'.cone y ∧ (y ∈ M ↔ y ∈ M') ∧ (y ∈ H ↔ y ∈ H'))) :
    g.Panels M H := by
  intro x hx
  obtain ⟨g', M', H', p, e⟩ := get x hx
  obtain ⟨f, U, ho, hu, cd, h⟩ := p x (e.self_of_nhds.2.2.mp hx)
  obtain ⟨V, sub, hv, hx⟩ := mem_nhds_iff.mp e
  refine ⟨f, U ∩ V, ho.inter hv, ⟨hu, hx⟩, cd.mono inter_subset_left, ?_⟩
  intro y hy
  unfold Lor.causal Lor.mat
  rw [(sub hy.2).1, (sub hy.2).2.1, (sub hy.2).2.2]
  exact h y hy.1

lemma panels_local {H : Set N}
    (get : ∀ x ∈ H, ∃ (g' : Lor N) (H' : Set N), g'.Panels M H' ∧
      (∀ᶠ y in 𝓝 x, g.cone y = g'.cone y ∧ (y ∈ H ↔ y ∈ H'))) :
    g.Panels M H := by
  apply panels_local'
  intro x hx
  obtain ⟨g', H', p, e⟩ := get x hx
  exact ⟨_, _, _, p, e.mono fun _ h => ⟨h.1, Iff.rfl, h.2⟩⟩

lemma panels_change {H M' : Set N} (p : g.Panels M' H)
    (e : ∀ x ∈ H, ∀ᶠ y in 𝓝 x, y ∈ M ↔ y ∈ M') :
    g.Panels M H :=
  panels_local' fun x hx => ⟨_, _, _, p, (e x hx).mono fun _ h => ⟨rfl, h, Iff.rfl⟩⟩

/-!
## Using local panel optics

Both features of `SheetAPI` follow from the optical charts already available
in the proof of smooth branching. The panel coordinate can be taken to be a
weak time function locally; and one can go back along its null normal.
-/

open SmoothBranching.Future SmoothBranching.Future.Zone SmoothBranching.PDE in
theorem sheetAPI [CurvatureAPI] [Ein.Evolution] [Zone.TubeAPI] [TubePlusAPI]
    [PathTheory] [TrialAPI] : SheetAPI := by
  obtain ⟨R, hr⟩ := TrialAPI.get
  have get {N : Mfd 4} {g : Lor N} {M P} (h : Sheet g M P) {x} (hx : x ∈ P ∩ frontier M) :
      ∃ l : BoxLab R ⟨N, M, P, P ∩ frontier M, g, 0⟩, l.Ready ∧ l.x = x :=
    BoxLab.exists_ready hr ⟨h.open_M, h.sub, inter_subset_left, h.panels, h.ricciFlat.einstein⟩ hx
  refine ⟨?_, ?_⟩
  · intro N g M P h x y c
    refine c.of_local (fun a b => b ∈ M → a ∈ M) (fun ab bc hc => ab (bc hc)) ?_
    intro z hz
    by_cases hm : z ∈ M
    · exact ⟨_, h.open_M.mem_nhds hm, fun _ _ e _ => e.left_mem.2⟩
    by_cases hc : z ∈ closure M
    · obtain ⟨l, hl, rfl⟩ := get h ⟨hz, h.open_M.frontier_eq.symm.subset ⟨hc, hm⟩⟩
      refine ⟨_, l.open_foot.mem_nhds l.mem_foot, fun a b e hb => (l.side e.left_mem.2).mpr ?_⟩
      exact lt_of_le_of_lt (e.test_le (fun _ hw => hl.weak hw.2)) ((l.side e.right_mem.2).mp hb)
    · exact ⟨_, isClosed_closure.isOpen_compl.mem_nhds hc,
        fun _ _ e hb => (e.right_mem.2 (subset_closure hb)).elim⟩
  · intro N g M P V x h hx hv
    obtain ⟨l, hl, rfl⟩ := get h hx
    exact hl.step l.mem_foot hx hv

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Hidden.sheetAPI

/-! ## Finding an endless curve -/

variable [LimitAPI] {W : Set N}

private lemma step_interior (hg : g.GoodOn W) (hx : x ∈ interior W) :
    ∃ y, y ≠ x ∧ g.Causal W x y := by
  obtain ⟨p, hp, rfl⟩ := (hg.mono interior_subset).exists_ray isOpen_interior hx
  by_contra! h
  refine hp.future _ hx (tendsto_const_nhds.congr' ?_)
  exact (eventually_ge_atTop 0).mono fun t ht =>
    (by_contra fun he => h _ (Ne.symm he) ((hp.causal le_rfl ht).mono interior_subset))

/-- A locally closed set with a step forward at every non-interior point admits
endless future curves within that set. Compare `Future.exists_ray` for
the case with a temporal function (then simpler, using a compact maximum).
Proof: If there's no ray from x, every point to its future has compact future
and strong causality. But then by Zorn's lemma there is a maximal such point,
contradicting that we can always advance. -/
lemma ray_of_step (hg : g.GoodOn W) (hw : IsLocallyClosed W)
    (step : ∀ y ∈ W, y ∉ interior W → ∃ z, z ≠ y ∧ g.Causal W y z)
    (hx : x ∈ W) :
    ∃ p, g.Ray W p ∧ p 0 = x := by
  by_contra! no
  obtain ⟨y, -, c, last⟩ := hg.exists_latest hw hx no isClosed_univ trivial
  obtain ⟨z, ne, e⟩ := Classical.byCases (step_interior hg) (step y c.right_mem)
  exact ne (last z trivial e)

end

/-!
## Combining patches

An open extension covered by sheets oriented in arbitrary time directions.
We show:

* if strongly causal on each sheet, strongly causal in full;
* if the interior is a Cauchy development, the dependence domain is exactly
  this interior, and each sheet gives the corresponding portion of the
  **genuine** Cauchy horizon in its direction, missing the opposite horizon.
-/

variable {ι : Type}

structure Arrangement (g : Lor N) (M D : Set N) (s : ι → Dir) (P : ι → Set N) : Prop where
  sheet (i) : Sheet ((s i).orient g) M (P i)
  cover : D = ⋃ i, P i
  overlap : Pairwise fun i j => P i ∩ P j ⊆ M

section
variable [PathTheory] [LimitAPI] {P : Set N}

/-- The closed post side of a sheet in an extension does not belong to
the dependence domain, if it is a future set. -/
private lemma excluded [SheetAPI] (h : Sheet g M P) (hm : S ⊆ M)
    (hd : IsOpen D) (hg : g.GoodOn D) (hsub : P ⊆ D)
    (closed : closure (P \ M) ∩ D ⊆ P \ M)
    (future : ∀ {x y}, g.Causal D x y → x ∈ P \ M → y ∈ P \ M)
    (hx : x ∈ P \ M) :
    x ∉ g.depend D S := by
  -- Past endless ray in the post side.
  have hw : IsLocallyClosed (P \ M) :=
    ⟨_, _, h.isOpen, h.open_M.isClosed_compl, rfl⟩
  have step (y) (hy : y ∈ P \ M) (hn : y ∉ interior (P \ M)) :
      ∃ z, z ≠ y ∧ g.reverse.Causal (P \ M) y z := by
    have cy : y ∈ closure M := by
      by_contra hc
      exact hn (mem_interior_iff_mem_nhds.mpr (inter_mem (h.isOpen.mem_nhds hy.1)
        ((isClosed_closure.isOpen_compl.eventually_mem hc).mono
          fun _ hz m => hz (subset_closure m))))
    have fy := h.open_M.frontier_eq.symm.subset ⟨cy, hy.2⟩
    obtain ⟨z, ne, c⟩ := h.step ⟨hy.1, fy⟩ univ_mem
    exact ⟨z, ne, c.reverse.mono fun _ hq =>
      ⟨hq.2.1, (h.open_M.frontier_eq.subset hq.2.2).2⟩⟩

  have inc : P \ M ⊆ D := sdiff_subset.trans hsub
  have rg : g.reverse.GoodOn D := Dir.past.good hg
  obtain ⟨p, hp, e⟩ := ray_of_step (rg.mono inc) hw step hx
  obtain ⟨q, hq, f⟩ := (hp.of_closed inc closed).extend rg hd
  have base := (f self_mem_Ici).trans e
  rw [← reverse_depend]
  intro hxD
  obtain ⟨t, ht⟩ := hxD.2 q hq ⟨0, base⟩
  have post : q t ∈ P \ M := by
    rcases le_total 0 t with ht | ht
    · rw [f ht]
      exact hp.mapsTo ht
    · exact future (hq.causal ht).of_reverse (base.symm ▸ hx)
  exact post.2 (hm ht)

/-- Localize the horizon to a causally convex open subset containing
the whole dependence domain M (itself a Cauchy development). -/
private lemma horizon_local
    (hg : g.GoodOn D) (hd : IsOpen D) (hp : IsOpen P) (hm : IsOpen M)
    (sub : M ⊆ P) (inc : P ⊆ D)
    (hc : g.Cauchy M S) (ha : g.Acausal D S)
    (dd : g.depend D S = M) (cv : g.CausallyConvex D P) (hx : x ∈ P) :
    g.depend P S = M ∧ (x ∈ g.horizon D S ↔ x ∈ g.horizon P S) := by
  have dep : g.depend P S = M := Subset.antisymm
    ((depend_mono hp inc).trans dd.subset) (hc.subset_depend hm sub)
  have eq : g.futureDepend D S = g.futureDepend P S := by
    rw [ha.futureDepend_eq hg hd, (ha.mono inc).futureDepend_eq (hg.mono inc) hp, dd, dep]
    apply Subset.antisymm
    · rintro y ⟨m, z, hz, c⟩
      exact ⟨m, z, hz, cv.causal c (sub (hc.subset hz)) (sub m)⟩
    · rintro y ⟨m, z, hz, c⟩
      exact ⟨m, z, hz, c.mono inc⟩
  rw [Lor.horizon, Lor.horizon, eq]
  refine ⟨dep, ?_, ?_⟩
  · rintro ⟨⟨-, cl⟩, n⟩
    refine ⟨⟨hx, cl⟩, ?_⟩
    rintro ⟨y, hy, c⟩
    exact n ⟨y, hy, c.mono inc⟩
  · rintro ⟨⟨-, cl⟩, n⟩
    refine ⟨⟨inc hx, cl⟩, ?_⟩
    rintro ⟨y, hy, c⟩
    exact n ⟨y, hy, c.restrict hg fun _ a b => cv a b hx hy.1⟩

/-- Empty horizon when the dependence domain is a future set. -/
private lemma not_horizon (hg : g.GoodOn P) (hp : IsOpen P)
    (ha : g.Acausal P S)
    (future : g.reverse.PastSet P (g.depend P S)) :
    x ∉ g.horizon P S := by
  rw [Lor.horizon, ha.futureDepend_eq hg hp]
  rintro ⟨⟨hx, cl⟩, n⟩
  obtain ⟨y, c⟩ := (hg.frequent_chron (hp.mem_nhds hx)).1.exists
  obtain ⟨z, ⟨hz, t, ht, c₀⟩, c'⟩ := ((mem_closure_iff_frequently.mp cl).and_eventually
    (c.eventually_left hg hp)).exists
  have c'' := c'.causal hg
  exact n ⟨y, ⟨future c''.reverse hz, t, ht, c₀.trans c''⟩, c⟩

end

namespace Arrangement
variable {s : ι → Dir} {P : ι → Set N}
variable (a : Arrangement g M D s P) {y : N}
include a

lemma find (hx : x ∈ D) : ∃ i, x ∈ P i :=
  mem_iUnion.mp (a.cover.subset hx)

lemma inc (i) : P i ⊆ D := (subset_iUnion _ i).trans a.cover.symm.subset

lemma isOpen : IsOpen D :=
  a.cover.symm ▸ isOpen_iUnion fun i => (a.sheet i).isOpen

lemma unique {i j} (h : x ∈ P i \ M) (k : x ∈ P j) : i = j :=
  by_contra fun e => h.2 (a.overlap e ⟨h.1, k⟩)

/-- The post side in a piece is relatively closed in the whole extension. -/
lemma closed (i) : closure (P i \ M) ∩ D ⊆ P i \ M := by
  rintro x ⟨hc, hx⟩
  obtain ⟨j, hj⟩ := a.find hx
  obtain ⟨_, k, h⟩ := mem_closure_iff.mp hc _ (a.sheet j).isOpen hj
  exact ⟨(a.unique h k).symm ▸ hj,
    closure_minimal (fun _ hx => hx.2) (a.sheet i).open_M.isClosed_compl hc⟩

section
variable [Nonempty ι]

lemma sub : M ⊆ D :=
  let i := Classical.ofNonempty (α := ι)
  (a.sheet i).sub.trans (a.inc i)

lemma ricciFlat : g.RicciFlat ∞ D := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ricciFlat_of_locally (a.sheet i).ricciFlat.reg₂ a.isOpen ?_
  intro x hx
  obtain ⟨j, hj⟩ := a.find hx
  exact ⟨_, hj, (s j).twice g ▸ (s j).ricciFlat (a.sheet j).ricciFlat⟩

lemma vacuum (hm : M.Nonempty) (hc : ∀ i, IsConnected (P i)) : g.Vacuum ∞ D :=
  ⟨a.ricciFlat, hm.mono a.sub,
    a.cover.symm ▸ isPreconnected_iUnion (hm.mono (subset_iInter fun i => (a.sheet i).sub))
      (fun i => (hc i).isPreconnected)⟩

end

variable [SheetAPI]

/-- That post is also a future set (in its own direction). -/
lemma future (i) (c : ((s i).orient g).Causal D x y) :
    x ∈ P i \ M → y ∈ P i \ M := by
  refine c.of_local (fun x y => x ∈ P i \ M → y ∈ P i \ M)
    (fun p q h => q (p h)) ?_
  intro z hz
  obtain ⟨j, hj⟩ := a.find hz
  refine ⟨_, (a.sheet j).isOpen.mem_nhds hj, fun x y e hx => ?_⟩
  obtain rfl := a.unique hx e.left_mem.2
  exact ⟨e.right_mem.2, fun hy => hx.2 ((a.sheet i).past (e.mono inter_subset_right) hy)⟩

variable [PathTheory]

/-- On a causal segment passing through a post point, at least one of
the endpoints is in that same post. -/
lemma reaches {i z} (a₁ : g.Causal D x z) (a₂ : g.Causal D z y) (h : z ∈ P i \ M) :
    x ∈ P i \ M ∨ y ∈ P i \ M := by
  cases he : s i
  · exact .inr (a.future i (by rw [he]; exact a₂) h)
  · exact .inl (a.future i (by rw [he]; exact a₁.reverse) h)

lemma convex_core : g.CausallyConvex D M := by
  intro x z y c d hx hy
  obtain ⟨j, hj⟩ := a.find d.left_mem
  exact by_contra fun h => (a.reaches c d ⟨hj, h⟩).elim (fun t => t.2 hx) (fun t => t.2 hy)

lemma convex (i) : g.CausallyConvex D (P i) := by
  intro x z y c d hx hy
  by_cases h : z ∈ M
  · exact (a.sheet i).sub h
  obtain ⟨j, hj⟩ := a.find d.left_mem
  have e := (a.reaches c d ⟨hj, h⟩).elim (fun t => a.unique t hx) (fun t => a.unique t hy)
  exact e ▸ hj

theorem strong (hs : ∀ i, g.StronglyCausal (P i)) : g.StronglyCausal D := by
  intro x hx
  obtain ⟨i, hi⟩ := a.find hx
  exact (a.convex i).strongAt (hs i) hx
    (mem_nhdsWithin_of_mem_nhds ((a.sheet i).isOpen.mem_nhds hi))

theorem acausal (hc : g.Cauchy M S) : g.Acausal D S := by
  intro x hx y hy z c d
  have hz := a.convex_core c d (hc.subset hx) (hc.subset hy)
  exact hc.acausal hx hy (a.convex_core.causal c (hc.subset hx) hz)
    (a.convex_core.causal d hz (hc.subset hy))

variable [LimitAPI] [Nonempty ι]

theorem depend (hc : g.Cauchy M S) : g.depend D S = M := by
  have hm := (a.sheet Classical.ofNonempty).open_M
  refine Subset.antisymm ?_ (hc.subset_depend hm a.sub)
  intro x hx
  obtain ⟨i, hi⟩ := a.find hx.1
  rw [← (s i).depend] at hx
  exact by_contra fun h => excluded (a.sheet i) hc.subset a.isOpen
    ((s i).good a.ricciFlat.toGoodOn) (a.inc i) (a.closed i)
    (a.future i) ⟨hi, h⟩ hx

/-- The exact assignment of horizons, on each piece. -/
theorem horizon (hc : g.Cauchy M S) {i} (hx : x ∈ P i) {d : Dir} :
    x ∈ (d.orient g).horizon D S ↔ d = s i ∧ x ∈ frontier M := by
  have m := a.sheet i
  have gd := d.good a.ricciFlat.toGoodOn
  have ac := d.acausal (a.acausal hc)
  obtain ⟨dep, localize⟩ := horizon_local gd a.isOpen m.isOpen m.open_M m.sub (a.inc i)
    (d.cauchy hc) ac (d.depend.trans (a.depend hc)) (d.convex (a.convex i)) hx
  rw [localize]
  have gp := gd.mono (a.inc i)
  have ap := ac.mono (a.inc i)
  by_cases e : d = s i
  · subst d
    rw [ap.horizon_eq gp m.isOpen (by rw [dep]; exact m.open_M)
      (by rw [dep]; exact m.past), dep]
    exact ⟨fun t => ⟨rfl, t.2⟩, fun t => ⟨hx, t.2⟩⟩
  exact iff_of_false
    (not_horizon gp m.isOpen ap (by rw [dep, Dir.disagree e]; exact m.past))
    (fun t => e t.1)

theorem panels (hc : g.Cauchy M S) (d : Dir) :
    (d.orient g).Panels M ((d.orient g).horizon D S) := by
  apply panels_local
  intro x hx
  obtain ⟨i, hi⟩ := a.find hx.1.1
  obtain ⟨rfl, -⟩ := (a.horizon hc hi).mp hx
  refine ⟨_, _, (a.sheet i).panels, ?_⟩
  filter_upwards [(a.sheet i).isOpen.mem_nhds hi] with y hy
  refine ⟨rfl, ?_⟩
  rw [a.horizon hc hy]
  exact ⟨fun t => ⟨hy, t.2⟩, fun t => ⟨rfl, t.2⟩⟩

end Arrangement

/-- Use the sheet calculus to verify all requirements. -/
lemma Arrangement.valid [PathTheory] [LimitAPI] [SheetAPI]
    {X : Mission} {B : Attachment X} {ι : Type} [Nonempty ι]
    {s : ι → Dir} {P : ι → Set X.M}
    (a : Arrangement B.g X.U B.D s P)
    (vx : X.Valid) (agree : EqOn B.g.cone X.g.cone X.U) (hc : B.g.Cauchy X.U X.slice)
    (proper : ∀ i, X.U ⊂ P i) (conn : ∀ i, IsConnected (P i))
    (strong : ∀ i, B.g.StronglyCausal (P i)) :
    B.Valid where
  vacuum := a.vacuum vx.connected.nonempty conn
  proper := (proper Classical.ofNonempty).trans_subset (a.inc _)
  agree := agree
  strong := a.strong strong
  acausal := a.acausal hc
  depend := a.depend hc
  panels := a.panels hc

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden
