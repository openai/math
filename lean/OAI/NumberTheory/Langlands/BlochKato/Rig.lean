module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Lines
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Play
public import OAI.NumberTheory.Langlands.BlochKato.Section.FrameLocal

/-!
# Rig a swing with panels

The cell divisors combine slot contributions, plus or minus a
constant from the absent part. The west panels bracket the given
model; a via panel above those uses slot coordinates coarsened
upwards. Add a common scalar bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Probability.Langlands

open Transverse

open Section Fam Model _root_.MeasureTheory
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {R : Radar F} {p : Nat.Primes} {L : PointLift (legMeasure G p)}
  {M : F.Model} {x : F.Generic} {s : ℝ}

variable {m : Mesh} {E J : Type} [CompleteLattice E] [Ranked E] [Fintype J]
  {e : RankHom E F.Generic} {d : J → B.D} {a : B.D} {S : Swing m E J}


variable {I : Type}

namespace Suspends

variable (he : Suspends e) [Fintype I] (A : CellFrame E I)

def liftFrame := (he.hangs A).choose

lemma lift_apply (s) : he.liftFrame A s = F.rep (e (A s)) :=
  (he.hangs A).choose_spec s

lemma lift_push {K : Type} [Fintype K] (f : I → K) :
    he.liftFrame (A.push f) = (he.liftFrame A).push f := by
  refine Framer.ext (CellFrame.ext fun s => ?_)
  change he.liftFrame (A.push f) s = he.liftFrame A (f ⁻¹' s)
  rw [lift_apply,lift_apply,CellFrame.push_apply]

variable [F.Sound] [RRAPI]

lemma generic (s) : (he.liftFrame A).generic s = e (A s) := by
  change F.gen (he.liftFrame A s) = _
  rw [lift_apply]
  exact (F.rr.regular_good (he.regular _)).1

lemma good : (he.liftFrame A).Good :=
  fun _ => by rw [generic]; exact he.regular _

lemma mass : (he.liftFrame A).mass = fun i => rk (A.cell i) := by
  funext i
  simp [Framer.mass,CellFrame.cell,generic,he.scale]

variable [CutOK E]

lemma point (f) :
    e.mapScore2 (A.point f) = (he.liftFrame A).generic.point f := by
  ext t
  exact (he.generic A _).symm

variable [BasicAPI]

lemma paste_cell (hd : Split Finset.univ d) (x : J → I → ℝ) :
    (paste F.free Finset.univ d fun j => F.free.paint (d j) (e.mapScore2 (A.point (x j)))) =
      (he.liftFrame A).panel (mixSlots d x) := by
  have hp (j) :
      F.free.paint (d j) (e.mapScore2 (A.point (x j))) =
      (he.liftFrame A).panel (fun i => x j i • d j) := by
    rw [he.point]
    exact (he.liftFrame A).paint_free (hd.nonneg j (Finset.mem_univ _)) _
  simp_rw [hp]
  exact ((he.liftFrame A).paste_panel F.hasTwists F.line_twist hd x).eq

end Suspends

namespace Transverse

omit [Fintype J] in
lemma Clasp.sum (hd : ∀ j, Clasp (d j)) (s : Finset J) : Clasp (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Clasp.zero (B := B)
  | @insert j _ h ih => rw [Finset.sum_insert h]; exact (hd j).add ih

lemma Clasp.bound (hd : ∀ j, Clasp (d j)) : ∃ u, Cap u ∧ ∀ j, d j ≤ u := by
  have ab (j) : Clasp |d j| := by
    rw [Clasp,abs,map_sup,map_neg]
    exact (hd j).age.abs
  have nn (j) (_ : j ∈ Finset.univ) := abs_nonneg (d j)
  exact ⟨_, ⟨Finset.sum_nonneg nn,Clasp.sum ab _⟩,fun j =>
    (le_abs_self _).trans (Finset.single_le_sum nn (Finset.mem_univ j))⟩

section
variable (m) (z : PhasePair G p)

def weights (d : J → B.D) (j) := B.footCurve m z (d j)

lemma curve_add {b : B.D} (ha : Clasp a) (hb : Clasp b) :
    B.footCurve m z (a+b) = B.footCurve m z a + B.footCurve m z b := by
  apply Curve.eval_ext
  simp [Surface.footCurve, fun s => B.foot_add z s ha hb]

lemma curve_smul (r : ℝ) (a) :
    B.footCurve m z (r • a) = r • B.footCurve m z a := by
  apply Curve.eval_ext
  simp [Surface.footCurve,Surface.foot_smul]

lemma curve_sum (hd : ∀ j, Clasp (d j)) :
    B.footCurve m z (∑ j, d j) = ∑ j, B.footCurve m z (d j) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => exact Curve.eval_ext (by simp [Surface.footCurve])
  | @insert j _ h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h,curve_add m z (hd j) (Clasp.sum hd _),ih]

end

def Played (m : Mesh) (d : J → B.D) (a : B.D) (x : J → I → ℝ) (g : I → B.D) :=
  (∀ i, Clasp (g i)) ∧
  ∀ {p} (z : PhasePair G p), B.footCurve m z a = 0 →
    ∀ i, B.footCurve m z (g i) = mixSlots (weights m z d) x i

lemma played (hd : ∀ j, Cap (d j)) (ha : Cap a) (m) (x : J → I → ℝ) (r : ℝ) :
    Played m d a x (fun i => mixSlots d x i + r • a) := by
  have hr := ha.clasp.smul r
  have hs (i j) := (hd j).clasp.smul (x j i)
  have hc (i) : Clasp (mixSlots d x i) := Clasp.sum (hs i) _
  refine ⟨fun i => (hc i).add hr,fun z off i => ?_⟩
  rw [curve_add m z (hc i) hr,curve_smul,off,smul_zero,add_zero,
    mixSlots,curve_sum m z (hs i)]
  simp only [curve_smul,mixSlots,weights]

structure Rig (he : Suspends e) (M : F.Model) (d : J → B.D) (a : B.D) (S : Swing m E J) where
  low : S.W → B.D
  west : S.W → B.D
  via : S.K → B.D
  u : B.D
  cap : Cap u
  bound (i) : via i ≤ u
  rises (i) : west i ≤ via (S.w i)
  below (i) : low i ≤ west i
  lo : (he.liftFrame S.west).panel low ≤ M
  hi : M ≤ (he.liftFrame S.west).panel west
  low_play : Played m d a S.x low
  west_play : Played m d a S.x west
  via_play : Played m d a S.y via

variable [CutOK E]

/-- Input to the energy inequality. -/
structure Hosts (M : F.Model) (e : RankHom E F.Generic) (d : J → B.D) (a : B.D)
    (base : J → Score2 E) : Prop where
  tame : M.Tame
  slots : Split Finset.univ d
  caps : ∀ j, Cap (d j)
  absent : Cap a
  near : Near a M (paste F.free Finset.univ d
    fun j => F.free.paint (d j) (e.mapScore2 (base j)))

lemma Hosts.rig [F.Sound] [RRAPI] [BasicAPI] (h : Hosts M e d a S.base)
    (he : Suspends e) :
    Nonempty (Rig he M d a S) := by
  let A := he.liftFrame S.west
  have near : Near a M (A.panel (mixSlots d S.x)) := by
    unfold A; rw [← he.paste_cell _ h.slots]; exact h.near
  obtain ⟨r,hr,hi,lo⟩ := near.bound h.absent.nonneg
  rw [A.twist_panel F.hasTwists F.line_twist] at hi
  rw [le_twist_iff, A.twist_panel F.hasTwists F.line_twist, ← neg_smul] at lo
  have via := played h.caps h.absent m S.y r
  obtain ⟨u,hu,hb⟩ := Clasp.bound via.1
  refine ⟨⟨_,_,_,u,hu,hb,?_,?_,lo,hi,played h.caps h.absent m S.x (-r),
    played h.caps h.absent m S.x r,via⟩⟩
  · exact fun i => add_le_add_left (Finset.sum_le_sum fun j _ =>
      smul_le_smul_of_nonneg_right (S.slots j i) (h.caps j).nonneg) _
  · exact fun _ => add_le_add_right
      (smul_le_smul_of_nonneg_right (neg_le_self hr) h.absent.nonneg) _

end Transverse
end OAI.NumberTheory.Langlands.BlochKato
