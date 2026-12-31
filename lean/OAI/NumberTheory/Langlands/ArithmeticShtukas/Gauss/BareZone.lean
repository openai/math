module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.CineCut.Frame
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Haven

/-!
# The bounded available subspace
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open CategoryTheory.Langlands

open _root_.Filter Topology BT
open LatticeModifications EN Lab
open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
variable [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {G : Geo K} {R : KitRep K (FB C)}
variable {I J : Type} {U : Ultrafilter I} {V : Ultrafilter J}
variable {A B : Lab K} {d e : ℝ}


def CineCut.wide (X : CineCut R I A d) (b z : ℝ)
    (h : d ≤ d+(z/2+b)) (k : d+(z/2+b) ≤ z) : CineCut R I A z :=
  (X.raise h).lower k

omit [GenericKit] in
lemma can_wide (d b : ℝ) :
    ∀ᶠ z : ℝ in atTop, d ≤ d+(z/2+b) ∧ d+(z/2+b) ≤ z := by
  filter_upwards [eventually_ge_atTop (-2*b), eventually_ge_atTop (2*(d+b))] with z h k
  constructor <;> linarith

lemma CineCut.frame_wide (U : Ultrafilter I) (hd : 0 < d) (X : CineCut R I A d)
    (b z : ℝ) (h : d ≤ d+(z/2+b)) (k : d+(z/2+b) ≤ z) :
    (X.wide b z h k).frame U = shift (shift (X.frame U) b) (z/2) := by
  rw [wide, frame_lower U (hd.trans_le h), frame_raise U hd, shift_shift]
  ring_nf

namespace Lease

def Bare (L : Lease R U) (p : Mist U (R.space A)) : Prop :=
  ∃ d, 0 < d ∧ ∃ X : CineCut R I A d, L.Has X ∧ ∃ b, p = shift (X.frame U) b

variable {L : Lease R U} {p q : Mist U (R.space A)}

lemma bare (hd : 0 < d) {X : CineCut R I A d} (h : L.Has X) : L.Bare (X.frame U) :=
  ⟨d,hd,X,h,0,(shift_zero _).symm⟩

lemma Bare.wide (h : L.Bare p) :
    ∀ᶠ z : ℝ in atTop, ∃ X : CineCut R I A z, L.Has X ∧ X.frame U = shift p (z/2) := by
  obtain ⟨d,hd,X,hX,b,rfl⟩ := h
  filter_upwards [can_wide d b] with z hz
  exact ⟨X.wide b z hz.1 hz.2, (L.lower (hd.trans_le hz.1) _).2 ((L.raise hd _).2 hX),
    X.frame_wide U hd ..⟩

lemma Bare.shifted (h : L.Bare p) (t : ℝ) : L.Bare (shift p t) := by
  obtain ⟨d,hd,X,hX,b,rfl⟩ := h
  exact ⟨d,hd,X,hX,b+t,shift_shift ..⟩

def sand (L : Lease R U) (A : Lab K) : Subspace (Mist U (R.space A)) where
  has := L.Bare
  shifted := Bare.shifted
  sup hp hq := by
    obtain ⟨z,hz,⟨X,hX,eq⟩,Y,hY,eq'⟩ := ((eventually_gt_atTop (0:ℝ)).and (hp.wide.and hq.wide)).exists
    refine ⟨z,hz,_,L.sup hz hX hY,-(z/2), ?_⟩
    rw [CineCut.frame_sup U hz, eq, eq', ← shift_sup, shift_shift, add_neg_cancel, shift_zero]
  inf hp hq := by
    obtain ⟨z,hz,⟨X,hX,eq⟩,Y,hY,eq'⟩ := ((eventually_gt_atTop (0:ℝ)).and (hp.wide.and hq.wide)).exists
    refine ⟨z,hz,_,L.inf hz hX hY,-(z/2), ?_⟩
    rw [CineCut.frame_inf U hz, eq, eq', ← shift_inf, shift_shift, add_neg_cancel, shift_zero]

lemma has_of_bare (hd : 0 < d) {X : CineCut R I A d} (h : L.Bare (X.frame U)) : L.Has X := by
  obtain ⟨z,⟨Y,hY,eq⟩,h,k⟩ := (h.wide.and (can_wide d 0)).exists
  suffices L.Has (X.wide 0 z h k) from (L.raise hd h).mp ((L.lower (hd.trans_le h) k).mp this)
  have hz := (hd.trans_le h).trans_le k
  refine L.closed hz (fun ε hε => ⟨Y,hY,?_⟩)
  rw [CineCut.cost_frame U hz, eq, CineCut.frame_wide U hd, shift_zero, rdist_self]
  exact hε.le

variable (L)

abbrev shore (A : Lab K) := haven (L.sand A)

lemma bare_zero (A : Lab K) : L.Bare (0 : Mist U (R.space A)) := by
  refine ⟨1,one_pos,_, L.still (⊤ : Sb (win 1 (R.wire A))) one_pos, -1,?_⟩
  have eq : CineCut.frame U (CineCut.still I (⊤ : Sb (win 1 (R.wire A)))) = shift 0 1 :=
    CineCut.agree U one_pos _ ((Limit.Strong.zero _).shift _) (fun _ => MC.tablet_top)
  rw [eq,shift_shift,add_neg_cancel,shift_zero]

lemma has_of_shore (hd : 0 < d) {X : CineCut R I A d}
    (h : (L.shore A).has (X.frame U)) : L.Has X := by
  obtain ⟨q,hq,c⟩ := land_seq h
  let u n := (0 ⊔ q n) ⊓ shift 0 d
  have lim : Tendsto u atTop (𝓝 (X.frame U)) := by
    have := BTMetric.topologicalLattice (Mist U (R.space A))
    have cu := ((tendsto_const_nhds (x := 0)).sup_nhds c).inf_nhds
      (tendsto_const_nhds (x := shift 0 d))
    rwa [sup_eq_right.mpr (X.frame_mem U hd).1, inf_eq_left.mpr (X.frame_mem U hd).2] at cu
  have cost : Tendsto (fun n => rdist (X.frame U) (u n)) atTop (𝓝 0) :=
    (rdist_self (X.frame U)) ▸
      (BTMetric.continuous_rdist.tendsto (X.frame U,X.frame U)).comp
        (tendsto_const_nhds.prodMk_nhds lim)
  refine L.closed hd fun ε hε => ?_
  obtain ⟨n,hn⟩ := (cost.eventually (ge_mem_nhds hε)).exists
  obtain ⟨Y,eq⟩ := CineCut.exists_frame hd (p := u n)
    ⟨le_inf le_sup_left (le_shift _ hd.le), inf_le_right⟩
  refine ⟨Y, has_of_bare hd ?_, ?_⟩
  · rw [eq]
    exact (L.sand A).inf ((L.sand A).sup (L.bare_zero A) (hq n)) ((L.bare_zero A).shifted _)
  rw [CineCut.cost_frame U hd, eq]
  exact hn

end Lease

namespace Mist

omit [GenericKit]
variable (U)
variable {X : Type} [Zero X] [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]

lemma fog_shift (x : X) (t : ℝ) : fog U (shift x t) = shift (fog U x) t :=
  (fog_spec ..).rep.unique ((fog_spec ..).shift t).rep

lemma fog_iso : Isometry (fog U (X := X)) :=
  Isometry.of_dist_eq fun x y => tendsto_nhds_unique
    ((fog_spec U x).tendsto_dist (fog_spec U y)) tendsto_const_nhds

end Mist

lemma tablet_induct {P : R.space A → Prop} (hc : IsClosed {x | P x})
    (base : ∀ d, 0 < d → ∀ S : Sb (win d (R.wire A)), ∀ b, P (shift (MC.tablet S) b)) (x) : P x := by
  refine hc.mem_of_tendsto (tendsto_chop 0 x) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  obtain ⟨S,eq⟩ := MC.tablet_exists (add_nonneg ht.le ht.le)
    (x := shift (chop 0 x t) t)
    ⟨le_shift_iff.mpr (le_chop ..), (by rw [← shift_shift]; exact shift_le_shift_iff.mpr (chop_le _ _ ht.le))⟩
  have h := base _ (add_pos ht ht) S (-t)
  rwa [eq,shift_shift,add_neg_cancel,shift_zero] at h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
