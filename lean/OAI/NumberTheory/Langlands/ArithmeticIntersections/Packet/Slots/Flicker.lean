module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TowerDivisor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Flank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps

/-!
# Visibility of slot sub-divisors: potentials and their diagonal estimate

The essential seam ingredient is equality of shadows of the same divisor
on the two sides of δ. We test the triangle, consequently charging growth
of coverage on the left against growth of uncovered rank on the right.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots

open Langlands

open Set _root_.Filter Langlands.TimeGroup
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space} {A : Slots G ι S} {P Q : Chart G ι}
variable {D : A.Divisor} {C F H X Y : MP G ι}

variable [A.DivisorAlgebra]

namespace Divisor

/-- Degree covered in a slot. -/
def dew (D : A.Divisor) (X) := (A.slotDivisor X ⊓ D : A.Divisor).deg

/-- Degree missed in a slot. -/
def dry (D : A.Divisor) (X) := (A.slotDivisor X - D : A.Divisor).deg

lemma dew_add_dry (D : A.Divisor) (X) : D.dew X + D.dry X = X.mass := by
  rw [dew,dry,← deg_add, inf_add_sub,A.deg_slotDivisor]

lemma dew_mono (m : A.MDS) (D : A.Divisor) : Monotone D.dew :=
  fun _ _ h => deg_mono (inf_le_inf_right D (m.slotDivisor_mono h))

lemma dry_mono (m : A.MDS) (D : A.Divisor) : Monotone D.dry :=
  fun _ _ h => deg_mono (tsub_le_tsub_right (m.slotDivisor_mono h) D)

@[simp] lemma dew_zero (D : A.Divisor) : D.dew 0 = 0 := by
  rw [dew,slotDivisor_zero,inf_of_le_left (show 0 ≤ D from bot_le),deg_zero]

@[simp] lemma dry_zero (D : A.Divisor) : D.dry 0 = 0 := by
  rw [dry,slotDivisor_zero,zero_tsub,deg_zero]

lemma dew_potential (m : A.MDS) (D : A.Divisor) (j : ι) :
    Potential (fun x => D.dew (.single j x)) :=
  ⟨by simp,fun _ _ h => D.dew_mono m (Finsupp.single_le_single.mpr h),by
    intro x y h
    rw [← MP.mass_single j y, ← MP.mass_single j x,← D.dew_add_dry,← D.dew_add_dry]
    linarith only [D.dry_mono m ((Finsupp.single_le_single (i := j)).mpr h)]⟩

lemma dry_potential (m : A.MDS) (D : A.Divisor) (j : ι) :
    Potential (fun x => D.dry (.single j x)) :=
  ⟨by simp,fun _ _ h => D.dry_mono m (Finsupp.single_le_single.mpr h),by
    intro x y h
    rw [← MP.mass_single j y, ← MP.mass_single j x,← D.dew_add_dry,← D.dew_add_dry]
    linarith only [D.dew_mono m ((Finsupp.single_le_single (i := j)).mpr h)]⟩

private lemma dew_eq (D : A.Divisor) (X) :
    D.dew X = D.deg - (D - A.slotDivisor X : A.Divisor).deg := by
  rw [dew,eq_sub_iff_add_eq,← deg_add,inf_comm,inf_add_sub]

lemma dew_shift [Infinite ι] (m : A.MDS) (D : A.Divisor) (H X) :
    (D - A.slotDivisor H).dew X = D.dew (H + X) - D.dew H := by
  rw [dew_eq,dew_eq,dew_eq,m.slotDivisor_add,tsub_tsub]
  abel

lemma dry_shift [Infinite ι] (m : A.MDS) (D : A.Divisor) (H X) :
    (D - A.slotDivisor H).dry X = D.dry (H + X) - D.dry H := by
  linarith only [D.dew_add_dry (H+X),MP.mass_add H X,D.dew_add_dry H,
    (D - A.slotDivisor H).dew_add_dry X,D.dew_shift m H X]

lemma join_small (D : A.Divisor) (X) :
    (A.slotDivisor X ⊔ D : A.Divisor).deg ≤ X.mass + D.deg := by
  rw [← A.deg_slotDivisor, ← deg_add]
  exact deg_mono (sup_le le_self_add le_add_self)

variable [A.DivisorLaws] (h : A.Scene)
include h

lemma filled_eq (fit : X.mass + D.deg ≤ P.width) :
    A.filled P (D P) X = D.dew X := by
  rw [filled,← A.slotDivisor_apply,← inf_apply h ((join_small ..).trans fit),
    size_eq_deg _ h.mds ((deg_mono (inf_le_left.trans le_sup_left)).trans ((join_small ..).trans fit))]
  rfl

lemma voids_eq (fit : X.mass + D.deg ≤ P.width) :
    A.voids P (D P) X = D.dry X := by
  have e := MDS.split A P (D P) X
  rw [filled_eq h fit,h.mds.size_slot,min_eq_right (((le_add_of_nonneg_right D.nonneg).trans fit).trans
      (le_max_left ..))] at e
  linarith only [D.dew_add_dry X,e]

end Divisor

variable [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry]

/-- The two fixed cylinders, simultaneously. Their shadows on the
diagonal agree; their intersection gives one *raw* cut to work with. -/
def Divisor.vault (D : A.Divisor) (P Q : Chart G ι) :=
  (A.obj P).cyl (A.obj Q) (D P) ⊓ (A.obj Q).cyl (A.obj P) (D Q)

variable [Infinite ι] [A.DetectionLaws]

namespace Tower

variable (t : A.Tower P Q)
include t

omit [A.DivisorAlgebra] in
lemma shadow_size (hd : D.deg < P.width) :
    (A.delta 1 P Q).size (A.shadow P Q (D P)) = ZRank.lead 1 D.deg := by
  obtain ⟨R,e,dr⟩ := Q.supported.external G ι (P.width - D.deg)
  have r := e.trans_gt (sub_pos.mpr hd)
  obtain ⟨a,ha,da⟩ := D.fresh_rep_to t.toScene t.d.symm dr.symm e r
  have x : A.Act Q P R a :=
    ⟨t.toGenerated,ha.good.horizontal,t.d.symm,dr.symm,da⟩
  have y := x.epic 1 ha.good
  rw [← ha.ker, ← x.ker_shadow, eq_sub_of_add_eq y.hom.rank_nullity,
    y.ran, Ivl.size_hi, (t.toSeams.deltaLaws' t.ne t.p t.q).rank,
    (t.toSeams.deltaLaws' (Chart.apart_iff.mp dr) r t.q).rank, ← map_sub,
    add_sub_add_right_eq_sub, e, sub_sub_cancel]

variable [Replay S 1]

omit [A.DivisorAlgebra] in
lemma vault_inf (hp : D.deg < P.width) (hq : D.deg < Q.width) :
    (A.delta 1 P Q).hi ⊓ (D.vault P Q).map (zStd 1) = A.shadow P Q (D P) := by
  rw [Divisor.vault, Cut.map_inf, Cut.map_cyl, Cut.map_cyl,
    inf_inf_distrib_left]
  conv => lhs; rhs; rw [A.delta_comm 1 P Q]
  change A.shadow P Q (D P) ⊓ A.shadow Q P (D Q) = _
  rw [← t.over_divisor hp, ← t.flip.over_divisor hq,
    t.comm (D.invariant _), inf_idem]

variable [A.DivisorLaws]

lemma vault_gap (hp : X.mass + D.deg < P.width) (hq : D.deg < Q.width) :
    (A.shadow P Q (A.slot P X)).gap ((D.vault P Q).map (zStd 1)) =
      ZRank.lead 1 (D.dry X) := by
  let W := A.slotDivisor X
  have e : W.deg = X.mass := A.deg_slotDivisor X
  have dp : D.deg < P.width := (le_add_of_nonneg_left (MP.mass_nonneg _)).trans_lt hp
  rw [← A.slotDivisor_apply]
  have fit := (D.join_small X).trans_lt hp
  have fit' : W.deg < P.width := (Divisor.deg_mono le_sup_left).trans_lt fit
  rw [Ivl.gap_eq_size_sub_size (A.delta 1 P Q), t.shadow_size fit']
  rw [← inf_of_le_left (show A.shadow P Q (W P) ≤ (A.delta 1 P Q).hi from inf_le_left), inf_assoc,
    t.vault_inf dp hq]
  rw [← t.shadow_inf (W.has P) (D.has P) (W.apart t.d.symm) (D.apart t.d.symm),
    ← Divisor.inf_apply t.toScene fit.le,
    t.shadow_size ((Divisor.deg_mono inf_le_right).trans_lt dp),
    ← map_sub,e,← D.dew_add_dry X, Divisor.dew, add_sub_cancel_left]

end Tower

/-- Potential charging the mixed increment at the level of raw cuts.
Pointwise o(m) when packets are sufficiently wide. -/
def Divisor.flicker (D : A.Divisor) (P Q) (i : ZIdx) (X) :=
  (A.tri P Q ((lens G).f i) ⊓ A.slotIn P (A.obj Q) X).gap (D.vault P Q)
    - zMass i * D.dry X

lemma Tower.flicker [Replay S 1] [A.DivisorLaws] (t : A.Tower P Q)
    (hp : X.mass + D.deg < P.width) (hq : D.deg < Q.width) :
    Tendsto (fun i => D.flicker P Q i X / zMass i) thinU.f (𝓝 0) := by
  have v := t.vault_gap hp hq
  have a := (A.zRep_hi_delta 1 P Q).inf
    (Cut.ZRep.std 1 (A.slotIn P (A.obj Q) X))
  have b := Cut.ZRep.std 1 (D.vault P Q)
  rw [slotIn,Cut.map_cyl] at a
  rw [shadow,a.gap b,ZRank.cls_eq_lead_iff (a.bdd_gap b)] at v
  simp only [pow_one] at v
  have r := v.sub_const (D.dry X)
  rw [sub_self] at r
  refine r.congr fun i => ?_
  rw [Divisor.flicker,sub_div, mul_div_cancel_left₀ _ (zMass_pos i).ne']

namespace Divisor

omit [A.DivisorAlgebra] [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry]
  [Infinite ι] [A.DetectionLaws] in
private lemma flank (h : A.Scene) (D : A.Divisor) (hp : (X+C).mass ≤ P.width) :
    A.Flank P (D P) X C 0 := by
  refine Flank.make h.mds h.mobile (D.has _) (D.supports _) 0
    (by rw [sup_of_le_left (show 0 ≤ X from bot_le),add_zero]) disjoint_bot_right ?_
  rw [Chart.width_cut,MP.mass_zero]
  rw [MP.mass_add] at hp
  linarith

omit [Zoom] [ZoomGeometry] in
private lemma growth {D a b p t y : Cut S} (ab : a ≤ b) (td : t ≤ D ⊔ a)
    (tb : t ≤ b) (ay : a ≤ y) (py : p ≤ y) :
    t.gap y ≤ (D ⊓ b).gap p - (D ⊓ a).gap p := by
  have h := le_inf tb td
  rw [← inf_sup_assoc_of_le _ ab,inf_comm b] at h
  refine (Cut.gap_mono_left h _).trans ?_
  rw [Cut.gap_eq,sup_assoc,sup_of_le_right ay,← Cut.gap_eq]
  have l : D ⊓ a ⊔ p ≤ y := sup_le (inf_le_right.trans ay) py
  refine (Cut.gap_anti_right l _).trans_eq ?_
  rw [Cut.gap_eq,Cut.gap_eq,Cut.gap_eq,← sup_assoc,sup_of_le_left (inf_le_inf_left D ab)]
  abel

omit [Zoom] [A.DetectionLaws] in
lemma spark [A.DivisorLaws] (D : A.Divisor) (h : A.Scene) (sep : P.wire ≠ Q.wire) (i : ZIdx)
    (hp : (X+C).mass + D.deg ≤ P.width) (hq : H.mass + D.deg ≤ Q.width)
    (m : H.mass ≤ zMass i)
    (onTri : A.rect (P.cut X) Q C H ≤ A.tri (P.cut X) Q ((lens G).f i)) :
    (D.dew (X+C) - D.dew X) * D.dry H ≤
      D.flicker P Q i (X+C) - D.flicker P Q i X + (zMass i - H.mass)*C.mass := by
  have f := D.flank h ((le_add_of_nonneg_right D.nonneg).trans hp)
  have g : A.Flank Q (D Q) 0 H 0 :=
    D.flank h (by simpa using (le_add_of_nonneg_right D.nonneg).trans hq)
  have e : A.slotIn P (A.obj Q) X = (f.box ⊗ᵥ g.box).lo := by
    rw [h.mds.slotIn_eq,Flank.box,Flank.box,Q.cut_zero]
  have e' : A.slotIn P (A.obj Q) (X+C) = f.box.cyl g.box f.cell := by
    change _ = A.slotIn (P.cut X) (A.obj (Q.cut 0)) C
    rw [h.mds.slotIn_eq,h.mds.slotIn_eq,P.cut_cut,Q.cut_zero]
  have roof : D.vault P Q ≤ f.both g := by
    have l := f.roof g
    rw [A.slot_zero,A.slot_zero,Ivl.corect_lo_right (D.has P),Ivl.corect_lo_left _ (D.has Q)] at l
    exact l
  have cell : f.test g ≤ A.tri P Q ((lens G).f i) ⊔ (f.box ⊗ᵥ g.box).lo := by
    change A.rect (P.cut X) (Q.cut 0) C H ≤ _ ⊔ (A.box (P.cut X) (Q.cut 0)).lo
    rwa [← h.toGenerated.tri_cut sep,Q.cut_zero]
  have sl := growth (f.cell_has.cyl g.box).1 cell
    (Ivl.rect_mono _ _ le_rfl g.cell_has.2) (f.floor g) roof
  have hig : X.mass + D.deg ≤ P.width :=
    (add_le_add_left (MP.mass_le_mass le_self_add) _).trans hp
  rw [f.toll g (Ne.symm sep), ← e, ← e', zero_add,
    D.filled_eq h hp, D.filled_eq h hig,
    D.voids_eq h hq,voids,A.slot_zero,Cut.gap_of_le (D.has Q).1,sub_zero,D.voids_eq h hp,D.voids_eq h hig] at sl
  have l : D.dry (X+C) - D.dry X ≤ C.mass := by
    linarith only [D.dew_add_dry X,D.dew_add_dry (X+C),MP.mass_add X C,
      D.dew_mono h.mds (show X ≤ X+C from le_self_add)]
  rw [flicker,flicker]
  linarith only [sl,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr m)]

end Divisor

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots
