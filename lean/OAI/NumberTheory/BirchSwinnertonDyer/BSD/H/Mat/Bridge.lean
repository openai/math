module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Realization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Input.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Plot

/-!
Turn a marking and a realization into the matrix component input.
Pairs in the mark are graphs of simultaneous **columns** of negative
matrix labels. The realization already reverses orientation: in its
frame we read a pair as a **row** of two generic maps. Mark carry
constraints mean explicit equalities on these morphisms; they identify
the entries with the unary maps and give all the matrix ring laws,
with transposition. We do the calculation for a reversed spine
(`Spine` specifies all the frames), then apply to a realized mark.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory _root_.Filter Filter

namespace BSD.H.Mat

open P2 P2.H

universe u

open H2 Sync Opposite Functor.LaxMonoidal Functor.Monoidal

variable {A : Arith.{0}} {R : Rig}
variable (F : R.Obᵒᵖ ⥤ A.C) [F.Additive]

def reverse {X Y Z : R} (s : SumFrame X Y Z) :
    SumFrame (op X) (op Y) (op Z) where
  inl := s.fst.op
  inr := s.snd.op
  fst := s.inl.op
  snd := s.inr.op
  inl_fst := by simp [← op_comp]
  inl_snd := by simp [← op_comp]
  inr_fst := by simp [← op_comp]
  inr_snd := by simp [← op_comp]
  total := by simp [← op_comp,← op_add]

def counter {X Y Z : R} (s : SumFrame X Y Z) :
    SumFrame (F.obj (op X)) (F.obj (op Y)) (F.obj (op Z)) :=
  (reverse s).image F

variable (s : Spine R)

abbrev α (r : Rate) := F.obj (op (s.A r))

abbrev binary (r : Rate) := counter F (s.double r)

abbrev ternary (r : Rate) := counter F (s.triple r)

section

variable [F.Braided] (r : Rate)

def baseUnit : α F s 1 ≅ 𝟙_ A.C :=
  F.mapIso s.unit.symm.op ≪≫ (εIso F).symm

omit [F.Additive] in
lemma spacer_lift :
    μ F (op (s.A r)) (op (s.A 1)) ≫ F.map (s.spacer r).inv.op =
    (spacer (α F s r) (baseUnit F s)).hom := by
  simp [spacer,Spine.spacer,baseUnit,α]

def bridgeCylinder :
    α F s r ⊗ F.obj (op (s.B 1)) ≅ F.obj (op (s.B r)) :=
  μIso F _ _ ≪≫ F.mapIso (s.cylinder r).symm.op

lemma bridge_fst :
    (bridgeCylinder F s r).hom ≫ (binary F s r).fst =
    α F s r ◁ (binary F s 1).fst ≫ (spacer (α F s r) (baseUnit F s)).hom := by
  rw [← spacer_lift]
  change (μ F (op (s.A r)) (op (s.B 1)) ≫ F.map (s.cylinder r).inv.op) ≫
    F.map (s.double r).inl.op =
    F.obj (op (s.A r)) ◁ F.map (s.double 1).inl.op ≫ _
  rw [Category.assoc,← F.map_comp,← op_comp, Spine.cylinder,SumFrame.inl_mapIso_inv]
  change _ ≫ F.map ((s.spacer r).inv ≫ s.A r ◁ (s.double 1).inl).op = _
  simp

lemma bridge_snd :
    (bridgeCylinder F s r).hom ≫ (binary F s r).snd =
    α F s r ◁ (binary F s 1).snd ≫ (spacer (α F s r) (baseUnit F s)).hom := by
  rw [← spacer_lift]
  change (μ F (op (s.A r)) (op (s.B 1)) ≫ F.map (s.cylinder r).inv.op) ≫
    F.map (s.double r).inr.op =
    F.obj (op (s.A r)) ◁ F.map (s.double 1).inr.op ≫ _
  rw [Category.assoc,← F.map_comp,← op_comp, Spine.cylinder,SumFrame.inr_mapIso_inv]
  change _ ≫ F.map ((s.spacer r).inv ≫ s.A r ◁ (s.double 1).inr).op = _
  simp

end

variable (r : Rate)

abbrev primary : Type := GenHom (α F s r) (α F s r)
abbrev secondary : Type := GenHom (F.obj (op (s.B r))) (α F s r)

def col (p : Row3) := A.η.map (F.map (s.row r p).op)

lemma columns (p q : Row3) :
    A.η.map (F.map (s.rows r p q).op) =
      blend (binary F s r) (col F s r p) (col F s r q) := by
  simp only [Spine.rows,op_add,op_comp,F.map_add,F.map_comp,A.η.map_add,A.η.map_comp]
  rfl

lemma col_eq (p : Row3) :
    col F s r p =
      p.a • (A.η.map (binary F s r).inl ≫ A.η.map (ternary F s r).inl) +
      p.b • (A.η.map (binary F s r).inr ≫ A.η.map (ternary F s r).inl) +
      p.c • A.η.map (ternary F s r).inr := by
  simp only [col,Spine.row,op_add,op_comp,op_zsmul,
    F.map_add,F.map_zsmul,F.map_comp,A.η.map_add,A.η.map_zsmul,A.η.map_comp]
  rfl

def oneIn (g : secondary F s r) : primary F s r :=
  A.η.map (binary F s r).inl ≫ g

def twoIn (g : secondary F s r) : primary F s r :=
  A.η.map (binary F s r).inr ≫ g

def expr (g : secondary F s r) (p : Row3) : primary F s r :=
  p.a • oneIn F s r g + p.b • twoIn F s r g + p.c • (-𝟙 _)

lemma col_residual (g : secondary F s r) (p : Row3) :
    col F s r p ≫ residual (ternary F s r) g = expr F s r g p := by
  rw [col_eq]
  simp only [Preadditive.add_comp,Preadditive.zsmul_comp,Category.assoc,inl_residual,inr_residual]
  rfl

variable {s F r} {K : Level}

/-- The ring calculation needed for the marking. Orientation is reversed
from the desired action: here `f` must stand for action by the transpose.
The chosen branch `f` and the joint map `g` representing pair may be
arbitrary, so long as the carry constraints hold. -/
def Linked (σ : Speed) (f : Family K r → primary F s r)
    (g : Family K r → Family K r → secondary F s r) : Prop :=
  ∀ {M N L} (p q), Eligible σ M → Eligible σ N → Eligible σ L →
    Entails σ M N p q L →
    pushCut (F.map (s.rows r p q).op) (plot (binary F s r) (f L)) ≤
      plot (ternary F s r) (g M N)

namespace Linked

variable {σ : Speed} {f : Family K r → primary F s r}
  {g : Family K r → Family K r → secondary F s r}
  (h : Linked σ f g)
variable {M N L : Family K r}

include h

lemma rel (p q) (hm : Eligible σ M) (hn : Eligible σ N) (hl : Eligible σ L)
    (e : Entails σ M N p q L) :
    expr F s r (g M N) p = -(f L ≫ expr F s r (g M N) q) := by
  have k := h p q hm hn hl e
  rw [pushCut,columns] at k
  have j := constrain _ _ _ _ _ _ k
  rw [col_residual,col_residual] at j
  exact eq_neg_of_add_eq_zero_left j

lemma lhs (hm : Eligible σ M) (hn : Eligible σ N) :
    oneIn F s r (g M N) = f M := by
  simpa [expr,Preadditive.comp_neg] using h.rel ⟨1,0,0⟩ ⟨0,0,1⟩ hm hn hm (by
    simp [Entails,Row3.val])

lemma rhs (hm : Eligible σ M) (hn : Eligible σ N) :
    twoIn F s r (g M N) = f N := by
  simpa [expr,Preadditive.comp_neg] using h.rel ⟨0,1,0⟩ ⟨0,0,1⟩ hm hn hn (by
    simp [Entails,Row3.val])

lemma pair (hm : Eligible σ M) (hn : Eligible σ N) :
    g M N = blend (binary F s r) (f M) (f N) := by
  rw [← h.lhs hm hn,← h.rhs hm hn]
  exact (blend_expand ..).symm

lemma add (hm : Eligible σ M) (hn : Eligible σ N) :
    f (M+N) = f M + f N := by
  simpa [expr,Preadditive.comp_neg,h.lhs hm hn,h.rhs hm hn] using
    (h.rel ⟨1,1,0⟩ ⟨0,0,1⟩ hm hn (hm.add hn) (by
      simp [Entails,Row3.val,add_comm])).symm

lemma one : f 1 = 𝟙 _ := by
  simpa [expr] using
    (h.rel ⟨0,0,1⟩ ⟨0,0,-1⟩ .one .one .one (by simp [Entails,Row3.val])).symm

lemma zero : f 0 = 0 := by simpa using h.add .zero .zero

lemma mul (hm : Eligible σ M) (hn : Eligible σ N) :
    f (M*N) = f M ≫ f N := by
  simpa [expr,h.lhs (hm.mul hn) hn,h.rhs (hm.mul hn) hn,Preadditive.comp_neg] using
    h.rel ⟨1,0,0⟩ ⟨0,-1,0⟩ (hm.mul hn) hn hm (by simp [Entails,Row3.val])

lemma congr (hm : Eligible σ M) (e : ∀ᶠ n in σ.u.toFilter, M n = N n) :
    f M = f N := by
  simpa [expr,h.lhs hm hm,Preadditive.comp_neg] using
    h.rel ⟨1,0,0⟩ ⟨0,0,1⟩ hm hm (hm.congr e) (by simpa [Entails,Row3.val])

end Linked

end BSD.H.Mat
namespace BSD.H.Mat

open P2 P2.H

universe u

open Bundles Sync H2 SharedCat Functor.LaxMonoidal Opposite

variable {A : Arith.{0}} {F : Level} {R : Rig}
  {S : H2.System (places F) R}
  {h : ∀ {a : R}, S.gen.pt a → WithTop ℝ}
  (r : Realization S h A)

lemma exists_match_plot {X Y Z : R} {s : SumFrame X Y Z} {x : S.gen.pt Z}
    (hx : Over s 1 x) (price : h x < ⊤) :
    ∃ g, r.Matches x (plot (counter r.F s) g) := by
  obtain ⟨U,hU⟩ := r.exists_matches ⟨hx.nonneg,hx.le,by simpa using hx.moment⟩ price.ne
  have ax := (r.matches_one X).blk (r.matches_zero Y) s
  rw [pushCut_bot,bot_sup_eq] at ax
  obtain ⟨g,e⟩ := exists_plot (counter r.F s) U
    (((hU.sup ax).eq_iff (r.matches_one Z)).mpr hx.union)
    (((hU.inf ax).eq_iff (r.matches_zero Z)).mpr hx.inter)
  exact ⟨g,e.symm ▸ hU⟩

structure Readout (m : Mark Set.univ S h 1) where
  act {t : Rate} : Family F t → primary r.F m.toSpine t
  row {t : Rate} : Family F t → Family F t → secondary r.F m.toSpine t
  has {t : Rate} {M : Family F t} : Eligible m.speed M →
    r.Matches (m.graph M) (plot (binary r.F m.toSpine t) (act M))
  has_row {t : Rate} {M N : Family F t} : Eligible m.speed M → Eligible m.speed N →
    r.Matches (m.pair M N) (plot (ternary r.F m.toSpine t) (row M N))

lemma readout (m : Mark Set.univ S h 1) : Nonempty (Readout r m) := by
  classical
  have e (t) (M : Family F t) (p : Eligible m.speed M) :=
    exists_match_plot r (m.over_graph p) (m.finite_graph p)
  have d (t) (M N : Family F t) (p : Eligible m.speed M) (q : Eligible m.speed N) :=
    exists_match_plot r (m.over_pair p q) (m.finite_pair p q)
  exact ⟨⟨fun {t} M => if p : Eligible m.speed M then (e t M p).choose else 0,
    fun {t} M N => if p : Eligible m.speed M ∧ Eligible m.speed N then (d t M N p.1 p.2).choose else 0,
    fun p => by rw [_root_.dite_eq_left p]; exact (e _ _ p).choose_spec,
    fun p q => by rw [_root_.dite_eq_left ⟨p,q⟩]; exact (d _ _ _ p q).choose_spec⟩⟩

namespace Readout

variable {r} {m : Mark Set.univ S h 1}
  (q : Readout r m) {t : Rate} {M N : Family F t} {a : ℕ → F}

lemma linked : Linked m.speed (@q.act t) (@q.row t) := by
  intro M N L p j hm hn hl e
  exact ((q.has_row hm hn).carry_iff (q.has hl) _).mp (m.carry hm hn hl e)

lemma compatible (t : Rate) (ha : Tag m.speed a) :
    q.act (times t a) =
      byScalar (scalarOf (baseUnit r.F m.toSpine) (q.act (times 1 a)))
        (α r.F m.toSpine t) := by
  apply plot_injective (binary r.F m.toSpine t)
  rw [← plot_scalar (binary r.F m.toSpine 1) _ _
    (bridgeCylinder r.F m.toSpine t) (bridge_fst ..) (bridge_snd ..)]
  apply (q.has (ha.times t)).uniq
  rw [m.scalar t ha]
  have h' := ((q.has ha).right (m.toSpine.A t)).act (m.toSpine.cylinder t)
  rw [← pushCut_comp] at h'
  exact h'

lemma price (hm : Eligible m.speed M) (hn : Eligible m.speed N)
    {w : ℝ} (hw : 0 < w) (l : Lead m.speed a M w) (j : Lead m.speed a N w) :
    ((-w : ℝ) : WithBot ℝ) ≤ cutDegree (Mat.row (q.act M) (q.act N)) := by
  rw [← row_standard (binary r.F m.toSpine t) (ternary r.F m.toSpine t),
    ← Linked.pair q.linked hm hn,le_cutDegree]
  have hp := q.has_row hm hn
  have b := hp.price (m.price_pair hm hn hw l j)
  rw [wt, Spine.cnt_c] at b
  constructor
  · exact hp.rational.push _
  rw [hp.rational.cutDeg_push_iso]
  norm_num at b
  linarith

lemma calibrate {v : FPlace F} {w u : ℝ} (ha : Tag m.speed a)
    (d : Deep m.speed a v w) (pos : 0 < u) (lt : u < w) :
    (r.place v u).spec (graph (q.act (times 1 a))) =
      (r.place v u).spec (graph 0) := by
  have hz : Tag m.speed (0 : ℕ → F) := by rw [Tag,map_zero]; exact .zero
  have dz : Deep m.speed (0 : ℕ → F) v w := by
    filter_upwards with n
    simpa using (radial_pos n (-w)).le
  have e := r.spec_eq (q.has ha) (q.has hz) v pos.le
    ((m.calibration (Set.mem_univ v) ha d pos lt).trans
      (m.calibration (Set.mem_univ v) hz dz pos lt).symm)
  let s := binary r.F m.toSpine 1
  have b := congrArg (Subobject.push ((r.place v u).redMap (toStd s).hom)) e
  rw [Depth.spec_push_mono _ _ (saturated_image_of_epi _) (q.has ha).rational,
    Depth.spec_push_mono _ _ (saturated_image_of_epi _) (q.has hz).rational,
    plot_toStd,plot_toStd,map_zero,Linked.zero q.linked] at b
  exact b

end Readout

variable {t : Rate}

lemma tr_times (a : ℕ → F) : tr (times t a) = times t a := by
  funext n
  ext i j
  simp [tr,eq_comm]

lemma tr_one : tr (1 : Family F t) = 1 :=
  funext fun _ => Matrix.transpose_one

lemma tr_mul (M N : Family F t) : tr (M*N) = tr N * tr M :=
  funext fun _ => Matrix.transpose_mul ..

lemma Lead.times {σ} {a : ℕ → F} {M : Family F t} {w : ℝ}
    (h : Lead σ a M w) :
    Lead σ a (times t a) w := by
  filter_upwards [h] with n hn
  refine ⟨hn.1, fun v => ⟨(hn.2 v).1,(hn.2 v).2.1,fun i j => ?_⟩⟩
  rw [times_apply]
  split
  · exact le_rfl
  · rw [map_zero]
    exact zero_le_one.trans (hn.2 v).1

variable {r} {m : Mark Set.univ S h 1}

/-- After reversing matrix conventions we get exactly the required input,
including the joint price estimate and calibration. -/
def Readout.input (q : Readout r m) : Input A F where
  place := r.place
  weight := r.weight
  separated := r.coprm
  speed := m.speed
  obj := α r.F m.toSpine
  neutral _ := r.neutral' _
  rank t := (r.mass_obj _).trans (by simp [wt,m.bare])
  unit := baseUnit r.F m.toSpine
  act M := q.act (tr M)
  one := by intro _; rw [tr_one]; exact Linked.one q.linked
  add hm hn := Linked.add q.linked hm.tr hn.tr
  mul hm hn := by rw [tr_mul]; exact Linked.mul q.linked hn.tr hm.tr
  congr hm e := Linked.congr q.linked hm.tr (e.mono fun _ => congrArg Matrix.transpose)
  compatible t _ ha := by
    rw [tr_times,tr_times]
    exact q.compatible t ha
  price hm ha ht lead := by
    rw [tr_times]
    exact q.price (ha.times _) hm.tr ht lead.times lead.tr
  calibration ha d pos lt _ := by
    rw [tr_times]
    exact (q.calibrate ha d pos lt).le

variable (r)

public theorem from_marks (m : Markable Set.univ S h) :
    ∃ d, Data d F ∧ ∀ (v : FPlace F) ⦃s : ℝ⦄, 0 ≤ s →
      d (s • (P2.Cell.place F (.finite v)).pole) = r.place v s := by
  obtain ⟨m⟩ := m (show (0:ℝ) < 1 from zero_lt_one)
  obtain ⟨q⟩ := readout r m
  exact q.input.exists_fits

end BSD.H.Mat

end OAI.NumberTheory.BirchSwinnertonDyer
