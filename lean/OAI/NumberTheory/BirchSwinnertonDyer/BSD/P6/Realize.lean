module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.P6Budget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Stabilizes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Germ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space.RankLattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Submean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Pivot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.MassAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.NSeries.NSeries


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Koszul.Run
open _root_.CategoryTheory CategoryTheory Limits
open P3.Vol SharedCat Filter
open scoped Topology ENNReal

variable {P : Probe} [P.Saturated] {W : Ban ℝ P}
variable {C : Type*} [Category C] [Abelian C] {r : Run P C} {L : Len C ℝ≥0∞}

theorem tame_pi (V : W.Space) : Tame V.π :=
  Tame.of_ocost_zero V.ocost_π

variable (hf : r.Flat L) (hL : L.Faithful)
    (hw : W.rank ≠ ⊤)

theorem quotient_rank_le (V : W.Space) : V.quot.rank ≤ W.rank :=
  (le_add_self).trans V.rank_add_rank_quot.le

include hw

theorem finite_quotient (V : W.Space) : V.quot.rank ≠ ⊤ :=
  (lt_of_le_of_lt (quotient_rank_le V) hw.lt_top).ne

private theorem tiny (V : ℕ → W.Space) (hm : Monotone V) (he : (⨆ i, V i) = ⊤)
    (n : ℕ) : ∃ i, (V i).quot.rank ≤ ENNReal.ofReal (Real.exp (-n)) := by
  by_contra! h
  have h' : W.rank + ENNReal.ofReal (Real.exp (-n)) ≤ W.rank := by
    have eq := Ban.Space.rank_iSup V hm.directed_le
    rw [he, Ban.Space.rank_top] at eq
    nth_rw 1 [eq]
    rw [ENNReal.iSup_add]
    exact iSup_le fun i => (add_le_add le_rfl (h i).le).trans (V i).rank_add_rank_quot.le
  have hz : ENNReal.ofReal (Real.exp (-n)) ≤ 0 :=
    (ENNReal.add_le_add_iff_left hw).mp (by rw [add_zero]; exact h')
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).not_ge hz

omit hw

theorem sta_comp_of_eq {V X Y : Ban ℝ P} {a : V ⟶ X} {b : X ⟶ Y} {c : V ⟶ Y} {ha hb hc}
    (e : a ≫ b = c) (Z : RList) :
    r.sta Z a ha ≫ r.sta Z b hb = r.sta Z c hc := by
  subst c
  exact r.sta_comp ..

private theorem epi_further (he : r.Exact) {V V' : W.Space} (h : V ≤ V') (X) :
    Epi (r.sta X _ (tame_further h)) := by
  have e : r.sta X _ (tame_pi V) ≫ r.sta X _ (tame_further h) = r.sta X _ (tame_pi V') :=
    sta_comp_of_eq (π_further h) _
  have := he.epi V' X
  exact epi_of_epi_fac e

include hf hL hw

/-- Exhaustion. -/
theorem finish (V : ℕ → W.Space) (hm : Monotone V)
    (he : (⨆ i, V i) = ⊤)
    {J : Target W} (dj : ∀ n, J.Supported (preserves (V n)))
    (hd : Monotone fun n => (r.test (J.quotient (dj n))).mass L) :
    r.Win (J.quotient (dj 0)) := by
  choose i hi using tiny hw V hm he
  have fade := J.flat₁.fades_quotient _ (fun n => (dj (i n)).P₁) hi
  have hlim := hf.tail ⟨W.rank.toReal, fun n =>
    (quotient_rank_le _).trans (ENNReal.ofReal_toReal hw).symm.le⟩
    (fun _ => J.flat₁.quotient _) fade
  rw [win_iff hL, ← nonpos_iff_eq_zero]
  apply ge_of_tendsto hlim
  exact .of_forall fun n => (hd (Nat.zero_le _)).trans
    (budget hf (finite_quotient hw _) (J.quotient (dj (i n))))

end BSD.P6.Koszul.Run

/-!
### Germ realization and detector kernels

We realize the Koszul detections in growth germs. The pivot theorem
and determinant estimates give the needed flatness. The solution tests
restricted to real constant inputs in the carrier determine a closed
subspace of the coefficient space (the detector *kernel*). We give its
natural behavior under intertwiners; this is best checked by testing in
growth germs rather than at the floor, because a merely tame intertwiner
would accumulate unbounded cost over infinitely many slots if we asked it
to act at the floor.
-/

namespace BSD.P6
open _root_.CategoryTheory CategoryTheory Limits P3 Vol Germ Precision SharedCat FM Depth
open scoped ENNReal Topology

variable {P : Probe.{0}} [P.Saturated] {W V : Ban ℝ P} {X Y : RList}

@[expose] def RM.complex (f : RM W X Y) : RM W.complex X Y :=
  f.map (PropCat.complexify_preserves P)

theorem RM.Rapid.complex {f : RM W X Y} (h : f.Rapid) : f.complex.Rapid :=
  h.map _

theorem RM.Flat.complex {f : RM W X Y} (h : f.Flat) : f.complex.Flat :=
  h.map _

theorem Grid.Step.complex {G : Grid X} {f : RM W X X} (h : G.Step f) : G.Step f.complex :=
  let ⟨a, ha, h⟩ := h
  ⟨a, ha, RM.map_decay (PropCat.complexify_preserves P) h⟩

theorem Grid.Col.complex {G : Grid X} {f : RM W 1 X} (h : G.Col f) : G.Col f.complex :=
  RM.map_decay (PropCat.complexify_preserves P) h

namespace Koszul

variable (i : Index) (D : Disk)

/-- Realization in growth germs, complexifying real input. -/
@[expose] def realize : Run P ((i.site P).RAb) :=
  run (EntCat.complexify P ⋙ growth (O i D))

@[expose] def pivot (f : RM W X X) : X.floor W.complex ⟶ X.floor W.complex :=
  𝟙 _ - f.complex.operator

/-- Detector kernel. -/
@[expose] def mark (q : Detector W) : W.Space :=
  foot D q.p (pivot q.T) (RList.column q.h.complex)

theorem sound {f : RM W X X} (hf : f.Flat) (hw : W.Finite) : Sound (pivot f) where
  ok := hf.complex.exists_ld_ne_bot hw.complex.rank_ne_top
  pert := by
    rw [pivot, sub_right_comm, sub_self, zero_sub]
    exact (hf.complex.rapid.nSeries hw.complex.rank_ne_top).neg

private theorem realize_act (f : RM W X Y) :
    (realize i D).act f = (growth (O i D)).map f.complex.place := rfl

theorem defect {f : RM W X X} (hf : f.Flat) (hw : W.Finite) :
    elen (cokernel (miss ((realize i D).act f))) =
      Potential.riesz (Jensen.ld (pivot f)) D.set := by
  have h := sound hf hw
  exact ((LengthInf.std _).iso' (growth_coker (O i D) hf.complex.rapid).some).trans
    (elen_cokernel_O i D h.pert h.ok)

theorem flat : (realize (P := P) i D).Flat (LengthInf.std _) where
  mono hw hf := by
    have h := sound hf (Ban.finite_iff.mpr hw)
    rw [realize_act]
    exact growth_mono (O i D) hf.complex.rapid (mono_O i D h.pert h.ok)
  tail {W X f} hw hf h := by
    obtain ⟨s, hw⟩ := hw
    have hw' (n) : (W n).Finite := Ban.finite_iff.mpr
      ((hw n).trans_lt ENNReal.ofReal_lt_top).ne
    have hw'' (n) : (W n).complex.rank ≤ ENNReal.ofReal (2 * s) := by
      rw [Ban.rank_complex, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      exact mul_le_mul_right (hw n) _
    obtain ⟨a,b,c,ha,hc,hc'⟩ := h.map (PropCat.complexify_preserves P)
    have ht := RM.tendsto_riesz_zero (f := fun n => (f n).complex) ha hc hw'' hc'
      tendsto_natCast_atTop_atTop D.compact
    exact ht.congr (fun n => (defect i D (hf n) (hw' n)).symm)

private theorem complex_coeff (a : W ⟶ V) (ha : Tame a) :
    (EntCat.complexify P).map (X.coefficient a ha) =
      X.coefficient a.complex (tameComplex ha) := by
  ext i j : 2
  change (Formal.map (Ban.complexify P)).map (X.coefficient a ha i j) = _
  by_cases h : i = j
  · subst j
    rw [RList.coefficient_self, RList.coefficient_self]
    ext n : 1
    cases n <;> simp
  · rw [RList.coefficient_ne _ _ _ h, RList.coefficient_ne _ _ _ h, Functor.map_zero]

private theorem realize_sta (a : W ⟶ V) (ha : Tame a) :
    (realize i D).sta X a ha =
      (growth (O i D)).map (X.coefficient a.complex (tameComplex ha)) := by
  rw [← complex_coeff]
  rfl

/-- Identification on a singleton. -/
private def start (W : Ban ℝ P) :
    (O i D).obj (Entire.of W.complex) ≅ (realize i D).obj W 1 :=
  RList.startOne _ _

private theorem start_nat (a : W ⟶ V) (ha : Tame a) :
    (start i D W).hom ≫ (realize i D).sta 1 a ha =
      germsOf i D a ha ≫ (start i D V).hom := by
  rw [realize_sta]
  exact RList.startOne_nat _ _ _

variable {T : RM W X X} {h : RM W 1 X}

private def Accept (T : RM W X X) (h : RM W 1 X)
    (x : El ((O i D).obj (Entire.of W.complex))) :=
  ∃ y, ap ((O i D).map (pivot T)) y =
    ap ((O i D).map (RList.column h.complex)) x

private theorem accept (ht : T.Flat) (hh : h.Rapid) (x) :
    Accept i D T h x ↔
      ∃ y, ap (miss ((realize i D).act T)) y =
        ap ((realize i D).act h) (ap (start i D W).hom x) := by
  rw [realize_act, realize_act]
  exact growth_solve _ ht.complex.rapid hh.complex.works x

variable {T' : RM V X X} {h' : RM V 1 X} {i D}

private theorem accept_inter (ht : T.Flat) (hh : h.Rapid) (ht' : T'.Flat) (hh' : h'.Rapid)
    (a : W ⟶ V) (ha : Tame a) (hat : RM.Inter a T T') (hah : RM.Inter a h h')
    {x} (hx : Accept i D T h x) :
    Accept i D T' h' (ap (germsOf i D a ha) x) := by
  rw [accept _ _ ht hh] at hx
  rw [accept _ _ ht' hh', ← ap_comp _ _ x, ← start_nat, ap_comp]
  let r := realize (P := P) i D
  obtain ⟨y,hy⟩ := hx
  have he : miss (r.act T) ≫ r.sta X a ha = r.sta X a ha ≫ miss (r.act T') := by
    simp [miss, r.inter hat]
  refine ⟨ap (r.sta X a ha) y, ?_⟩
  rw [← ap_comp, ← he, ap_comp, hy, ← ap_comp, r.inter hah, ap_comp]

private theorem foot_inter (hw : W.Finite) (hv : V.Finite)
    (ht : T.Flat) (hh : h.Rapid) (ht' : T'.Flat) (hh' : h'.Rapid)
    (p : End W) (p' : End V) (a : W ⟶ V) (ha : Tame a)
    (hat : RM.Inter a T T') (hah : RM.Inter a h h') (hap : p ≫ a = a ≫ p') :
    foot D p (pivot T) (RList.column h.complex) ≤
      (foot D p' (pivot T') (RList.column h'.complex)).pull a := by
  refine (asSub_le_asSub default).mp ?_
  rw [← pull_asSub _ hw, FM.le_iff]
  intro x
  rw [mem_pull, mem_foot _ _ _ (sound ht hw) _ hw, mem_foot _ _ _ (sound ht' hv) _ hv]
  rintro ⟨hp,hx⟩
  constructor
  · rw [← ap_comp, ← Functor.map_comp, ← hap, Functor.map_comp, ap_comp, hp]
  · rw [← ap_comp _ _ x, realIn_nat _ _ _ ha, ap_comp]
    exact accept_inter ht hh ht' hh' a ha hat hah hx

theorem stable (hw : W.Finite) (q : Detector W) (A B)
    (hq : q.Supported A) (hc : CommuteAll A B) :
    Stabilizes B (mark D q) := by
  intro a ha ht
  apply Ban.Space.push_le_iff_le_pull.mpr
  apply foot_inter hw hw q.flat_T q.rapid_h q.flat_T q.rapid_h _ _ a ht
  · exact fun i j n => (hc _ (hq.T i j n) a ha).symm
  · exact fun i j n => (hc _ (hq.h i j n) a ha).symm
  · exact (hc _ hq.p a ha).symm

private theorem mark_quotient (hw : W.Finite) (q : Detector W) {S : W.Space}
    (hq : q.Supported (preserves S)) :
    (mark D q).push S.π ≤ mark D (q.quotient hq) := by
  have hv := Ban.finite_iff.mpr (Run.finite_quotient hw.rank_ne_top S)
  exact Ban.Space.push_le_iff_le_pull.mpr (foot_inter hw hv q.flat_T q.rapid_h
    (q.quotient hq).flat_T (q.quotient hq).rapid_h _ _ _ (Run.tame_pi S)
    (RM.inter_quotient hq.T) (RM.inter_quotient hq.h) (Detector.quotient_p hq))

variable (i D)

private theorem solves (hw : W.Finite) (q : Detector W) (a : W ⟶ V) [Epi a.hom] (ha : Tame a)
    (hk : Ban.ker a ≤ mark D q) :
    (realize i D).Solves q a ha := by
  intro x hx
  obtain ⟨x,rfl⟩ := surjective_ap (start i D W).hom x
  have hx' : ap (germsOf i D a ha) x = 0 := by
    apply injective_ap (start i D V).hom
    rw [← ap_comp, ← start_nat, ap_comp, hx, map_zero]
  obtain ⟨hp,hz⟩ := foot_solve i D q.p (sound q.flat_T hw) (RList.column q.h.complex)
    hw q.tame a ha hk x hx'
  constructor
  · have hd : (realize i D).act (RM.diag 1 q.p q.tame) = (realize i D).sta 1 q.p q.tame :=
      run_act_diag _ _ _ _
    rw [hd, ← ap_comp, start_nat, ap_comp, hp]
  · exact (accept i D q.flat_T q.rapid_h x).mp hz

theorem exact_realize : (realize (P := P) i D).Exact := by
  intro _ _ _ _ _ h S hf hg
  rw [realize_sta, realize_sta]
  exact h.complex.realization ..

/-- A detection step. Descend further from L by adjoining the detector
kernel for E. On every subdisk D we get nondecrease of mass. -/
theorem step {E : Disk} (hle : D ≤ E) (hw : W.Finite)
    (J : Target W) (L L' : W.Space) (q : Detector W) (e : L' = L ⊔ mark E q)
    (c : Cert q J)
    (dj : J.Supported (preserves L)) (ds : J.Supported (preserves L'))
    (dq : q.Supported (preserves L)) (dc : c.Supported (preserves L))
    (A B : Set (End W)) (hq : q.Supported A) (hj : J.Supported B) (hc : CommuteAll A B) :
    ((realize i D).test (J.quotient dj)).mass (LengthInf.std _) ≤
    ((realize i D).test (J.quotient ds)).mass (LengthInf.std _) := by
  subst L'
  have fin := Run.finite_quotient hw.rank_ne_top
  refine Run.compare (flat i D) LengthInf.faithful (fin _) (fin _)
    (Run.link_further le_sup_left dj ds) (Run.epi_further (exact_realize i D) le_sup_left _)
    (q.quotient dq) _ _ ?_ (hj.quotient dj) (hq.quotient dq)
    hc.quotient (c.quotient dq dj dc)
  apply solves i D (Ban.finite_iff.mpr (fin _))
  rw [ker_further_sup]
  exact (mark_quotient hw q dq).trans (foot_antitone _ _ hle)

open MeasureTheory

@[expose] def curvature (q : Detector W) : Measure ℂ :=
  Potential.riesz (Jensen.ld (pivot q.T))

theorem curvature_blue (hw : W.Finite) (q : Detector W) (m : q.Model) :
    Blue (curvature q) 3 :=
  m.step.complex.blue hw.complex.rank_ne_top

theorem mark_bound (hw : W.Finite) (q : Detector W) :
    (permitted q.p).rank ≤ (mark D q).rank + curvature q D.set :=
  foot_bound D q.p (sound q.flat_T hw) (RList.column q.h.complex) hw

end Koszul

end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
