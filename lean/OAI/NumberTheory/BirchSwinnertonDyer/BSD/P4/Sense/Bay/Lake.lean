module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shallows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot

/-!
# The `Shallows` on a Lake

Both endpoint operators are regular, because a seam and an endpoint
form a regular sequence and the two endpoint window topologies on that
slot are mutually cofinal. Payment is possible by the exact duration
theorem applied to a phase-adjusted Teichmüller power.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P3 P2 SharedCat Surf Disk Common Hodge
open scoped SharedCat.Cut

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {x y : I} {E E' : Cut Seam}
variable {ps qs : List (Cut (SBase p I))} {P P' : Cut (SBase p I)}

namespace Sense
open Patch Space

open _root_.MeasureTheory MeasureTheory Filter Function

namespace Bay

variable (b : S.Bay x y E)

section
variable {C : Type} [Preorder C] {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {Y : Space C T}

lemma exists_share {f : Map Y Y} {d P : Cut T}
    (hd : f.HasDuration d) (l : d ≤ P) :
    ∃ g : Map Y Y, g.Degree P.val ∧ f * g = Y.shift P := by
  obtain ⟨u,hu,hdeg,rfl⟩ := hd
  rw [← Cut.add_diff l]
  refine ⟨u.inverse hu * Y.shift (Cut.diff l), ?_, ?_⟩
  · have hd' : (u.inverse hu).Degree d.val := by simpa using hdeg.inverse hu
    exact hd'.mul (Y.degree_shift _)
  · rw [shift_add]
    exact Map.ext (fun _ => by simp)

end

lemma pond_reg (ne : x ≠ y) :
    QSlot.Reg (S.pond [seamCut x y E]) (S.unet.c x) := by
  have k := (S.fplus.frame S.B).regular_contact (S.fplus.isSheaf S.B)
    (.seam ne E ⟨RefinedPole.exponent p 1,_root_.map_nonneg _ zero_le_one⟩)
  exact (k.subperm (List.Perm.swap ..).subperm).head

lemma reg_x : QSlot.Reg b.base (S.unet.c x) := pond_reg b.ne

lemma reg_y : QSlot.Reg b.base (S.unet.c y) := by
  rw [base,edge,← seamCut_rev]
  exact pond_reg b.ne.symm

variable (r : TestAb S.P)

lemma regLake_x : Injective ((b.Lake r).shift (S.unet.c x)) :=
  injective_shift_compAt ((reg_iff_test ..).mp b.reg_x r)

lemma regLake_y : Injective ((b.Lake r).shift (S.unet.c y)) := by
  intro u v huv
  apply ((b.rev r).bijective_map (b.cofinal r)).1
  apply injective_shift_compAt ((reg_iff_test ..).mp b.reg_y r)
  rw [← Map.map_shift,← Map.map_shift,huv]

lemma bedSlot :
    IsSlot [b.edge] (testNat (QSlot.π S.mat [b.edge]) (Obj.eval r)) :=
  test_isSlot ..

abbrev bedAct (i : I) : WAct (b.bed r) (S.unet.c i) (PhInt p S.n) :=
  (wAct S r i).restrict (b.bedSlot r)

lemma bedDur (i : I) :
    (b.bedAct r i).Duration S.per.z (S.unet.c i) :=
  (testWAct_duration (Obj.eval r) (S.scalar.op i) (S.scalar.reg i)
    ⟨1,by rw [one_nsmul]⟩ (S.scalar.dur i)).restrict (b.bedSlot r)

abbrev bayX := b.bedAct r x
abbrev bayY := (b.bedAct r y).change (b.cofinal r)

/-- Edge operations on the Lake. -/
def ops : EdgeOps (seamCut x y) (b.bayX r).act (b.bayY r).act :=
  (b.kit r).completion (b.bedSlot r) (b.cofinal r)

lemma xDur (f : SimpleFunc (Phase p) (TiltInt p)) (h : ∀ᵐ q, f q ≠ 0) :
    (b.bayX r).Duration (f.map (WInt.teich p S.n))
      (durationPin x (Duration.valuationCut f)) :=
  (testWAct_duration (Obj.eval r) (S.phaseActs.act x) (S.scalar.reg x)
    (S.durationPin_bounded x _) (S.phaseActs.duration x f h)).restrict (b.bedSlot r)

lemma affordable (a : NNReal) (d : ℚ≥0) :
    ∃ f : SimpleFunc (Phase p) (TiltInt p),
      (∀ᵐ q, f q ≠ 0) ∧ Duration.valuationCut f ≤ Duration.phys p a ∧
      ∀ q, d * q.delta ≤ (a : ℝ) → f q = pFlatPow p d := by
  let s := {q : Phase p | d * q.delta ≤ (a : ℝ)}
  have m : MeasurableSet s :=
    measurableSet_le (measurable_const.mul Phase.measurable_delta) measurable_const
  let f := SimpleFunc.piecewise s m (SimpleFunc.const _ (pFlatPow p d)) 1
  have yes q (h : q ∈ s) : f q = pFlatPow p d := by simp [f,h]
  have no q (h : q ∉ s) : f q = 1 := by simp [f,h]
  refine ⟨f, ?_, Duration.le_iff.mpr ?_, yes⟩
  · apply Eventually.of_forall
    intro q
    by_cases h : q ∈ s
    · rw [yes q h]
      intro e
      simpa [e] using v_pFlatPow p d
    · rw [no q h]
      exact one_ne_zero
  · filter_upwards [Duration.valuationCut_ae f] with q eq
    rw [eq,Duration.coe_phys,Duration.const_apply]
    by_cases h : q ∈ s
    · rw [yes q h,Duration.exponentOf,v_pFlatPow]
      exact h
    · simp [no q h]

lemma payment {s : Set (PhasePair p)} {d : ℚ≥0} {a : NNReal} (le : physPin p x a ≤ P)
    (h : ∀ z ∈ s, d * z.1.delta ≤ (a : ℝ)) :
    ∃ g : Map (b.Lake r) (b.Lake r), g.Degree P.val ∧
      (b.bayX r).act (PhInt.const S.n (AInf.zPow p d)) * g =
        (b.Lake r).shift P * (b.ops r).proj s := by
  obtain ⟨f,ne,cost,hf⟩ := affordable (p := p) a d
  have fee : durationPin x (Duration.valuationCut f) ≤ P :=
    le_trans ((durationPin x).monotone' cost) le
  have ev := (b.ops r).proj_x_congr (s := s)
    (a := PhInt.const S.n (AInf.zPow p d))
    (b := f.map (WInt.teich p S.n))
    (fun z hz => by
      rw [SimpleFunc.map_apply,hf z.1 (h z hz)]
      rfl)
  obtain ⟨u,du,eu⟩ := exists_share (b.xDur r f ne) fee
  refine ⟨(b.ops r).proj s * u, ?_, ?_⟩
  · simpa using ((b.ops r).proj_degree s).mul du
  · rw [← mul_assoc,← (b.ops r).commute_proj_x,ev,mul_assoc,eu,← shift_commute]

/-- The setting for transport at one test. -/
def sh : Shallows p S.n (b.Lake r) (seamCut x y) (physPin p x) E where
  cx := S.unet.c x
  cy := S.unet.c y
  x := ⟨(b.bayX r).act,(b.bayX r).degree,b.bedDur r x,b.regLake_x r⟩
  y := ⟨(b.bayY r).act,(b.bayY r).degree,
    (b.bedDur r y).change (b.cofinal r),b.regLake_y r⟩
  ops := b.ops r
  compact := b.compact
  killed := b.killed r
  payment _ := fun le h => b.payment r le h

lemma respects_sub (a : S.Bay x y E') (l : E' ≤ E) :
    (b.sh r).Respects (a.sh r) (b.subMap r a l) :=
  ⟨(b.kit r).respects_completion _ _ _ _ _ (fun v => by
      rw [← Map.comp_apply,← testNat_comp,QSlot.π_res]),
    l⟩

lemma respects_out (w : S.Wade x y E ps) :
    (b.sh r).ops.Respects ((b.kit r).atTest w.live) (b.out r w) :=
  (b.kit r).respects_out _ _ _ _ _ _ (fun v => by rw [out_toComp,outlet_π])

/-! ## The basic operations descend -/

def west (a : Spume p S.n) : b.Flow := fun r => (b.sh r).x.act a
def east (a : Spume p S.n) : b.Flow := fun r => (b.sh r).y.act a

def proj (s : Set (PhasePair p)) : b.Flow := fun r => (b.sh r).ops.proj s

def roof {s : Set (PhasePair p)} (m : MeasurableSet s) (a : (E.val.roof b.compact s).R) : b.Flow :=
  fun r => (b.sh r).act m a

variable (w : S.Wade x y E ps)

lemma bedAct_slot (i : I) (l : QSlot.Live S.mat [S.unet.c i] ps) (a) :
    (b.bedAct r i).atSlot (b.isSlot_outlet r w) (testSlot_complete _ _ l) a =
      testNat (S.pondAct i l a) (Obj.eval r) := by
  rw [bedAct,WAct.atSlot_restrict]
  refine Eq.trans ?_ (testWAct_atSlot (S.scalar.op i) _ l a)
  exact Map.ext (fun v =>
    ((b.isSlot_outlet r w).comp (b.bedSlot r)).eval_factor
      (test_isSlot _ _ ps) (testSlot_complete _ _ l) (testSlot_complete _ _ l)
      (Map.id _) (b.outlet_π r w) ((wAct S r i).act a) v)

lemma west_models (a) : b.Models w (b.west a) (S.pondAct x w.left a) := by
  intro r v
  rw [testMap_ofNat,← b.bedAct_slot r w]
  exact ((b.isSlot_outlet r w).eval_desc (testSlot_complete _ _ w.left) (b.west a r) v).symm

lemma east_models (a) : b.Models w (b.east a) (S.pondAct y w.right a) := by
  intro r v
  rw [testMap_ofNat,← b.bedAct_slot r w,
    ← WAct.atSlot_change _ (b.cofinal r) _ (testSlot_complete _ _ w.left)]
  exact ((b.isSlot_outlet r w).eval_desc (testSlot_complete _ _ w.left) (b.east a r) v).symm

lemma proj_models (s) : b.Models w (b.proj s) (S.pondPair b.ne w.live s) := by
  intro r v
  rw [proj,(b.respects_out r w).proj]
  exact Map.congr_fun (b.sys.proj_eq (Obj.eval r) w.live s) _

lemma roof_models {s} (m : MeasurableSet s) (a) :
    ∃ f, b.Models w (b.roof m a) f := by
  obtain ⟨f,hf⟩ := b.sys.act_exists w.live m b.compact w.seam
    (E.val.covers_roof b.compact s) a
  refine ⟨f, fun r v => ?_⟩
  rw [testMap_ofNat, ← hf]
  exact (b.respects_out r w).act ((b.sh r).eligible m) _ a v

variable {r} {t : TestAb S.P}

lemma leMap_proj (h : r ⟶ t) (s) (v) :
    b.leMap h ((b.sh r).ops.proj s v) = (b.sh t).ops.proj s (b.leMap h v) :=
  (natural_of_models (fun _ w => ⟨_,b.proj_models w s⟩)) h v

lemma leMap_xPow (h : r ⟶ t) (d) (v) :
    b.leMap h ((b.sh r).xPow d v) = (b.sh t).xPow d (b.leMap h v) :=
  (natural_of_models (fun _ w => ⟨_,b.west_models w (PhInt.const S.n (AInf.zPow p d))⟩)) h v

lemma leMap_roof (h : r ⟶ t) {s} (m : MeasurableSet s) (a) (v) :
    b.leMap h ((b.sh r).act m a v) = (b.sh t).act m a (b.leMap h v) :=
  (natural_of_models (fun _ w => b.roof_models w m a)) h v

lemma src_models (o : Dir) (ax ay) :
    b.Models w (o.src (b.west ax) (b.east ay))
      (o.src (S.pondAct x w.left ax) (S.pondAct y w.right ay)) := by
  cases o
  · exact b.east_models w ay
  · exact b.west_models w ax

lemma dest_models (o : Dir) (ax ay) :
    b.Models w (o.dest (b.west ax) (b.east ay))
      (o.dest (S.pondAct x w.left ax) (S.pondAct y w.right ay)) := by
  cases o
  · exact b.west_models w ax
  · exact b.east_models w ay

end Bay
end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
