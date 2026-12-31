module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune.SysHalves
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.SysPassbook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Ribbon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stamp

/-!
# Halves: basic operations

Coordinate bookkeeping for the junction tuning problem. In
particular, `rows_valid` sends a regular bill to valid equation
data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune

set_option autoImplicit false

public section
noncomputable section

open scoped Stamp ZoomCalc.ZMove ZoomCalc.ZMove.Side

open ZoomCalc Soft Pod
open scoped ZoomCalc.Tablet ComplexConjugate FastAdd

variable [Zoom] {b : Book}
variable {x y : Halves b}

namespace Smooth

theorem zero : Smooth (0 : Halves b) :=
  ⟨.const _, .const _, .const _, .const _⟩

theorem add (h : Smooth x) (k : Smooth y) : Smooth (x + y) :=
  ⟨h.E.add k.E, h.W.add k.W, h.L.add k.L, h.Z.add k.Z⟩

theorem smul (h : Smooth x) (c : K) : Smooth (c • x) :=
  ⟨.smul (.const _) h.E, .smul (.const _) h.W, .smul (.const _) h.L, .smul (.const _) h.Z⟩

end Smooth

variable [Request] [Design] [Forecast] {s : Stage} {w v : ℝ}

namespace ValidBase

theorem mono (h : ValidBase s w x) (le : w ≤ v) : ValidBase s v x :=
  { h with band := fun u c n => (h.band u c n).mono le }

theorem zero : ValidBase s w (0 : Halves b) :=
  ⟨.zero, fun _ _ h => (h rfl).elim, fun _ => .zero,
   fun _ _ => (map_zero _).symm, fun _ _ => (map_zero _).symm,
   fun _ _ => show (0 : KC) = -conj 0 by simp,
   fun _ _ => (map_zero _).symm, fun _ _ _ => rfl,
   fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

theorem add (h : ValidBase s w x) (k : ValidBase s w y) : ValidBase s w (x+y) := by
  refine ⟨h.toSmooth.add k.toSmooth, ?_, fun u => (h.high u).add (k.high u),
    fun u i => (congrArg₂ _ (h.bar_E u i) (k.bar_E u i)).trans (map_add _ _ _).symm,
    fun u i => (congrArg₂ _ (h.bar_W u i) (k.bar_W u i)).trans (map_add _ _ _).symm,
    fun u i => (congrArg₂ (·+·) (h.bar_L u i) (k.bar_L u i)).trans ?_,
    fun u a => (congrArg₂ _ (h.bar_Z u a) (k.bar_Z u a)).trans (map_add _ _ _).symm,
    fun u i n => (congrArg₂ (·+·) (h.fast_E u i n) (k.fast_E u i n)).trans (add_zero _),
    fun u i n => (congrArg₂ (·+·) (h.fast_W u i n) (k.fast_W u i n)).trans (add_zero _),
    fun u i n => (congrArg₂ (·+·) (h.fast_L u i n) (k.fast_L u i n)).trans (add_zero _),
    fun i => (congrArg₂ (·+·) (h.dc i) (k.dc i)).trans (add_zero _)⟩
  · intro u c n
    by_cases e : x u c = 0
    · exact k.band _ _ (by simpa [e] using n)
    · exact h.band _ _ e
  · rw [← neg_add, ← map_add]
    rfl

theorem smul (h : ValidBase s w x) (c : K) : ValidBase s w (c • x) := by
  have bar {a b : KC} (e : a = conj b) : c • a = conj (c • b) := by simp [e, KC.smul_def]
  have zero {a : KC} (e : a = 0) : c • a = 0 := by rw [e,smul_zero]
  refine ⟨h.toSmooth.smul c,
    fun _ _ n => h.band _ _ (fun hz => n (zero hz)),
    fun u => (h.high u).smulK c, fun u i => bar (h.bar_E u i),
    fun u i => bar (h.bar_W u i), ?_, fun u i => bar (h.bar_Z u i),
    fun u i n => zero (h.fast_E u i n), fun u i n => zero (h.fast_W u i n),
    fun u i n => zero (h.fast_L u i n), fun i => zero (h.dc i)⟩
  intro u i
  change c • x.phase (-u) i = -conj (c • x.phase u i)
  simp [h.bar_L, KC.smul_def]

end ValidBase

namespace ValidX

theorem mono (h : ValidX s w x) (le : w ≤ v) : ValidX s v x :=
  ⟨h.toValidBase.mono le, h.ann⟩

theorem zero : ValidX s w (0 : Halves b) := ⟨.zero, fun _ m _ => m.word.dot_zero⟩

theorem add (h : ValidX s w x) (k : ValidX s w y) : ValidX s w (x + y) := by
  refine ⟨h.toValidBase.add k.toValidBase, fun u m hc => ?_⟩
  change m.word.dot (x.vel u + y.vel u) = 0
  rw [Word.dot_add, h.ann u m hc, k.ann u m hc, zero_add]

theorem smul (h : ValidX s w x) (c : K) : ValidX s w (c • x) := by
  refine ⟨h.toValidBase.smul c, fun u m hc => ?_⟩
  let L := (DistribSMul.toAddMonoidHom KC c)
  change m.word.dot (fun i => L (x.vel u i)) = 0
  rw [← m.word.map_dot, h.ann u m hc, map_zero]

theorem neg (h : ValidX s w x) : ValidX s w (-x) := by
  simpa using h.smul (-1)

theorem sub (h : ValidX s w x) (k : ValidX s w y) : ValidX s w (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

end ValidX

namespace ValidY

variable {k : b.Net}

theorem add (h : ValidY s k w x) (g : ValidY s k w y) : ValidY s k w (x+y) := by
  refine ⟨h.toValidBase.add g.toValidBase, fun u i => ?_⟩
  change cut k (fun j => x.vel u j + y.vel u j) i = x.vel u i + y.vel u i
  rw [← h.trimmed, ← g.trimmed]
  simp only [cut,smul_add,integralZ_add]

theorem neg (h : ValidY s k w x) : ValidY s k w (-x) := by
  refine ⟨by simpa using h.toValidBase.smul (-1), fun u i => ?_⟩
  change cut k (fun j => -x.vel u j) i = -x.vel u i
  rw [← h.trimmed u i]
  simp only [cut,smul_neg,integralZ_neg]

end ValidY

theorem rot_N {k : b.Net} (hn : k.Algebra s) (i : b.Wave) : Rot s b (k.N i) :=
  ⟨fun _ hc => hn.clear_N _ hc,
   hn.lifts_N.comp (.pair (.const i) .id) (fun _ _ => Set.mem_univ _),
   fun j => (hn.price_N i j).mono (by stamp_price s.weight_pos)⟩

variable [GenericTheory]

theorem cut_cut {k : b.Net} (hn : k.Algebra s) {f : b.Wave → KC}
    (hf : Lifts f) (i : b.Wave) :
    cut k (cut k f) i = cut k f i := by
  simp only [cut, ← integralZ_smul, smul_smul]
  rw [integralZ_swap_finite]
  · simp only [integralZ_smul_const, hn.idem_N]
  · zmove [hn.lifts_N, hf] <;> zside

variable {k : b.Net} {P : Bill b} {A : b.Wave → K}

attribute [local zmove] LiftsOn.integralZ_finite

theorem rows_smooth (hn : k.Algebra s) (h : k.FrameOK s)
    (ha : Lifts A) (nz : ∀ i, A i ≠ 0) (hp : Bill.Smooth s P) :
    Smooth (rows s k A P) := by
  classical
  have pay (u a) : P u (.pay a) = P.pay u a := rfl
  constructor
  · unfold Function.uncurry
    simp only [Halves.power, rows, row, pay]
    zmove [hp.lifts_pay,ha] <;> first | zside | simp [nz]
  · unfold Function.uncurry
    simp only [Halves.vel, rows, row, cut]
    apply LiftsOn.if_then_else ((LiftsOn.id.fst).eq (.const _)) (.const _)
    apply LiftsOn.integralZ_finite
    apply LiftsOn.smul
    · zmove [hn.lifts_N]; zside
    exact (hp.lifts_wws k.N hn.lifts_N (rot_N hn)).comp (.pair (.fst (.fst .id)) (.snd .id)) (fun _ _ => Set.mem_univ _)
  · unfold Function.uncurry
    simp only [Halves.phase, rows, row, pay]
    zmove [h.lifts_dual, hp.lifts_pay, @LiftsOn.inl] <;> zside
  · exact .if_then_else (liftsOn_box (spool s) (.snd .id)) (.const _) hp.lifts_jump

omit [GenericTheory] in
theorem row_zero (hn : k.Algebra s) {u}
    (h : ∀ c : Path b, c.Allowed s → P u c = 0) (c) :
    rows s k A P u c = 0 := by
  have pay (x) := h (.pay x) trivial
  have ww (i) := h (.ww (k.N i)) (rot_N hn i)
  have jump (a) := h (.jump a) trivial
  cases c <;> simp [rows, row, cut, pay, ww, jump, integralZ_zero]

theorem rows_valid (hn : k.Algebra s) (h : k.FrameOK s)
    (ha : Lifts A) (nz : ∀ i, A i ≠ 0)
    (hp : Bill.Smooth s P) (hr : Bill.Real s P) (hb : Bill.Band s w P) :
    ValidY s k w (rows s k A P) := by
  classical
  have sm := rows_smooth hn h ha nz hp
  have pp (u i) : P (-u) (.pay (1,i)) = conj (P u (.pay (-1,i))) :=
    by simpa [Bill.pay] using hr.pay u (-1,i)
  have pn (u i) : P (-u) (.pay (-1,i)) = conj (P u (.pay (1,i))) :=
    hr.pay u (1,i)
  have ww (u i) : P (-u) (.ww (k.N i)) = conj (P u (.ww (k.N i))) :=
    hr.ww u _ (rot_N hn i)
  have fast (u) (hu : u.1 ≠ 0) (a) : P u (.pay a) = 0 :=
    not_not.mp fun n => hu (hp.pay u a n)
  refine { sm with
    band := ?_
    high := ?_
    bar_E := ?_
    bar_W := ?_
    bar_L := ?_
    bar_Z := ?_
    fast_E := ?_
    fast_W := ?_
    fast_L := ?_
    dc := by simp [Halves.vel, rows, row]
    trimmed := ?_
  }
  · intro u c n
    by_contra bad
    exact n (row_zero hn (fun p hp => not_not.mp fun z => bad (hb u p hp z)) c)
  · intro u
    constructor
    · constructor
      · exact sm.Z.comp (.pair (.const u) .id) (fun _ _ => Set.mem_univ _)
      · intro a n
        simp only [Halves.script,rows,row] at n
        split at n
        · exact (n rfl).elim
        exact (hp.jump u).freq a n
    · funext a
      by_cases e : a ∈ LowMark s
      · simp [keep,mask,Halves.script,rows,row,e]
      · simpa [keep,mask,Halves.script,rows,row,e] using congrFun (hp.free u) a
    · exact fun _ h => ite_eq_left h
  · intro u i
    simp [Halves.power,rows,row,pp,pn,add_comm, map_ofNat]
  · intro u i
    by_cases hu : u = 0
    · simp [Halves.vel,rows,row,hu]
    simp [Halves.vel,rows,row,hu, cut, conj_integralZ, ww, KC.smul_def]
  · intro u i
    simp only [Halves.phase,rows,row,conj_integralZ,← integralZ_neg]
    apply integralZ_congr
    intro j _
    simp only [pp,pn,KC.smul_def,map_mul,map_div₀,map_sub,map_ofNat,KC.conj_ofK]
    rw [← mul_neg, ← neg_div, neg_sub]
  · intro u a
    simp only [Halves.script,rows,row]
    split
    · rw [map_zero]
    exact congrFun (hr.jump u) a
  · intro u i hu
    simp [Halves.power,rows,row,fast _ hu]
  · intro u i hu
    have gone (j) : P u (.ww (k.N j)) = 0 :=
      not_not.mp fun n => hu (hp.ww u _ (rot_N hn _) n)
    simp [Halves.vel,rows,row,cut,gone,integralZ_zero]
  · intro u i hu
    simp [Halves.phase,rows,row,fast _ hu,integralZ_zero]
  · intro u i
    by_cases hu : u = 0
    · simp [cut,Halves.vel,rows,row,hu,integralZ_zero]
    have he : (rows s k A P).vel u = cut k (fun j => P.ww u (k.N j)) :=
      funext fun _ => ite_eq_right hu
    rw [he]
    exact cut_cut hn ((hp.lifts_wws k.N hn.lifts_N (rot_N hn)).comp
      (.pair (.const u) .id) (fun _ _ => Set.mem_univ _)) i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune
