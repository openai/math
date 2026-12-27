module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll.Joint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.ProfileApprox

/-!
# Pricing actual slot ideals
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll

open P2 Absolute SharedCat _root_.CategoryTheory CategoryTheory Set Filter MeasureTheory
open Nat (Primes)
open scoped Cut ENNReal

variable {I : Type} [Fintype I] [LinearOrder I] {p : Primes}
variable {C : Type*} [Category* C] [Abelian C]

open Limits
variable [LengthInf C] [SubobjectComplete C]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {X : Sh I (T I p) C} {c : ℝ} {P : Box I p} {D : T I p}
variable {x y : I} {U V : Set (Phase p)} {E Q : Cut Seam} {F : Level}

namespace Impl

private lemma read_one (eco : Eco X c) (f : Focus P x y U V) (E : Cut Seam) :
    let g := register X c P x y
    edefect ⊤ ((book X).ideal P D (seamCut x y E)) =
      g.fee D [g.bar E, g.A (P.d x), g.B (P.d y)] := by
  have t := realize (D := D) eco f.active x y [seamCut x y E]
  simp only [List.mem_singleton,iSup_iSup_eq_left] at t
  exact t.symm

theorem single_upper (eco : Eco X c) (f : Focus P x y U V) (ck : E.val.Compact) :
    edefect ⊤ ((book X).ideal P D (seamCut x y E)) ≤
      factor c P x y * one U V E (P.d y) := by
  have v := valid eco P f.ne
  rw [read_one eco f, v.swap, ← source_eq f.left f.right f.tgt]
  exact v.upper ck f.left f.src

theorem single (eco : Eco X c) (f : Focus P x y U V)
    (ck : E.val.Compact) (lvl : E.val.AtLevel F)
    (a : Cut Pole) (pin : a.val.IsPin) (al : a.val.AtLevel F)
    (dom : (P.d y).val ≤ RefinedPole.duration p a.val)
    (src : Paid (P.d x) U F (Rx.ofSeam E.val.transpose) (Rx.ofX a.val)) :
    edefect ⊤ ((book X).ideal P D (seamCut x y E)) =
      factor c P x y * one U V E (P.d y) := by
  rw [read_one eco f]
  exact (valid eco P f.ne).exact_one f.left f.right f.src f.tgt ck lvl a pin al dom (src.le f.left)

theorem double (eco : Eco X c) (f : Focus P x y U V)
    (h : Dyad F E Q)
    (src : Paid (P.d x) U F (Rx.ofSeam E.val.transpose) (Rx.ofSeam Q.val.transpose))
    (tgt : Paid (P.d y) V F (Rx.ofSeam E.val) (Rx.ofSeam Q.val)) :
    edefect ⊤ ((book X).ideal P D (seamCut x y E) ⊔ (book X).ideal P D (seamCut x y Q)) =
      factor c P x y * two U V F E Q := by
  let g := register X c P x y
  have v : Valid g := valid eco P f.ne
  let L := [g.bar E, g.bar Q]
  let K := [g.A (P.d x), g.B (P.d y)]
  have t : g.fee D (L ++ K) =
      edefect ⊤ (⨆ a ∈ [seamCut x y E,seamCut x y Q], (book X).ideal P D a) :=
    realize eco f.active x y L
  simp only [List.mem_cons,List.not_mem_nil,or_false,iSup_or,
    iSup_sup_eq,iSup_iSup_eq_left] at t
  refine t.symm.trans ?_
  have eq : g.fee D (L ++ K) = g.fee D (K ++ L) :=
    v.same fun _ => (List.perm_append_comm).mem_iff
  exact eq.trans (v.exact_joint h f.left f.right f.src f.tgt (src.le f.left) (tgt.le f.right))

private lemma small (ck : Q.val.Compact) (E : Cut Seam) :
    ∃ M : ℝ, ∀ r > (0:ℝ), ∃ A B : Cut Seam, (A+B).val.Compact ∧ Q ≤ E + (A+B) ∧
      (∀ z, A.val z ≤ max (Q.val z - E.val z) 0) ∧
      em B = ENNReal.ofReal (r * M) := by
  let d (z) := max (Q.val z - E.val z) 0
  have dn : 0 ≤ d := fun _ => le_max_right _ _
  have dc : Continuous d :=
    (Q.val.continuous.sub E.val.continuous).max continuous_const
  have dk : HasCompactSupport d := by
    refine ck.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    exact fun z hz e => hz (max_eq_right (sub_nonpos.mpr (e.le.trans (E.property z))))
  obtain ⟨b,b0,bs,bk,-,bm⟩ := Profile.exists_bump ck.hasCompactSupport isOpen_univ (subset_univ _)
  refine ⟨b.mu, fun r hr => ?_⟩
  obtain ⟨p,p0,ps,pk,-,pm⟩ := Profile.exists_inner_approx dn dc dk hr
  let B : Cut Seam := ⟨⟨r • b, bs.smul r⟩, smul_nonneg hr.le b0⟩
  let A : Cut Seam := ⟨⟨p, ps⟩, p0⟩
  refine ⟨A, B, pk.add (bk.smul r), ?_, ?_, congrArg _ (b.mu_smul r)⟩
  · intro z
    by_cases e : Q.val z = 0
    · exact e.le.trans ((E+(A+B)).property z)
    have rb : r ≤ r * b z := le_mul_of_one_le_right hr.le (bm z (subset_tsupport _ e))
    change Q.val z ≤ E.val z + (p z + r * b z)
    have t : Q.val z - E.val z ≤ d z := le_max_left _ _
    linarith only [t,rb,(pm z).2]
  · exact fun z => (pm z).1

open _root_.CategoryTheory.Subobject CategoryTheory.Subobject
open scoped Topology

private lemma charge (eco : Eco X c) (f : Focus P x y U V)
    {R : Cut Seam} (ck : R.val.Compact) (h : Q ≤ E + R) :
    edefect ((book X).ideal P D (seamCut x y E)) ((book X).ideal P D (seamCut x y Q)) ≤
      factor c P x y * one U V R (P.d y) := by
  let j := (register X c P x y).bar
  have t : seamCut x y Q ≤ seamCut x y E + seamCut x y R :=
    (map_rel j h).trans_eq (map_add j E R)
  refine (edefect_mono le_rfl ((book X).anti t)).trans ?_
  rw [← (book X).push_inc, ← (book X).image_inc, ← push_top]
  exact (edefect_push_le _ _ _).trans (single_upper eco f ck)

/-- Local continuity bound. -/
theorem ideal_defect (eco : Eco X c) (f : Focus P x y U V) (ck : Q.val.Compact) :
    edefect ((book X).ideal P D (seamCut x y E)) ((book X).ideal P D (seamCut x y Q)) ≤
      factor c P x y * excess U V (P.d y) E Q := by
  let a := excess U V (P.d y) E Q
  obtain ⟨M,h⟩ := small ck E
  have lim : Tendsto (fun r => factor c P x y * (a + ENNReal.ofReal (r * M) * em (P.d y)))
      (𝓝[>] 0) (𝓝 (factor c P x y * (a + ENNReal.ofReal (0 * M) * em (P.d y)))) := by
    apply ENNReal.Tendsto.const_mul _ (.inr ENNReal.ofReal_ne_top)
    apply tendsto_const_nhds.add
    apply ENNReal.Tendsto.mul_const _ (.inr ENNReal.ofReal_ne_top)
    exact ENNReal.tendsto_ofReal ((tendsto_id'.mpr nhdsWithin_le_nhds).mul_const _)
  rw [zero_mul,ENNReal.ofReal_zero,zero_mul,add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨A,B,cr,t,pay,e⟩ := h r hr
  rw [← e]
  exact (charge eco f cr t).trans (mul_le_mul_right (one_bound f.left f.right f.tgt pay) _)

theorem ideal_left (eco : Eco X c) (f : Focus P x y U V) (ck : Q.val.Compact)
    (le : ∀ ψ ∈ V, ∀ z : TimeAxis, z • ψ ∈ U → Q.val z ≤ E.val z) :
    (book X).ideal P D (seamCut x y E) ≤ (book X).ideal P D (seamCut x y Q) := by
  rw [← edefect_eq_zero, ← nonpos_iff_eq_zero]
  exact (ideal_defect eco f ck).trans_eq (by rw [excess_zero f.left f.right le, mul_zero])

end Impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll
