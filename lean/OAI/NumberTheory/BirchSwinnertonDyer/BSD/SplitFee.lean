module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SplitFee.SplitLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoardFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins

/-!
# Gluing split bounds

At each place (except sensor prime) either paying axis suffices.
The guard lemma of `SplitLocal` then makes each one-ended fee
a guard after adding durations on the unpaid places. On the
first side this includes a duration at the sensor prime; accept
this excess fee. All remaining supplementary durations now
cancel by coprimality.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped BSD.SharedCat.Cut

namespace BSD.SharedCat.QSlot
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C] {F : T ⥤ C} {a b d : Cut T}

lemma joint_kill (ha : Killed F (d+a)) (hb : Killed F (d+b))
    (h : ∀ t, IsIso (inc (QSlot F [a]) b t)) : Killed F d := by
  intro t
  have vanish {c} (hc : Killed F (d+c)) : inc F c _ ≫ inc F d t = 0 := by
    rw [← F.map_comp]
    exact hc.eq_zero _ (by change _ + (d.val + c.val) ≤ _; rw [sub_sub, sub_add_cancel])
  obtain ⟨z,hz⟩ := (π_isProjection F [a] _).factors (inc F d t)
    (by simpa [Kills] using vanish ha)
  have : z = 0 := by
    have := h (t - d)
    rw [← cancel_epi (inc _ b (t - d)), Limits.comp_zero, ← cancel_epi ((π F [a]).app _),
      inc, ← NatTrans.naturality_assoc, hz, vanish hb, Limits.comp_zero]
  rw [← hz,this,Limits.comp_zero]

end BSD.SharedCat.QSlot

namespace BSD.P4
open P2 SharedCat LegTwist
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

namespace SplitFee
variable {V : Place ℚ → Prop} {a b : Cut Pole}

lemma Reserve.apart (h : Reserve V b) {v} (hv : ¬ V v) (t) :
    apart (WKey.duration v t).val b.val := by
  induction h with
  | zero => exact fun _ => .inr rfl
  | @step w b s hw _ ih =>
    have ha : P2.apart (WKey.duration v t).val (WKey.duration w s).val :=
      RefinesPole.apart_pinCut Pole (by rintro rfl; exact hv hw) t s
    exact fun z => or_iff_not_imp_left.mpr fun ne =>
      add_eq_zero_iff_eq_neg.mpr (by rw [(ih z).resolve_left ne,(ha z).resolve_left ne,neg_zero])

lemma Reserve.extract (h : Reserve V a) (v : Place ℚ) :
    ∃ t a', a = WKey.duration v t + a' ∧ Reserve (fun w => w ≠ v ∧ V w) a' := by
  induction h with
  | zero => exact ⟨0,0,by simp,.zero⟩
  | @step w a s hw _ ih =>
    obtain ⟨t,a',rfl,ha⟩ := ih
    by_cases h : w = v
    · subst w
      exact ⟨t+s,a',by rw [WKey.duration_add,add_right_comm],ha⟩
    · exact ⟨t,_,add_assoc ..,.step s ⟨h,hw⟩ ha⟩

lemma Distinct.rev {A : Coeff} {e f : Cut Seam} (h : Distinct p A e f) :
    Distinct p A (revCut e) (revCut f) := by
  intro x y hx hy eq
  have pos {s : Cut Seam} {z} : 0 < (revCut s).val z → 0 < s.val z⁻¹ := by
    change 0 < s.val.toProfile.transpose z → _
    rw [Profile.transpose_apply]
    exact fun h => pos_of_mul_pos_right h (inv_pos.mpr z.R_pos).le
  apply h _ _ (pos hx) (pos hy)
  rw [TimeType.inv_g,TimeType.inv_g, ← A.inv_act, ← A.inv_act, eq]

variable {x y : I} {e : Cut Seam} {ps : List (Cut (STw p I))}

lemma joint {U : Place ℚ → Prop} (hne : x ≠ y) (he : edge e.val)
    (hk : S.Killed ps (edgeCut x y e))
    (ha : Reserve U a) (hb : Reserve V b) (hd : ∀ v, U v → ¬ V v)
    {d} (hu : S.Killed ps (d + STw.ordPin p x a)) (hv : S.Killed ps (d + STw.ordPin p y b)) :
    S.Killed ps d := by
  induction ha with
  | zero => simpa using hu
  | @step v a t h _ ih =>
    let c := STw.ordPin p x (WKey.duration v t)
    obtain ⟨s,hs⟩ := RefinesPole.exists_costPin Pole _ (Seam.Capped.of_edge he) v t
    have hr : S.Restr ps (c::ps) := S.restr (fun _ => List.mem_cons_of_mem _)
    have hg := S.killed_pin_guard hne (hk.res hr) (q := WKey.duration v t)
      (S.killed List.mem_cons_self) (g := WKey.duration _ s) hs
    rw [map_add, ← add_assoc] at hu
    apply ih
    intro z
    exact QSlot.joint_kill (hu z) ((hv z).mono (add_le_add le_self_add le_rfl))
      (S.iso_inc_of_acyclic z (S.acyclic_ordPin_pair z y (hb.apart (hd v h) s)) hg)

public lemma split {A : Coeff} {f : Cut Seam} {P Q : Cut Pole} (hne : x ≠ y)
    (he : edge e.val) (hf : edge f.val) (ha : Distinct p A e f)
    (hp : SharpPays p A (e.val+f.val) P.val Q.val) :
    ∃ t, S.Killed [edgeCut x y e, edgeCut x y f]
      (STw.ordPin p x P + STw.ordPin p y Q +
        STw.ordPin p x (WKey.duration (.finite (ratPlace p)) t)) := by
  have er : edge (revCut e).val := Profile.Compact.transpose he
  have fr : edge (revCut f).val := Profile.Compact.transpose hf
  obtain ⟨a,ua,hpa⟩ := reserve_guard P hp.first_pin er fr ha.rev
  obtain ⟨b,vb,hqb⟩ := reserve_guard Q hp.second_pin he hf ha
  have hsum : (revCut e).val+(revCut f).val = (e.val+f.val).transpose :=
    (map_add rev e.val f.val).symm
  rw [hsum,Seam.transpose_transpose] at ua
  obtain ⟨t,a,rfl,ua'⟩ := ua.extract (.finite (ratPlace p))
  refine ⟨t,joint S hne he (S.killed List.mem_cons_self) ua' vb ?_ ?_ ?_⟩
  · rintro (v|v) ⟨hv,hx⟩ hy
    · have hq : p ≠ v.p := fun eq => hv (by rw [eq]; rfl)
      exact (hp.away v.p hq).elim (fun h => hx ⟨hq,h⟩) (fun h => hy ⟨hq,h⟩)
    · exact hp.arch.elim hx hy
  · have hu := S.killed_edge_pair (q := P+_) hne.symm er fr ha.rev.apart hpa
    rw [edgeCut_rev,edgeCut_rev,map_add,map_add, ← add_assoc] at hu
    exact hu.mono (add_le_add (add_le_add le_self_add le_rfl) le_rfl)
  · have hv := S.killed_edge_pair (q := Q+b) hne he hf ha.apart hqb
    rw [map_add] at hv
    exact hv.mono (add_le_add (le_add_self.trans le_self_add) le_rfl)

end SplitFee
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
