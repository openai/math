module
public import OAI.NumberTheory.Beal.Cone.Frame
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y I : Type}
variable {M N : Leg L X} {f g : I → X → L.K} {a p : Plane}

private theorem sim_atSite [Finite I] (a : Plane) (hg : ∀ i, g i ∈ M.space) :
    (M.atSite a).out.Sim L.int (Fam.atom a g) := by
  obtain ⟨_,_,h⟩ := M.exists_gen
  exact ((M.atSite a).out_gen.sim (h.atSite a).mem).trans (h.sim a hg)

private theorem diag [Fintype I] [DecidableEq I] (a p : Plane) (d : I → L.K) :
    L.price.val (Layout.wire a p I) (fun v => if v.1 = v.2 then d v.1 else 0) =
      soft (dist a p) (fun i => logBot (L.av (d i))) := by
  have e : (fun v : I × I => if v.1 = v.2 then d v.1 else 0) =
      ∑ i, d i • (fun v => if v = (i,i) then (1 : L.K) else 0) := by
    funext ⟨x,y⟩
    simp [ite_and, eq_comm]
  rw [e, L.price.direct (s := {a,p}) (by simp)]
  · simp [L.price.val_smul,L.price.val_delta,Flat.Cap.width_pair]
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro c hc i j v w h hv hw
    have ev : v = (i,i) := Classical.byContradiction fun h => hv (by simp [h])
    have ew : w = (j,j) := Classical.byContradiction fun h => hw (by simp [h])
    subst v w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc.elim h.1 h.2

private theorem soft_real [Fintype I] [Nonempty I] {D : ℝ} (h : D ≠ 0) (s : I → ℝ) :
    soft D (fun i => ↑(s i)) = ↑(D * Real.log (∑ i, Real.exp (s i / D))) := by
  simp only [soft, ite_eq_right h, scaleBot_coe,expBot_coe,div_eq_inv_mul]
  rw [logBot_of_ne_zero (by positivity),scaleBot_coe]

/-- Simulate leg M at p if its generators are multiples of
observables of leg N. Pay just wire cost. -/
private theorem send [Fintype I] (hf : M.Gen f) (d : I → L.K)
    (hg : ∀ i, g i ∈ N.space) (e : ∀ i x, f i x = g i x * d i)
    {r : ℝ} (hr : soft (dist a p) (fun i => logBot (L.av (d i))) ≤ ↑r) :
    (M.atSite p).FrameLE (N.atSite a) r := by
  refine frame_contract (hf.atSite p) (sim_atSite a hg) _ ?_
    ((diag a p d).trans_le hr)
  simp [Fam.atom,e]

theorem leg_discount (a : Plane) (u : L.K) (hu : u ≠ 0)
    (h : ∀ f ∈ M.space, u • f ∈ N.space) :
    (M.atSite a).FrameLE (N.atSite a) (-Real.log (L.av u)) := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  refine send hf (fun _ => u⁻¹) (fun i => h _ (hf.mem i)) ?_ ?_
  · intro i x; rw [Pi.smul_apply, smul_eq_mul,mul_right_comm,mul_inv_cancel₀ hu,one_mul]
  · rw [dist_self,soft_zero,map_inv₀,
      logBot_of_ne_zero (inv_ne_zero (L.av.ne_zero hu)), Real.log_inv]
    exact Finset.sup_le fun _ _ => le_rfl

theorem wire [Finite X] [Fintype I] (hg : M.Gen f) (v : X → Y)
    (hv : ∀ x x', v x = v x' → ∀ i, f i x = f i x')
    (s : I → ℝ) (hs : ∀ i x, L.av (f i x) ≤ Real.exp (-s i))
    (hne : a ≠ p) :
    (tap L a v + M.atSite p).FrameLE (tap L a v)
      (dist a p * Real.log (∑ i, Real.exp (-s i / dist a p))) := by
  suffices h : (M.atSite p).FrameLE ((Leg.tap L v).atSite a)
      (dist a p * Real.log (∑ i, Real.exp (-s i / dist a p))) by
    simpa using h.add_left (tap L a v)
  choose d hd using fun i => L.onto _ (Real.exp_pos (-s i))
  refine send hg d (g := fun i x => f i x / d i) ?_ ?_ ?_
  · refine fun i => ⟨fun x => L.mem_int.mpr ?_, fun x y h => by simp only [hv x y h]⟩
    rw [map_div₀, hd]
    exact (div_le_one (Real.exp_pos _)).mpr (hs i x)
  · intro i x; rw [div_mul_cancel₀]
    exact L.av.ne_zero_iff.mp (by rw [hd]; positivity)
  · simp only [hd,logBot_exp]
    cases isEmpty_or_nonempty I
    · rw [soft_empty]; exact bot_le
    · exact (soft_real (dist_ne_zero.mpr hne) (fun i => -s i)).le

theorem frame_tap [Finite X] [Finite Y] [Nonempty Y]
    (v : X → Y) (a p : Plane) :
    (tap L p v).FrameLE (tap L a v) (dist a p * Real.log (Nat.card Y)) := by
  let := Fintype.ofFinite Y
  rw [← Leg.tap_atSite, ← Leg.tap_atSite]
  refine send Leg.gen_tap (fun _ => 1) Leg.gen_tap.mem (by simp) ?_
  simp [soft_const,Nat.card_eq_fintype_card]

theorem ord_diag_le [Fintype X] [Nonempty X] [Fintype I] [Nonempty I] [DecidableEq I]
    (M : Leg L X) (f g : I → X → L.K) (d : I → L.K)
    (hf : ∀ i, f i ∈ M.space)
    (hg : ∀ i x, g i x ∈ L.int)
    (hd : ∀ i, d i ≠ 0)
    (h : ∀ i j, ∑ x, g i x * f j x = if i = j then d i else 0)
    (hne : a ≠ p) :
    dist a p * Real.log (∑ i, Real.exp (Real.log (L.av (d i)) / dist a p)) ≤
      (tap L a id + M.atSite p).ord := by
  have hs : (tap L a id).out.Sim L.int (Fam.atom a g) := by
    rw [← Leg.tap_atSite]
    exact sim_atSite a (fun i => ⟨hg i, fun _ _ e => congrArg _ e⟩)
  rw [← WithBot.coe_le_coe, ← val_ord ((tap L a id).out_gen.add (M.atSite p).out_gen)
    ((sep_tap _).add_right _)]
  refine le_trans ?_ (val_le_of_sim (hs.tmul (sim_atSite p hf)))
  have et : ((Fam.atom a g).tmul (Fam.atom p f)).total =
      fun v => if v.1 = v.2 then d v.1 else 0 :=
    funext fun v => (Fam.total_apply _ v).trans (h v.1 v.2)
  rw [et]
  refine le_trans ?_ (diag a p d).ge
  simp only [fun i => logBot_of_ne_zero (L.av.ne_zero (hd i))]
  exact (soft_real (dist_ne_zero.mpr hne) _).ge

end OAI.NumberTheory.Beal.Cone.Proof
