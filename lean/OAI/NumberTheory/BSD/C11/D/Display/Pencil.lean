module

public import OAI.NumberTheory.BSD.C11.D.Display.Degree
public import OAI.NumberTheory.BSD.C11.D.Display.Grading
import OAI.NumberTheory.BSD.C11.D.Display.Transport
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.BSD.MRP.Parity.Naturality

noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR

-- Save synthesis time; not using complex modules.
attribute [-instance]
  IntermediateField.instSMulSubtypeMem IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD.C11.D
open AG AuxGeom Filter

variable [AtlasGap] {ι S κ : Type} [Fintype ι] [Fintype S] [Fintype κ]

-- Consequences of RR.
private theorem rank_twist (H : ℤ × Tors) (h : H.1 ≠ 0) :
    Module.finrank Kalg (Γ (twist H)) = H.1.toNat := by
  let L : Lines Unit Unit := ⟨fun _ => 0, fun _ => 0⟩
  have hL : L.Good := fun _ => FormWith.zero
  have q : L.q () 0 = 0 := by simp [Lines.q]
  let p : Site Unit Unit := ((),0)
  have r := (AtlasGap.codes hL).rank 0 H p (by rwa [q, zero_add])
  have hp : L.path 0 p = 0 := Line.zero_pull _
  rwa [q, zero_add, hL.fiber_code, hp, zero_add] at r

private theorem code_nonzero {L : Lines ι Unit} (hL : L.Good) (x : ι → ℤ)
    (p : ι → Tors) :
    ∃ a ∈ Γ (L.path x ((),p) + twist (1 - L.q () x,0)), a ≠ 0 := by
  let H : ℤ × Tors := (1 - L.q () x,0)
  let i : Site ι Unit := ((),p)
  have he : L.q i.1 x + H.1 = 1 := add_sub_cancel _ _
  have : 0 < Module.finrank Kalg (L.code x H i) := by
    rw [(AtlasGap.codes hL).rank _ _ _ (by rw [he]; decide), he]
    decide
  have := Module.nontrivial_of_finrank_pos this
  obtain ⟨a,ha⟩ := exists_ne (0 : L.code x H i)
  refine ⟨a.val, ?_, fun e => ha (Subtype.ext e)⟩
  exact hL.fiber_code x H i ▸ a.prop

variable [Basic] {C : Stage} [C.Full] {V : C.Obj}

namespace Display

/-! ### Common twist -/

variable (g : Display V ι S) {L L' : Lines ι S} {Y : V.Cut} {J : Set S}
variable {N : Lines ι Unit}
variable (hL : L.Good) (hL' : L'.Good) (hN : N.Good)
variable (hop : ∀ s ∈ J, L'.line s = N.line () + L.line s)
variable (hsupp : Y ≤ g.sector J)
variable (hc : ∀ a, Common a → (g.ρ a).Stable Y)
include hL hL' hN hop hsupp hc

-- One-unit cost per length, removable by scaling.
private theorem common_step (x : ι → ℤ) (hY : ((g.atlas hL).degree x).reg Y) :
    ((g.atlas hL').degree x).reg Y ∧
      ((g.atlas hL).degree x).d Y + ((N.q () x : ℝ)-1) * len Y ≤
        ((g.atlas hL').degree x).d Y := by
  let c := 1 - N.q () x
  choose a ha hne using code_nonzero hN x
  rw [← Degree.coe_le_extd, Atlas.extd_degree, Wing.le_value_iff]
  intro H
  let K : ℤ × Tors := (H.1 - c, H.2)
  have ht : twist H = twist (c,0) + twist K := by
    rw [twist_zero]
    dsimp only [twist,K]
    rw [sub_smul H.1 c]
    abel
  have h : ((g.atlas hL).wing x).tau K Y ≤ ((g.atlas hL').wing x).tau H Y := by
    refine g.len_thru_common (L := L.code x K) (L' := L'.code x H) (x := stepBy x)
      hsupp (fun f => hc _ ⟨f,rfl⟩) a ?_ ?_
    · intro i hi
      have e : L'.path x i + twist H =
          (N.path x ((),i.2) + twist (c,0)) + (L.path x i + twist K) := by
        rw [Lines.path, hop _ hi, Line.add_pull, ht, add_add_add_comm]
        rfl
      rw [hL.fiber_code, hL'.fiber_code, e]
      exact fun s hs => ΓOn.mul (ha _) hs
    · intro i hi
      rw [hL.fiber_code]
      exact fun s hs hz => (Basic.domain (ha _) hs hz).resolve_left (hne _)
  rw [WithBot.coe_le_coe, le_sub_iff_add_le]
  have hk : (K.1 : ℝ) = ((N.q () x : ℝ)-1) + H.1 := by
    dsimp [K,c]
    push_cast; ring
  rw [add_assoc, ← add_mul, ← hk]
  exact ((g.atlas hL).lower_tau hY K).trans h

/-- Adding a common line, on a sector, changes degree as expected. (Lower
bound suffices; reversing gives equality when using the opposite line.) -/
public theorem common_change (x : ι → ℤ) (hY : (g.degree L x).reg Y) :
    (g.degree L' x).reg Y ∧
      (g.degree L x).d Y + N.q () x * len Y ≤ (g.degree L' x).d Y := by
  rw [g.degree_eq hL] at hY
  rw [g.degree_eq hL', g.degree_eq hL]
  have h := g.common_step hL hL' hN hop hsupp hc
  refine ⟨(h _ hY).1, ?_⟩
  let a := ((g.atlas hL).degree x).d Y + (N.q () x : ℝ) * len Y -
    ((g.atlas hL').degree x).d Y
  by_contra! hn
  have ht : Tendsto (fun m : ℕ+ => (m : ℕ)^2 * a) deep atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp deep.tendsto_real).atTop_mul_const
      (sub_pos.mpr hn)
  obtain ⟨m,hm⟩ := (ht.eventually (eventually_gt_atTop (len Y))).exists
  have e := (h ((m : ℕ) • x) (by rwa [Atlas.reg_nsmul])).2
  rw [Atlas.d_nsmul, Atlas.d_nsmul, Lines.q_nsmul] at e
  push_cast at e
  dsimp only [a] at hm
  linarith only [e, hm]

end Display

namespace Pencil
open MRP.Parity

variable [DecidableEq ι]

/-! ### Limit of first grading -/

private theorem first_extd (g : Display V κ S)
    (T : Site κ S → ι → GLbit Kalg) (A : Bits ι → Lines κ S)
    (ha : Attached T A) (hA : ∀ d, (A d).Good)
    (x : κ → ℤ) (Y : V.Cut) (hs : ∀ b, (g.shift b).Stable Y) :
    0 ≤ ∑ d, (g.degree (A d) x).extd (firstCut g.ρ T d Y) := by
  simp only [g.degree_eq (hA _), Atlas.extd_degree]
  let K (n : ℤ) : ℤ × Tors := (n,0)
  have h d := ((g.atlas (hA d)).wing x).tendsto_value (K := K) tendsto_id
    (firstCut g.ρ T d Y)
  open scoped ExtendedRiemannHypothesis in
  refine ge_of_tendsto (tendsto_finsetSum Finset.univ (fun d _ => h d)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℤ)] with n hn
  rw [← WithBot.coe_sum, ← WithBot.coe_zero, WithBot.coe_le_coe,
    Finset.sum_sub_distrib, sub_nonneg, ← Finset.mul_sum, sum_len_firstCut,
    ← mul_assoc, mul_comm ((K n).1 : ℝ) (Fintype.card _)]
  have r : (Module.finrank Kalg (Γ (twist (K n))) : ℝ) = (K n).1 := by
    rw [rank_twist (K n) (ne_of_gt hn)]
    exact_mod_cast Int.toNat_of_nonneg hn.le
  rw [← r]
  exact first_grading g T A ha hA x (K n) Y (fun b _ => (hs b).mem)

public theorem first_degree (g : Display V κ S)
    (T : Site κ S → ι → GLbit Kalg) (A : Bits ι → Lines κ S)
    (ha : Attached T A) (hA : ∀ d, (A d).Good)
    (x : κ → ℤ) (Y : V.Cut) (hs : ∀ b, (g.shift b).Stable Y) :
    (∀ d, (g.degree (A d) x).reg (firstCut g.ρ T d Y)) ∧
      0 ≤ ∑ d, (g.degree (A d) x).d (firstCut g.ρ T d Y) := by
  have h := first_extd g T A ha hA x Y hs
  have r d : (g.degree (A d) x).reg (firstCut g.ρ T d Y) := by
    by_contra hn
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d), Degree.extd_not _ hn, WithBot.bot_add] at h
    exact (WithBot.bot_lt_coe (0 : ℝ)).not_ge h
  refine ⟨r, WithBot.coe_le_coe.mp ?_⟩
  simpa only [Degree.extd_eq _ (r _), ← WithBot.coe_sum, WithBot.coe_zero] using h

/-! ### Provisional lines and the diagonal correction -/

-- Diagonal correction has entries -2 times signs, from d on the left
-- and e on the right. For unused e, adjust to have the same trace.
private def signs (d : Bits ι) : ℤ := ∑ i, sign (d i)
private def align (d e : Bits ι) := if signs e = signs d then e else d
private def diagWeight (d e : Bits ι) : ι ⊕ ι → ℤ :=
  Sum.elim (fun i => -2 * sign (d i)) (fun i => -2 * sign (align d e i))

private def standard (Z : S → Matrix κ κ ℤ) : Lines κ S :=
  ⟨fun s => mat (Z s) .id, Z⟩

private def offset (d e : Bits ι) : Lines (ι ⊕ ι) Unit :=
  standard fun _ => Matrix.diagonal (diagWeight d e)

section
omit [Basic] [AtlasGap] [Fintype S]

private theorem offset_good (d e : Bits ι) : (offset d e).Good :=
  fun _ => FormWith.standard (Matrix.isSymm_diagonal _)

private theorem offset_trace (d e : Bits ι) :
    ∑ i, (offset d e).q () (Pi.single i 1) = -4 * signs d := by
  simp [Lines.q, offset, standard]
  simp [diagWeight, ← Finset.mul_sum]
  have h : signs (align d e) = signs d := by unfold align; split <;> simp [*]
  unfold signs at *
  rw [h]
  ring

variable (π : S → Equiv.Perm ι)

omit [DecidableEq ι] in
private theorem align_tau (d : Bits ι) (s : S) :
    align d (tau π d s) = tau π d s := by
  rw [align, ite_eq_left]
  exact (π s).symm.sum_comp (fun i => sign (d i))

private def provisional (d : Bits ι) : Lines (ι ⊕ ι) S :=
  standard fun s => ZMatrix (π s) d - Matrix.diagonal (diagWeight d (tau π d s))

private theorem provisional_good (d : Bits ι) : (provisional π d).Good :=
  fun s => FormWith.standard
    ((ZMatrix_isSymm (π s) d).sub (Matrix.isSymm_diagonal _))

private theorem line_change (d e : Bits ι) (s : S) (hs : tau π d s = e) :
    (lines π d).line s = (offset d e).line () + (provisional π d).line s := by
  subst e
  simp only [lines, offset, provisional, standard]
  rw [← mat_add, add_sub_cancel]

@[expose] public def slotMap (s : S) (i : ι) : Map (pow (ι ⊕ ι)) M :=
  Map.proj (.inl i) + Map.proj (.inr (π s i))

@[expose] public def SlotSplit (T : Site (ι ⊕ ι) S → ι → GLbit Kalg) : Prop :=
  ∀ s i, Splitting ((2:ℤ) • θ (slotMap π s i)) (fun p => T (s,p) i)

private theorem provisional_attached (T : Site (ι ⊕ ι) S → ι → GLbit Kalg)
    (h : SlotSplit π T) : Attached T (provisional π) := by
  intro s
  refine ⟨_,h s,fun d => ?_⟩
  apply add_left_cancel (a := (offset d (tau π d s)).line ())
  rw [← line_change π _ _ _ rfl, lines_line]
  simp only [offset, standard, mat_diagonal, Map.comp_id, Fintype.sum_sum_type,
    diagWeight, Sum.elim_inl, Sum.elim_inr, align_tau]
  rw [← Equiv.sum_comp (π s) (fun j => (-2 * sign (tau π d s j)) • θ (Map.proj (.inr j : ι ⊕ ι)))]
  simp only [tau_perm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P, smul_sub, smul_sub, slotMap, ← mul_smul, mul_comm (sign _) 2, neg_mul, neg_smul, neg_smul]
  abel

end

/-! ### Second grading -/

attribute [local instance] keyOrder

variable (g : Display V (ι ⊕ ι) S) (π : S → Equiv.Perm ι)

omit [Basic] in
private theorem tauSplit (L : Lines (ι ⊕ ι) S) (hL : L.Good)
    (x : ι ⊕ ι → ℤ) (d : Bits ι) :
    (g.degree L x).SplitsBlocks (blocks g.ρ (tau π d ∘ Prod.fst)) := by
  rw [← blocks_coarsen]
  exact (g.degree_splitsBlocks hL x).coarsen _

omit [Basic] [AtlasGap] [Fintype ι] [DecidableEq ι] [Fintype S] [C.Full] in
private theorem sideStable (a : Site (ι ⊕ ι) S → Kalg)
    {Y : V.Cut} (h : (g.ρ a).Stable Y) (d e : Bits ι) :
    (g.ρ a).Stable (sidePiece g.ρ Prod.fst π d e Y) := by
  unfold sidePiece
  apply Hom.Stable.map _ (g.rho_mul_proj _ _)
  exact h.inf (Hom.Stable.top.map (g.rho_mul_proj _ _))

private theorem second (d : Bits ι) (Y : V.Cut)
    (hc : ∀ a, Common a → (g.ρ a).Stable Y)
    (x : ι ⊕ ι → ℤ) (hy : (g.degree (provisional π d) x).reg Y) :
    (g.degree (lines π d) x).reg (sideCut g.ρ Prod.fst π d Y) ∧
      (g.degree (provisional π d) x).d Y +
        (∑ e, (offset d e).q () x * len (sidePiece g.ρ Prod.fst π d e Y)) ≤
      (g.degree (lines π d) x).d (sideCut g.ρ Prod.fst π d Y) := by
  let D := g.degree (provisional π d) x
  let D' := g.degree (lines π d) x
  let Z := fun e => sidePiece g.ρ Prod.fst π d e Y
  have sp := tauSplit g π _ (provisional_good π d) x d
  have cmp e : D'.reg (Z e) ∧
      D.d (Z e) + (offset d e).q () x * len (Z e) ≤ D'.d (Z e) := by
    refine g.common_change (J := {s | tau π d s = e})
      (provisional_good π d) (lines_good π d) (offset_good d e)
      (line_change π d e) ?_ (fun a ha => sideStable g π a (hc a ha) d e) x ?_
    · rw [sidePiece]
      exact (g.proj _).map_mono le_top
    · rw [sidePiece_eq_inf_grade]
      exact sp.reg_piece hy e
  have le : D.d Y ≤ ∑ e, D.d (Z e) := by
    simp only [Z, sidePiece_eq_inf_grade]
    exact sp.le_sum_grade hy
  have reg e := (cmp e).1
  refine ⟨Degree.SplitsBlocks.reg_iSup reg, ?_⟩
  refine le_trans (add_le_add le le_rfl) ?_
  rw [← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum (fun e _ => (cmp e).2)) ?_
  apply Degree.SplitsBlocks.sum_le_of_le_block
    (blocks g.ρ (tau π d ∘ Prod.fst)) reg
  intro e
  rw [show Z e = _ from sidePiece_eq_inf ..]
  exact inf_le_left

public theorem traced_of_slotSplit
    (T : Site (ι ⊕ ι) S → ι → GLbit Kalg)
    (hT : SlotSplit π T) (Y : V.Cut)
    (hs : ∀ b, (g.shift b).Stable Y)
    (hc : ∀ a, Common a → (g.ρ a).Stable Y) :
    Traced π T g Y := by
  let Z (d : Bits ι) := firstCut g.ρ T d Y
  let Z' (d : Bits ι) := pencilCut g.ρ Prod.fst π T d Y
  have fst x := first_degree g T _ (provisional_attached π T hT)
    (provisional_good π) x Y hs
  have hc' d a (ha : Common a) : (g.ρ a).Stable (Z d) := by
    have h : MRP.Parity.Linear g.ρ g.ρ (g.ρ a) := fun b v =>
      DFunLike.congr_fun ((Commute.all a b).map g.ρ).eq v
    exact h.firstCut_le T (hc a ha) d
  have snd d x := second g π d (Z d) (hc' d) x ((fst x).1 d)
  refine ⟨fun d x => (snd d x).1, ?_⟩
  let cost d x := ∑ e, (offset d e).q () x * len (sidePiece g.ρ Prod.fst π d e (Z d))
  have hx x : ∑ d, cost d x ≤ ∑ d, (g.degree (lines π d) x).d (Z' d) := by
    refine le_trans (le_add_of_nonneg_left (fst x).2) ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun d _ => (snd d x).2
  rw [Finset.sum_comm (f := fun d i =>
    (g.degree (lines π d) (Pi.single i 1)).d (pencilCut g.ρ Prod.fst π T d Y))]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => hx (Pi.single i 1))
  rw [Finset.sum_comm]
  refine le_of_eq (Finset.sum_congr rfl fun d _ => ?_)
  dsimp only [cost]
  rw [Finset.sum_comm]
  have off (e : Bits ι) :
      ∑ i, ((offset d e).q () (Pi.single i 1) : ℝ) = -4 * ∑ j, (sign (d j) : ℝ) := by
    exact_mod_cast offset_trace d e
  simp only [← Finset.sum_mul, off, ← Finset.mul_sum, sum_len_sidePiece,
    pencilCut, len_sideCut, Z]

end Pencil
end OAI.NumberTheory.BSD.C11.D

namespace OAI.NumberTheory.BSD.C11.D.Pencil
open AG AuxGeom MRP.Parity

local notation "Bit" => ZMod 2
private theorem bit (i : Bit) : i = 0 ∨ i = 1 := by revert i; decide

section Multiply

variable [Basic] {X : Shape} [Good X] {L : Line X.sp} (H : Line X.sp)

/-- Pencil trick: surjectivity of products. -/
private theorem pencil_trick (g : Bit → X.K → Kalg)
    (hg : ∀ i, g i ∈ Γ' L) (hn : ∀ x, ∃ i, g i x ≠ 0)
    (h : Module.finrank Kalg (Γ (H - L - L)) + Module.finrank Kalg (Γ H)
      ≤ 2 * Module.finrank Kalg (Γ (H - L)))
    (s) (hs : s ∈ Γ H) :
    ∃ v : Bit → X.T → Kalg, (∀ i, v i ∈ Γ (H - L)) ∧
      ∀ t, g 0 (X.pt t) * v 0 t + g 1 (X.pt t) * v 1 t = s t := by
  let G i t := g i (X.pt t)
  have hm (N : Line X.sp) i f (hf : f ∈ Γ (N - L)) : G i * f ∈ Γ N := by
    simpa only [add_sub_cancel] using ΓOn.mul (Γ.restrict (hg i)) hf
  let q : (Bit → Γ (H-L)) →ₗ[Kalg] Γ H :=
    { toFun := fun x => ⟨G 0 * (x 1).val - G 1 * (x 0).val,
        sub_mem (hm H _ _ (x 1).prop) (hm H _ _ (x 0).prop)⟩
      map_add' := fun x y => Subtype.ext (by simp [mul_add, add_sub_add_comm])
      map_smul' := fun c x => Subtype.ext (by simp [smul_sub]) }
  let p : Γ (H - L - L) →ₗ[Kalg] (Bit → Γ (H-L)) :=
    { toFun := fun f i => ⟨_, hm _ i _ f.prop⟩
      map_add' := fun x y => funext fun i => Subtype.ext (mul_add ..)
      map_smul' := fun c x => funext fun i => Subtype.ext (mul_smul_comm ..) }
  have hk : q.ker ≤ p.range := by
    intro v hv
    have e := sub_eq_zero.mp (show G 0 * (v 1).val - G 1 * (v 0).val = 0 from
      congrArg Subtype.val (LinearMap.mem_ker.mp hv))
    have cross (i j : Bit) : G i * (v j).val = G j * (v i).val := by
      rcases bit i with rfl|rfl <;> rcases bit j with rfl|rfl <;> simp [e]
    have sol t : ∃ c, ∀ i, G i t * c = (v i).val t := by
      obtain ⟨j,hj⟩ := hn (X.pt t)
      refine ⟨(v j).val t / G j t, fun i => ?_⟩
      rw [← mul_div_assoc, div_eq_iff (show G j t ≠ 0 from hj), mul_comm _ (G j t)]
      exact congrFun (cross i j) t
    choose f hf using sol
    have e' (i) : G i * f = (v i).val := funext fun t => hf t i
    have mem : f ∈ Γ (H - L - L) := by
      refine Γ.divide g hg hn (fun i => ?_)
      change G i * f ∈ _
      rw [e', add_sub_cancel]
      exact (v i).prop
    exact ⟨⟨f,mem⟩,funext fun i => Subtype.ext (e' i)⟩
  have hq : Function.Surjective q := by
    have rk := q.finrank_range_add_finrank_ker
    have lo := (Submodule.finrank_mono hk).trans p.finrank_range_le
    rw [Module.finrank_pi_fintype] at rk
    simp at rk
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    omega
  obtain ⟨v,hv⟩ := hq ⟨s,hs⟩
  refine ⟨fun i => if i=0 then (v 1).val else -(v 0).val, ?_, ?_⟩
  · intro i
    beta_reduce
    split
    · exact Subtype.prop _
    · exact neg_mem (Subtype.prop _)
  · intro t
    beta_reduce
    rw [ite_eq_left rfl, ite_eq_right one_ne_zero, Pi.neg_apply, mul_neg, ← sub_eq_add_neg]
    exact congrFun (congrArg Subtype.val hv) t

end Multiply

/-! ### The chosen base-point-free pair -/

private def col (i : Bit) (a : M.K) : Kalg :=
  if i = 0 then zeta a ^ 2 else Curve.X auxCurve a

private theorem col_section [Curve.ThetaAPI] {X : Shape} (i : Bit) (f : Map X M) :
    (fun a => col i (f a)) ∈ Γ' ((2:ℤ) • θ f) := by
  rw [show (2:ℤ) = ((2:ℕ) : ℤ) from rfl, natCast_zsmul]
  by_cases h : i = 0
  · simp only [col, ite_eq_left h]
    exact ΓOn.pow (zeta_mem' f) 2
  · simp only [col, ite_eq_right h]
    exact ΓOn.mem (Curve.section_pull_X f.raw) id

private theorem col_unit [Curve.CoordAPI] (x : M.K) : ∃ i, col i x = 1 := by
  by_cases h : x = 0
  · refine ⟨1,?_⟩
    rw [col, ite_eq_right one_ne_zero, h]
    exact Curve.CoordAPI.X_zero _
  · exact ⟨0, by simp [col, zeta_one h]⟩

private theorem col_nonzero [Curve.CoordAPI] (x : M.K) : ∃ i, col i x ≠ 0 := by
  obtain ⟨i,h⟩ := col_unit x
  exact ⟨i, h ▸ one_ne_zero⟩

private def tr (b : Tors) : Map M M := Map.const b.pt + Map.id

private def poleLine : Line M.sp := twist (6,0)

private theorem rank_tr [AtlasGap] (b : Tors) (k : ℤ) (h : k ≠ 6) :
    Module.finrank Kalg (Γ (poleLine - k • θ (tr b))) = (6-k).toNat := by
  let Z : Matrix Unit Unit ℤ := Matrix.diagonal (fun _ => -k)
  let L : Lines Unit Unit := ⟨fun _ => mat Z .id, fun _ => Z⟩
  have hL : L.Good := fun _ => FormWith.standard (Matrix.isSymm_diagonal _)
  let p : Site Unit Unit := ((), fun _ => b)
  have q : L.q p.1 1 + (6:ℤ) = 6-k := by
    simp [Lines.q,L,Z,dotProduct,sub_eq_add_neg,add_comm]
  have e : L.path 1 p + twist (6,0) = poleLine - k • θ (tr b) := by
    simp [Lines.path, L,Z, mat_diagonal, pathMap, p, tr, poleLine,
      sub_eq_add_neg, add_comm]
  rw [← e, ← hL.fiber_code, (AtlasGap.codes hL).rank _ _ _ (by rw [q]; omega), q]

open Classical in
private def pool : Submodule Kalg (Tors → Kalg) :=
  Γ poleLine ⊔ Kalg ∙ (fun t => if t = 0 then 1 else 0)

private theorem pool_finite [Basic] : Module.Finite Kalg pool := by
  unfold pool
  infer_instance

private theorem mem_pool {f g : Tors → Kalg}
    (hg : g ∈ Γ poleLine) (he : ∀ t, t ≠ 0 → f t = g t) :
    f ∈ pool := by
  classical
  unfold pool
  refine Submodule.mem_sup.mpr ⟨g,hg, f-g, ?_,add_sub_cancel ..⟩
  refine Submodule.mem_span_singleton.mpr ⟨f 0 - g 0, funext fun t => ?_⟩
  by_cases h : t = 0
  · simp [h]
  · simp [h, he t h]

private theorem row [AtlasGap] [Basic] [Curve.ThetaAPI] [Curve.CoordAPI] (b : Tors) :
    ∃ v : Tors → Bit → Kalg,
      (∀ t : Tors, col 0 (t+b).pt * v t 0 + col 1 (t+b).pt * v t 1 = 1) ∧
        ∀ i j, (fun t => col i (t+b).pt * v t j) ∈ pool := by
  classical
  have hs : (fun t : Tors => zeta t.pt ^ 6) ∈ Γ poleLine := by
    rw [poleLine, twist_zero, show (6:ℤ)=((6:ℕ):ℤ) from rfl, natCast_zsmul]
    exact ΓOn.pow (zeta_mem Map.id) 6
  let g i (t : M.K) := col i (tr b t)
  have eq i (t : Tors) : g i (M.pt t) = col i (t+b).pt := by simp [g,tr,add_comm]
  have r : Module.finrank Kalg (Γ poleLine) = 6 := by
    have h := rank_tr b 0 (by decide)
    rw [zero_smul, sub_zero] at h
    exact h
  obtain ⟨v,hv,h⟩ := pencil_trick poleLine g (fun i => col_section i (tr b))
    (fun _ => col_nonzero _) (by
      rw [r, sub_sub, ← add_smul, rank_tr _ _ (by decide), rank_tr _ _ (by decide)]; decide) _ hs
  obtain ⟨k,hk⟩ := col_unit b.pt
  refine ⟨fun t i => if t = 0 then (if k = i then 1 else 0) else v i t, ?_, ?_⟩
  · intro t
    by_cases ht : t = 0
    · rcases bit k with rfl|rfl <;> simp [ht, hk]
    · simp only [ite_eq_right ht, ← eq, h]
      rw [zeta_one, one_pow]
      exact fun h => ht (M.pt_injective (h.trans (map_zero M.pt).symm))
  · intro i j
    have mem := ΓOn.mul (Γ.restrict (col_section i (tr b))) (hv j)
    rw [add_sub_cancel] at mem
    refine mem_pool mem fun t ht => ?_
    change _ = g i (M.pt t) * v j t
    rw [eq]
    simp [ht]

private def rot (v : Bit → Kalg) (i : Bit) : Kalg :=
  if i = 0 then -v 1 else v 0

private theorem frame (u v : Bit → Kalg)
    (h : u 0 * v 0 + u 1 * v 1 = 1) :
    ∃ F : GLbit Kalg, (∀ i, F.val i 0 = u i) ∧
      (∀ i, (F⁻¹).val 0 i = v i) ∧
      (∀ i, (F⁻¹).val 1 i = rot u i) := by
  let f := Matrix.of fun (i j : Bit) => if j = 0 then u i else rot v i
  let g := Matrix.of fun (i j : Bit) => if i = 0 then v j else rot u j
  have hfg : f * g = 1 := by
    ext i j
    rw [Matrix.mul_apply, show (Finset.univ : Finset Bit) = {0,1} by decide,
      Finset.sum_pair zero_ne_one, Matrix.one_apply]
    rcases bit i with rfl|rfl <;> rcases bit j with rfl|rfl <;>
      simp [f,g,rot,← h] <;> ring
  exact ⟨⟨f,g,hfg,mul_eq_one_comm.mp hfg⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private structure Family (F : Tors → Tors → GLbit Kalg) : Prop where
  first (a b : Tors) (i) : (F a b).val i 0 = col i (a+b).pt
  last (a b : Tors) (i) : ((F a b)⁻¹).val 1 i = rot (fun j => col j (a+b).pt) i
  inPool (i j b) : (fun a => (F a b).val i 0 * ((F a b)⁻¹).val 0 j) ∈ pool

attribute [local irreducible] col

private theorem exists_family [AtlasGap] [Basic] [Curve.ThetaAPI] [Curve.CoordAPI] :
    ∃ F, Family F := by
  choose v hv hm using row
  choose F hx hy hz using fun a b =>
    frame (fun i => col i (a+b).pt) (v b a) (hv b a)
  exact ⟨F,hx,hz,by simp only [hx,hy]; exact fun i j b => hm b i j⟩

/-! ### Assemble -/

public theorem pencilWitnesses [AtlasGap] [Basic] [Curve.ThetaAPI] [Curve.CoordAPI] :
    PencilGap := by
  obtain ⟨F,hF⟩ := exists_family
  refine ⟨Module.finrank Kalg pool, ?_⟩
  intro ι S _ _ _ π
  let T (p : Site (ι ⊕ ι) S) (i : ι) :=
    F (p.2 (.inl i)) (p.2 (.inr (π p.1 i)))
  refine ⟨T,?_,?_,?_⟩
  · intro i j
    have := pool_finite
    let B := Module.finBasis Kalg pool
    let z (b) : pool := ⟨_,hF.inPool i j b⟩
    let L (n) (k) (t : ι ⊕ ι → Tors) := (B n).val (t (.inl k))
    let R (n) (k) (t : ι ⊕ ι → Tors) := B.repr (z (t (.inr k))) n
    refine ⟨fun n k => L n k ∘ Prod.snd, fun n k => R n k ∘ Prod.snd,
      fun _ _ => ⟨_,rfl⟩, fun _ _ => ⟨_,rfl⟩, ?_⟩
    intro p k
    have H := congrFun (congrArg Subtype.val
      (B.sum_repr (z (p.2 (.inr (π p.1 k)))))) (p.2 (.inl k))
    simp only [Submodule.coe_sum, Finset.sum_apply] at H
    exact H.symm.trans (Finset.sum_congr rfl fun n _ => mul_comm (R n (π p.1 k) p.2) _)
  · intro s k i j
    let f (t) := (T (s,t) k).val i j
    refine ⟨f ∘ Prod.snd, ⟨_,rfl⟩, fun p hp => ?_⟩
    subst s; rfl
  · intro C _ V g Y hs hc
    refine traced_of_slotSplit g π T ?_ Y hs hc
    intro s k
    let f := slotMap π s k
    let pt := (pow (ι ⊕ ι)).pt
    have eq (p) : (p (.inl k) + p (.inr (π s k)) : Tors).pt = f (pt p) :=
      map_add _ _ _
    refine ⟨⟨fun i x => col i (f x), fun i => col_section i f,
      fun _ => col_nonzero _, ?_⟩, ?_⟩
    · intro p i
      exact (hF.first ..).trans (congrArg (col i) (eq p))
    · intro i
      simp only [T,hF.last,rot,eq]
      split_ifs
      · exact neg_mem (Γ.restrict (col_section 1 f))
      · exact Γ.restrict (col_section 0 f)

end OAI.NumberTheory.BSD.C11.D.Pencil
