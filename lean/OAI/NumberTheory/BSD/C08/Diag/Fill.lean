module

public import OAI.NumberTheory.BSD.C08.Diag.API
public import OAI.NumberTheory.BSD.C08.Core.API
public import OAI.NumberTheory.BSD.C08.Gain.API
public import OAI.NumberTheory.BSD.C08.Core.GermAPI
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.C08.Diag.Bound
import OAI.NumberTheory.BSD.C08.Core.Measure
import OAI.NumberTheory.BSD.Prob.Degree.Limits
import OAI.NumberTheory.BSD.Cat.Neutral.Closure
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Proof of the diagonal API
-/

set_option autoImplicit false
noncomputable section

/-!
## Diagonal has zero cost
-/

namespace OAI.NumberTheory.BSD.Kernel

open ShaFiniteness Stage Obj HeckeWeil.AR AC

variable {A : AC} [A.Tensor] {G : PhaseGroup}

abbrev RectTest (P : Profile G) := {t : Profile G × Profile G // P.Rect t.1 t.2}

def rectTest (T : Kernel A G) (w : ℝ) (S : Kernel A G) (v : ℝ) {P : Profile G} (t : RectTest P) :
    (T.tape w ⊗ᵦ S.tape v).Cut :=
  (T.K w t.1.1).cross (S.K v t.1.2)

theorem diag_iInf (T : Kernel A G) (w : ℝ) (S : Kernel A G) (v : ℝ) (P : Profile G) :
    T.diag w S v P = ⨅ t : RectTest P, T.rectTest w S v t :=
  le_antisymm (le_iInf fun t => diag_le t.2)
    (le_diag_iff.mpr fun F H r => iInf_le (T.rectTest w S v) ⟨(F,H),r⟩)

namespace Good

variable [_root_.OAI.NumberTheory.BSD.CoreAPI] [_root_.OAI.NumberTheory.BSD.KernelCrossAPI]
variable [A.Tilted] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
variable {R : Rot V G} [R.EqDist] {T S : Kernel A G}
variable (hT : T.Good R) (hS : S.Good R) (w v : ℝ)
include hT hS

theorem core_rectTest {P : Profile G} (t : RectTest P) :
    R.Core (T.tape w ⊗ᵦ S.tape v) (T.rectTest w S v t) :=
  (hT.core_K ..).cross (hS.core_K ..)

theorem core_diag_aux (P : Profile G) :
    R.Core (T.tape w ⊗ᵦ S.tape v) (T.diag w S v P) := by
  rw [diag_iInf]
  exact Rot.Core.iInf ((hT.neutral _).tens (hS.neutral _)) (hT.core_rectTest hS w v)

theorem tr_diag_aux (P : Profile G) (z : Z G) :
    R.tr (T.tape w ⊗ᵦ S.tape v) (T.diag w S v P) z = T.diag w S v P := by
  have c := hT.core_diag_aux hS w v P
  refine eq_of_len_eq (le_diag_iff.mpr ?_) (c.len_tr z)
  intro F H r
  have f := hT.core_K w (F.tr z⁻¹)
  have h := hS.core_K v (H.tr z⁻¹)
  have e := (c.tr_le_tr (f.cross h) z).mpr (diag_le (r.tr z⁻¹))
  rw [f.tr_cross h, hT.tr_K, hS.tr_K] at e
  simpa using e

theorem clear_diag_aux (P : Profile G) :
    (T.tape w ⊗ᵦ S.tape v).Clear (T.diag w S v P) :=
  (hT.core_diag_aux hS w v P).clear_iff.mpr (hT.tr_diag_aux hS w v P)

end Good
end OAI.NumberTheory.BSD.Kernel

/-!
## Increment on a diagonal
-/

namespace OAI.NumberTheory.BSD.Kernel.Good

open ShaFiniteness Stage Obj HeckeWeil.AR AC

variable [_root_.OAI.NumberTheory.BSD.CoreAPI] [_root_.OAI.NumberTheory.BSD.KernelCrossAPI]
  [_root_.OAI.NumberTheory.BSD.GermAPI] [_root_.OAI.NumberTheory.BSD.AC.BarePlace.EvalGap]
variable {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
variable {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} [R.EqDist] {T S : Kernel A G}
variable (hT : T.Good R) (hS : S.Good R) (w v : ℝ)
include hT hS

theorem diag_inc_aux (M N : Profile G) {P F H : Profile G} (h : P.Rect F H) :
    T.diag w S v P ⊓ (T.K w M ⊗ₛ S.K v N) ≤
      (T.K w (M+F)).cross (S.K v (N+H)) := by
  obtain ⟨g,hg⟩ := R.exists_germ 1
  let B := T.tape w
  let C := S.tape v
  let U := R.low B (T.K w F)
  let W := R.low C (S.K v H)
  have d := hT.core_diag_aux hS w v P
  have low :
      (B ⊗ᵦ C).fix (T.diag w S v P) ≤ (B.upRect C).cross U W := by
    rw [← R.low_clear (hT.clear_diag_aux hS w v P),
      ← (hT.core_K w F).low_cross (hS.core_K v H)]
    exact (d.low_le_low ((hT.core_K ..).cross (hS.core_K ..))).mpr (diag_le h)
  apply le_of_gap
  apply le_trans (g.bound_gap_cross
    (U' := B.fix (T.K w M) ⊓ U) (W' := C.fix (S.K v N) ⊓ W)
    (d.inf ((hT.core_K ..).tens (hS.core_K ..))).visible
    (hT.visible_K _ _) (hS.visible_K _ _)
    (by unfold U; rw [hT.low_K]; exact hT.red_gap_tendsto g hg w M F)
    (by unfold W; rw [hS.low_K]; exact hS.red_gap_tendsto g hg v N H))
  apply le_of_eq
  apply gap_of_le
  rw [Bundle.fix_inf, Bundle.fix_tens, inf_comm]
  apply le_trans (inf_le_inf le_rfl low)
  let p := B.upRect C
  rw [Rect.box_inf_cross]
  exact sup_le ((p.box_le_left ..).trans (p.left_le_cross ..))
    ((p.box_le_right ..).trans (p.right_le_cross ..))

end OAI.NumberTheory.BSD.Kernel.Good

namespace OAI.NumberTheory.BSD

open HeckeWeil.AR Filter Topology

/-- Closed predicates on a rank lattice stable under finite meets are
stable under all meets. -/
theorem inf_closed_induction {L : Type*} [RankLat L] {P : L → Prop}
    (cl : IsClosed {x | P x}) (top : P ⊤)
    (inf : ∀ x y, P x → P y → P (x ⊓ y)) {ι : Sort*} {f : ι → L}
    (h : ∀ i, P (f i)) : P (⨅ i, f i) := by
  let s := {x | P x ∧ (⨅ i, f i) ≤ x}
  have : Nonempty s := ⟨⟨⊤,top,le_top⟩⟩
  have : IsCodirectedOrder s := ⟨fun x y =>
    ⟨⟨x.1 ⊓ y.1, inf _ _ x.2.1 y.2.1, le_inf x.2.2 y.2.2⟩, inf_le_left,inf_le_right⟩⟩
  have e : (⨅ i, f i) = ⨅ x : s, x.val :=
    le_antisymm (le_iInf fun x => x.2.2) (le_iInf fun i =>
      iInf_le (fun x : s => x.val) ⟨_,h i,iInf_le _ i⟩)
  rw [e]
  exact cl.mem_of_tendsto (tendsto_atBot_iInf (fun _ _ h => h))
    (.of_forall fun x => x.2.1)

namespace Degree

variable {L : Type*} [RankLat L] (D : Degree L)

/-- Below `U`, the score at strike `-r` can only improve after intersecting with
the stop `S`. -/
def Stop (U : L) (r : ℝ) (S : L) : Prop :=
  ∀ Y, D.reg Y → Y ≤ U →
    D.reg (Y ⊓ S) ∧ D.d Y + r * len Y ≤ D.d (Y ⊓ S) + r * len (Y ⊓ S)

variable {D} {U S T : L} {r : ℝ}
namespace Stop

theorem top : D.Stop U r ⊤ := by intro Y p _; simpa

theorem inf (h : D.Stop U r S) (k : D.Stop U r T) : D.Stop U r (S ⊓ T) := by
  intro Y p le
  obtain ⟨p',e⟩ := h Y p le
  obtain ⟨p'',e'⟩ := k _ p' (inf_le_left.trans le)
  rw [← inf_assoc]
  exact ⟨p'', e.trans e'⟩

theorem closed (c : D.Closed) : IsClosed {S | D.Stop U r S} := by
  simp only [Stop, Set.ofPred_forall]
  refine isClosed_iInter fun Y => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  simp only [← sub_le_iff_le_add]
  exact c.isClosed.preimage ((continuous_const.inf continuous_id').prodMk
    (continuous_const.sub (continuous_const.mul (continuous_len.comp
      (continuous_const.inf continuous_id')))))

theorem iInf (c : D.Closed) {ι : Sort*} {S : ι → L} (h : ∀ i, D.Stop U r (S i)) :
    D.Stop U r (⨅ i, S i) :=
  inf_closed_induction (closed c) top (fun _ _ => inf) h

theorem callBetween (h : D.Stop U r S) (p : D.reg U) :
    D.callBetween (U ⊓ S) U (-r) = 0 := by
  have q := (h U p le_rfl).1
  refine le_antisymm (D.callBetween_le q inf_le_left ?_) (D.callBetween_nonneg q inf_le_left _)
  intro Y pY lo hi
  have e := (h Y pY hi).2
  have e' : Y ⊓ S = U ⊓ S :=
    le_antisymm (inf_le_inf_right S hi) (le_inf lo inf_le_right)
  rw [e'] at e
  rw [neg_mul, mul_sub, sub_neg_eq_add, sub_add_sub_comm]
  exact sub_nonpos.mpr e

end Stop
end Degree
end OAI.NumberTheory.BSD

/-!
## Second comparison

Use the arbitrary-test degree gain on the late version of each rectangle. The
profile-only `Profile.Inside.threshold` suffices.
-/

namespace OAI.NumberTheory.BSD.Kernel.Good

open ShaFiniteness Stage Obj HeckeWeil.AR AC

variable [_root_.OAI.NumberTheory.BSD.CoreAPI] [_root_.OAI.NumberTheory.BSD.KernelCrossAPI]
  [_root_.OAI.NumberTheory.BSD.Kernel.GainAPI] [_root_.OAI.NumberTheory.BSD.UPRelax]
variable {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
variable {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} [R.EqDist] {T S : Kernel A G}
variable (hT : T.Good R) (hS : S.Good R) (w v : ℝ)
include hT hS

theorem stop_diag {P Q F : Profile G} (i : Q.Inside P) (f : F.Lsc)
    {z : Z G} (thin : F.Thin z i.threshold) :
    (T.tape w ⊗ᵦ S.tape v).D.Stop
      ((T.K w F).cross (S.K v (P.tr z))) F.comass (T.diag w S v Q) := by
  let B := T.tape w
  let C := S.tape v
  let D := B ⊗ᵦ C
  let X := S.K v (P.tr z)
  let U := (T.K w F).cross X
  let stop := D.upD.Stop (D.fix U) F.comass
  have nt := hT.neutral w
  have ns := hS.neutral v
  have nd := nt.tens ns
  have one (t : RectTest Q) :
      stop (R.low D (T.rectTest w S v t)) := by
    rcases t with ⟨⟨H,K⟩,r⟩
    intro Y p le
    dsimp only [rectTest]
    rw [(hT.core_K w H).low_cross (hS.core_K v K), hT.low_K]
    have le' : Y ≤ (B.upRect C).cross (B.fix (T.K w F)) (C.fix X) := by
      rwa [← Bundle.fix_cross]
    have gain := hT.gain w f ns p le' (hS.core_K v K).cheap_low H (le_refl 0)
    simp only [mul_zero, zero_mul, add_zero] at gain
    apply gain
    intro g u hu hx b hb bound
    rw [hS.low_K]
    apply le_of_eq
    apply gap_of_le
    apply hS.cross_high g v hb.le (P.tr z)
    rw [add_comm] at bound
    intro y hy
    let x := y * g.θ⁻¹
    have e := i.rect_cross.choose_spec.2 (thin.mono (min_le_right ..)) r u x g.θ hu hy hx
    rw [show x*g.θ = y by simp [x]] at e
    exact bound.trans ((le_mul_of_one_le_left (hb.le.trans bound)
      (le_add_of_nonneg_right i.rect_cross.choose_spec.1.le)).trans e)
  have all : stop (D.fix (T.diag w S v Q)) := by
    rw [← R.low_clear (hT.clear_diag_aux hS w v Q), diag_iInf,
      Rot.low_iInf nd (hT.core_rectTest hS w v)]
    exact Degree.Stop.iInf D.closed_upD one
  intro Y p le
  have e := all (D.fix Y) ((D.good_fix _).mpr p) (D.fix_le.mpr le)
  rwa [← Bundle.fix_inf, Bundle.UP.reg_upD, Bundle.UP.d_upD, Bundle.good_fix,
    Bundle.price_fix, Bundle.price_fix, Bundle.len_fix, Bundle.len_fix] at e

end OAI.NumberTheory.BSD.Kernel.Good

/-!
## The diagonal is the section cut
-/

namespace OAI.NumberTheory.BSD.Kernel.Good

open Filter Topology ShaFiniteness Stage Obj HeckeWeil.AR AC

variable [_root_.OAI.NumberTheory.BSD.CoreAPI] [_root_.OAI.NumberTheory.BSD.KernelCrossAPI]
  [_root_.OAI.NumberTheory.BSD.Kernel.GainAPI] [_root_.OAI.NumberTheory.BSD.Kernel.FocusAPI]
  [_root_.OAI.NumberTheory.BSD.UPRelax]
variable {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
variable {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} [R.EqDist] {T S : Kernel A G}
variable (hT : T.Good R) (hS : S.Good R) (w v : ℝ)
include hT hS

/-- Lower bound on the smaller-profile diagonal. -/
theorem len_smaller {P Q : Profile G} (hw : 0 < w) (i : Q.Inside P) :
    T.rho * (S.tape v).D.callOn (S.K v P) (-w) ≤ len (T.diag w S v Q) := by
  rw [← le_div_iff₀' hT.rho_pos]
  refine (S.tape v).D.callOn_le fun X p h => ?_
  apply le_of_forall_pos_le_add
  intro ε hε
  let := hT.focus_neBot 1
  obtain ⟨F,focus,pos,g,ineq⟩ := ((hT.focus_eventually 1 i.threshold_pos).and
    ((T.focus_comass_pos 1).and (hT.focus_co 1 hw (hS.neutral v) p hε))).exists
  let Y := (T.K w F).cross X
  obtain ⟨q,score⟩ := hT.stop_diag hS w v i focus.lsc focus.thin Y g
    (by rw [Profile.tr_one]; exact Cut.cross_mono le_rfl h)
  have np := ((hT.neutral w).tens (hS.neutral v)).slopesLE.price_le q
  rw [zero_mul] at np
  rw [Z.freq_one, div_one] at ineq
  rw [neg_mul, sub_neg_eq_add, ← sub_le_iff_le_add, le_div_iff₀' hT.rho_pos,
    ← mul_le_mul_iff_right₀ pos, ← mul_assoc, mul_comm F.comass T.rho]
  refine ineq.trans (score.trans ((add_le_of_nonpos_left np).trans ?_))
  exact mul_le_mul_of_nonneg_left (len_mono inf_le_right) pos.le

variable [GammaTheory]

theorem diag_eq_aux {P : Profile G} (hl : P.Lsc) :
    T.diag w S v P = T.Γ R w (S.tape v) (S.K v P) := by
  have upper : T.diag w S v P ≤ T.Γ R w (S.tape v) (S.K v P) := by
    apply Passes.le_Γ
    intro ε hε
    obtain ⟨δ,hδ,e⟩ := hT.diag_leak hS.toBase w v hl ε hε
    refine ⟨δ,hδ,fun _ _ t => ?_⟩
    rw [hS.tr_K]
    exact e t
  refine eq_of_len_eq upper (le_antisymm (len_mono upper) ?_)
  rcases le_or_gt w 0 with hw|hw
  · refine le_trans (Cut.len_le_vol _) ?_
    change (T.tape w ⊗ᵦ S.tape v).rank ≤ _
    rw [Bundle.rank_tens,hT.rank,max_eq_right hw,mul_zero,zero_mul]
    exact len_nonneg _
  rw [hT.len_Γ w (hS.core_K v P)]
  obtain ⟨Q,k,i,m,t⟩ := hl.exhaust
  exact ge_of_tendsto' (continuous_len.continuousAt.tendsto.comp
    (hT.tendsto_diag hS.toBase w v k m t)) (fun n => hT.len_smaller hS w v hw (i n))

theorem len_diag_aux {P : Profile G} (hl : P.Lsc) :
    len (T.diag w S v P) = T.rho * (S.tape v).D.callOn (S.K v P) (-w) := by
  rw [hT.diag_eq_aux hS w v hl, hT.len_Γ w (hS.core_K v P)]

end OAI.NumberTheory.BSD.Kernel.Good

/-!
## Price-direction of the diagonal argument

Assume the diagonal length over one kernel and call translation law, along with
the basic kernel hypotheses (no rotation). Deduce `Cost.Good`, the regular-price
upper bound, the exact degree for all regular profiles, etc.
-/

namespace OAI.NumberTheory.BSD.Kernel

open Filter Topology ShaFiniteness Stage Obj HeckeWeil.AR AC

variable {A : AC} [A.Tensor] {G : PhaseGroup}
variable {P Q : Profile G}

structure PriceData (T : Kernel A G) : Prop extends T.Base where
  len_diag (w v : ℝ) {P : Profile G} (hl : P.Lsc) :
    len (T.diag w T v P) = T.rho * (T.tape v).D.callOn (T.K v P) (-w)
  call_tr {P : Profile G} (hl : P.Lsc) (z : Z G) (w v : ℝ) :
    (T.tape w).D.callOn (T.K w (P.tr z)) (-(z.freq * v)) =
      z.freq * (T.tape w).D.callOn (T.K w P) (-v)

namespace PriceData

variable {T : Kernel A G} (d : T.PriceData)
include d

theorem loss_eq (hl : P.Lsc) (w v : ℝ) :
    T.cost.loss P w v = max (w-P.mass) 0 * max (v-P.comass) 0 -
      (T.tape w).D.callOn (T.K w P) (-v) / T.rho := by
  rw [T.loss_eq_diag hl, d.len_diag _ _ hl]
  field_simp [d.rho_pos.ne']

variable {w v v' : ℝ}

/-- If the source width is at or below comass: reverse and the target cut
is empty. -/
theorem loss_small (hl : P.Lsc) (w) (hv : v ≤ P.comass) :
    T.cost.loss P w v = 0 := by
  have l := (d.K_eq_bot_iff v (star P)).mpr (by simpa using hv)
  rw [← T.loss_star hl, d.loss_eq hl.star, l]
  simp [hv]

/- Use the call deficit in the source width variable. This differs from loss
by the effective-width cost of paying `P.comass` on the whole cut, when `v`
is large enough. -/
omit d [A.Tensor] in
def deficit (T : Kernel A G) (P : Profile G) (w v : ℝ) : ℝ :=
  v * len (T.K w P) - (T.tape w).D.callOn (T.K w P) (-v)

omit d [A.Tensor] in
theorem mono_deficit (P : Profile G) (w) : Monotone (deficit T P w) := by
  intro v v' h
  unfold deficit
  have e := (T.tape w).D.monotone_putOn (T.K w P) (neg_le_neg h)
  rw [Degree.putOn_eq, Degree.putOn_eq] at e
  cash only [e]

theorem deficit_eq (hl : P.Lsc) (hv : P.comass ≤ v) :
    deficit T P w v =
      T.rho * (T.cost.loss P w v + max (w-P.mass) 0 * P.comass) := by
  rw [deficit, d.loss_eq hl, d.rank_K, max_eq_left (sub_nonneg.mpr hv)]
  cash only [d.rho_pos]

omit d [A.Tensor] in
theorem deficit_isLub (P : Profile G) (w D : ℝ) :
    ↑(-D) ≤ (T.tape w).deg (T.K w P) ↔ ∀ v, deficit T P w v ≤ D := by
  rw [← Bundle.extd_D, (T.tape w).closed_D.coe_le_extd_iff]
  constructor
  · intro h v
    apply le_trans (mono_deficit _ _ (le_max_left v 1))
    unfold deficit
    cash only [h (max v 1) (lt_max_of_lt_right one_pos)]
  · intro h v _
    unfold deficit at h
    cash only [h v]

theorem loss_mono (hl : P.Lsc) (w) : Monotone (T.cost.loss P w) := by
  have eq (v) : deficit T P w (max v P.comass) =
      T.rho * (T.cost.loss P w v + max (w-P.mass) 0 * P.comass) := by
    rw [d.deficit_eq hl (le_max_right ..)]
    rcases le_total v P.comass with h|h
    · rw [max_eq_right h, d.loss_small hl _ le_rfl, d.loss_small hl _ h]
    · rw [max_eq_left h]
  intro v v' h
  cash only [eq v, eq v', d.rho_pos,
    mono_deficit (T := T) P w (max_le_max h (le_refl P.comass))]

theorem disc_large (hl : P.Lsc) :
    ∀ᶠ w in atTop, T.cost.disc P w w =
      w^2 - w * (P.mass + P.comass) - (T.tape w).D.callOn (T.K w P) (-w) / T.rho := by
  filter_upwards [eventually_ge_atTop P.mass, eventually_ge_atTop P.comass]
    with w hw hv
  rw [Cost.disc, d.loss_eq hl, max_eq_left (sub_nonneg.mpr hw),
    max_eq_left (sub_nonneg.mpr hv)]
  ring

theorem submod (hl : P.Lsc) (hk : Q.Lsc) :
    ∀ᶠ w in atTop, T.cost.disc (P ⊔ Q) w w + T.cost.disc (P ⊓ Q) w w ≤
      T.cost.disc P w w + T.cost.disc Q w w := by
  filter_upwards [d.disc_large hl, d.disc_large hk, d.disc_large (hl.sup hk),
    d.disc_large (hl.inf hk)] with w a b c e
  have f : T.K w P ⊔ T.K w Q ≤ T.K w (P ⊓ Q) :=
    sup_le (d.K_anti _ inf_le_left) (d.K_anti _ inf_le_right)
  rw [a,b,c,e,d.K_sup]
  have g := (star P).mass_sup_add_mass_inf (star Q)
  simp only [← Profile.star_sup, ← Profile.star_inf, Profile.mass_star] at g
  cash only [d.rho_pos, P.mass_sup_add_mass_inf Q, g,
    (T.tape w).D.callOn_supermod (T.K w P) (T.K w Q) (-w),
    (T.tape w).D.callOn_mono f (-w)]

theorem disc_bound (hl : P.Lsc) {b : ℝ}
    (h : ∀ᶠ w in atTop, ↑(-(T.rho * (b + w*P.comass))) ≤ (T.tape w).deg (T.K w P)) :
    ∀ᶠ w in atTop, T.cost.disc P w w ≤ b := by
  filter_upwards [h, eventually_ge_atTop P.mass, eventually_ge_atTop P.comass]
    with w dw hw hv
  have e := (deficit_isLub _ _ _).mp dw w
  rw [d.deficit_eq hl hv, max_eq_left (sub_nonneg.mpr hw)] at e
  unfold Cost.disc
  cash only [e,d.rho_pos]

theorem loss_zero (w v : ℝ) : T.cost.loss 0 w v = 0 := by
  rw [T.loss_eq_diag Profile.lsc_zero, d.diag_zero d.toBase]
  rw [show len (⊤ : (T.tape v ⊗ᵦ T.tape w).Cut) = (T.tape v ⊗ᵦ T.tape w).rank from rfl,
    Bundle.rank_tens, d.rank, d.rank]
  simp only [Profile.mass_zero, Profile.comass_zero, sub_zero]
  cash only [d.rho_pos]

theorem cost_good : T.cost.Good where
  loss_zero := d.loss_zero
  loss_mono_right := d.loss_mono
  loss_eq_zero_right hl w _ h := d.loss_small hl w h
  loss_star := T.loss_star
  loss_tr {P} hl z w v := by
    rw [d.loss_eq (hl.tr z), d.loss_eq hl, d.call_tr hl, Profile.mass_tr, Profile.comass_tr]
    rw [← mul_sub (a := z.freq)]
    have e := mul_max_of_nonneg (v-P.comass) 0 z.freq_pos.le
    rw [mul_zero] at e
    rw [← e]
    ring
  disc_submod := d.submod
  disc_lsc {P Q} hl ha ht hc {w v b r} hb he := by
    have tm := (Profile.continuous_mass.tendsto P).comp ht
    let g (R : Profile G) (s : ℝ) :=
      (max (w - R.mass) 0 * max (v - R.comass) 0 - R.mass * R.comass - s) * T.rho
    have e (R : Profile G) (p : R.Lsc) (s) :
        T.cost.disc R w v ≤ s ↔ g R s ≤ (T.tape w).D.callOn (T.K w R) (-v) := by
      rw [Cost.disc, d.loss_eq p]
      unfold g
      constructor <;> intro h <;> cash only [h,d.rho_pos]
    have tg : Tendsto (fun i => g (Q i) (b i)) atTop (𝓝 (g P r)) :=
      (((((tm.const_sub w).max tendsto_const_nhds).mul
        ((hc.const_sub v).max tendsto_const_nhds)).sub (tm.mul hc)).sub hb).mul_const _
    refine (e P hl r).mpr ?_
    exact ((T.tape w).closed_D.usc_callOn (-v)).IsClosed_hypograph.mem_of_tendsto
      ((((d.continuous_K w).tendsto P).comp ht).prodMk_nhds tg)
      (.of_forall fun i => (e (Q i) (ha i) (b i)).mp (he i))
  thin_bdd ε hε := by
    obtain ⟨P,h⟩ := d.focus 1 ε hε
    refine ⟨P,h.lsc,h.thin,h.pos, ε * P.mass, d.disc_bound h.lsc ?_⟩
    filter_upwards [eventually_ge_atTop ε] with w hw
    rw [add_comm]
    exact h.cost hw

theorem regular_price_le_of_eventually (hl : P.Lsc) {b : ℝ}
    (h : ∀ᶠ w in atTop, ↑(-(T.rho * (b + w*P.comass))) ≤ (T.tape w).deg (T.K w P)) :
    T.cost.Regular P ∧ T.cost.price P ≤ b :=
  d.cost_good.regular_price_le hl (d.disc_bound hl h)

theorem deg_K (w : ℝ) (p : T.cost.Regular P) :
    (T.tape w).deg (T.K w P) = ↑(-(T.rho * T.cost.h P w)) := by
  have t : Tendsto (deficit T P w) atTop (𝓝 (T.rho * T.cost.h P w)) := by
    have e := ((d.cost_good.tendsto_loss p w).add_const
      (max (w-P.mass) 0 * P.comass)).const_mul T.rho
    rw [sub_add_cancel] at e
    apply e.congr'
    filter_upwards [eventually_ge_atTop P.comass] with v hv
    exact (d.deficit_eq p.lsc hv).symm
  apply le_antisymm
  · cases h : (T.tape w).deg (T.K w P) with
    | bot => exact bot_le
    | coe a =>
      have e : T.rho * T.cost.h P w ≤ -a := le_of_tendsto' t
        ((deficit_isLub _ _ _).mp (by rw [h, neg_neg]))
      exact WithBot.coe_le_coe.mpr (by cash only [e])
  exact (deficit_isLub _ _ _).mpr fun v =>
    ge_of_tendsto t ((eventually_ge_atTop v).mono fun _ h => mono_deficit _ _ h)

theorem cost_eq {S : Kernel A G} (e : S.PriceData)
    (h : ∀ w v {P : Profile G}, P.Lsc →
      len (T.diag w S v P) = T.rho * (S.tape v).D.callOn (S.K v P) (-w))
    (k : ∀ w v {P : Profile G}, P.Lsc →
      len (S.diag w T v P) = S.rho * (T.tape v).D.callOn (T.K v P) (-w)) :
    T.cost = S.cost := by
  apply Cost.ext
  funext P w v
  by_cases p : P.Lsc
  · rw [d.loss_eq p, ← S.loss_star p, e.loss_eq p.star, Profile.mass_star,
      Profile.comass_star]
    have f := T.len_diag_star w S v P
    rw [h _ _ p.star, k _ _ p] at f
    cash only [f,d.rho_pos,e.rho_pos]
  · simp [cost,p]

end PriceData
end OAI.NumberTheory.BSD.Kernel

/-!
## Assembling the diagonal API
-/

namespace OAI.NumberTheory.BSD

open Kernel Filter Topology ShaFiniteness Stage Obj HeckeWeil.AR AC

variable [_root_.OAI.NumberTheory.BSD.CoreAPI] [_root_.OAI.NumberTheory.BSD.KernelCrossAPI]
  [_root_.OAI.NumberTheory.BSD.Kernel.GainAPI] [_root_.OAI.NumberTheory.BSD.Kernel.FocusAPI]
  [_root_.OAI.NumberTheory.BSD.UPRelax] [_root_.OAI.NumberTheory.BSD.GammaTheory]

namespace Kernel.Good

variable {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes}
variable {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G} [R.EqDist] {T S : Kernel A G}

theorem pdata (hT : T.Good R) : T.PriceData where
  toBase := hT.toBase
  len_diag w v := hT.len_diag_aux hT w v
  call_tr {P} _ z w v := by
    rw [← hT.tr_K]
    rw [← mul_neg]
    let := hT.rich
    exact (hT.core_K w P).callOn_tr z (-v)

theorem goodAux (hT : T.Good R) {P : Profile G} (w) (p : T.cost.Regular P) :
    (T.tape w).Good (T.K w P) := by
  rw [← Bundle.deg_ne_bot,hT.pdata.deg_K w p]
  exact WithBot.coe_ne_bot

end Kernel.Good

variable [GermAPI] [AC.BarePlace.EvalGap]

public theorem diagTheoryImpl : DiagTheory where
  clear_diag hT hS := by
    let := hT.eqDist
    exact hT.clear_diag_aux hS
  diag_inc hT hS := by
    let := hT.eqDist
    exact hT.diag_inc_aux hS
  diag_eq_Γ hT hS := by
    let := hT.eqDist
    exact fun w v {_} p => hT.diag_eq_aux hS w v p
  len_diag hT hS := by
    let := hT.eqDist
    exact fun w v {_} p => hT.len_diag_aux hS w v p
  callBetween_diag hT hS w v _ _ _ i p f _ thin := by
    let := hT.eqDist
    exact (hT.stop_diag hS w v i f.lsc thin).callBetween
      ((hT.goodAux w f).cross (hS.goodAux v (hS.pdata.cost_good.regular_tr p _)))
  cost_eq hT hS := by
    let := hT.eqDist
    exact hT.pdata.cost_eq hS.pdata (fun w v => hT.len_diag_aux hS w v)
      (fun w v => hS.len_diag_aux hT w v)
  cost_good hT := by
    let := hT.eqDist
    exact hT.pdata.cost_good
  loss_eq hT _ := by
    let := hT.eqDist
    exact hT.pdata.loss_eq
  regular_price_le_of_eventually hT _ := by
    let := hT.eqDist
    exact hT.pdata.regular_price_le_of_eventually
  deg_K hT w _ := by
    let := hT.eqDist
    exact hT.pdata.deg_K w

end OAI.NumberTheory.BSD
