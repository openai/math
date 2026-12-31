module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCloseFields -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtend -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels

-- internal

/-!
# Extension and blurring on working cylinders

Regularity of outward and low (`ExtLFKit`). First record the echo property
for shifted comparisons on working cylinders. Then restrict the generic
extension and blur lemmas to this setting. To preserve agreement we
translate the second input and work with the difference in the regular
past (or unrestricted) view. To preserve plots we use bounded linearity
on power balls.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

open ER Fifth

namespace Rims

variable [Epoch] {a : ℋ ℝ}

public theorem mem_work_offset (h : Rims) (ha : Ev (a ∈ levels)) (τ : RefTime) :
    Ev (∀ y, y + τ.offset ∈ work a ↔ y ∈ work a) := /-impl-/ by
  obtain ⟨_, hw⟩ := h.point
  evt [hw, ha]
  exact fun y => ((hw.work _ ha).echo.int_mul τ.epochs y).to_iff

public theorem workV_offset (h : Rims) (ha : Ev (a ∈ levels)) (τ : RefTime)
    {y : ℋ (X 4)} (hy : (workV a).has y) : (workV a).has (y + τ.offset) := /-impl-/ by
  change Ev (y ∈ work a) at hy
  change Ev (_ ∈ work a)
  evt [h.mem_work_offset ha τ, hy] with he hy
  exact (he _).mpr hy

end Rims

-- begin internal

theorem RefTime.reg {τ : RefTime} {d : View K (X 4)} {x : ℝ}
    (hr : d.Reg x) : (τ.view d).Reg x := by
  rcases τ with ⟨p, _⟩
  cases p
  · simpa [view, View.restrict, has] using hr
  · simpa [view, View.restrict, has, View.past] using hr.past

namespace SmoothLF

open View

local notation "Ω" => workV 20
local notation "D" => View.all K (X 4)

lemma rad_pos (r : ℝ) : Ev (0 < K.val ^ (-r)) :=
  Ev.all (Real.rpow_pos_of_pos K.pos _)

variable [Epoch]

lemma estimates {a : ℋ ℝ} (hs : K.Safe (workH a)) {r : ℝ} (hr : 0 ≤ r)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {n : ℕ} {b : ℝ} {f : ℋ (X 4 → F)} (hf : (workV a).Low n b f) :
    let g : ℋ (X 4 → F) := (workH a).extend f
    let k : ℋ (X 4 → F) := K.blur .back (K.val ^ (-r)) g
    (D).Band n r b k ∧ (D).Bd (b - n * r) (k - g) ∧
    ∀ i, i ≤ n → (workV a).Low i (b - (n - i : ℕ) * r) (k - f) := by
  intro g k
  have hg := hf.ck_extend hs work_access
  have he (i : ℕ) (hi : i ≤ n) : (D).Low i (b - (n - i : ℕ) * r) (k - g) := by
    rw [Nat.cast_sub hi]
    exact hg.blur_error K.blurry_back (rad_pos r) hr (K.pow_mag _).bd all_access hi
  refine ⟨hg.blur_band K.blurry_back (rad_pos r) (K.pow_mag _).lo all_access,
    by simpa using (he 0 (Nat.zero_le _)).bd, ?_⟩
  intro i hi
  simpa only [g, Pi.sub_apply, sub_add_sub_cancel] using! ((he i hi).restrict of_sub_all).add
    ((hf.mono hi le_rfl).ck_extend_error hs work_self_access fun _ h => h)

variable {x y : ℝ} {f g : ℋ TenF}

def rad : ℋ ℝ := K.val ^ (-z)

lemma ready (hs : K.Safe (workH 20)) (hf : (Ω).Cap x f) :
    Ev ((∀ y, ContinuousOn f ((workH 20).picks y)) ∧
        (∀ y, ContinuousOn (outward f) (BlurWindow.back.reads rad y))) := by
  obtain ⟨_, hb⟩ := hf
  exact (Ev.forall_iff.mpr fun y => hb.low.continuousOn_reads work_access y trivial).and
    (Ev.forall_iff.mpr fun y =>
      (hb.low.ck_extend hs work_access).continuousOn_reads all_access y trivial)

lemma add (hs : K.Safe (workH 20)) (hf : (Ω).Cap x f) (hg : (Ω).Cap x g) :
    Ev (outward (f + g) = outward f + outward g) ∧
    Ev (low (f + g) = low f + low g) := by
  rw [← Ev.and_iff]
  evt [hs.1, ready hs hf, ready hs hg] with hv hf hg
  have he : outward (f + g) = outward f + outward g :=
    funext fun y => hv.extend_add (hf.1 y) (hg.1 y)
  refine ⟨he, ?_⟩
  unfold low
  rw [he]
  exact funext fun y => K.blur_add BlurWindow.back_valid (hf.2 y) (hg.2 y)

lemma smul (hs : K.Safe (workH 20)) (hf : (Ω).Cap x f) (c : ℋ ℝ) :
    Ev (outward (c • f) = c • outward f) ∧ Ev (low (c • f) = c • low f) := by
  rw [← Ev.and_iff]
  evt [hs.1, ready hs hf] with hv hf
  have he : outward (c • f) = c • outward f :=
    funext fun y => hv.extend_smul (hf.1 y) _
  refine ⟨he, ?_⟩
  unfold low
  rw [he]
  exact funext fun y => K.blur_smul BlurWindow.back_valid (hf.2 y) _

lemma causal (hr : Rims) {τ : RefTime} (hf : (Ω).Cap x f) (hg : (Ω).Cap x g)
    (he : τ.Agrees Ω f g) :
    τ.Agrees D (outward f) (outward g) ∧ τ.Agrees D (low f) (low g) := by
  have hs := hr.work_safe (levEv 20)
  let j : ℋ TenF := fun y => g (y + τ.offset)
  have hj : (Ω).Cap x j := hg.translate fun _ hy =>
    ⟨hr.workV_offset (levEv 20) τ hy, .refl⟩
  have hn : (τ.view Ω).Null (f - j) := by
    refine (RefTime.reg hs.reg).null ((hf.sub hj).restrict restrict_sub) ?_
    intro b
    exact (bd_bare (d := τ.view Ω)).mpr fun y hy => he y hy.1 hy.2 _
  have ho : (τ.view D).Null (outward (f-j)) := by
    refine hn.ck_extend hs (work_access.restrict ?_)
    intro x _ ht y hy
    apply ht.mono
    evt [work_before (a := 20), hy] with h hy
    exact h _ _ hy
  have hl : (τ.view D).Null (low (f-j)) := by
    refine ho.blur K.blurry_back (rad_pos z) (all_access.restrict ?_)
    intro x _ ht y hy
    apply ht.mono
    evt [rad_pos z, hy] with h hy
    linarith only [h, (BlurWindow.back_reads h.le hy).2]
  have ht : Ev ((fun y => outward g (y + τ.offset)) = outward j) := by
    evt [hs.1, hr.mem_work_offset (levEv 20) τ] with hv he
    exact funext (hv.extend_translate he _)
  obtain ⟨h1, h2⟩ := add (f := f - j) hs (hf.sub hj) hj
  constructor
  · intro y hy ht' b
    refine ((bd_bare (d := τ.view D)).mp (ho.bd b) y ⟨hy, ht'⟩).congr ?_
    evt [ht, h1]
    rw [sub_add_cancel] at h1
    rw [h1, Pi.add_apply, ← ht, add_sub_cancel_right]
  · intro y hy ht' b
    refine ((bd_bare (d := τ.view D)).mp (hl.bd b) y ⟨hy, ht'⟩).congr ?_
    evt [ht, h2]
    rw [sub_add_cancel] at h2
    rw [h2, Pi.add_apply]
    unfold low
    rw [K.blur_translate, ht, add_sub_cancel_right]

lemma plot (hs : K.Safe (workH 20)) {m : PlotKind} {p : ℋ (ℝ → TenF)}
    (hc : ∀ t : ℋ ℝ, K.PlotDom m t → (Ω).Cap x (p t)) (hp : (Ω).Plot m p)
    (L : ℋ (TenF → TenF))
    (ha : ∀ {f g : ℋ TenF}, (Ω).Cap x f → (Ω).Cap x g → Ev (L (f+g) = L f + L g))
    (hm : ∀ {f : ℋ TenF}, (Ω).Cap x f → ∀ c : ℋ ℝ, Ev (L (c • f) = c • L f))
    (hb : ∀ {f : ℋ TenF}, (Ω).Band 0 x 0 f → (D).Band 0 y 0 (L f)) :
    (D).Plot m (fun t => L (p t)) := by
  have hi := hp.ball_n 0 rfl (Sat.ev _) hs.reg hc
  refine of_ball_plot (n := 0) (x := y) (hi.map_linear L ?_ ?_ (b := 0) (fun _ => hb)) rfl
  · intro f g hf hg
    refine PowerBall.Negl.zero.congr ?_
    evt [ha hf hg] with h
    rw [h, sub_self]
  · intro c f _ hf
    refine PowerBall.Negl.zero.congr ?_
    evt [hm hf c] with h
    rw [h, sub_self]

end SmoothLF
open SmoothLF View

-- end internal

public theorem Rims.extLFKit [Epoch] (hr : Rims) : ExtLFKit := /-impl-/ by
  have hs := hr.work_safe (levEv 20)
  have hz : 0 ≤ z := (Epoch.tiny_pos _).le
  refine {
    outward_band := fun h => h.ck_extend hs work_access
    outward_eq := fun _ => hs.1.mono fun hv _ => hv.extend_eq _
    outward_add := fun h h' => (add hs h h').1
    outward_smul := fun h c => (smul hs h c).1
    outward_agrees := fun h h' he => (causal hr h h' he).1
    outward_plot := fun hc hp => plot hs hc hp outward
      (fun h h' => (add hs h h').1) (fun h c => (smul hs h c).1)
      (fun h => h.ck_extend hs work_access)
    low_band := fun h => (estimates hs hz h.low).1
    low_approx := fun h _ => (estimates hs hz h.low).2.2 _
    low_add := fun h h' => (add hs h h').2
    low_smul := fun h c => (smul hs h c).2
    low_agrees := fun h h' he => (causal hr h h' he).2
    low_plot := fun hc hp => plot hs hc hp low
      (fun h h' => (add hs h h').2) (fun h c => (smul hs h c).2)
      (fun h => (estimates hs hz h.low).1)
    low_outward := fun h => (estimates hs hz h.low).2.1
    approx := ?_
  }
  intro _ _ _ _ _ _ _ _ _ hf hh
  obtain ⟨hb, _, he⟩ := estimates (hr.work_safe (levEv 55)) hh hf.low
  refine ⟨_, hb.restrict of_sub_all, ?_⟩
  simpa only [Nat.sub_zero, Pi.sub_apply, neg_sub] using! (he 0 (Nat.zero_le _)).neg.bd

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
