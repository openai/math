module
public import OAI.NumberTheory.EllipticRank.SAM.Tremolo
public import OAI.NumberTheory.EllipticRank.SAM.Phase

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open Keys Flag
variable {c : Clock G} {I D A : NSA.Obj.{0}} {X Z : C.Obj}
variable {m k : ℕˢ} [G.Small (HFin m)] [G.Small (HFin k)]

variable [Testable A] [Nonempty A]

/-- Interval payout for m rows. Expected rank covers expected
intersection with a random interval ending at i, through budget b
and negligible error. -/
def Cue (r : Rig I D c X Z) (k : ℕˢ) [G.Small (HFin k)]
    (T : A ⟶ᵢ Choir I D m) (p : ℝˢ) (b : G.R) :=
  ∀ U : (Stage X k).Sub, (r.u.pack k).Stable U → ∀ i,
    rexpect (cool p m i) (fun j => (band X j i ⊓ U).dim) -
      ravg (fun a => ((r.run k (T a)).image U).dim) ≤ₐ[c.d] b

/-- Uniform over compatible instances. -/
def Ticketed (V : C.Obj) (P : ℝˢ) (ε : G.R) (T : Draw c (Choir I D m)) :=
  ∀ (k : ℕˢ) [G.Small (HFin k)], k < c.M →
    ∀ {X Z : C.Obj}, Embeds (Stage X k) V →
    ∀ (r : Rig I D c X Z) {p h}, r.Laser P p h →
      Cue r k T.read p (G.res m * (h+ε))

namespace Rig
variable (r : Rig I D c X Z)

/-- Interval payout debt at a flag (concave). -/
def tip (p : ℝˢ) (i : Stop k) (M : Choir I D m) (F : (Stage X k).Flag) :=
  rexpect (cool p m i) (fun j => F.moment (band X j i)) - fill (r.run k M) F

@[legal] theorem legal_tip : Legal (r.tip (k:=k) (m:=m)) := by unfold tip; legal

variable (p : ℝˢ) (i : Stop k) (M : Choir I D m) (F H : (Stage X k).Flag)

theorem tip_mid :
    (r.tip p i M F + r.tip p i M H)/2 ≤ r.tip p i M (F.mid H) := by
  unfold tip
  focus_sum; intro j
  linarith only [moment_mid F H (band X j i),fill_mid (r.run k M) F H]

theorem tip_lip :
    r.tip p i M F - r.tip p i M H ≤ (3+3*(Stage X k).dim) * F.d H := by
  unfold tip
  focus_sum; intro j
  linarith only [abs_le.mp (moment_lip (band X j i) F H),
    abs_le.mp (fill_lip (r.run k M) F H)]

end Rig

variable {r : Rig I D c X Z} {p : ℝˢ} {b : G.R} {T : A ⟶ᵢ Choir I D m}

/-- Integrated payout bound. -/
theorem Cue.tip (pay : Cue r k T p b) (i : Stop k) {F}
    (oak : (r.u.pack k).Oak F) :
    ravg (fun a => r.tip p i (T a) F) ≤ₐ[c.d] b := by
  have e : (Piece.stair 1 G.mod_one b).integral = b := by simp [Piece.integral_stair]
  rw [←e]
  simp only [Rig.tip,ravg,fill_lift,moment]
  layer t
  simp only [cut_zero]

  by_cases h : t ≤ 0
  · left; simp [h, h.trans zero_le_one, oak.within.low h]
  by_cases g : t ≤ 1
  · right; refine ⟨?_,by trop⟩
    simp [h,g]
    rw [reval_sub _ (by legal) (by legal),reval_const, HDist.mass_eq, Scale.res_one,one_mul]
    exact pay _ (oak.stable _) i
  · left; simp [h,g,oak.within.high (not_le.mp g)]

theorem Cue.base {B : NSA.Obj.{0}} [Testable B] [Nonempty B]
    (pay : Cue r k T p b) {g : B ⟶ᵢ A} (bal : Balanced g) :
    Cue r k (icomp T g) p b := by
  intro U s i
  simp only [icomp_apply]
  have h := pay U s i
  rw [←bal.reindex _] at h
  exact h

/-- One-sided heat inequality for stock at i, through the tip
at a strum return and negligible. -/
theorem Rig.tip_covers (r : Rig I D c X Z) (p : ℝˢ) (i : Stop k)
    (len : k < c.M) (vol : (Stage X k).dim ≼ₐ[c.d] 1)
    (U : (Stage X k).Sub) (s : (r.u.pack k).Stable U) (M : Choir I D m) :
    ravg (fun z : c.Time => stock (U ⊓ (r.run k (tremolo M z)).ker) i) -
      rexpect (cool p m i) (stock U) ≤ₐ[c.d]
        r.tip p i M (strum c (left X i ⊓ U).flag) := by
  let P := left X i ⊓ U
  have oak : (r.u.pack k).Oak P.flag := ((r.u.stable_left i).inf s).oak

  have refund :
      ravg (fun z : c.Time => stock (U ⊓ (r.run k (tremolo M z)).ker) i) +
        ravg (fun z : c.Time => fill (r.run k (tremolo M z)) P.flag) = P.dim := by
    focus_sum; intro z; rw [stock,←inf_assoc,fill_marker]
    exact Hom.dim_inf_ker_add_image _ P
  have cost :
      P.dim - rexpect (cool p m i) (stock U) ≤ₐ[c.d]
        rexpect (cool p m i) fun j => (strum c P.flag).moment (band X j i) := by
    focus_sum; intro j
    apply AlmostLE.trans _ (finds c P.flag oak.within vol len i j)
    rw [Sub.moment_flag,Sub.moment_flag, inf_eq_right.mpr (show P ≤ left X i from inf_le_left)]
    exact AlmostLE.of_le (sub_le_sub le_rfl (Sub.dim_mono (inf_le_inf le_rfl inf_le_right)))
  unfold tip
  change _ ≤ₐ[c.d] _ - fill _ (strum c P.flag)
  trop only [refund,cost,r.tremolo_fill M vol oak]

end OAI.NumberTheory.EllipticRank.SAM
