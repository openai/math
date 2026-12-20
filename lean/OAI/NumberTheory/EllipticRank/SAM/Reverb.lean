module
public import OAI.NumberTheory.EllipticRank.SAM.Twist
public import OAI.NumberTheory.EllipticRank.SAM.Ray
public import OAI.NumberTheory.EllipticRank.HX.Tel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open IPred Mask Convolution
variable {I D J : NSA.Obj.{0}} {X Z : C.Obj} {c : Clock G}

/-- Modify a play by phase twist. -/
@[internal]
def reverb (a : Play I D) (w : Ray I) (z : c.Time) : Play I D :=
  ★((a.1,fun y => a.2 y + (z.val:ℤ) * w.2 y))

namespace Rig
variable (r : Rig I D c X Z)

def block (a : Play I D) := r.shift (ifst a) (icomp (isnd a) r.y)

@[legal] theorem legal_block : Legal r.block := by unfold block; legal

theorem block_add (a) {p q t : IPred r.B}
    (e : ∀ b, b ∈ t ↔ b ∈ p ∨ b ∈ q) (d : ∀ b, b ∈ p → b ∈ q → False) :
    r.block a t = r.block a p + r.block a q :=
  r.plus _ _ e d

theorem block_empty (a) : r.block a emptyP = 0 := by
  have h := r.block_add a (p:=emptyP) (q:=emptyP) (t:=emptyP) (by simp) (by simp)
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- Part on controls grouped by reading (used with natural delay). -/
def voice (a : Play I D) (w : r.B ⟶ᵢ J) (i : J) := r.block a (fiber w i)

@[legal] theorem legal_voice : Legal (r.voice (J:=J)) := by unfold voice; legal

@[internal] def pull (w : I ⟶ᵢ J) (s : IPred J) : IPred I := ★(fun i => s (w i))

@[simp] theorem mem_pull {w : I ⟶ᵢ J} {s : IPred J} {i : I} :
    i ∈ pull w s ↔ w i ∈ s := by standardize; rfl

theorem sum_voice [G.Small J] (a : Play I D) (w : r.B ⟶ᵢ J) :
    (∑ₕ i, r.voice a w i) = r.eval a := by
  have h := Hom.sum_of_steps (fun s => r.block a (pull w s)) (r.voice a w)
    (fun s i hi => r.block_add a (p:=fiber w i) (by simp) (by simp; grind))
  rw [show pull w fullP = fullP by standardize; rfl,
      show pull w emptyP = emptyP by standardize; rfl, block_empty,add_zero] at h
  exact h.symm

theorem reverb_eval [G.Small J] (a : Play I D) (w : Ray I) (n : r.B ⟶ᵢ J)
    (d : J → ℕˢ) (eq : ∀ b, d (n b) = isnd w (r.y b)) (z : c.Time) :
    r.eval (reverb a w z) = tuned c r.v d (r.voice a n) z := by
  rw [←r.sum_voice _ n]
  apply Hom.sum_congr; intro i
  rw [voice,voice,block,block,
    show ifst (reverb a w z) = ifst a by standardize; rfl]
  apply r.phase
  intro b h
  rw [←mem_fiber.mp h,eq]
  standardize; rfl

abbrev Height (c : Clock G) := HFin (c.M^2+1)

namespace Laser
variable {r} {P p B : ℝˢ} {h : G.R}
variable (L : r.Laser P p h) {w : Ray I} (pose : Pose c P B w)
include L

theorem page_y (b) : fits P (r.y b) := fits_iff.mpr (L.bound_y b)
theorem page_z (z) : fits P (r.z z) := fits_iff.mpr (L.bound_z z)

include pose
private theorem sees (a : Play I D) (n : r.B ⟶ᵢ Height c)
    (eq : ∀ b, hval (n b) = isnd w (r.y b)) {k : ℝˢ}
    (abs : |k| = unit c)
    {F : X.Flag} {H : Z.Flag}
    (x : r.sx.Paint (fun i => k * r.read w i) F)
    (z : r.sz.Paint (fun i => k * icomp (isnd w) r.z i) H) :
    Sees hval (r.voice a n) F H k (unit c * B) := by
  intro i t
  obtain ⟨p,xp,hp⟩ := x.cut t
  obtain ⟨q,zq,hq⟩ := z.cut (t - k * hval i - unit c * B)
  rw [xp,zq]
  apply r.momentum
  intro α hα β hβ γ fits
  apply (hq γ).mpr
  rw [←mem_fiber.mp hβ,eq, icomp_apply]
  have a := (hp α).mp hα
  rw [read_eq] at a
  have law := pose.law (L.page α) (L.page_y β) (L.page_z γ) fits
  have e := mul_le_mul_of_nonneg_left law (abs_nonneg k)
  rw [←abs_mul,abs] at e
  linarith only [(abs_le.mp e).2,a]

/-- Ray twist pays static fill on return modulo negligible (group by control delay,
use momentum for cut transport and twist). -/
theorem pay (room : Room c B) (vol : X.dim ≼ₐ[c.d] 1)
    {F} (oak : r.u.Oak F) (a : Play I D) :
    fill (r.eval a) (r.spin w F) ≤ₐ[c.d]
      ravg fun z : c.Time => fill (r.eval (reverb a w z)) F := by
  have : G.Small (Height c) := Scale.small_hFin (by xrtrop +cash)
  obtain ⟨n,eq⟩ : ∃ n : r.B ⟶ᵢ Height c, ∀ b, hval (n b) = isnd w (r.y b) := by
    have l (b) := room.cap (pose.right (L.page_y b))
    standardize with l
    exact ⟨fun b => ⟨_,Nat.lt_succ_iff.mpr (l b)⟩, fun _ => rfl⟩
  rw [←r.sum_voice _ n]
  simp only [r.reverb_eval _ _ n hval eq]
  have g : Good c hval (r.voice a n) r.u r.v :=
    ⟨by standardize; exact fun i => Nat.lt_succ_iff.mp i.isLt,
      fun _ => r.lock _ _ _, by legal, by legal⟩
  have bound (i) : (icomp (isnd w) r.z i : ℝˢ) ≤ B * c.M := by
    rw [icomp_apply]; exact pose.right (L.page_z i)
  have pos : 0 < unit c := by xrtrop +cash
  exact g.twist (r.axis w) (r.sz.axis_heat ..) (by rtrop)
    (by rtrop only [room.low]) (by rtrop only [room.mod])
    (L.sees pose a n eq (abs_of_pos pos) (L.warm room pose) (r.sz.warm_paint room bound))
    (L.sees pose a n eq (by rw [abs_neg,abs_of_pos pos]) (L.cold room pose) (r.sz.cold_paint room bound))
    vol oak

theorem spin_oak (room : Room c B) {F} (oak : r.u.Oak F) :
    r.u.Oak (r.spin w F) := by
  refine ⟨(r.axis w).within oak.within,fun a => ((oak.via a).plus ?_).plus ?_⟩
  · intro t
    obtain ⟨p,e,-⟩ := (L.warm room pose).cut t
    rw [e]; exact r.stable_x p a
  · intro t
    obtain ⟨p,e,-⟩ := (L.cold room pose).cut t
    rw [e]; exact r.stable_x p a

end Laser
end Rig
end OAI.NumberTheory.EllipticRank.SAM
