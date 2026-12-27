module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Latch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Tip.Mark
import Mathlib.Analysis.Convex.Contractible

/-!
# Root tips and filling disk
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open BSD.Common.TruncPath Path.Homotopic.Quotient
open scoped unitInterval

def Latch.incl (B : Latch) : C(B.U, B.plus.U) :=
  ⟨Set.inclusion B.subset, continuous_inclusion _⟩

namespace Tip
variable {B : Latch} (t : Tip B.U) (e : ℕ+)

lemma im_mul {z : ℂ} :
    t.floor < ((e:ℕ) * z).im ↔ t.floor / (e:ℕ) < z.im := by
  have he : (0:ℝ) < (e:ℕ) := Nat.cast_pos.mpr e.2
  simp [div_lt_iff₀' he]

def root : Tip (B.root e).U where
  floor := t.floor / (e:ℕ)
  hb := t.hb / (e:ℕ)
  lt := (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr e.2)).mpr t.lt
  mem h := by
    rw [B.root_mem, ← qexp_nat_mul]
    exact t.mem ((t.im_mul e).mpr h)

lemma root_floor : (t.root e).floor = t.floor / (e:ℕ) := rfl
lemma root_hb : (t.root e).hb = t.hb / (e:ℕ) := rfl

lemma root_zbase : (e:ℕ) * (t.root e).zbase = t.zbase := by
  rw [zbase, zbase, root_hb, Complex.ofReal_div, Complex.ofReal_natCast,
    ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr e.ne_zero)]

lemma root_base : B.powPoint e (t.root e).base = t.base := by
  apply Subtype.ext
  change qexp (t.root e).zbase ^ (e:ℕ) = qexp t.zbase
  rw [← qexp_nat_mul, root_zbase]

lemma root_atPoint :
    ((B.root e).minus.atPoint (t.root e).base).comp (B.power e)
      = B.minus.atPoint t.base := by
  rw [B.atPoint_power, root_base]

lemma root_turns :
    (((t.root e).turns 1).map (B.powPoint e).continuous).cast
      (t.root_base e).symm (t.root_base e).symm = t.turns (e:ℕ) := by
  refine Path.ext (funext fun s => Subtype.ext ?_)
  change ((t.root e).turns 1 s : ℂ) ^ (e:ℕ) = _
  rw [turns_apply, turns_apply, ← qexp_nat_mul, mul_add, root_zbase]
  push_cast
  ring_nf

lemma root_turn :
    ((Loop.arc (t.root e).turn).map (B.powPoint e)).cast
     (t.root_base e).symm (t.root_base e).symm = Loop.arc (t.turn ^ (e:ℕ)) := by
  have h := t.turns_arc (e:ℕ)
  rw [zpow_natCast, ← t.root_turns] at h
  exact h

def rootLift (u : Univ (t.root e).base) : Univ t.base :=
  ⟨B.powPoint e u.proj, (u.q.map (B.powPoint e)).cast (t.root_base e).symm rfl⟩

lemma root_mark {z : ℂ} (hz : (t.root e).floor < z.im) :
    t.mark ((e:ℕ)*z) = t.rootLift e ((t.root e).mark z) := by
  obtain ⟨p,x,w,hp,hw⟩ := (t.root e).exists_path hz
  rw [(t.root e).mark_path p hp w hw]
  let f : ℂ → ℂ := fun a => (e:ℕ)*a
  have cf : Continuous f := by unfold f; fun_prop
  refine t.mark_path ((p.map cf).cast (t.root_zbase e).symm rfl)
    (fun s => (t.im_mul e).mpr (hp s))
    ((w.map (B.powPoint e).continuous).cast (t.root_base e).symm rfl) ?_
  intro s
  change (w s : ℂ) ^ _ = qexp ((e:ℕ)*p s)
  rw [hw, qexp_nat_mul]

lemma root_radius : (t.root e).radius ^ (e:ℕ) = t.radius := by
  rw [radius, root_floor, ← Real.exp_nat_mul, mul_neg, mul_left_comm,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr e.ne_zero)]; rfl

def disk : Set B.plus.U := {x | ‖(x:ℂ)‖ < t.radius}

lemma disk_mem {x : ℂ} (h : ‖x‖ < t.radius) : x ∈ B.plus.U :=
  if h0 : x = 0 then h0 ▸ B.zero_mem else B.subset (t.of_lt_radius h h0)

lemma incl_base_mem : B.incl t.base ∈ t.disk := t.base_lt_radius

lemma root_disk_mem {x} (hx : x ∈ (t.root e).disk) : B.powPointA e x ∈ t.disk := by
  change ‖(x : ℂ) ^ _‖ < _
  rw [norm_pow, ← t.root_radius e]
  exact pow_lt_pow_left₀ hx (norm_nonneg _) e.ne_zero

lemma disk_paths {x y : B.plus.U} (p q : Path x y)
    (hp : ∀ s, p s ∈ t.disk) (hq : ∀ s, q s ∈ t.disk) :
    Path.Homotopic.Quotient.mk p = .mk q := by
  let D := Metric.ball (0:ℂ) t.radius
  have sub : D ⊆ B.plus.U := fun _ h => t.disk_mem (mem_ball_zero_iff.mp h)
  have hx : (x:ℂ) ∈ D := mem_ball_zero_iff.mpr (show x ∈ t.disk by simpa using hp 0)
  have hy : (y:ℂ) ∈ D := mem_ball_zero_iff.mpr (show y ∈ t.disk by simpa using hp 1)
  let lift (p : Path x y) (hp : ∀ s, p s ∈ t.disk) :
      Arc (⟨x,hx⟩ : D) ⟨y,hy⟩ := .mk {
        toFun := fun s => ⟨p s, mem_ball_zero_iff.mpr (hp s)⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (congrArg (Subtype.val (p := (· ∈ B.plus.U))) p.source)
        target' := Subtype.ext (congrArg (Subtype.val (p := (· ∈ B.plus.U))) p.target) }
  let : ContractibleSpace D := (convex_ball ..).contractibleSpace ⟨_,hx⟩
  exact congrArg (fun a => map a ⟨Set.inclusion sub, continuous_inclusion sub⟩)
    (Subsingleton.elim (lift p hp) (lift q hq))

lemma scale_mem {x : B.plus.U} (hx : x ∈ t.disk) (s : I) :
    ‖(s:ℝ)*(x:ℂ)‖ < t.radius := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.2.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) s.2.2) hx

def radial {x : B.plus.U} (hx : x ∈ t.disk) : Path B.zero x where
  toFun s := ⟨_, t.disk_mem (t.scale_mem hx s)⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp
  target' := by ext; simp

lemma radial_mem {x : B.plus.U} (hx : x ∈ t.disk) (s : I) : t.radial hx s ∈ t.disk :=
  t.scale_mem hx s

def ray : Path B.zero (B.incl t.base) := t.radial t.incl_base_mem

lemma ray_apply (s : I) : (t.ray s : ℂ) = (s:ℝ)*(t.base:ℂ) := rfl
lemma ray_mem (s : I) : t.ray s ∈ t.disk := t.radial_mem _ s

lemma root_ray :
    ((Path.Homotopic.Quotient.mk (t.root e).ray).map (B.powPointA e)).cast
      (B.powPointA_zero e).symm (congrArg B.incl (t.root_base e).symm) = .mk t.ray :=
  t.disk_paths ((((t.root e).ray).map (B.powPointA e).continuous).cast
      (B.powPointA_zero e).symm (congrArg B.incl (t.root_base e).symm)) _
    (fun s => t.root_disk_mem e ((t.root e).ray_mem s)) t.ray_mem

lemma turn_fill : (Loop.arc t.turn).map B.incl = .refl (B.incl t.base) := by
  apply t.disk_paths ((t.turns 1).map B.incl.continuous) (.refl _) _ (fun _ => t.incl_base_mem)
  intro s
  change ‖(t.turns 1 s : ℂ)‖ < _
  rw [turns_apply, lt_radius]
  simpa using t.zbase_lt

lemma incl_mark_mem {z : ℂ} (hz : t.floor < z.im) : B.incl (t.mark z).proj ∈ t.disk := by
  change ‖((t.mark z).proj : ℂ)‖ < _
  rwa [t.proj_mark hz, lt_radius]

lemma mark_fill {z : ℂ} (hz : t.floor < z.im) :
    (Path.Homotopic.Quotient.mk t.ray).trans ((t.mark z).q.map B.incl) =
      .mk (t.radial (t.incl_mark_mem hz)) := by
  obtain ⟨p,x,w,hp,hw⟩ := t.exists_path hz
  have hd (s) : B.incl (w s) ∈ t.disk := by
    change ‖(w s : ℂ)‖ < _
    rw [hw, lt_radius]
    exact hp s
  generalize_proofs hm
  revert hm
  rw [t.mark_path p hp w hw]
  intro
  refine t.disk_paths (t.ray.trans (w.map B.incl.continuous)) _ ?_ (t.radial_mem _)
  intro s; rw [Path.trans_apply]
  split
  · exact t.ray_mem _
  · exact hd _

end Tip
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
