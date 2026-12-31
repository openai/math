module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.ToneRect
public import OAI.NumberTheory.Langlands.MovesBasic

/-!
# Uniformity through twists

Adaptation of the local calculation at the end of `MovesBasic`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open ArithmeticGeometry.Langlands

open BLine Study Filter Set Topology
open Digit

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}


variable {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
variable {U : Tilt p (Cp p) → DShell p D}
local notation "I" => Ioc (-logP p) 0

theorem EvenTone.shift
    {M : Type} [AddCommGroup M] [Module A M] [PPower p M]
    {f : K → M} (hf : S.MRegOn V f) (h : EvenTone S V)
    (q : ℚ) :
    ∀ᶠ y in glint V, inc p M (f y.1 - f y.2) ∈ qshift q (std p M) := by
  by_cases hq : q ≤ 0
  · exact Eventually.of_forall fun _ =>
      qshift_anti hq (by rw [qshift_zero]; exact ⟨_,rfl⟩)
  obtain ⟨n,hn⟩ := PPower.exists_kill (p:=p) (D:=M)
  have sub : boxRect p n q • (⊤ : Submodule A M) ≤ (qshift q (std p M)).comap (inc p M) := by
    refine Submodule.smul_le.mpr ?_
    intro r hr x _
    obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hr
    rw [add_smul, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hn, smul_zero, zero_add,
      mul_smul, Submodule.mem_comap, map_smul, map_smul, ← qmul_of_nonneg (not_le.mp hq).le]
    exact Submodule.smul_mem _ b (qmul_mem_qshift.mpr ⟨_,rfl⟩)
  exact (h.rect_m hf n q).mono fun y hy => sub hy

variable {e : ℝ → Tilt p (Cp p) → DA p D ≃ₗ[AinfC p] DA p D}

theorem EvenTone.locmap (he : IsoOn S V e) (h : EvenTone S V)
    (q r : ℚ) :
    ∀ᶠ y in glint V, ∀ u ∈ I, ∀ x ∈ qshift q (std p (DA p D)),
      locMap (e u y.1).toLinearMap x - locMap (e u y.2).toLinearMap x ∈
        qshift r (std p (DA p D)) := by
  have ev : ∀ᶠ y in glint V, ∀ f ∈ e '' I, ∀ d,
      inc p (DA p D) ((f y.1) (DA.ι p d) - (f y.2) (DA.ι p d)) ∈
        qshift (r-q) (std p (DA p D)) := by
    rw [he.step.finite_image.eventually_all]
    rintro _ ⟨u,hu,rfl⟩
    exact eventually_all.mpr fun d => h.shift (he.reg u hu _) _
  filter_upwards [ev] with y hy u hu
  specialize hy (e u) ⟨u,hu,rfl⟩
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  rw [map_qmul, map_qmul, locMap_inc, locMap_inc, ← map_sub, ← map_sub]
  rw [show qshift r (std p (DA p D)) = qshift q (qshift (r-q) (std p (DA p D))) by
    rw [← qshift_add, add_sub_cancel], qmul_mem_qshift]
  change inc p _ (e u y.1 x - e u y.2 x) ∈ _
  induction x using DA.induction_on with
  | smul a d =>
    rw [map_smul, map_smul, ← smul_sub, map_smul]
    exact Submodule.smul_mem _ a (hy _)
  | add x x' ih ih' =>
    rw [map_add, map_add, add_sub_add_comm, map_add]
    exact add_mem ih ih'

theorem EvenTone.twist_eq (he : IsoOn S V e) (h : EvenTone S V)
    {X : DShell p D} (hX : IsShell X) :
    ∀ᶠ y in glint V, EqOn (twist (fun u => e u y.1) X) (twist (fun u => e u y.2) X) I := by
  obtain ⟨a,b,hb⟩ := bounded_iff_bDepth.mp hX.bounded
  obtain ⟨q,hq⟩ := exists_depth_lt p a
  obtain ⟨r,hr⟩ := exists_lt_depth p b
  filter_upwards [h.locmap he q r] with y hy u hu
  have hw := (hb hu).mono hq.le hr.le
  have hsub (w) : twist (fun u => e u w) X u ≤ qshift q (std p (DA p D)) :=
    (between_q.mp (hw.comap (comap_std_equiv (e u w)))).2
  ext x
  by_cases hx : x ∈ qshift q (std p (DA p D))
  · have hd := (between_q.mp hw).1 (hy u hu x hx)
    simp only [twist, Submodule.mem_comap]
    constructor
    · intro hm; simpa using sub_mem hm hd
    · intro hm; simpa using add_mem hd hm
  · exact iff_of_false (fun hm => hx (hsub y.1 hm)) (fun hm => hx (hsub y.2 hm))

theorem EvenTone.eqOn (hU : PresentedOn S V U)
    (h : EvenTone S V) :
    ∀ᶠ y in glint V, EqOn (U y.1) (U y.2) I := by
  obtain ⟨_,_,hU⟩ := hU
  cases hU with
  | fst X e hX hb he eq =>
    filter_upwards [glint_mem V, h.twist_eq he hX] with y hy htw u hu
    rw [eq _ hy.1 hu, eq _ hy.2 hu, left, left, Digit.restrict, Digit.restrict, htw hu]
  | snd X e hX hb he eq =>
    filter_upwards [glint_mem V, h.twist_eq he hX] with y hy htw u hu
    rw [eq _ hy.1 hu, eq _ hy.2 hu, right, right, project, project, htw hu]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues
