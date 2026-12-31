module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Twin.TwinRect
public import OAI.NumberTheory.Langlands.MovesBasic

/-!
# Uniform constancy in line presentations

Adapts MovesBasic via Twin test.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Twin

open ArithmeticGeometry.Langlands
open Digit BLine Study Filter Set

variable {p : ℕ} [Fact p.Prime] [IsAlgClosed (Tilt p (Cp p))]
  {ι : Type*} {l : Filter ι} {x : BLine (Tilt p (Cp p))}
  {aa bb : ι → Tilt p (Cp p)} (h : Twin l x aa bb)
  {V : Set (BLine (Tilt p (Cp p)))}

local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p

include h

local notation "I" => Ioc (-logP p) 0
variable {D : Type} [AddCommGroup D] [Finite D] [PPower p D]

lemma rectShift
    {M : Type} [AddCommGroup M] [Module A M] [PPower p M]
    {f : K → M} (hf : (line K).MRegOn V f)
    (hz : x ∈ V) (q : ℚ) :
    ∀ᶠ i in l, inc p M (f (aa i) - f (bb i)) ∈ qshift q (std p M) := by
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
  exact (h.rectM hz hf n q).mono fun i hy => sub hy

variable {e : ℝ → Tilt p (Cp p) → DA p D ≃ₗ[AinfC p] DA p D}

theorem rectMap (he : IsoOn (line K) V e)
    (hz : x ∈ V) (q r : ℚ) :
    ∀ᶠ i in l, ∀ u ∈ I, ∀ x ∈ qshift q (std p (DA p D)),
      locMap (e u (aa i)).toLinearMap x - locMap (e u (bb i)).toLinearMap x ∈
        qshift r (std p (DA p D)) := by
  have ev : ∀ᶠ i in l, ∀ f ∈ e '' I, ∀ d,
      inc p (DA p D) ((f (aa i)) (DA.ι p d) - (f (bb i)) (DA.ι p d)) ∈
        qshift (r-q) (std p (DA p D)) := by
    rw [he.step.finite_image.eventually_all]
    rintro _ ⟨u,hu,rfl⟩
    exact eventually_all.mpr fun d => h.rectShift (he.reg u hu _) hz _
  filter_upwards [ev] with i hy u hu
  specialize hy (e u) ⟨u,hu,rfl⟩
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  rw [map_qmul, map_qmul, locMap_inc, locMap_inc, ← map_sub, ← map_sub]
  rw [show qshift r (std p (DA p D)) = qshift q (qshift (r-q) (std p (DA p D))) by
    rw [← qshift_add, add_sub_cancel], qmul_mem_qshift]
  change inc p _ (e u (aa i) x - e u (bb i) x) ∈ _
  induction x using DA.induction_on with
  | smul a d =>
    rw [map_smul, map_smul, ← smul_sub, map_smul]
    exact Submodule.smul_mem _ a (hy _)
  | add x x' ih ih' =>
    rw [map_add, map_add, add_sub_add_comm, map_add]
    exact add_mem ih ih'

theorem rectTwist (he : IsoOn (line K) V e)
    (hz : x ∈ V) {X : DShell p D} (hX : IsShell X) :
    ∀ᶠ i in l, EqOn (twist (fun u => e u (aa i)) X) (twist (fun u => e u (bb i)) X) I := by
  obtain ⟨a,b,hb⟩ := bounded_iff_bDepth.mp hX.bounded
  obtain ⟨q,hq⟩ := exists_depth_lt p a
  obtain ⟨r,hr⟩ := exists_lt_depth p b
  filter_upwards [h.rectMap he hz q r] with i hy u hu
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
  · exact iff_of_false (fun hm => hx (hsub (aa i) hm)) (fun hm => hx (hsub (bb i) hm))

omit h in
public theorem uniform {U : K → DShell p D} (hU : PresentedOn (line K) V U)
    (hc : IsCompact V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b, pt a ∈ V → pt b ∈ V → dist a b < ε → EqOn (U a) (U b) I := by
  apply uniform_pair hc
  intro a b ha hb l x hx h
  obtain ⟨_,_,hU⟩ := hU
  cases hU with
  | fst X e hX _ he eq =>
    filter_upwards [h.rectTwist he hx hX] with i hi u hu
    rw [eq _ (ha i) hu, eq _ (hb i) hu, left, left, Digit.restrict, Digit.restrict, hi hu]
  | snd X e hX _ he eq =>
    filter_upwards [h.rectTwist he hx hX] with i hi u hu
    rw [eq _ (ha i) hu, eq _ (hb i) hu, right, right, project, project, hi hu]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Twin
