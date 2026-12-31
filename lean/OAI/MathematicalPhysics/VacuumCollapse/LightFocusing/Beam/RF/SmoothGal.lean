module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.EnergySmoothGalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.Rough.Screen

/-!
# Classical high regularity of a Galerkin limit

Reuse the energy mechanism at growth rate 1. We work at sharp budget,
for one fixed family member (but a varying Galerkin cutoff and trajectory).
Thus e.g. the large a priori Sobolev bound in `FullGal` is just a constant
here. In particular, instead of obtaining slot sup estimates by dyadic
summation from profile bounds, just use Sobolev.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.SmoothGal

set_option autoImplicit false

noncomputable section

section
open scoped SmoothBranching.FilterAll

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf Set
open SmoothBranching.Stat.Rf.Energy SmoothBranching.Stat.Rf.Energy.Moser SmoothBranching.Stat.Rf.Energy.Rough
open scoped SmoothBranching.FastInstances

variable {I : Type} [Fintype I] {X : Indices}

omit [Fintype I] in
lemma band {u : Hy (FSeq 3 I)} (h : OBall sharp (vsob 20) u 1)
    {q : Hy ℝ} (hq : Ev (1 ≤ q)) (j : ℕ) :
    OBall sharp (vsob (20+j)) (lpLow q u) (q ^ j) := by
  induction j with
  | zero =>
    simpa only [Nat.cast_zero, add_zero, pow_zero, one_mul] using
      (RBd.of_ball (.of_forall (lpLow_bd q _))).ap h
  | succ j ih =>
    simp only [Nat.cast_succ, ← add_assoc, pow_succ']
    have w := RBd.of_ball (b := sharp) (hq.mono fun g =>
      fball_raises (I := I) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (zero_le_one.trans g)) (20+j))
    exact ((w.ap ih).congr (hq.mono fun g => (supported_lpLow g _).proj)).trans
      (.mul (.mul_left (.const _) .rfl) .rfl)

lemma propagate [QTAPI] (P : Paint) [P.Law] {s : Sys I X} (g : Core P s)
    (pert : ∀ t b z, z.2 ≠ 0 → Perturbed s t b z)
    {w : FSeq 3 I} (hw : ∀ m, Fits (vsob m) w) {N : ℝ}
    {K : Hy ℝ} (hk : Ev (1 ≤ K)) {u : Hy (ℝ → FSeq 3 I)}
    (h : Ev (FullGal s N K w u)) {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) (n : ℕ) :
    OBall sharp (vsob n) (u t) 1 := by
  let v : Hy (ℝ → FSeq 3 I) := fun t => s.gal K t (u t)
  have supp : Ev (∀ t ∈ Icc 0 1,
      Supported (fball (3*K)) (u t) ∧ Supported (fball (3*K)) (v t)) :=
    filter_all _i => fun _ b => ⟨(¡h).supp b, by
      unfold v; rw [Sys.gal]; exact supported_lpLow ¡hk _⟩
  have hold {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) :
      OBall sharp (vsob 20) (u t) 1 :=
    ⟨_, filter_all _i => (¡h).pos ¡ht, .const _⟩
  have vel {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) :
      OBall sharp (vsob 20) (v t) 1 :=
    ⟨_, filter_all _i => (¡h).vel ¡ht, .const _⟩

  have line : Line P 1 1 1 u :=
    { clock := .of_forall ⟨zero_le_one, le_rfl⟩
      fin ht := filter_all _i => ((¡h).supp ¡ht).finSupp (finite_fball _)
      low ht op x := by simpa only [div_one] using eye_ink op (hold ht) (by norm_num) x
      mid ht op := eye_ink op (hold ht) (by norm_num)
      high ht op x := by simpa only [mul_one] using eye_ink op (hold ht) (by norm_num) x
      lip := by
        intro _ _ _ _ A p q op x
        refine trace_path (.of_forall (by intro; exact convex_Icc _ _))
          (D := fun t => vsynth (A (v t)) x)
          (M := fun t => vsynth (A (u t)) x) ?_
          (fun t ht => eye_ink op (vel ht) (by norm_num) x) p q
        exact filter_all _i => read_fin (finite_fball _) (¡h).deriv
          (fun _ => (¡h).supp) (fun _ b => ((¡supp) _ b).2) (eye x ∘ₗ A) }
  have one : Ev ((1 : ℝ) ≤ 1) := .of_forall le_rfl
  have c := (line.cap hk).read g ⟨one, one, .rfl⟩
  obtain ⟨_, m⟩ := meter hk g c (fun _ _ => .of_forall (fun _ => pert _ _ _))
    (S := fball (3*K)) (.of_forall (finite_fball _))

  have init (j : ℕ) : OBall sharp (vsob j) (u 0) (1 ^ j) := by
    rw [one_pow]
    obtain ⟨r, hr⟩ := hw j
    refine ⟨1*r, h.mono (fun a => ?_), .const _⟩
    change Ball (vsob j) (u 0) (1*r)
    rw [a.init]
    exact (lpLow_bd _ _).ap hr
  suffices OBall sharp (vsob n) (u t) (1 ^ n) from by simpa only [one_pow] using this
  refine (TopMeter.propagate ⟨m, one, ?_, ?_⟩ accepts_one one
    (h.mono (fun a => a.deriv)) supp init ht n).1
  · intro t b; exact model_order hk g c b
  · intro t A b ha i n paid
    let l : Loom := ⟨n, 1, A, 1, one, ha, one, .rfl⟩
    have warp : Warp P l (u t) :=
      { supp := ⟨K, hk, filter_all _i => (¡h).supp ¡b⟩
        zero op := line.mid b op
        approx := by
          intro J _ j _ op q hq x
          simpa only [l, mul_one, one_mul] using
            eye_ink op (band (hold b) hq j) (by linarith only) x
        paid := paid }
    exact warp.remainder g hk (List.length_replicate ..) t

public theorem make : SmoothGalAPI where
  all := by
    intro _ I _ X P _ s g pert N hN w hw v hv m
    obtain ⟨n, hn⟩ := exists_nat_gt m
    obtain ⟨C, _, _, cost⟩ := sharp.uniform
      (fun p : ℝ × (ℝ → FSeq 3 I) × ℝ =>
        1 ≤ p.1 ∧ FullGal s N p.1 w p.2.1 ∧ p.2.2 ∈ Icc 0 1)
      (fun p => wnorm (vsob n) (p.2.1 p.2.2)) (fun _ => 1)
      (fun _ a => (propagate P g pert hw (a.mono fun e => e.1)
        (a.mono fun e => e.2.1) (a.mono fun e => e.2.2) n).norm)
    obtain ⟨_, bound⟩ := cost.exists
    refine ⟨C, fun _ ht => hv _ ht _ _ (fun K hK u h => ?_)⟩
    have le := bound (K, u, _) ⟨(one_le_pow₀ hN).trans hK, h, ht⟩
    rw [abs_one, mul_one] at le
    have fin := (h.supp ht).finSupp (finite_fball _)
    exact ((fin.fits _).self.mono ((le_abs_self _).trans le)).wmono (vsob_mono hn.le)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.RF.SmoothGal.make

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.SmoothGal
