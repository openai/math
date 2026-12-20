module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.World
import OAI.NumberTheory.BSD.RADCOM.C10.Var.Jump
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Base
import OAI.NumberTheory.BSD.RADCOM.HMat.Positive
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic

/-!
# Secant estimate from returns

1. Along a ray the finite jumps are ranks of templates on an extension.
2. Return those templates at each point, giving actual competitors and
   an upper slope bound by ambient degree along the ray.
3. The offer gives a Decay law by competitor pressure.
4. Use the secant argument to pass to limit jumps.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Walk.World
open Filter Topology DualVar Drift OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}
  [Finite D] {G : Sheet} [G.Length]
  {N J : Type} [Fintype N] [Fintype J]
  (w : World s Ω a G)

def submit {i} (o : Offer D (w.r.stage i).Tpl J) : Offer D G.Cut J where
  rate := o.rate
  pen := o.pen.map (w.r.eval i)
  twist := o.twist

/-- Offered ambient pressure plus loss at the base cut. -/
def pay (A : G.Cut) (o : Offer D G.Cut J) :=
  w.vertical.P o.pen o.rate + o.pen.loss A


lemma competitor {U : G.Cut} {o : Offer D G.Cut J} (A : G.Cut) (X : J → G.Cut)
    (hu : w.v.Reg U) (ho : o.pen.Nonneg)
    (hx : ∀ j, X j ≤ U) (hy : ∀ j, X j ≤ A ⊔ o.pen.tgt j)
    {l : ℝ} (hl : 0 < l) :
    l * w.v.deg U ≤ l * w.pay A o - (o.rate - w.c) * (l * len U) +
      ∑ j, o.pen.w j * (l * len U - l * len (X j)) := by
  have h := w.vertical_feasible.pObj_le_P o.pen o.rate hu
  rw [vertical, Deg.pObj_shift, Deg.pObj] at h
  have hh : o.pen.loss U - o.pen.loss A ≤
      ∑ j, o.pen.w j * (len U - len (X j)) := by
    rw [Pens.loss_eq, Pens.loss_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr
      ((gap_triangle U (X j) _).trans (add_le_add ?_ ?_))) (ho j)
    · rw [gap_eq, inf_eq_right.mpr (hx j)]
    · exact (gap_mono_left (hy j) _).trans_eq (gap_sup ..)
  have h' : w.v.deg U ≤ w.pay A o - (o.rate - w.c) * len U +
      ∑ j, o.pen.w j * (len U - len (X j)) := by
    unfold pay vertical
    linarith only [h,hh]
  refine (mul_le_mul_of_nonneg_left h' hl.le).trans_eq ?_
  rw [mul_add, Finset.mul_sum]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ => by ring)

variable [s.Law] [s.FirstVar] [s.PosReturn] [Finite C]
  {i : w.r.Idx}

lemma decay_of_rank {T : Stage s Ω a} (e : (w.r.stage i).Ext T)
    {o : Offer D (w.r.stage i).Tpl J} (ho : o.pen.Nonneg)
    (A : (w.r.stage i).Tpl) (U : T.Tpl) (X : J → T.Tpl)
    (hx : ∀ j, X j ≤ U) (hy : ∀ j, X j ≤ e.lift (A ⊔ o.pen.tgt j))
    {l : ℝ} (hl : 0 < l) {Z : HMat D} (hz : Z.PosDef)
    {f : ℝ → ℝ} {g : J → ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → f t = l * T.ρ (Z + t • w.Y) U)
    (hg : ∀ j t, 0 ≤ t → g j t = l * T.ρ (Z + t • w.Y) (X j)) :
    Decay (l * w.pay (w.r.eval i A) (w.submit o)) (o.rate - w.c) o.pen.w f g := by
  have hd (t : ℝ) (ht : 0 ≤ t) :=
    hz.of_le (le_add_of_nonneg_right (smul_nonneg ht w.hy))
  have hm (t) (ht) := T.mem_dom (hd t ht).nonneg
  have ha {u t : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (h : t ≤ u) (V) :=
    mul_le_mul_of_nonneg_left
      (T.antitoneOn_ρ V (hm _ ht) (hm _ hu)
        (by gcongr; exact w.hy))
      hl.le
  constructor
  · have hc : Continuous (fun t : ℝ => Z + t • w.Y) := by fun_prop
    exact (continuousOn_const.mul
      ((T.locallyLipschitzOn_ρ U).continuousOn.comp hc.continuousOn hm)).congr
      (fun t ht => hf t ht)
  · intro t ht u hu h
    rw [hf _ ht, hf _ hu]
    exact ha ht hu h _
  · intro j t ht u hu h
    rw [hg _ _ ht, hg _ _ hu]
    exact ha ht hu h _
  · intro t ht
    obtain ⟨r, hr, hle, hr₀, hlen, hup⟩ := w.return_at e (hd t ht)
    have hy' (j) : r (X j) ≤ w.r.eval i A ⊔ (w.submit o).pen.tgt j := by
      refine ((hr (hy j)).trans (hle _)).trans_eq ?_
      exact w.law.sup i _ _
    have hh := w.competitor (o := w.submit o) _ _ (hr₀ U) ho (fun j => hr (hx j)) hy' hl
    simp_rw [hlen] at hh
    simp_rw [hf t ht, fun j => hg j t ht]
    refine Upper.mono (((hup U).mul hl).shift ?_) hh
    intro u hu
    rw [hf _ (add_nonneg ht hu), add_smul, add_assoc]

/-- Finite jump along a raw-coordinate line, with width shift r. -/
def onLine
    (p : Pens N (w.r.stage i).Tpl) (l : ℝ) (A : (w.r.stage i).Tpl)
    (q : Space D) (x : QCol D) (r : ℝ) (U : (w.r.stage i).Tpl)
    (t : ℝ) : ℝ :=
  let z := q + t • (w.Y, dir s.a w.Y x)
  (w.r.stage i).jump p l A U z.1 z.2.1 (z.2.2 + r)

variable [Nonempty D] {p : Pens N (w.r.stage i).Tpl} {l : ℝ}
    {A U : (w.r.stage i).Tpl} {o : Offer D (w.r.stage i).Tpl J}

lemma decay (hp : p.Nonneg) (hl : 0 < l) (hle : A ≤ U) (ho : o.pen.Nonneg)
    (q : Space D) (hz : q.1.PosDef) (x : QCol D) (r : ℝ) :
    Decay (l * w.pay (w.r.eval i A) (w.submit o)) (o.rate - w.c) o.pen.w
      (w.onLine p l A q x r U)
      (fun j => w.onLine p l A q x r (A ⊔ (U ⊓ o.pen.tgt j))) := by
  obtain ⟨T, e, V, hm, hv, _, he⟩ := (w.r.stage i).jump_ray hp hl
    ((w.r.stage i).mem_dom hz.nonneg) A q.2.1 (q.2.2 + r) x
  have hh (S) (hS : A ≤ S) (t : ℝ) (ht : 0 ≤ t) :
      w.onLine p l A q x r S t = l * T.ρ (q.1 + t • w.Y) (V S) := by
    rw [← he _ (smul_nonneg ht w.hy) _ hS]
    simp [onLine, dir]
    congr 1
    ring
  refine w.decay_of_rank e ho A (V U) (fun j => V (A ⊔ (U ⊓ o.pen.tgt j))) ?_ ?_
    hl hz (hh U hle) (fun _ => hh _ le_sup_left)
  · exact fun _ => hm (sup_le hle inf_le_left)
  · intro j
    exact (hm (sup_le_sup_left inf_le_right A)).trans (hv _ le_sup_left)


/-- Upper derivative estimate for the limiting jump along a ray. -/
lemma derivative
    (F : w.frame i) (hp : p.Nonneg) (hl : 0 < l) (hle : A ≤ U) (ho : o.pen.Nonneg)
    (q : Space D) (hz : q.1.PosDef) (x : QCol D)
    (hc : ∀ S, A ≤ S → S ≤ U → ContinuousAt (F.jump p l A S) q)
    {d} (hd : HasDerivAt
      (fun t : ℝ => F.jump p l A U
        (centered w.g (raw w.g q + t • (w.Y, dir s.a w.Y x))))
      d 0) :
    d ≤ l * w.pay (w.r.eval i A) (w.submit o) - (o.rate - w.c) * F.jump p l A U q +
      ∑ j, o.pen.w j *
        (F.jump p l A U q - F.jump p l A (A ⊔ (U ⊓ o.pen.tgt j)) q) := by
  let pt (t : ℝ) := raw w.g q + t • (w.Y, dir s.a w.Y x)
  let fin (r : ℝ) :=
    w.onLine ((p.push r F.K).push r F.T) l A (raw w.g q) x r
  have h (S) (t) (ht : 0 ≤ t) :
      Tendsto (fun r => fin r S t) atTop
        (𝓝 (F.jump p l A S (centered w.g (pt t)))) := by
    rw [F.jump_centered]
    have hz' : 0 ≤ (pt t).1 := add_nonneg hz.nonneg (smul_nonneg ht w.hy)
    exact (w.r.stage i).tendsto_jump ((w.r.stage i).mem_dom hz') _ hp _ F.input.le hl.le A S
  have h0 : centered w.g (pt 0) = q := by simp only [pt, zero_smul, add_zero, centered_raw]
  rw [← h0]
  let Cstep (j) := A ⊔ (U ⊓ o.pen.tgt j)
  refine Decay.limit (G := fun r j => fin r (Cstep j))
    (f := fun t => F.jump p l A U (centered w.g (pt t)))
    (g := fun j t => F.jump p l A (Cstep j) (centered w.g (pt t)))
    ?_ ho (h U) (fun j => h (Cstep j)) hd ?_
  · filter_upwards [eventually_ge_atTop 0] with r hr
    exact w.decay ((hp.push hr _).push hr _) hl hle ho (raw w.g q) hz x r
  · have hc' : ContinuousAt (fun t => centered w.g (pt t)) 0 :=
      (lipAt_centered w.g (pt 0)).continuousAt.comp
        (show ContinuousAt pt (0 : ℝ) by unfold pt; fun_prop)
    exact fun j => (hc (Cstep j) le_sup_left (sup_le hle inf_le_left)).comp_of_eq hc' h0

end OAI.NumberTheory.BSD.RADCOM.C10.Walk.World
