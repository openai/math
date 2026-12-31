module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecSession
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Basic

/-!
# Computing finite Weyl columns

A basis coefficient table of precision-standard depth can play the role of a
finite-dimensional vector in execution proofs. We test it one coordinate at a time.
Unlike an implicit specification, this test can expose the entries directly to payload
construction.

Alongside we give some budget helpers that allow uniform use of this same coordinate
access in asymptotic arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace CPU.Low
open scoped FilterAll Ultra.Grow

open Weyl Ultra Feas
open scoped Matrix.Norms.Elementwise

variable {m n : Type} [Fintype m] [Fintype n]

/-- Computability at precision of all coefficients of a word of precision-standard depth. -/
def CompW (P : Plan) (W : Work) (X : Var (WOp m n)) : Prop :=
  (∀ [Point], Active W → Std P.k X.depth) ∧
    ∀ r : Hy Mono, Std P.k r → Comp P W (X.coeff r)

variable {P : Plan} {V W : Work} {X Y : Var (WOp m n)}

namespace CompW

lemma mono (h : CompW P W X) (e : V ⊒[P] W) : CompW P V X :=
  ⟨fun a => h.1 (a.up e), fun r hr => (h.2 r hr).mono e⟩

lemma zero : CompW P W (0 : Var (WOp m n)) :=
  ⟨fun _ => .const _, fun _ _ => .zero⟩

lemma depth (h : CompW P W X) [Point] (a : Active W) : Std P.k X.depth :=
  h.1 a

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Std.of_mono_depth {k : ℕ} {d : Hy ℕ} {r : Hy Mono}
    (hd : Std k d) (h : Ev (r.depth ≤ d)) : Std k r :=
  .of_mem_finite (hd.map (fun i => {r : Mono | r.depth ≤ i}))
    (.of_forall (Mono.finite_box _)) h

lemma coeff (h : CompW P W X) (r : Hy Mono) : Comp P W (X.coeff r) := by
  by_cases hr : Std P.k r
  · exact h.2 r hr
  refine Comp.zero.congr (.of fun a => ?_)
  have hh : Ev (¬ r.depth ≤ X.depth) :=
    ev_not.mpr (fun g => hr ((h.depth a).of_mono_depth g))
  exact filter_all _ => Eq.symm ((WOp.depth_le.mp le_rfl).eq_zero ¡hh)

lemma box (h : CompW P W X) : ∃ d : Hy ℕ, Std P.k d ∧ Here W (X.depth ≤ d) := by
  let p : Hy (ℕ → ℕ → Prop) := fun d n =>
    letI : Query inferInstance := ⟨n⟩
    W.active → X.depth ≤ d
  obtain ⟨d,hd,e⟩ := std_uniformize (k := P.k) p
    (.of_forall (fun _ _ _ hd hn a => (hn a).trans hd)) (by
      intro n
      let : Point := ⟨n⟩
      by_cases a : Active W
      · exact ⟨X.depth,h.depth a,.of_forall fun _ => le_rfl⟩
      exact ⟨0,.const _,ev_imp.mpr (a.elim)⟩)
  exact ⟨d,hd,filter_all _ => (¡e) row⟩

lemma intro {d : Hy ℕ} (hd : Std P.k d) (hx : Here W (X.depth ≤ d))
    (h : ∀ r : Hy Mono, Ev (r.depth ≤ d) → Comp P W (X.coeff r)) : CompW P W X := by
  refine ⟨fun a => hd.of_le (hx.ev a),fun r _ => ?_⟩
  by_cases hr : Ev (r.depth ≤ d)
  · exact h r hr
  have := ev_not.mpr hr
  exact Comp.zero.congr (here_all Eq.symm <| (WOp.depth_le.mp ¿hx).eq_zero ¡this)

lemma congr (h : CompW P W X) (e : Here W (X = Y)) : CompW P W Y :=
  ⟨fun a => (h.depth a).of_le (filter_all _ => by rw [¡(e.ev a)]),
    fun r _ => (h.coeff r).congr (here_all congrArg (·.coeff r) ¿e)⟩

lemma close (h : CompW P W X)
    (d : ∀ [Point], Active W → Std P.k Y.depth)
    (e : ∀ [Point], Active W → ‖Y-X‖ ≺[P.poly] 1) : CompW P W Y := by
  refine ⟨d,fun r _ => (h.coeff r).close fun a => ?_⟩
  have he : Ev (‖Y.coeff r - X.coeff r‖ ≤ ‖Y-X‖) :=
    .of_forall ((Y-X).norm_coeff_le r)
  ugrow [e a, he]

lemma branch {p : Var Prop} (h : Feas.Flag P W p)
    (t : CompW P (cut W p) X) (e : CompW P (cut W (¬p)) X) : CompW P W X := by
  refine ⟨fun a => ?_,fun r _ => .branch h (t.coeff r) (e.coeff r)⟩
  by_cases b : Ev p
  · exact t.depth (filter_all _ => ⟨¡a,¡b⟩)
  · exact e.depth (filter_all _ => ⟨¡a,¡(ev_not.mpr b)⟩)

lemma ite {p : Var Prop} [∀ [i : UIdx] [Query i], Decidable p]
    (h : Feas.Flag P W p) (x : CompW P W X) (y : CompW P W Y) :
    CompW P W (if p then X else Y) :=
  branch h
    ((x.mono (.cut _)).congr (here_all (ite_eq_left ¿(here_cut _)).symm))
    ((y.mono (.cut _)).congr (here_all (ite_eq_right ¿(here_cut _)).symm))

lemma single {A : Var (Matrix m n ℝ)} {r : Hy Mono}
    (hr : Std P.k r) (h : Comp P W A) : CompW P W (WOp.single r A) := by
  refine ⟨fun _ => (hr.map Mono.depth).of_le (.of_forall (WOp.depth_single _ _)),fun s _ => ?_⟩
  by_cases g : Ev (r=s)
  · exact h.congr (here_all Eq.symm <| (WOp.coeff_single ..).trans (ite_eq_left ¡g))
  · exact Comp.zero.congr (here_all Eq.symm <| (WOp.coeff_single ..).trans (ite_eq_right ¡(ev_not.mpr g)))

lemma cut (h : CompW P W X) (p : Hy (Mono → Prop)) : CompW P W (WOp.cut p X) := by
  classical
  refine ⟨fun a => (h.depth a).of_le (.of_forall (WOp.depth_cut _ _)),fun s _ => ?_⟩
  by_cases g : Ev (p s)
  · exact (h.coeff s).congr (here_all Eq.symm <| (WOp.coeff_cut ..).trans (ite_eq_left ¡g))
  · exact Comp.zero.congr (here_all Eq.symm <| (WOp.coeff_cut ..).trans (ite_eq_right ¡(ev_not.mpr g)))

end CompW

/-! ### Estimates via coefficients -/

private lemma norm_coeff_max (x : WOp m n) :
    ∃ r : Mono, r.depth ≤ x.depth ∧ ‖x‖ = ‖x.coeff r‖ := by
  obtain ⟨r, hr, h⟩ := Finset.exists_max_image (Mono.box x.depth) (fun s => ‖x.coeff s‖)
    ⟨0,by simp⟩
  refine ⟨r,Mono.mem_box.mp hr,le_antisymm (WOp.norm_le.mpr fun s => ?_) (x.norm_coeff_le r)⟩
  by_cases hs : s.depth ≤ x.depth
  · exact h s (Mono.mem_box.mpr hs)
  · rw [(WOp.depth_le.mp le_rfl).eq_zero hs]
    simp

variable {x y : Hy (WOp m n)} {k : ℕ} {b : Budget} {c : Hy ℝ}

lemma word_coeff_max (x : Hy (WOp m n)) :
    ∃ r : Hy Mono, Ev (r.depth ≤ x.depth) ∧ Ev (‖x‖ = ‖x.coeff r‖) := by
  obtain ⟨r,h⟩ := ev_exists.mp (.of_forall (norm_coeff_max x))
  exact ⟨r,ev_and.mp h⟩

lemma word_bound (hx : Std k x.depth) :
    ‖x‖ ≲[b] c ↔ ∀ r : Hy Mono, Std k r → ‖x.coeff r‖ ≲[b] c := by
  constructor
  · intro h r _
    have e : Ev (‖x.coeff r‖ ≤ ‖x‖) := .of_forall (x.norm_coeff_le r)
    ugrow [h,e]
  · intro h
    obtain ⟨r,hr,e⟩ := word_coeff_max x
    ugrow [e,h r (hx.of_mono_depth hr)]

lemma word_strict (hx : Std k x.depth) :
    ‖x‖ ≺[b] c ↔ ∀ r : Hy Mono, Std k r → ‖x.coeff r‖ ≺[b] c := by
  constructor
  · intro h r _
    have e : Ev (‖x.coeff r‖ ≤ ‖x‖) := .of_forall (x.norm_coeff_le r)
    ugrow [h,e]
  · intro h
    obtain ⟨r,hr,e⟩ := word_coeff_max x
    ugrow [e,h r (hx.of_mono_depth hr)]

lemma CompW.bound_norm (h : CompW P W X) [Point] (a : Active W) : ‖X‖ ≲[P.poly] 1 :=
  (word_bound (h.depth a)).mpr fun r _ => (h.coeff r).bound_norm a

private lemma compact_word (d : ℕ) (C : ℝ) :
    IsCompact {w : WOp m n | w.depth ≤ d ∧ ‖w‖ ≤ C} := by
  have h := (isCompact_closedBall (0 : WOp.box m n d) C).image continuous_subtype_val
  let s := Metric.closedBall (0 : WOp.box m n d) C
  suffices (Subtype.val '' s) = {w : WOp m n | w.depth ≤ d ∧ ‖w‖ ≤ C} from this ▸ h
  ext w
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨WOp.mem_box.mp a.property,by simpa [s] using ha⟩
  · rintro ⟨hw,hn⟩
    exact ⟨⟨w,WOp.mem_box.mpr hw⟩, by simpa [s],rfl⟩

lemma word_shadow (hx : Std k x.depth) (h : ‖x‖ ≲[Budget.level k] 1) :
    ∃ y : Hy (WOp m n), Std k y ∧ Ev (y.depth ≤ x.depth) ∧ ‖x - y‖ ≺[Budget.level k] 1 := by
  rw [Budget.bound_one, Budget.ok_level_iff] at h
  obtain ⟨C,hC,hxC⟩ := h
  obtain ⟨y,hy,hd,hn⟩ := nearAt_of_isCompact (x := x)
    (hx.map₂ hC (fun d c => {w : WOp m n | w.depth ≤ d ∧ ‖w‖ ≤ c}))
    (.of_forall fun [_i : UIdx] => compact_word _ _)
    (filter_all _ => ⟨le_rfl,le_trans (le_abs_self _) ¡hxC⟩)
  exact ⟨y,hy,filter_all _ => (¡hd).1,
    by simpa only [dist_eq_norm] using ((nearAt_nhds_iff hy).mp hn)⟩

/-! ### Summing on small sets -/

section
variable {α E : Type*} [SeminormedAddCommGroup E] {s : Hy (Finset α)} {f : Hy (α → E)}

private lemma sum_witness (s : Hy (Finset α)) (f : Hy (α → E)) :
    Ev (∑ i ∈ s, f i = 0) ∨
      ∃ i : Hy α, Ev (i ∈ s) ∧ Ev (‖∑ j ∈ s, f j‖ ≤ s.card * ‖f i‖) := by
  suffices Ev ((∑ i ∈ s, f i = 0) ∨ ∃ i ∈ s, ‖∑ j ∈ s, f j‖ ≤ s.card * ‖f i‖) by
    simpa only [ev_or, ev_exists, ev_and] using this
  apply Ev.of_forall
  intro
  rcases s.eq_empty_or_nonempty with h|h
  · left; simp [h]
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image s (fun j => ‖f j‖) h
  right
  exact ⟨i,hi,(norm_sum_le ..).trans ((Finset.sum_le_sum hm).trans (by simp))⟩

lemma bound_norm_sum (hs : Nat.cast s.card ≲[b] 1)
    (h : ∀ i : Hy α, Ev (i ∈ s) → ‖f i‖ ≲[b] c) :
    ‖∑ i ∈ s, f i‖ ≲[b] c := by
  rcases sum_witness s f with h0 | ⟨i,hi,hx⟩
  · have e : Ev (‖∑ i ∈ s, f i‖ = 0) := filter_all _ => by rw [¡h0, norm_zero]
    ugrow [e]
  · ugrow [hx,hs,h i hi]

lemma strict_norm_sum (hs : Nat.cast s.card ≲[b] 1)
    (h : ∀ i : Hy α, Ev (i ∈ s) → ‖f i‖ ≺[b] 1) :
    ‖∑ i ∈ s, f i‖ ≺[b] 1 := by
  rcases sum_witness s f with h0 | ⟨i,hi,hx⟩
  · have e : Ev (‖∑ i ∈ s, f i‖ = 0) := filter_all _ => by rw [¡h0, norm_zero]
    ugrow [e]
  · ugrow [hx,hs,h i hi]

lemma bound_sum {f : Hy (α → ℝ)} (hs : Nat.cast s.card ≲[b] 1)
    (h : ∀ i : Hy α, Ev (i ∈ s) → f i ≲[b] c) :
    ∑ i ∈ s, f i ≲[b] c := by
  have g := bound_norm_sum (f := f) (c := c) hs (fun i hi => by ugrow [h i hi])
  ugrow [g]

lemma strict_sum {f : Hy (α → ℝ)} (hs : Nat.cast s.card ≲[b] 1)
    (h : ∀ i : Hy α, Ev (i ∈ s) → f i ≺[b] 1) :
    ∑ i ∈ s, f i ≺[b] 1 := by
  have g := strict_norm_sum (f := f) hs (fun i hi => by ugrow [h i hi])
  ugrow [g]

end

section

omit [Fintype m] [Fintype n]

variable {α : Type*} {s : Hy (Finset α)} {f : Hy (α → WOp m n)}

lemma depth_sum {d : Hy ℕ} (h : ∀ i : Hy α, Ev (i ∈ s) → Ev ((f i).depth ≤ d)) :
    Ev ((∑ i ∈ s, f i).depth ≤ d) := by
  have e : Ev (∀ i ∈ s, (f i).depth ≤ d) :=
    ev_forall.mpr fun i => ev_imp.mpr (h i)
  exact filter_all _ => WOp.depth_sum_le ¡e

lemma std_depth_sum (h : ∀ i : Hy α, Ev (i ∈ s) → Std k (f i).depth) :
    Std k (∑ i ∈ s, f i).depth := by
  by_cases hs : Ev (s = ∅)
  · exact (Std.const 0).of_le (filter_all _ => by simp [¡hs])
  have e : Ev (∃ i ∈ s, (∑ i ∈ s, f i).depth ≤ (f i).depth) := filter_all _ => by
    obtain ⟨i,hi,hm⟩ := Finset.exists_max_image s (fun i => (f i).depth)
      (Finset.nonempty_iff_ne_empty.mpr ¡(ev_not.mpr hs))
    exact ⟨i,hi,WOp.depth_sum_le hm⟩
  obtain ⟨i,hi⟩ := ev_exists.mp e
  exact (h i (ev_and.mp hi).1).of_le (ev_and.mp hi).2

lemma std_depth_add (hx : Std k x.depth) (hy : Std k y.depth) : Std k (x+y).depth :=
  (hx.map₂ hy max).of_le (.of_forall (WOp.depth_add_le (le_max_left ..) (le_max_right ..)))

lemma std_depth_sub (hx : Std k x.depth) (hy : Std k y.depth) : Std k (x-y).depth :=
  (hx.map₂ hy max).of_le (.of_forall (WOp.depth_sub_le (le_max_left ..) (le_max_right ..)))

lemma std_depth_smul (hx : Std k x.depth) (c : Hy ℝ) : Std k (c • x).depth :=
  hx.of_le (.of_forall (WOp.depth_smul ..))

end

end CPU.Low

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
