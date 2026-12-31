module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileSynthesis

/-!
# Algebra of amplitudes

For the parametrix of ADS, atube.
Each amplitude has a soft part and an array of hard modes.
We implement the formal field operations needed to expand the
split equations: notably product by charge convolution, and
derivative with phase correction.

Several properties run through the operations.

* `Voice`: represents a certain field exactly, with the qualitative
  support conditions. (Under product we may add charges because
  our range is little in the cutoff.)
* `Family` and its analogue for amplitudes: regularity with a parameter.
* Agreement on the past.
* Polynomial dependence. Operations on amplitudes are polynomial
  even when applied to arbitrary fields, using harmless conventions
  about truncation and differentiation.
* Weight estimates: a graded algebra using Fog on the soft part
  with Speck on the hard part.

Ultimately we want to solve equations by an approximate fixed point.
It will matter that we work with an *actual* polynomial, not just
up to negligible remainders. Likewise, our matching conditions
to be propagated are exact, and we preserve literal continuity
throughout. The quantitative estimates, on the other hand, can use
subpower losses freely.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Parametrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra CEFE
open scoped Matrix ContDiff FastInstances FastInstances.Normed Fleet

open scoped Toll.Tactic DecArith FilterAll RealArith
open Function Broadcast

abbrev Amp (E : Type) := Fld E × Hard E

/- Instance shortcuts, using the normed coefficient space for field modules. -/

section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

@[reducible] scoped instance (priority := 2000) : AddCommGroup (Fld E) := inferInstance
@[reducible] scoped instance (priority := 2000) : AddCommMonoid (Fld E) := inferInstance
@[reducible] scoped instance (priority := 2000) : Module ℝ (Fld E) := inferInstance
@[reducible] scoped instance (priority := 2000) : SMul ℝ (Fld E) := inferInstance
@[reducible] scoped instance (priority := 2000) : AddCommGroup (Hard E) := inferInstance
@[reducible] scoped instance (priority := 2000) : AddCommMonoid (Hard E) := inferInstance
@[reducible] scoped instance (priority := 2000) : Module ℝ (Hard E) := inferInstance
@[reducible] scoped instance (priority := 2000) : SMul ℝ (Hard E) := inferInstance
@[reducible] scoped instance (priority := 2000) : AddCommGroup (Amp E) := inferInstance
@[reducible] scoped instance (priority := 2000) : AddCommMonoid (Amp E) := inferInstance
@[reducible] scoped instance (priority := 2000) : Module ℝ (Amp E) := inferInstance
@[reducible] scoped instance (priority := 2000) : SMul ℝ (Amp E) := inferInstance
end

variable {E F G : Type}

/-! ## Polynomial plots

Here `Plot` captures dependence on a real parameter by a polynomial
**of standard degree** with internal coefficients. Rather than
bookkeep degrees we only use closure properties.
-/

section
open Polynomial

variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

inductive Plot : (f : Hy (ℝ → E)) → Prop
  | term (p : Polynomial ℝ) (c : Hy E) : Plot (fun t => p.eval t • c)
  | add {f g : Hy (ℝ → E)} : Plot @f → Plot @g → Plot (fun t => f t + g t)
  | congr {f g : Hy (ℝ → E)} : Plot @f → Ev (f = g) → Plot @g

variable {f f' : Hy (ℝ → E)} {g : Hy (ℝ → F)}

lemma Plot.const (x : Hy E) : Plot (fun _ => x) := by
  simpa only [eval_one, one_smul] using Plot.term 1 x

lemma Plot.line (x y : Hy E) : Plot (fun t => x + t • y) :=
  (Plot.const x).add (by simpa using Plot.term X y)

lemma Plot.linear {L : Hy (E → F)} (h : Ev (IsLinearMap ℝ L)) (hf : Plot @f) :
    Plot (fun t => L (f t)) := by
  induction hf with
  | term p c =>
    exact (Plot.term p (L c)).congr (filter_all _ => funext fun _ => ((¡h).map_smul ..).symm)
  | add _ _ i j =>
    exact (i.add j).congr (filter_all _ => funext fun _ => ((¡h).map_add ..).symm)
  | congr _ e i => exact i.congr (filter_all _ => by rw [¡e])

lemma Plot.bi {L : Hy (E → F → G)} (h : Ev (IsBilinearMap ℝ L)) (hf : Plot @f) (hg : Plot @g) :
    Plot (fun t => L (f t) (g t)) := by
  induction hf with
  | term p c =>
    induction hg with
    | term q d =>
      exact (Plot.term (p*q) (L c d)).congr (filter_all _ => funext fun _ => by
        rw [(¡h).smul_left, (¡h).smul_right, eval_mul, mul_smul])
    | add _ _ i j =>
      exact (i.add j).congr (filter_all _ => funext fun _ => ((¡h).add_right ..).symm)
    | congr _ e i => exact i.congr (filter_all _ => by rw [¡e])
  | add _ _ i j =>
    exact (i.add j).congr (filter_all _ => funext fun _ => ((¡h).add_left ..).symm)
  | congr _ e i => exact i.congr (filter_all _ => by rw [¡e])

lemma Plot.prod (hf : Plot f) (hg : Plot g) : Plot (fun t => (f t, g t)) := by
  have l : IsLinearMap ℝ (fun x : E => (x, (0:F))) := (LinearMap.inl ℝ E F).isLinear
  have r : IsLinearMap ℝ (fun y : F => ((0:E), y)) := (LinearMap.inr ℝ E F).isLinear
  simpa using (hf.linear (.of_forall l)).add (hg.linear (.of_forall r))

lemma Plot.sub (hf : Plot f) (hf' : Plot f') : Plot (fun t => f t - f' t) := by
  simp only [sub_eq_add_neg]
  have h : IsLinearMap ℝ (fun x : E => -x) := (-LinearMap.id).isLinear
  exact hf.add (hf'.linear (.of_forall h))

lemma Plot.fst {h : Hy (ℝ → E × F)} (hh : Plot h) : Plot (fun t => (h t).1) :=
  hh.linear (L := Prod.fst) (.of_forall (LinearMap.fst ℝ E F).isLinear)

lemma Plot.snd {h : Hy (ℝ → E × F)} (hh : Plot h) : Plot (fun t => (h t).2) :=
  hh.linear (L := Prod.snd) (.of_forall (LinearMap.snd ℝ E F).isLinear)

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section
variable [Setup]

structure Flock (u : Hy (Par → Amp E)) : Prop where
  soft : Ev (Family (fun p => (u p).1))
  hard : Ev (∀ k, Family (fun p => (u p).2 k))

variable [Pick]

/-- Amplitude synthesizing a field. -/
structure Voice (c : Hy Chord) (u : Hy (Amp E)) (f : HF E) : Prop where
  soft : Ev (Fine u.1)
  hard : Fair u.2
  sing : Ev (u.1 + perform c u.2 = f)

/-- Agreement on the whole past region. -/
structure MatchPast (u v : Hy (Amp E)) : Prop where
  soft : Ev (past.EqOn u.1 v.1)
  hard : Ev (∀ k, past.EqOn (u.2 k) (v.2 k))

structure Weight (d : ℕ) (v : ℝ) (u : Hy (Amp E)) : Prop where
  soft : Fog q d (v+d) (v+d) u.1
  hard : Chime q v u.2

end

/-! ## Basic operations -/

def mapA (L : E → F) (u : Amp E) : Amp F :=
  (L ∘ u.1, fun k => mapC L ∘ u.2 k)

def zip (u : Amp E) (v : Amp F) : Amp (E × F) :=
  (fun x => (u.1 x, v.1 x), fun k x => zipC (u.2 k x) (v.2 k x))

variable {L : E → F} {B : E → F → G}
variable {u u' : Hy (Amp E)} {v v' : Hy (Amp F)} {f f' : HF E} {g : HF F} {c : Hy Chord}
variable {r t : ℝ} {d e : ℕ}
variable {a a' : Hy (ℝ → Amp E)} {z : Hy (ℝ → Amp F)}

lemma mapA_lin (hl : IsLinearMap ℝ L) : IsLinearMap ℝ (mapA L) :=
  ⟨fun _ _ => Prod.ext (funext fun _ => hl.map_add ..)
    (funext fun _ => funext fun _ => (mapC_lin hl).map_add ..),
   fun _ _ => Prod.ext (funext fun _ => hl.map_smul ..)
    (funext fun _ => funext fun _ => (mapC_lin hl).map_smul ..)⟩

private lemma zipL : IsLinearMap ℝ (fun x : E => (x, (0:F))) :=
  (LinearMap.inl ℝ E F).isLinear

private lemma zipR : IsLinearMap ℝ (fun y : F => ((0:E), y)) :=
  (LinearMap.inr ℝ E F).isLinear

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma zip_sum (u : Amp E) (v : Amp F) :
    zip u v = mapA (fun x => (x, 0)) u + mapA (fun y => (0, y)) v :=
  Prod.ext (funext fun _ => Prod.ext (add_zero _).symm (zero_add _).symm)
    (funext fun _ => funext fun _ => zipC_sum ..)

lemma Plot.map (hl : IsLinearMap ℝ L) (h : Plot a) : Plot (fun s => mapA L (a s)) :=
  h.linear (.of_forall (mapA_lin hl))

protected lemma Plot.zip (h : Plot a) (i : Plot z) : Plot (fun s => zip (a s) (z s)) :=
  by simp only [zip_sum]; exact (h.map zipL).add (i.map zipR)

section
variable [Setup] {p p' : Hy (Par → Amp E)} {h : Hy (Par → Amp F)}

lemma Flock.zero : Flock (E := E) 0 :=
  ⟨.of_forall Family.zero, .of_forall (fun _ => Family.zero)⟩

lemma Flock.add (hp : Flock p) (hp' : Flock p') : Flock (fun x => p x + p' x) :=
  ⟨filter_all _ => (¡hp.soft).add ¡hp'.soft, filter_all _ => fun k => ((¡hp.hard) k).add ((¡hp'.hard) k)⟩

lemma Flock.sub (hp : Flock p) (hp' : Flock p') : Flock (fun x => p x - p' x) :=
  ⟨filter_all _ => (¡hp.soft).sub ¡hp'.soft, filter_all _ => fun k => ((¡hp.hard) k).sub ((¡hp'.hard) k)⟩

lemma Flock.map [FiniteDimensional ℝ E] (hl : IsLinearMap ℝ L) (hp : Flock p) :
    Flock (fun x => mapA L (p x)) :=
  ⟨filter_all _ => (¡hp.soft).map hl, filter_all _ => fun k => ((¡hp.hard) k).map (mapC_lin hl)⟩

lemma Flock.zip [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hp : Flock p) (hh : Flock h) :
    Flock (fun x => zip (p x) (h x)) :=
  ⟨filter_all _ => (¡hp.soft).pair ¡hh.soft, filter_all _ => fun k =>
    (((¡hp.hard) k).pair ((¡hh.hard) k)).map zipC_lin⟩

variable [Pick]

namespace MatchPast

section
omit [NormedSpace ℝ E] [NormedSpace ℝ F]

omit [NormedAddCommGroup E] in
lemma refl (u : Hy (Amp E)) : MatchPast u u :=
  ⟨filter_all _ => fun _ _ => rfl, filter_all _ => fun _ _ _ => rfl⟩

lemma add (h : MatchPast u u') {z z' : Hy (Amp E)} (i : MatchPast z z') :
    MatchPast (u+z) (u'+z') :=
  ⟨filter_all _ => fun _ hx => congrArg₂ (·+·) ((¡h.soft) hx) ((¡i.soft) hx),
   filter_all _ => fun k _ hx => congrArg₂ (·+·) ((¡h.hard) k hx) ((¡i.hard) k hx)⟩

lemma sub (h : MatchPast u u') {z z' : Hy (Amp E)} (i : MatchPast z z') :
    MatchPast (u-z) (u'-z') :=
  ⟨filter_all _ => fun _ hx => congrArg₂ (·-·) ((¡h.soft) hx) ((¡i.soft) hx),
   filter_all _ => fun k _ hx => congrArg₂ (·-·) ((¡h.hard) k hx) ((¡i.hard) k hx)⟩

omit [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma map (h : MatchPast u u') : MatchPast (mapA L u) (mapA L u') :=
  ⟨filter_all _ => fun _ hx => congrArg L ((¡h.soft) hx),
   filter_all _ => fun k _ hx => congrArg (mapC L) ((¡h.hard) k hx)⟩

protected lemma zip (h : MatchPast u u') (i : MatchPast v v') :
    MatchPast (zip u v) (zip u' v') :=
  ⟨filter_all _ => fun _ hx => congrArg₂ Prod.mk ((¡h.soft) hx) ((¡i.soft) hx),
   filter_all _ => fun k _ hx => congrArg₂ zipC ((¡h.hard) k hx) ((¡i.hard) k hx)⟩

end
end MatchPast

namespace Voice

lemma congr (h : Voice c u f) (hu : Ev (u=u')) (hf : Ev (f=f')) :
    Voice c u' f' :=
  ⟨filter_all _ => ¡hu ▸ ¡h.soft, h.hard.congr (hu.mono (congrArg _)),
    filter_all _ => ¡hu ▸ ¡hf ▸ ¡h.sing⟩

lemma zero : Voice c (E := E) 0 0 :=
  ⟨.of_forall Fine.zero, .zero, .of_forall (by intro _; simp [perform_zero])⟩

lemma add (h : Voice c u f) (h' : Voice c u' f') :
    Voice c (u+u') (f+f') := by
  refine ⟨filter_all _ => (¡h.soft).add ¡h'.soft, h.hard.add h'.hard, ?_⟩
  filter_upwards [h.sing, h'.sing, h.hard.little.perform_add h'.hard.little c] with _ e e' a
  rw [Prod.fst_add, Prod.snd_add, a, add_add_add_comm, e, e']

lemma map [FiniteDimensional ℝ E] (hl : IsLinearMap ℝ L) (h : Voice c u f) :
    Voice c (mapA L u) (L ∘ f) := by
  refine ⟨filter_all _ => (¡h.soft).map (L := L) hl, h.hard.map hl, ?_⟩
  filter_upwards [h.sing, h.hard.little.perform_map hl c] with _ e g
  simp only [mapA, g, ← e]
  exact funext fun _ => (hl.map_add ..).symm

protected lemma zip [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : Voice c u f) (i : Voice c v g) :
    Voice c (zip u v) (fun x => (f x, g x)) := by
  simp only [zip_sum]
  exact ((h.map zipL).add (i.map zipR)).congr (.of_forall rfl)
    (.of_forall (funext fun _ => Prod.ext (add_zero _) (zero_add _)))

lemma fine [Ready] [FiniteDimensional ℝ E] (h : Voice c u f) (hc : Ev (ClearChord c)) :
    Ev (Fine f) :=
  filter_all _ => ¡h.sing ▸ (¡h.soft).add ¡(h.hard.perform_fine hc)

end Voice

namespace Weight

lemma zero : Weight d r (E := E) 0 := ⟨.zero, .zero⟩

variable [Ready]

lemma mono (h : Weight d r u) (ht : t ≤ r) : Weight d t u :=
  ⟨h.soft.mono (by rarith [ht]) (by rarith [ht]), h.hard.mono ht⟩

lemma shallow (h : Weight (d+1) r u) : Weight d r u :=
  ⟨(h.soft.shallower q1).mono (by push_cast; darith) (by push_cast; darith), h.hard⟩

lemma add (h : Weight d r u) (h' : Weight d r u') : Weight d r (u+u') :=
  ⟨h.soft.add h'.soft, h.hard.add h'.hard⟩

lemma map [FiniteDimensional ℝ E] (hl : IsLinearMap ℝ L) (h : Weight d r u) :
    Weight d r (mapA L u) :=
  ⟨h.soft.map hl, h.hard.map hl⟩

protected lemma zip [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : Weight d r u) (i : Weight d r v) :
    Weight d r (zip u v) :=
  ⟨h.soft.pair i.soft, h.hard.pair i.hard⟩

end Weight

end

/-! ## Multiplication from the left by a soft field -/

def serve (B : E → F → G) (f : Fld E) (v : Amp F) : Amp G :=
  (fun x => B (f x) (v.1 x), fun k x => leftC B (f x) (v.2 k x))

lemma serve_bi (hb : IsBilinearMap ℝ B) : IsBilinearMap ℝ (serve B) :=
  ⟨fun _ _ _ => Prod.ext (funext fun _ => hb.add_left ..)
      (funext fun _ => funext fun _ => (leftC_bi hb).add_left ..),
    fun _ _ _ => Prod.ext (funext fun _ => hb.smul_left ..)
      (funext fun _ => funext fun _ => (leftC_bi hb).smul_left ..),
    fun _ _ _ => Prod.ext (funext fun _ => hb.add_right ..)
      (funext fun _ => funext fun _ => (leftC_bi hb).add_right ..),
    fun _ _ _ => Prod.ext (funext fun _ => hb.smul_right ..)
      (funext fun _ => funext fun _ => (leftC_bi hb).smul_right ..)⟩

protected lemma Plot.serve {n : Hy (ℝ → Fld E)}
    (hb : IsBilinearMap ℝ B) (h : Plot n) (i : Plot z) :
    Plot (fun s => serve B (n s) (z s)) :=
  h.bi (.of_forall (serve_bi hb)) i

section
variable [Setup]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] in
protected lemma MatchPast.serve [Pick] (hf : Ev (past.EqOn f f')) (h : MatchPast v v') :
    MatchPast (serve B f v) (serve B f' v') :=
  ⟨filter_all _ => fun _ hx => congrArg₂ B ((¡hf) hx) ((¡h.soft) hx),
   filter_all _ => fun k _ hx => congrArg₂ (leftC B) ((¡hf) hx) ((¡h.hard) k hx)⟩

lemma fair_diag [Pick] {x : Hy (Hard E)} {y : Hy (Hard F)} (h : Fair x)
    (fine : ∀ k : Hy Charge, Ev (Fine (y k)))
    (reality : ∀ k : Hy Charge, Ev (∀ z, y (-k) z = conjC (y k z)))
    (diag : ∀ k : Hy Charge, Ev (∀ z, x k z = 0 → y k z = 0)) :
    Fair y := by
  have d (k : Hy Charge) (hk : Ev (x k = 0)) : Ev (y k = 0) :=
    filter_all _ => funext fun z => (¡(diag k)) z (congrFun ¡hk z)
  exact Fair.intro (h.little.post d) (d _ h.mean) reality fine
    fun k => filter_all _ => (¡(h.carried k)).post ¡(diag k)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

protected lemma Flock.serve {n : Hy (Par → Fld E)} {h : Hy (Par → Amp F)}
    (hb : IsBilinearMap ℝ B) (hn : Ev (Family n)) (hh : Flock h) :
    Flock (fun p => serve B (n p) (h p)) :=
  ⟨filter_all _ => Family.bi (L := B) hb ¡hn ¡hh.soft,
   filter_all _ => fun k => Family.bi (L := leftC B) (leftC_bi hb) ¡hn ((¡hh.hard) k)⟩

variable [Pick]

protected lemma Voice.serve (hb : IsBilinearMap ℝ B) (hf : Ev (Fine f)) (h : Voice c v g) :
    Voice c (serve B f v) (fun x => B (f x) (g x)) := by
  simp only [serve]
  refine ⟨filter_all _ => Fine.bi (L := B) hb ¡hf ¡h.soft, fair_diag h.hard (fun k =>
    filter_all _ => Fine.bi (L := leftC B) (leftC_bi hb) ¡hf ¡(h.hard.fine k)) ?_ ?_, ?_⟩
  · intro k
    filter_upwards [h.hard.reality k] with _ e x
    simp only [e, leftC, conjC_map (linearRight hb _)]
  · exact fun _ => .of_forall (fun x hx => (congrArg (leftC B (f x)) hx).trans
      (linearRight (leftC_bi hb) _).map_zero)
  · filter_upwards [h.sing, h.hard.harmonic] with _ e hh
    funext x
    rw [Pi.add_apply, ← e, Pi.add_apply, hb.add_right, perform_sing, perform_sing]
    exact congrArg (_ + ·) (sing_map (angleHom c x) (linearRight hb (f x)) (hh x).finite)

variable [Ready]

protected lemma Weight.serve (hb : IsBilinearMap ℝ B)
    (hf : Fog q d (r+d) (r+d) f) (h : Weight e t v) :
    Weight (d+e) (r+t) (serve B f v) := by
  constructor
  · rw [show r+t+(↑(d+e):ℝ) = (r+d)+(t+e) by push_cast; darith]
    exact Fog.bi (L := B) hb hf h.soft q0 le_rfl le_rfl le_rfl
  · intro s k hk
    rw [add_comm r t]
    exact (h.hard s k hk).bi_fog (L := flip (leftC B)) (reverse_bi (leftC_bi hb))
      hf q0 q1 (by darith) (by rarith [Nat.cast_nonneg (α := ℝ) d])

protected lemma Weight.serve_const (hb : IsBilinearMap ℝ B)
    (hf : Spot slab q 0 f) (h : Weight d t v) :
    Weight d t (serve B f v) := by
  simpa only [zero_add] using Weight.serve (d := 0) (r := 0) hb
    (by rw [Nat.cast_zero, zero_add]; exact hf.fog) h

end

/-! ## Hard-hard interactions -/

variable [Setup]

section
variable [UIdx]

def overtones (k : Charge) : Finset Charge :=
  roll.filter fun i => i ≠ 0 ∧ k - i ≠ 0

/-- Convolution of hard parts, including their mean interaction.
The truncation makes this bilinear without hypothesis. -/
def hum (B : E → F → G) (u : Amp E) (v : Amp F) : Hard G :=
  fun k => ∑ i ∈ overtones k, fun x => biC B (u.2 i x) (v.2 (k-i) x)

def formatHard (a : Hard E) : Amp E :=
  (Prod.fst ∘ a 0, fun k => if k = 0 then 0 else a k)

def blend (B : E → F → G) (u : Amp E) (v : Amp F) : Amp G :=
  formatHard (hum B u v)

omit [Setup] [UIdx] in
lemma format_lin : IsLinearMap ℝ (formatHard (E := E)) := by
  constructor
  · intro a b
    refine Prod.ext rfl (funext fun k => ?_)
    by_cases hk : k = 0 <;> simp [formatHard, hk]
  · intro r a
    refine Prod.ext rfl (funext fun k => ?_)
    by_cases hk : k = 0 <;> simp [formatHard, hk]

lemma hum_bi (hb : IsBilinearMap ℝ B) : IsBilinearMap ℝ (hum B) := by
  constructor <;> intros <;> funext k x <;>
    simp [hum, (biC_bi hb).add_left, (biC_bi hb).add_right, (biC_bi hb).smul_left,
      (biC_bi hb).smul_right, Finset.sum_add_distrib, Finset.smul_sum]

end

protected lemma Plot.blend (hb : IsBilinearMap ℝ B) (h : Plot a) (i : Plot z) :
    Plot (fun s => blend B (a s) (z s)) :=
  (h.bi (L := hum B) (.of_forall (hum_bi hb)) i).linear (L := formatHard)
    (.of_forall format_lin)

section
variable [Pick]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℝ G] in
protected lemma MatchPast.blend (h : MatchPast u u') (l : MatchPast v v') :
    MatchPast (blend B u v) (blend B u' v') := by
  have eq : Ev (∀ k, past.EqOn (hum B u v k) (hum B u' v' k)) := by
    filter_upwards [h.hard, l.hard] with _ h l k x hx
    simp only [hum, Finset.sum_apply, h _ hx, l _ hx]
  constructor
  · exact filter_all _ => fun _ hx => congrArg Prod.fst ((¡eq) 0 hx)
  · filter_upwards [eq] with _ g k
    simp only [blend, formatHard]
    split
    · exact fun _ _ => rfl
    · exact g k

end

protected lemma Flock.blend [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G] {p : Hy (Par → Amp E)} {n : Hy (Par → Amp F)}
    (hb : IsBilinearMap ℝ B) (h : Flock p) (i : Flock n) :
    Flock (fun x => blend B (p x) (n x)) := by
  have H : Ev (∀ k, Family (fun x => hum B (p x) (n x) k)) := by
    filter_upwards [h.hard, i.hard] with _ h i k
    simp only [hum, ← Finset.sum_fn]
    exact Family.sum fun _ _ => Family.bi (biC_bi hb) (h _) (i _)
  refine ⟨filter_all _ => ((¡H) 0).map (L := Prod.fst) linFst, ?_⟩
  filter_upwards [H] with _ H k
  simp only [blend, formatHard]
  split
  · exact Family.zero
  · exact H k

section
variable [Pick]

omit [Pick] in
lemma little_hum (hb : IsBilinearMap ℝ B) (hu : LittleRange u.2) (hv : LittleRange v.2) :
    LittleRange (hum B u v) := by
  refine little_iff.mpr fun k hk => ?_
  have e : Ev (∀ i x, biC B (u.2 i x) (v.2 (k-i) x) = 0) := by
    refine ev_forall.mpr fun i => ?_
    by_cases hi : SmallCharge i
    · have hj : ¬ SmallCharge (k-i) := fun hj => hk (by simpa using hj.add hi)
      exact filter_all _ => fun x => by
        rw [¡(hv.vanish hj)]
        exact (linearRight (biC_bi hb) _).map_zero
    · exact filter_all _ => fun x => by
        rw [¡(hu.vanish hi)]
        exact (linearLeft (biC_bi hb) _).map_zero
  exact filter_all _ => by funext x; simp [hum, ¡e]

lemma hum_conv (hb : IsBilinearMap ℝ B) (hu : Fair u.2) (hv : Fair v.2) :
    Ev (∀ x, (fun k => hum B u v k x) =
      convolveC B (fun i => u.2 i x) (fun j => v.2 j x)) := by
  filter_upwards [hu.little.subset_roll, hu.mean, hv.mean] with _ hr m m' x
  funext k
  rw [hum, Finset.sum_apply, convolveC_finset hb roll ((support_cell_subset x).trans hr)]
  refine Finset.sum_subset (Finset.filter_subset ..) fun i hi hn => ?_
  simp only [overtones, Finset.mem_filter, hi, true_and, not_and_or, not_ne_iff] at hn
  rcases hn with h|h
  · rw [h, m]
    exact (linearLeft (biC_bi hb) _).map_zero
  · rw [h, m']
    exact (linearRight (biC_bi hb) _).map_zero

lemma hum_hr (hb : IsBilinearMap ℝ B) (hu : Fair u.2) (hv : Fair v.2) :
    Ev (∀ x, Harmonic (fun k => hum B u v k x)) :=
  filter_all _ => fun x => ((¡(hum_conv hb hu hv)) x).symm ▸
    ((¡hu.harmonic) x).convolve ((¡hv.harmonic) x) hb

lemma hum_supp (hb : IsBilinearMap ℝ B) (hu : Fair u.2) (hv : Fair v.2) :
    Ev (∀ k, Carried k (hum B u v k)) := by
  filter_upwards [hum_conv hb hu hv, hu.legal, hv.legal] with _ e l l' k x hx
  by_contra n
  obtain ⟨i, hi, j, hj, rfl⟩ := support_convolveC hb
    (show convolveC B (fun a => u.2 a x) (fun b => v.2 b x) k ≠ 0 by rwa [← e])
  exact hx (joint_add ⟨by_contra fun h => hi (l.carried _ x h),
    by_contra fun h => hj (l'.carried _ x h)⟩)

end

section
variable [UIdx] [Load]

lemma format_sound {a : Hard E} (h : support a ⊆ ↑roll) (c : Chord) :
    (formatHard a).1 + perform c (formatHard a).2 = perform c a := by
  have hs : support (formatHard a).2 ⊆ ↑roll :=
    fun k n => h fun e => n (by simp [formatHard, e])
  have hz := mem_roll.mpr band_zero
  rw [perform_finset c hs, perform_finset c h,
    ← Finset.add_sum_erase _ _ hz, ← Finset.add_sum_erase _ _ hz]
  rw [← add_assoc]
  refine congrArg₂ (·+·) ?_ (Finset.sum_congr rfl fun k hk =>
    by simp [formatHard, (Finset.mem_erase.mp hk).1])
  funext x
  simp [formatHard, swirl, angle_zero, spinC_zero]

end

section
variable [Pick]

lemma format_voice [FiniteDimensional ℝ E] {a : Hy (Hard E)} (hl : LittleRange a)
    (hf : Ev (∀ k, Fine (a k))) (hs : Ev (∀ k, Carried k (a k)))
    (hr : Ev (∀ x, Harmonic (fun k => a k x))) :
    Voice c (formatHard a) (perform c a) := by
  refine ⟨filter_all _ => ((¡hf) 0).map (L := Prod.fst) linFst,
    ⟨?_, hl.post fun _ e => filter_all _ => by simp [formatHard, ¡e]⟩,
    filter_all _ => format_sound ¡hl.subset_roll c⟩
  filter_upwards [hf, hs, hr] with _ hf hs hr
  refine ⟨⟨by simp [formatHard], ?_⟩, ?_, ?_⟩
  · intro k x
    simp only [formatHard, neg_eq_zero]
    split
    · exact conjC_lin.map_zero.symm
    · exact (hr x).reality k
  · intro k
    simp only [formatHard]
    split <;> [exact .zero; exact hf k]
  · intro k
    simp only [formatHard]
    split <;> [exact .zero; exact hs k]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

lemma voice_blend (hb : IsBilinearMap ℝ B) (hu : Fair u.2) (hv : Fair v.2) :
    Voice c (blend B u v) (fun x => B (perform c u.2 x) (perform c v.2 x)) := by
  have hf : Ev (∀ k, Fine (hum B u v k)) :=
    filter_all _ => fun _ => Fine.sum fun _ _ =>
      Fine.bi (biC_bi hb) ((¡hu.legal).fine _) ((¡hv.legal).fine _)
  refine (format_voice (little_hum hb hu.little hv.little) hf (hum_supp hb hu hv)
    (hum_hr hb hu hv)).congr (.of_forall rfl) ?_
  filter_upwards [hum_conv hb hu hv, hu.harmonic, hv.harmonic] with _ e hu hv
  funext x
  rw [perform_sing, e]
  exact sing_convolveC (angleHom c x) hb (hu x) (hv x)

variable [Ready]

omit [Pick] in
lemma overtones_cost (k : Hy Charge) :
    Size 0 (Nat.cast (R := ℝ) (overtones k).card) := by
  refine Size.real.mpr (.trans (.of_le (.of_forall (Nat.cast_nonneg _)) ?_)
    (Size.real.mp roll_cost))
  exact .of_forall (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset ..)))

omit [Pick] [Ready] in
lemma overtones_ne {k i : Hy Charge} (h : Ev (i ∈ overtones k)) :
    Ev (i ≠ 0) ∧ Ev (k-i ≠ 0) :=
  ev_and.mp (h.mono fun hi => (Finset.mem_filter.mp hi).2)

omit [FiniteDimensional ℝ G] in
lemma bi_active (hb : IsBilinearMap ℝ B) {u : Hy (Hard E)} {v : Hy (Hard F)}
    (hu : Chime q r u) (hv : Chime q t v)
    {i j : Hy Charge} (hi : Ev (i ≠ 0)) (hj : Ev (j ≠ 0))
    {s : Bool} (h : Ev (i s ≠ 0 ∨ j s ≠ 0)) :
    Speck q s (r+t) (fun x => biC B (u i x) (v j x)) := by
  rcases ev_or.mp h with h|h
  · obtain ⟨p, hp⟩ := ev_active_sheet hj
    exact (hu s i h).bi (biC_bi hb) (hv p j hp) q0 q1
  · obtain ⟨p, hp⟩ := ev_active_sheet hi
    rw [add_comm r t]
    exact (hv s j h).bi (L := flip (biC B)) (reverse_bi (biC_bi hb)) (hu p i hp) q0 q1

lemma weight_blend (hb : IsBilinearMap ℝ B) (hu : Chime q r u.2) (hv : Chime q t v.2) :
    Weight d (r+t) (blend B u v) := by
  constructor
  · refine Fog.map (L := Prod.fst) linFst (f := hum B u v 0) ?_
    refine Fog.hsum (overtones_cost _) fun i hi => ?_
    obtain ⟨a, b⟩ := overtones_ne hi
    obtain ⟨s, h⟩ := ev_active_sheet a
    exact ((bi_active hb hu hv a b (h.mono Or.inl)).rod (q₀_pos.le.trans q0) d).fog
  · intro s k hk
    suffices g : Speck q s (r+t) (hum B u v k) from
      g.congr (filter_all _ => (ite_eq_right (fun (e : k = 0) => (¡hk) (by rw [e];rfl))).symm)
    refine Speck.hsum (overtones_cost _) fun i hi =>
      bi_active hb hu hv (overtones_ne hi).1 (overtones_ne hi).2 ?_
    filter_upwards [hk] with _ h
    by_cases h' : i s = 0
    · right; simpa [h']
    · left; exact h'

end

/-! ## Product -/

def hardOnly (u : Amp E) : Amp E := (0, u.2)

/-- Charge convolution. Soft output is soft-soft plus mean beat;
hard is cross terms plus off-mean beats. -/
def mix [UIdx] (B : E → F → G) (u : Amp E) (v : Amp F) : Amp G :=
  serve B u.1 v + hardOnly (serve (flip B) v.1 u) + blend B u v

section
variable [UIdx]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℝ G]

lemma mix_soft (u : Amp E) (v : Amp F) :
    (mix B u v).1 = (fun x => B (u.1 x) (v.1 x)) + Prod.fst ∘ hum B u v 0 := by
  simp [mix, serve, hardOnly, blend, formatHard]

lemma mix_hard (u : Amp E) (v : Amp F) {k : Charge} (h : k ≠ 0) :
    (mix B u v).2 k =
      (fun x => leftC B (u.1 x) (v.2 k x)) +
      (fun x => rightC B (u.2 k x) (v.1 x)) +
      hum B u v k := by
  simp only [mix, serve, hardOnly, blend, formatHard, Prod.snd_add, Pi.add_apply, ite_eq_right h]
  rfl

end

omit [Setup] in
protected lemma Plot.hardOnly (h : Plot a) :
    Plot (fun s => hardOnly (a s)) :=
  (Plot.const _).prod h.snd

protected lemma Plot.mix (hb : IsBilinearMap ℝ B) (h : Plot a) (i : Plot z) :
    Plot (fun s => mix B (a s) (z s)) :=
  ((h.fst.serve hb i).add ((i.fst.serve (reverse_bi hb) h).hardOnly)).add (h.blend hb i)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℝ G] in
protected lemma MatchPast.mix [Pick] (h : MatchPast u u') (i : MatchPast v v') :
    MatchPast (mix B u v) (mix B u' v') := by
  refine ((MatchPast.serve (B := B) h.soft i).add ?_).add (MatchPast.blend (B := B) h i)
  exact ⟨filter_all _ => fun _ _ => rfl, (MatchPast.serve (B := flip B) i.soft h).hard⟩

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

protected lemma Flock.mix {p : Hy (Par → Amp E)} {n : Hy (Par → Amp F)}
    (hb : IsBilinearMap ℝ B) (h : Flock p) (i : Flock n) :
    Flock (fun x => mix B (p x) (n x)) := by
  refine ((Flock.serve hb h.soft i).add ?_).add (h.blend hb i)
  exact ⟨.of_forall Family.zero, (Flock.serve (reverse_bi hb) i.soft h).hard⟩

variable [Pick]

protected lemma Weight.mix [Ready] (hb : IsBilinearMap ℝ B)
    (h : Weight d r u) (i : Weight e t v) :
    Weight (d+e) (r+t) (mix B u v) := by
  refine ((Weight.serve hb h.soft i).add ?_).add (weight_blend hb h.hard i.hard)
  rw [add_comm r t]
  exact ⟨Fog.zero, (Weight.serve (reverse_bi hb) i.soft h).hard⟩

omit [FiniteDimensional ℝ E] in
protected lemma Voice.hardOnly (h : Voice c u f) :
    Voice c (hardOnly u) (f - u.1) :=
  ⟨.of_forall Fine.zero, h.hard, filter_all _ => by
    simp [Parametrix.hardOnly, ← ¡h.sing]⟩

protected lemma Voice.mix (hb : IsBilinearMap ℝ B) (h : Voice c u f) (i : Voice c v g) :
    Voice c (mix B u v) (fun x => B (f x) (g x)) := by
  refine (((Voice.serve hb h.soft i).add (Voice.serve (reverse_bi hb) i.soft h).hardOnly).add
    (voice_blend hb h.hard i.hard)).congr (.of_forall rfl) ?_
  filter_upwards [h.sing, i.sing] with _ hf hg
  funext x
  simp only [serve, ← hf, ← hg, Pi.add_apply, Pi.sub_apply, hb.add_left, hb.add_right]
  abel

end

/-! ## Derivatives

Extend the partial derivative operator linearly (since we want
literal polynomial dependence on the input).
-/

section
omit [Setup]

def smoothSpace : Submodule ℝ (Fld E) where
  carrier := {x | Fine x}
  zero_mem' := Fine.zero
  add_mem' := Fine.add
  smul_mem' a _ h := Fine.smul a h

lemma extend_smooth {D : Type} [AddCommGroup D] [Module ℝ D] (f : Fld E → D)
    (add : ∀ x y, Fine x → Fine y → f (x+y) = f x + f y)
    (smul : ∀ (r : ℝ) x, Fine x → f (r • x) = r • f x) :
    ∃ g, IsLinearMap ℝ g ∧ ∀ x, Fine x → g x = f x := by
  let F : smoothSpace (E := E) →ₗ[ℝ] D :=
    { toFun := fun x => f x
      map_add' := fun x y => add _ _ x.property y.property
      map_smul' := fun r x => smul r _ x.property }
  obtain ⟨g, hg⟩ := F.exists_extend
  exact ⟨g, g.isLinear, fun x h => DFunLike.congr_fun hg ⟨x, h⟩⟩

private lemma partEx : ∃ g, IsLinearMap ℝ g ∧ ∀ x : Fld E, Fine x → g x = parts x :=
  extend_smooth _ (fun _ _ f h => funext fun x => funext fun _ =>
    pd_add (f.diff x) (h.diff x)) fun _ _ _ => funext fun _ => funext fun _ => pd_const_smul _

@[no_expose] def grad : Fld E → Fld (Frm E) := partEx.choose

lemma grad_lin : IsLinearMap ℝ (grad (E := E)) := partEx.choose_spec.1

lemma grad_eq {x : Fld E} (h : Fine x) : grad x = parts x := partEx.choose_spec.2 _ h

def acrossC (x : Frm (CX E)) : CX (Frm E) := (fun i => (x i).1, fun i => (x i).2)

@[toll_rule]
lemma acrossC_lin : IsLinearMap ℝ (acrossC (E := E)) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

def gradC (x : Fld (CX E)) : Fld (CX (Frm E)) :=
  acrossC ∘ grad x

lemma gradC_lin : IsLinearMap ℝ (gradC (E := E)) := by
  constructor
  · intro x y; rw [gradC, grad_lin.map_add]; rfl
  · intro r x; rw [gradC, grad_lin.map_smul]; rfl

lemma gradC_eq {x : Fld (CX E)} (h : Fine x) :
    gradC x = acrossC ∘ parts x := by rw [gradC, grad_eq h]

lemma gradC_slots {x : Fld (CX E)} (h : Fine x) (y : V 4) :
    gradC x y = (parts (Prod.fst ∘ x) y, parts (Prod.snd ∘ x) y) := by
  rw [gradC_eq h]
  exact Prod.ext (funext fun _ => (pd_fst (h.diff y)).symm) (funext fun _ => (pd_snd (h.diff y)).symm)

def along (p : V 4) (x : E) : Frm E := fun i => p i • x

@[toll_rule]
lemma along_bi : IsBilinearMap ℝ (along (E := E)) :=
  ⟨fun _ _ _ => funext fun _ => add_smul ..,
    fun _ _ _ => funext fun _ => mul_smul ..,
    fun _ _ _ => funext fun _ => smul_add ..,
    fun _ _ _ => funext fun _ => smul_comm ..⟩

/-- Principal derivative term: i times phase gradient. -/
def accent (p : V 4) (x : CX E) : CX (Frm E) := rotC (leftC along p x)

@[toll_rule]
lemma accent_bi : IsBilinearMap ℝ (accent (E := E)) := by
  unfold accent
  have b := leftC_bi (along_bi (E := E))
  constructor
  · intros; rw [b.add_left, rotC_lin.map_add]
  · intros; rw [b.smul_left, rotC_lin.map_smul]
  · intros; rw [b.add_right, rotC_lin.map_add]
  · intros; rw [b.smul_right, rotC_lin.map_smul]

abbrev Pitch := Charge → Fld (V 4)

/-- Full derivative with a specified phase gradient. -/
def slope (n : Pitch) (u : Amp E) : Amp (Frm E) :=
  (grad u.1, fun k x => gradC (u.2 k) x + accent (n k x) (u.2 k x))

protected lemma Plot.slope {n : Hy (ℝ → Pitch)} (hn : Plot n) (ha : Plot a) :
    Plot (fun s => slope (n s) (a s)) := by
  have l : IsLinearMap ℝ (fun x : Hard E => fun k => gradC (x k)) :=
    ⟨fun _ _ => funext fun _ => gradC_lin.map_add .., fun _ _ => funext fun _ => gradC_lin.map_smul ..⟩
  have b : IsBilinearMap ℝ (fun n : Pitch => fun x : Hard E =>
      fun k y => accent (n k y) (x k y)) :=
    ⟨fun _ _ _ => funext fun _ => funext fun _ => accent_bi.add_left ..,
      fun _ _ _ => funext fun _ => funext fun _ => accent_bi.smul_left ..,
      fun _ _ _ => funext fun _ => funext fun _ => accent_bi.add_right ..,
      fun _ _ _ => funext fun _ => funext fun _ => accent_bi.smul_right ..⟩
  have p := (ha.snd.linear (.of_forall l)).add (hn.bi (.of_forall b) ha.snd)
  exact (ha.fst.linear (.of_forall grad_lin)).prod p

lemma accent_conj (p : V 4) (x : CX E) : conjC (accent p x) = accent (-p) (conjC x) := by
  rw [(linearLeft accent_bi _).map_neg, accent, accent, conjC_rot]
  simp only [leftC, conjC_map (linearRight along_bi _)]

lemma accent_apply (p : V 4) (x : CX E) (i : Fin 4) :
    mapC (· i) (accent p x) = p i • rotC x :=
  (rotC_lin.map_smul (p i) x)

lemma gradC_conj [FiniteDimensional ℝ E] {x : Fld (CX E)} (h : Fine x) (y : V 4) :
    conjC (gradC x y) = gradC (conjC ∘ x) y := by
  rw [gradC_eq h, gradC_eq (x := conjC ∘ x) (h.map (L := conjC) conjC_lin)]
  have he : parts (conjC ∘ x) y = fun i => conjC (parts x y i) :=
    funext fun i => congrFun (pd_wave_linear conjC_lin h i) y
  rw [Function.comp_apply, Function.comp_apply, he]
  rfl

lemma fine_grad {x : Fld E} (h : Fine x) : Fine (grad x) := by
  rw [grad_eq h]; exact h.parts

lemma fine_gradC [FiniteDimensional ℝ E] {x : Fld (CX E)} (h : Fine x) :
    Fine (gradC x) :=
  (fine_grad h).map (L := acrossC) acrossC_lin

end

lemma family_grad {x : Par → Fld E} (h : Family x) : Family (fun a => grad (x a)) := by
  rw [funext fun a => grad_eq (h.fine a)]
  exact h.parts

lemma family_gradC [FiniteDimensional ℝ E] {x : Par → Fld (CX E)} (h : Family x) :
    Family (fun a => gradC (x a)) :=
  (family_grad h).map (L := acrossC) acrossC_lin

protected lemma Flock.slope [FiniteDimensional ℝ E] {p : Hy (Par → Amp E)}
    {n : Hy (Par → Pitch)} (hn : Ev (∀ k, Family (fun p => n p k))) (hp : Flock p) :
    Flock (fun x => slope (n x) (p x)) :=
  ⟨hp.soft.mono family_grad,
   filter_all _ => fun k => (family_gradC ((¡hp.hard) k)).add
    (Family.bi accent_bi ((¡hn) k) ((¡hp.hard) k))⟩

variable [Pick] [Ready]

protected lemma MatchPast.slope {n n' : Hy Pitch} {c' : Hy Chord}
    (hn : Ev (∀ k, past.EqOn (n k) (n' k))) (h : MatchPast u u')
    (hu : Voice c u f) (hu' : Voice c' u' f') :
    MatchPast (slope n u) (slope n' u') := by
  simp only [Parametrix.slope]
  constructor
  · filter_upwards [h.soft, sound, hu.soft, hu'.soft] with _ e S h₁ h₂
    simp only [grad_eq h₁, grad_eq h₂]
    exact S.startPast.eq_parts h₁ h₂ e
  · filter_upwards [hn, h.hard, sound, hu.hard.legal, hu'.hard.legal] with _ hn e S h₁ h₂ k x hx
    simp only [gradC_eq (h₁.fine k), gradC_eq (h₂.fine k), comp_apply]
    rw [hn k hx, e k hx, S.startPast.eq_parts (h₁.fine k) (h₂.fine k) (e k) hx]

variable [FiniteDimensional ℝ E]

lemma fair_slope (hc : Ev (ClearChord c)) (h : Fair u.2) : Fair (slope (tone c) u).2 := by
  refine ⟨?_, h.little.post (fun k hk => ?_)⟩
  · filter_upwards [hc, h.legal, loaded] with _ hc h L
    refine ⟨⟨?_, ?_⟩, fun k => (fine_gradC (h.fine k)).add
      (Fine.bi accent_bi (L.tone_fine hc k) (h.fine k)), ?_⟩
    · simp only [slope, h.mean, gradC_lin.map_zero]
      exact funext fun _ => (zero_add _).trans (linearRight accent_bi _).map_zero
    · intro k x
      simp only [slope, tone_neg, Pi.neg_apply, h.reality, conjC_lin.map_add,
        accent_conj, gradC_conj (h.fine k)]
      rw [show u.2 (-k) = conjC ∘ u.2 k from funext (h.reality k)]
    · intro k x hx
      have e : parts (u.2 k) x = 0 := funext fun i => (h.carried k).pd i x hx
      simp only [slope, gradC_eq (h.fine k), comp_apply, h.carried k x hx, e,
        acrossC_lin.map_zero, zero_add]
      exact (linearRight accent_bi _).map_zero
  · filter_upwards [hk] with _ hk
    simp only [slope, hk, gradC_lin.map_zero]
    exact funext fun _ => (zero_add _).trans (linearRight accent_bi _).map_zero

lemma perform_slope (hc : Ev (ClearChord c)) (h : Fair u.2) (i : Fin 4) :
    Ev ((fun x => perform c (slope (tone c) u).2 x i) = pd i (perform c u.2)) := by
  have e : IsLinearMap ℝ (fun z : Frm E => z i) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  filter_upwards [h.perform_pd hc i, (fair_slope hc h).little.perform_map e c, h.legal]
    with _ g perf h
  refine perf.symm.trans ((congrArg (perform c) ?_).trans g.symm)
  funext k x
  rw [slope, comp_apply]
  simp only [gradC_eq (h.fine k), comp_apply, (mapC_lin e).map_add, accent_apply]
  rfl

protected lemma Voice.slope {n : Hy Pitch} (hn : Ev (n = tone c))
    (hc : Ev (ClearChord c)) (h : Voice c u f) :
    Voice c (slope n u) (parts f) := by
  refine Voice.congr ⟨h.soft.mono fine_grad, fair_slope hc h.hard, ?_⟩
    (hn.mono (fun e => by rw [e])) (.of_forall rfl)
  have e : Ev (∀ i, (fun x => perform c (Parametrix.slope (tone c) u).2 x i) =
      pd i (perform c u.2)) := by
    exact Filter.eventually_all.mpr (perform_slope hc h.hard)
  filter_upwards [h.sing, h.soft, h.hard.perform_fine hc, e] with _ g u₁ u₂ e
  funext x i
  rw [← g, parts, pd_add (u₁.diff _) (u₂.diff _), ← e]
  simp only [Parametrix.slope, grad_eq u₁]; rfl

omit [FiniteDimensional ℝ E] in
lemma grad_fog {s : ℝ} (h : Fog q d r s f) :
    Fog q (d+1) r (s-q) (grad f) :=
  (h.parts q0).congr (h.fine.mono fun h => (grad_eq h).symm)

lemma gradC_speck {s : Bool} {x : HF (CX E)} (h : Speck q s r x) :
    Speck q s (r-1) (gradC x) :=
  ((h.parts q0 q1).map acrossC_lin).congr (h.fine.mono fun h => (gradC_eq h).symm)

protected lemma Weight.slope {n : Hy Pitch} (hn : Ev (n = tone c))
    (hc : Tune c) (hu : Fair u.2) (h : Weight 0 r u) :
    Weight 0 (r-2) (slope n u) := by
  constructor
  · exact ((grad_fog h.soft).shallower q1).mono (by darith) (by rarith [q1])
  · intro s k hk
    have hh := h.hard s k hk
    refine ((gradC_speck hh).mono (by darith)).add ?_
    by_cases b : Ev (Band k)
    · have sp := (hc.tone_spot b).congr (hn.mono (fun e => congrFun e.symm k))
      change Speck q s (r-2) (fun x => accent (n k x) (u.2 k x))
      toll [q0, hh, sp]
    · have sm : ¬SmallCharge k := fun g => b g.band
      exact Speck.zero.congr (filter_all _ => funext fun _ => by
        rw [¡(hu.little.vanish sm)]; exact (linearRight accent_bi _).map_zero.symm)

omit [FiniteDimensional ℝ E] in
lemma Weight.envelope (h : Weight 0 r u) (hu : Fair u.2) : Envelope r u.1 u.2 :=
  ⟨hu, h.soft.spot q0 q1 (by darith) (by simp), h.hard.spot q0 q1 hu.mean⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Parametrix
