module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.Representability
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.Width
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FormalTransport

/-!
# Reading the woven flag

Comparison with an analytic solution and frame.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open PeriodBounds
open FlagInterpolation MarkedSystems.FormalFlags
open Nonstandard
open scoped LaurentSeries

namespace SmallDisc

variable {K : Type} [Field K]
variable [M : World] [Arith M]
variable {p : ★ℝ → Prop} {σ : K →+* ★ℂ} (l : SmallDisc p σ)
variable {i : Type} [Fintype i]

open FlagGeneration.GeometricDetection PowerSeries

def AnalyticExpansion (f : K⟦X⟧) (g : ★ℂ → ★ℂ) : Prop :=
  ∃ x, l.d.Post f x ∧ ∀ ⦃z⦄ (h : InSmallDisc p z), l.eval h x = g z

lemma plait_C (a : K) : l.AnalyticExpansion (C a) (fun _ => σ a) :=
  ⟨_, l.d.post_C a, fun _ h => l.base h a⟩

lemma plait_X : l.AnalyticExpansion X id := ⟨_, l.d.post_X, fun _ => l.coord⟩

namespace AnalyticExpansion

variable {l} {a b : K⟦X⟧} {f g : ★ℂ → ★ℂ}

lemma add (x : l.AnalyticExpansion a f) (y : l.AnalyticExpansion b g) : l.AnalyticExpansion (a+b) (f+g) := by
  obtain ⟨_,t,e⟩ := x; obtain ⟨_,u,d⟩ := y
  exact ⟨_, t.add u, fun _ _ => by rw [map_add,e,d]; rfl⟩

lemma mul (x : l.AnalyticExpansion a f) (y : l.AnalyticExpansion b g) : l.AnalyticExpansion (a*b) (f*g) := by
  obtain ⟨_,t,e⟩ := x; obtain ⟨_,u,d⟩ := y
  exact ⟨_, t.mul u, fun _ _ => by rw [_root_.map_mul,e,d]; rfl⟩

lemma congr (x : l.AnalyticExpansion a f) (h : ∀ ⦃z⦄, InSmallDisc p z → f z = g z) : l.AnalyticExpansion a g := by
  obtain ⟨_,t,e⟩ := x
  exact ⟨_,t,fun _ k => (e k).trans (h k)⟩

lemma divide (x : l.AnalyticExpansion a f) (hn : constantCoeff a ≠ 0)
    (y : l.AnalyticExpansion (a*b) (f*g)) : l.AnalyticExpansion b g := by
  obtain ⟨_,t,e⟩ := x
  obtain ⟨_,u,d⟩ := y
  obtain ⟨c,h⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)).exists_left_inv
  obtain ⟨z,m⟩ := (t.toRep.unit hn).exists_left_inv
  have n := t.inv (mul_comm _ _ |>.trans h) (mul_comm _ _ |>.trans m)
  have v := n.mul u
  rw [← _root_.mul_assoc,h,one_mul] at v
  exact ⟨_,v,fun _ _ => by
    rw [_root_.map_mul,d,Pi.mul_apply, ← _root_.mul_assoc, ← e ‹_›, ← _root_.map_mul,m,map_one,one_mul]⟩

end AnalyticExpansion

lemma plait_polynomial (a : Polynomial K) : l.AnalyticExpansion a (fun z => a.eval₂ σ z) := by
  induction a using Polynomial.induction_on with
  | C c => simpa using l.plait_C c
  | add _ _ x y =>
    simp only [Polynomial.coe_add,Polynomial.eval₂_add]
    exact x.add y
  | monomial n c ih =>
    rw [pow_succ, ← _root_.mul_assoc, Polynomial.coe_mul, Polynomial.coe_X]
    apply (ih.mul l.plait_X).congr
    intro z _
    simp only [Pi.mul_apply, Polynomial.eval₂_mul, Polynomial.eval₂_X,id_eq]

lemma plait_thread {S : Set (★ℂ)} (s : ∀ ⦃z⦄, InSmallDisc p z → z ∈ S)
    {a f} (t : SpecializesOn σ S a f) : l.AnalyticExpansion a f := by
  obtain ⟨b,c,n,e,h⟩ := t
  apply (l.plait_polynomial c).divide
  · simpa [Polynomial.coeff_zero_eq_eval_zero] using n
  · rw [e]; apply (l.plait_polynomial b).congr
    exact fun _ k => (h ⟨_,s k⟩).2.symm

omit [Fintype i] in
lemma post_mat {S : Set (★ℂ)} (s : ∀ ⦃z⦄, InSmallDisc p z → z ∈ S)
    (M : Matrix i i K⟦X⟧) (g : ★ℂ → Matrix i i (★ℂ))
    (t : ∀ a b, SpecializesOn σ S (M a b) (fun z => g z a b)) :
    ∃ X : Matrix i i l.R, (∀ a b, l.d.Post (M a b) (X a b)) ∧
      ∀ ⦃z⦄ (h : InSmallDisc p z), X.map (l.eval h) = g z := by
  choose x e d using fun a b => l.plait_thread s (t a b)
  exact ⟨of x,e,fun _ h => Matrix.ext fun a b => d a b h⟩

variable [DecidableEq i] [CharZero K]

/-- Solution on the tiny disc, with growth bounds. -/
def Moves (p : ★ℝ → Prop) (y r : ★ℂ → Matrix i i (★ℂ)) : Prop :=
  ∀ a b, ∃ f, Drop p f ∧ ∀ ⦃z⦄, InSmallDisc p z →
    notate f z = y z a b ∧ writeD f z = (y z * r z) a b

omit [DecidableEq i] [CharZero K] in
lemma lift_ode {y r : ★ℂ → Matrix i i (★ℂ)} (u : Moves p y r) {B : Matrix i i l.R}
    (e : ∀ ⦃z⦄ (h : InSmallDisc p z), B.map (l.eval h) = r z) :
    ∃ Y : Matrix i i l.R, Y.map l.d.D = Y * B ∧
      ∀ ⦃z⦄ (h : InSmallDisc p z), Y.map (l.eval h) = y z := by
  choose f d q using u
  choose x hx using fun a b => l.germ (d a b)
  let Y := of x
  have m {z} (h : InSmallDisc p z) : Y.map (l.eval h) = y z :=
    Matrix.ext fun a b => (hx a b h).trans (q a b h).1
  refine ⟨Y, ?_, @m⟩
  ext a b
  refine l.ext fun z h => (l.write (d a b) (hx a b) h).trans ?_
  rw [(q a b h).2, ← m h, ← e h, ← Matrix.map_mul]
  rfl

lemma weave {W : FormalTransport K i} (h : W.Ready) {S : Set (★ℂ)}
    (s : ∀ ⦃z⦄, InSmallDisc p z → z ∈ S)
    {y r g : ★ℂ → Matrix i i (★ℂ)}
    (tr : ∀ a b, SpecializesOn σ S (W.ω a b) (fun z => r z a b))
    (tg : ∀ a b, SpecializesOn σ S (W.G a b) (fun z => g z a b))
    (ini : y 0 = 1) (u : Moves p y r) :
    l.d.DescendsToFractionField W.F ∧ ∀ ⦃z⦄ (k : InSmallDisc p z), l.view W.F k = framed (y z * g z) W.e := by
  obtain ⟨B,b,e⟩ := l.post_mat s _ _ tr
  obtain ⟨G,c,d⟩ := l.post_mat s _ _ tg
  obtain ⟨Y,ode,m⟩ := l.lift_ode u e
  have n := l.d.post_ode _ W.P B Y b (by
    rw [← l.center,m,ini,W.init]; simp) W.ode ode
  have showM : l.d.FrameExists W.F W.e (Y*G) :=
    l.d.showcase (fun i j =>
      (Loop.Post.sum (s := Finset.univ) (fun a => W.P i a * W.G a j) (fun a => Y i a * G a j)
        (fun a _ => (n i a).mul (c a j))).toRep)
      h.unit_M W.e
  refine ⟨showM.reel, fun z k => ?_⟩
  rw [l.show_view showM k, Matrix.map_mul,m,d]

end SmallDisc
end OAI.AlgebraicGeometry.ZilberPink.Availability
