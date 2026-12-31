module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Sight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Report
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.EN.HeatSolar
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.EN.Solar

/-!
# Separation from a bijective cross
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real

variable {F : GField} {W : WorldF F} {V : Display}
  {A B C D : Letter} {I J : Band} {ε : ℝ}
variable {Q : Query W} {s u : Sample F V}

variable {G : Geo finiteKit}
  {x : State G A} {y : State G C} {α β : Type} {r : A → α} {f : C → β}

lemma On.push (h : On x r) (e : Gate A B) :
    On (push e x) (r ∘ e.symm) := by
  obtain ⟨C,p,u,h,low,a⟩ := h
  refine ⟨C,p.pull e.symm,u,fun _ _ => h _ _,low,?_⟩
  change EN.push (e.symm.trans p.coord) _ = _
  rwa [push_trans, push_symm_push]

variable [Control G]

lemma On.tens (h : On x r) (k : On y f) :
    On (x ⊗ₑ y) (fun a => (r a.1, f a.2)) := by
  obtain ⟨_,p,u,h,h₁,h₂⟩ := h
  obtain ⟨_,q,v,k,k₁,k₂⟩ := k
  refine ⟨_,p.prod q,_,?_,h₁.tens k₁,?_⟩
  · intro a b
    rw [Piece.prod_apply, Piece.prod_apply, Prod.ext_iff, h,k]
    exact Prod.mk.injEq .. |>.to_iff.symm
  change EN.push ((p.coord.prod q.coord).trans (.shuffle ..)) _ = _
  rw [push_trans,push_prod,h₂,k₂,push_shuffle,zero_tens_zero]
  rfl

omit [Control G] in
lemma on_all (h : LowAll x 0) : On x id := by
  refine ⟨A,.all A,x,fun _ _ => Iff.rfl,h,?_⟩
  exact push_prodUnit_symm x

lemma On.entropy_zero (h : On x r) (p : Piece A B)
    (s : Function.Bijective (fun a => (r a,p a))) :
    entropy p x = 0 := by
  obtain ⟨C,q,u,h,low,k⟩ := h
  have b : Function.Bijective (fun a => (q a,p a)) := by
    constructor
    · intro a c e
      obtain ⟨e,f⟩ := Prod.ext_iff.mp e
      exact s.1 (Prod.ext ((h _ _).mp e) f)
    · rintro ⟨c,t⟩
      obtain ⟨a,rfl⟩ := q.surjective c
      obtain ⟨d,hd⟩ := s.2 (r a,t)
      obtain ⟨e,f⟩ := Prod.ext_iff.mp hd
      exact ⟨d, Prod.ext ((h _ _).mpr e) f⟩
  let g : Gate A (C.prod B) := ⟨Equiv.ofBijective _ b,trivial⟩
  have e := low.control (q.coord.symm.trans g) (fun v => q.apply_symm v)
  rw [anchor_zero, anchor_zero, ← k, push_trans, push_symm_push] at e
  rw [← entropy_push_of g p (.snd ..) (fun _ _ => Iff.rfl), e, entropy_snd, lon_zero, neg_zero]

omit [Control G] in
private lemma bij {A B V : Type} [AddCommGroup V] {h : A → V} {k : B → V}
    {r : A → α} {f : B → β}
    (s : Function.Bijective (fun p : A × B => ((r p.1, f p.2), h p.1 - k p.2))) :
    Function.Bijective (fun p : (V × A) × (V × B) =>
      (((p.1.1 - h p.1.2, r p.1.2), (p.2.1 - k p.2.2, f p.2.2)), p.2.1 - p.1.1)) := by
  constructor
  · rintro ⟨⟨i,a⟩,⟨j,b⟩⟩ ⟨⟨u,c⟩,⟨v,d⟩⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨⟨e,ar⟩,e',br⟩,g⟩ := e
    have m : h a - k b = h c - k d := by
      calc
        _ = (j-k b) - (i-h a) - (j-i) := by abel
        _ = _ := by rw [e,e',g]; abel
    have n : (a,b) = (c,d) := s.1 (Prod.ext (Prod.ext ar br) m)
    cases n
    cases sub_left_inj.mp e
    cases sub_left_inj.mp e'
    rfl
  · rintro ⟨⟨⟨i,a⟩,⟨j,b⟩⟩,d⟩
    obtain ⟨⟨x,y⟩,e⟩ := s.2 ((a,b),j-i-d)
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl,rfl⟩,e⟩ := e
    refine ⟨((i+h x,x),(j+k y,y)),?_⟩
    simp only [add_sub_cancel_right]
    refine Prod.ext rfl ?_
    change j + k y - (i + h x) = d
    rw [show j + k y - (i+h x) = j-i-(h x-k y) from by abel, e]
    abel

variable [Standard W] {w : FinPlace F} {t : ℝ}

lemma flow_plate (V : Display) (h : A → V) (x : State W.gen A) (ht : 0 ≤ t) :
    flow w t (plate V h x 1) = plate V h (flow w t x) t := by
  unfold plate
  rw [flow_push,flow_tens,flow_anchor _ _ _ ht]

private lemma cheap {p : Piece A B} {x : State W.gen A} (ht : 0 < t)
    (h : entropy p (flow w t x) = 0) :
    log (Nat.card B) ≤ entropy p (warm x (-1)) := by
  have r : 0 ≤ entropy p x := by
    apply nonneg_of_mul_nonneg_right _ ht
    rw [← entropy_dilate _ _ ht.le, ← h]
    exact Solar.entropy_le ..
  rw [entropy_warm, Standard.rate]
  linarith

lemma ready {L : ℝ} (e : I.len = L) (l : 0 ≤ I.len)
    (σ : w.Split) (h : s.Ready L w) :
    Witness w s.y I 1 :=
  ⟨σ,l,by simpa [e] using h.1,h.2⟩

namespace Query.Laws

variable (k : Q.Laws)
include k

lemma report_cross {L : ℝ} (e : I.len = L) (l : 0 ≤ I.len)
    (σ : w.Split) (h : s.Cross u L w) :
    log (Nat.card V) ≤ difference V (Q.report s I) (Q.report u I) := by
  obtain ⟨a,ha,r⟩ := k.early (ready e l σ h.1)
  obtain ⟨b,hb,r'⟩ := k.early (ready e l σ h.2.1)
  have ht : 0 < min a b := lt_min ha hb
  specialize r _ ⟨ht,min_le_left _ _⟩
  specialize r' _ ⟨ht,min_le_right _ _⟩
  unfold difference report message
  rw [← warm_tens]
  refine cheap (p := diffDisplay V s.A u.A) (w := w) ht ?_
  rw [flow_tens,flow_plate _ _ _ ht.le,flow_plate _ _ _ ht.le]
  have top := on_all ((lowAll_anchor (W.loc w) V.lab _).mono ht.le)
  apply (((top.tens r).push (twist V s.hash)).tens
    ((top.tens r').push (twist V u.hash))).entropy_zero
  simp only [diffDisplay_apply]
  exact bij h.2.2

variable [ReadingComparisonResults]

lemma output_separation {L R : ℝ} (e : I.len = L) (l : 0 ≤ I.len)
    (σ : w.Split) (h : s.Cross u L w)
    (hs : log (Nat.card s.A) ≤ L + R + 1)
    (hu : log (Nat.card u.A) ≤ L + R + 1)
    (as' : s.CanSubtract ε) (au : u.CanSubtract ε)
    {v : Sample F V} (m : v.Match u ε) (hv : Lit v.y I)
    (rate : log (Nat.card V) = 2*R)
    (hR : 10 + 32*(14*√ε+1)^2 ≤ R) :
    1 ≤ dist (Q.output s I) (Q.output v I) := by
  by_contra! close
  have p : 0 ≤ 2*R := by nlinarith
  have s2 := sq_sqrt p
  have ls := (ready e l σ h.1).lit
  have lu := (ready e l σ h.2.1).lit
  have cross := k.report_cross e l σ h
  have sx := k.report_size ls
  have ux := k.report_size lu
  have lip : entropy (.fst ..) (Q.report u I) ≤ (3*R+1)/2 := by
    apply (abs_le.mp (abs_entropy ..)).2.trans
    rw [Standard.rate, rate]
    nlinarith [sq_nonneg (dist (Q.report u I) 0 - √(2*R))]
  have a := watch_triangle V (Q.report s I) (Q.report u I)
  have b := k.report_self ls as'
  have c := k.report_self lu au
  have d : dist (Q.output s I) (Q.output u I) ≤ 1 + 6*√ε :=
    (dist_triangle _ (Q.output v I) _).trans (add_le_add close.le (k.output_match hv lu m))
  unfold output at d
  rw [Standard.rate] at a
  rw [rate] at a b c cross
  linarith [mul_le_mul_of_nonneg_right d (sqrt_nonneg (2*R)),
    sq_nonneg (√(2*R)/4 - 2*(14*√ε+1))]

end Query.Laws

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
