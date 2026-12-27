module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Kit.Width
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Error

/-!
# Mending a trial with a reproducer

Given trial A (weight a) and exact reproducer B (weight b), use
`(b A + B (a − A)) B`. This is again an exact reproducer;
compared to b² A it differs only according to the two trial errors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
open _root_.CategoryTheory CategoryTheory Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

variable {C : Type*} [Category* C] [Preadditive C] [Price C]

open Preadditive

def mend {X : C} (a : ℕ) (A : X ⟶ X) (b : ℕ) (B : X ⟶ X) : X ⟶ X :=
  (b • A + B ≫ (a • 𝟙 _ - A)) ≫ B

lemma Quote.mend {X : C} {A B : X ⟶ X} {a b : ℕ} {x t : ℝ}
    (p : Quote A x (t+4)) (q : Quote B x (t+4)) (ha : 0 < a) (hb : 0 < b)
    (al : log a ≤ x) (bl : log b ≤ x) (one : 1 ≤ x) :
    Quote (Trial.mend a A b B) (8*x) t := by
  have e : Quote (a • 𝟙 _ - A) (0+x+x+1) (t+4-1) := by
    rw [sub_eq_add_neg]
    exact ((Quote.id le_rfl).nsmul ha al).add p.neg
  have r := (q.mono le_rfl (by linarith)).comp e
  have s := ((p.nsmul hb bl).mono le_rfl (by linarith)).add r
  exact (s.comp (q.mono le_rfl (by linarith))).mono (by linarith) (by linarith)

namespace Kit.Scene
variable {K : Kit C}
omit [Price C]

structure TestRun (s : K.Scene) (β : ℝ) (N : K.Test) (ε : ℝ) (a : ℕ) (A : s.band ⟶ s.band) :
    Prop where
  supp : K.Supp s.x s.y A
  pre : A ≫ K.crop s.x s.p s.z s.p (K.mass s.b) = a • K.crop s.x s.p s.z s.p (K.mass s.b)
  early : K.crop s.x (s.critical β) s.z s.p s.z ≫ A = 0
  send : K.Error N A ⊤ s.view ε
  kill : K.Error N (a • 𝟙 _ - A) s.view ⊥ ε

namespace TestRun

variable {s : K.Scene} {A B : s.band ⟶ s.band} {a b : ℕ} {β ε : ℝ} {N : K.Test}

lemma exacting (h : s.TestRun β N ε a A) (law : K.Laws) (g : s.Repro β b B) :
    s.Repro β (a*b^2) (mend a A b B) := by
  have supp := law.supp_crop s.pair s.p s.z s.p s.z
  rw [crop_self] at supp
  refine ⟨⟨?_, .comp .top g.1.send, ?_, ?_⟩,law.supp_comp
    (law.supp_add (law.supp_nsmul h.supp b) (law.supp_comp g.2
      (law.supp_sub (law.supp_nsmul supp a) h.supp))) g.2⟩
  · rw [mend,Category.assoc,g.1.pre, comp_nsmul,add_comp,nsmul_comp,h.pre,Category.assoc,
      sub_comp,nsmul_comp,Category.id_comp,h.pre,sub_self,Limits.comp_zero,add_zero,
      ← smul_assoc,← smul_assoc]
    congr 1
    simp; ring
  · have e : (a*b^2) • 𝟙 _ - mend a A b B =
        (a*b) • (b • 𝟙 _ - B) + (b • 𝟙 _ - B) ≫ (a • 𝟙 _ - A) ≫ B := by
      rw [← Category.assoc,sub_comp,nsmul_comp,Category.id_comp,smul_sub,← mul_smul,
        sq,← mul_assoc,smul_sub,← mul_smul,mul_comm b a,sub_sub, sub_comp,nsmul_comp,
        Category.id_comp,sub_add_sub_cancel]
      rfl
    rw [e]
    exact (g.1.kill.nsmul _).add (g.1.kill.comp .bot)
  · rw [mend,← Category.assoc,comp_add,comp_nsmul,h.early,smul_zero,zero_add,
      ← Category.assoc,g.1.early,Limits.zero_comp,Limits.zero_comp]

lemma error (h : s.TestRun β N ε a A) (g : s.Repro β b B) :
    K.Error N (mend a A b B - b^2 • A) ⊤ ⊥ (ε + ε) := by
  have e : mend a A b B - b^2 • A =
      -(b • (A ≫ (b • 𝟙 _ - B))) + B ≫ (a • 𝟙 _ - A) ≫ B := by
    rw [comp_sub,comp_nsmul,Category.comp_id,smul_sub,← mul_smul,mend,add_comp,nsmul_comp,
      Category.assoc,sq]
    abel
  rw [e]
  exact ((h.send.post g.1.kill).nsmul b).neg.add ((h.kill.post_bot B).pre g.1.send)

end TestRun
end Kit.Scene

namespace Kit

/-- Sensor test at each size, and a criterion on ordinary families.
At large sizes, a sufficiently small residue at the test forces
a price bound with zero log radius. -/
structure Clears (K : Kit C) (N : ℝ → K.Test) : Prop where
  size (v) : 1 ≤ v → K.testSize (N v) ≤ exp (2*v)
  clean {I : Type} {v : I → ℝ} (hv : ∀ i, 1 ≤ v i)
      (s : I → K.Scene) (fit : ∀ i, (s i).Fits (v i))
      {f : ∀ i, (s i).band ⟶ (s i).band}
      (ord : Ordinary v f)
      {M : ℝ} (m : 1 ≤ M) :
    ∃ V, ∀ i, V ≤ v i →
      K.Error (N (v i)) (f i) ⊤ ⊥ (exp (-((2*M+40)*v i))) →
      Quote (f i) 0 (M*v i)

/-- Band-center and dial requests to price simultaneously. -/
structure Match (K : Kit C) (β : ℝ) where
  d : Dial
  s : K.Scene
  ok : s.Center β d.v

variable {K : Kit C} {β δ : ℝ}

/-- Stock of trials at all sizes and terminal exact arrows. -/
structure Stock (K : Kit C) (N : ℝ → K.Test) (β δ : ℝ) where
  a : Dial → ℕ
  pos (d) : 0 < a d
  c : ℝ
  big : 1 ≤ c
  fee (d) : log (a d) ≤ c * d.v * d.r ^ δ
  R : Radius .lin
  run (x : K.Match β) (d : Dial) (le : 2*x.d.v ≤ d.v) :
    ∃ A, x.s.TestRun β (N x.d.v) (exp (-(2*d.v))) (a d) A ∧
      ∀ t, Quote A (d.v / (1+log d.r) * R.fee d.v t) t
  terminal (x : K.Match β) : x.s.band ⟶ x.s.band
  done (x : K.Match β) : x.s.Repro β 1 (terminal x)
  ordinary : Ordinary (fun x : K.Match β => x.d.v) terminal

lemma make_stocks (law : K.Laws) (trial : K.Yields .fast) (seed : K.Reach β id)
    {N} (guard : K.Clears N) :
    ∃ b, 2 ≤ b ∧ β ≤ b ∧ ∀ δ, 0 < δ → Nonempty (K.Stock N b δ) := by
  obtain ⟨k,hk,use⟩ := trial
  let b := max β k
  have bk : k ≤ b := le_max_right ..
  have low : β ≤ b := le_max_left ..
  refine ⟨b,hk.trans bk,low,fun δ pos => ?_⟩
  obtain ⟨R,c,hc,h⟩ := use b δ pos
  choose a ap fee run using fun d : Dial => h d.v d.r d.one d.rv
  obtain ⟨B,hB,o⟩ := seed.family
    (Control.of_fits law (fun x : K.Match b => x.ok.2))
    (Poly.const _ b) (fun x => x.ok.1.mono low le_rfl)
  refine ⟨⟨a,ap,c,hc,fee,R,?_,B,fun x => ⟨(hB x).1.mono x.s.pos low,(hB x).2⟩,o⟩⟩
  intro x d le
  have w := x.ok.1.mono bk le_rfl
  obtain ⟨A,s,p,pre,early,send,kill⟩ := run d x.s.pair
    ((guard.size _ x.d.size).trans (exp_le_exp.mpr le))
    (x.ok.2.mono (by linarith [x.d.size])) x.s.pos w.lo w.upper w.long
  refine ⟨A,⟨s,pre,?_,send, by simpa using kill.neg⟩,fun t => ⟨?_,p t⟩⟩
  · have hle : K.mass x.s.b + k*x.s.a ≤ x.s.critical b :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right bk x.s.pos.le)
    rw [← K.tail_tail _ hle, Category.assoc, early, Limits.comp_zero]
  · exact mul_nonneg (div_nonneg d.pos.le d.den_pos.le) (R.nonneg ..)

end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
