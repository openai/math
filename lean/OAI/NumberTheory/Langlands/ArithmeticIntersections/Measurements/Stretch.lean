module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas

/-! Dilation and stretching of trials. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Analysis.Langlands

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Arith
open scoped Ac NNReal


variable {N L I S : Type} {C : Ac.{0}} [Tensor C] {good : C → Prop}
variable {A B : Ports C} {F : Tensor.Format S I} {s : I → ℝ}
  {f : L → I → Mor A.obj B.obj}

lemma pf_map_map {X Y Z : Type} (G : Tensor.Format X I) (g : X → Y) (h : Y → Z) :
    (G.map g).map h = G.map (fun i => h (g i)) := by
  ext z i j
  exact ⟨fun k x he => k _ he _ rfl,
    fun k y hy x hx => k x ((congrArg h hx).trans hy)⟩

lemma Legal.slow (h : Legal good A B F s f) {t : ℝ} (ht : 0 ≤ t) :
    Legal good (A.mapTime (t * ·)) (B.mapTime (t * ·)) F (fun i => t * s i) f :=
  { h with
    scores := h.scores.mul t
    runs := fun l i => (h.runs l i).mapTime (r := (t * ·)) (fun _ _ k =>
      mul_le_mul_of_nonneg_left k ht) }

lemma Legal.dilateTrial {F : Tensor.Format (Book N) I} (h : Legal good A B F s f)
    {t : ℝ} (ht : 0 ≤ t) :
    Legal good (A.mapTime (t * ·)) (B.mapTime (t * ·))
      (F.map (Book.dilate t)) (fun i => t * s i) f :=
  { h.slow ht with scores := (h.scores.mul _).map _ }

lemma Legal.stretch {F : Tensor.Format (Book N) I} (h : Legal good A B F s f)
    (t : ℝ≥0) :
    Legal good (A.scale t) (B.scale t)
      (F.map (Book.dilate t)) (fun i => t * s i) f :=
  { h.dilateTrial t.prop with runs := fun l i => (h.runs l i).scale t }

namespace Trial

variable (x y : Trial (RayStar N) good L)

/-- Dilate (sites, times, scores). Does not scale colors. -/
abbrev dilated {t : ℝ} (ht : 0 ≤ t) : Trial (RayStar N) good L :=
  ⟨_,_,_,_,_, x.legal.dilateTrial ht⟩

/-- Stretch (sites, times, scores, colors). -/
def stretch (t : ℝ≥0) : Trial (RayStar N) good L :=
  ⟨_,_,_,_,_, x.legal.stretch t⟩

/-- Two trials with common entries and underlying ports. -/
lemma same [Finite I]
    {tin tin' tout tout' cin cin' cout cout'}
    {F G : Tensor.Format (Book N) I} {d : I → ℝ}
    {h : Legal good ((A.retime tin).recolor cin) ((B.retime tout).recolor cout) F s f}
    {h' : Legal good ((A.retime tin').recolor cin') ((B.retime tout').recolor cout') G d f}
    (hi : tin = tin') (ho : tout = tout')
    (hci : cin = cin') (hco : cout = cout')
    (hF : F = G) (hs : s = d) :
    mk _ _ _ _ _ h = mk _ _ _ _ _ h' := by
  subst_vars; rfl

lemma dilated_one : x.dilated zero_le_one = x := by
  refine same (A := x.A) (B := x.B) (tin := (x.A.mapTime (1 * ·)).time)
    (tout := (x.B.mapTime (1 * ·)).time) (h := x.legal.dilateTrial zero_le_one)
    (h' := x.legal) ?_ ?_ rfl rfl ?_ ?_
  · funext; simp [Ports.vectors_eq]
  · funext; simp [Ports.vectors_eq]
  · ext; simp
  · simp

lemma stretch_one : x.stretch 1 = x := by
  refine same (A := x.A) (B := x.B) (h := x.legal.stretch 1)
    (h' := x.legal) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [Ports.vectors_eq]
  · simp [Ports.vectors_eq]
  · simp [Ports.mapTime, Ports.vectors_eq]
  · simp [Ports.mapTime, Ports.vectors_eq]
  · ext; simp
  · simp

lemma stretch_mul (t) : (x.mul y).stretch t = (x.stretch t).mul (y.stretch t) := by
  simp only [stretch, mul]
  congr 1
  · ext
    exact ⟨fun h => ⟨fun _ he => (h _ he).1, fun _ he => (h _ he).2⟩,
      fun h _ he => ⟨h.1 _ he, h.2 _ he⟩⟩
  · simp [mul_add]

lemma stretch_twice (t u : ℝ≥0) :
    (x.stretch u).stretch t = x.stretch (t*u) := by
  simp only [stretch]
  apply same (A := x.A) (B := x.B)
  · simp [Ports.vectors_eq, Ports.scale, mul_assoc]
  · simp [Ports.vectors_eq, Ports.scale, mul_assoc]
  · simp [Ports.vectors_eq, Ports.scale, mul_assoc]
  · simp [Ports.vectors_eq, Ports.scale, mul_assoc]
  · rw [pf_map_map]
    exact congrArg (x.F.map) (funext (Book.dilate_dilate t.prop u))
  · simp [mul_assoc]

lemma stretch_paint (c t : ℝ≥0) :
    (x.paint c).stretch t = (x.dilated t.prop).paint (t*c) := by
  simp only [stretch, paint, dilated]
  apply same (A := x.A) (B := x.B)
  · rfl
  · rfl
  · simp [Ports.vectors_eq, Ports.paint]
  · simp [Ports.vectors_eq, Ports.paint]
  · rfl
  · rfl

end Trial

private lemma extend_scale_aux (r : ℝ) (hr : 0 < r) (x : WithBot ℝ) :
    wExtend ((r : WithBot ℝ)*x) = (r : EReal)*wExtend x := by
  cases x with
  | bot => rw [WithBot.mul_bot (by simpa using hr.ne'), wExtend_bot,
      EReal.mul_bot_of_pos (by simpa)]
  | coe => simp [← WithBot.coe_mul]

namespace Scene

variable [Finite L] (p : Scene C (RayStar N) good)

lemma price_stretch (hp : p.toPrice.Homogeneous good) (x : Trial (RayStar N) good L)
    {t : ℝ≥0} (ht : 0 < t) :
    (p.ofTrial (x.stretch t)).price = ((t : ℝ) : EReal) * (p.ofTrial x).price := by
  rw [price_ofTrial, price_ofTrial, ← extend_scale_aux (t : ℝ) ht]
  exact congrArg wExtend (hp.eq x.legal.total t ht)

lemma stretch_le (hp : p.toPrice.Homogeneous good)
    {x y : Trial (RayStar N) good L} (h : p.ofTrial x ≤ p.ofTrial y)
    {t : ℝ≥0} (ht : 0 < t) :
    p.ofTrial (x.stretch t) ≤ p.ofTrial (y.stretch t) := by
  refine p.le_iff.mpr fun z => ?_
  have hz : (z.stretch t⁻¹).stretch t = z := by
    rw [Trial.stretch_twice, mul_inv_cancel₀ ht.ne', Trial.stretch_one]
  rw [← hz, ← ofTrial_mul, ← ofTrial_mul, ← Trial.stretch_mul, ← Trial.stretch_mul,
    p.price_stretch hp _ ht, p.price_stretch hp _ ht, ofTrial_mul, ofTrial_mul]
  exact mul_le_mul_of_nonneg_left (p.le_iff.mp h _)
    (EReal.coe_nonneg.mpr t.prop)

end Scene

namespace Moving

variable (P : Moving C N L)

abbrev trial {x : P.Positions} (h : P.Valid good x) : Trial (RayStar N) good L :=
  ⟨_,_,_,_,_,P.legal h⟩

lemma valid_smul {x : P.Positions} (h : P.Valid good x) {t : ℝ} (ht : 0 ≤ t) :
    P.Valid good (t • x) := by
  have k := h.slow ht
  dsimp only [Ports.mapTime] at k
  rw [Ports.vectors_eq, Ports.vectors_eq] at k
  exact k

lemma trial_smul {x : P.Positions} (h : P.Valid good x) {t : ℝ} (ht : 0 ≤ t) :
    P.trial (P.valid_smul h ht) = (P.trial h).dilated ht := by
  refine Trial.same (A := P.A) (B := P.B)
    (tin := (t • x).tin) (tout := (t • x).tout)
    (tin' := Ports.vectors P.A.shape fun i => t * x.tin i)
    (tout' := Ports.vectors P.B.shape fun i => t * x.tout i)
    (cin := P.A.color) (cin' := P.A.color) (cout := P.B.color) (cout' := P.B.color)
    (h := P.legal (P.valid_smul h ht)) (h' := (P.legal h).dilateTrial ht)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact (Ports.vectors_eq _ _).symm
  · exact (Ports.vectors_eq _ _).symm
  · rfl
  · rfl
  · simp only [Config.format, pf_map_map]
    exact congrArg (P.F.map) (funext fun i => (Book.dilate_site ht (P.a i) (x.coord i)).symm)
  · rfl

end Moving

lemma Trial.exists_motion [Nontrivial N] (x : Trial (RayStar N) good L) :
    ∃ (P : Moving C N L) (z : P.Positions) (h : P.Valid good z), P.trial h = x := by
  have h (j : Book N) : ∃ a : Apt N, ∃ v, a.site v = j := by
    obtain ⟨a, ha, _⟩ := Book.exists_apt j j
    exact ⟨a, ha⟩
  choose a v ha using h
  let P : Moving C N L := ⟨x.A,x.B,Book N,x.I,x.F,a,x.f⟩
  let z : P.Positions := (x.A.time,x.B.time,v,x.s)
  have hv : P.Valid good z := x.legal
  refine ⟨P,z,hv,?_⟩
  refine Trial.same (A := x.A) (B := x.B) (h := P.legal hv) (h' := x.legal)
    rfl rfl rfl rfl ?_ rfl
  change x.F.map (fun j => (a j).site (v j)) = x.F
  ext; simp [ha]


lemma Scene.blend_dilated [Finite L] [Nontrivial N] (p : Scene C (RayStar N) good)
    (x : Trial (RayStar N) good L)
    {ι : Type} [Finite ι] (w : Weight ι) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (ht : 0 ≤ w.bary s) :
    p.Blend w (p.ofTrial (x.dilated ht)) (fun i => p.ofTrial (x.dilated (hs i))) := by
  obtain ⟨P,z,h,rfl⟩ := x.exists_motion
  simp_rw [← P.trial_smul h, p.ofTrial_eq]
  exact p.blend_moving w P _ (fun i => P.valid_smul h (hs i))
    (w.bary_map s (LinearMap.id.smulRight z)) (P.valid_smul h ht)

namespace PF.Station

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    {X : Roster B N} (S : Station X) [Finite L]

lemma render_dilated (x : Play B N L) {t : ℝ} (ht : 0 ≤ t) :
    S.render (x.dilated ht) = S.play x t :=
  rfl

lemma play_one (x : Play B N L) : S.play x 1 = S.render x := by
  erw [← render_dilated _ _ zero_le_one, Trial.dilated_one]

end PF.Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
