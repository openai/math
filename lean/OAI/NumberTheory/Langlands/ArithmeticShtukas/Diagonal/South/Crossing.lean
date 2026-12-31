module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Plate
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling.Fog
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Match
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition

/-! # Lower calibration by exact slot crossings -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
open Weather ArithmeticIntersections
open FundamentalCurve Filter Topology
open scoped Ac

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [Evaluators T.K]
    {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
    {L : T.Lock} {J I : Type} [Finite J]
    {A : T.Atlas} {x : Option J} {y : J} {U : UFrame I}
    {s : Sampling L M J U} (h : s.Good A x y)

variable [Serre.Available.{0}] [Brew] {J' : Type} [Finite J']
    {G H : Stock B.R.N.op (Slots.store κ)}
    {g : Console M.op (L.prod (Option J)).op G}
    {k : Console M.op (L.prod J').op H}
    {r : (L.prod (Option J)).Spec (L.prod J')} {ι : J' ↪ Option J}
    {w : s.breeze.Air G H} (fw : s.breeze.Forecast g k r (L.reindex ι) w)
variable (ne : x ≠ some y)
include h fw ne

private theorem cross_after {i j : Box (1/50)}
    (hb : i.band = j.band) (hi : i.age < j.age)
    {S : Set T.K} (hs : MeasurableSet S) (hm : ∀ a ∈ L.H, ∀ b, b*a ∈ S ↔ b ∈ S)
    {c} (fit : s.song.d.P * j.age < c)
    (n : (A.tape.T c).Neutral) (p q : L.unary.pred n.inN)
    (hp : L.ambient (L.shift (s.a y) p) = A.label.kernel c (i.bar hs))
    (hq : L.ambient (L.shift (s.a y) q) = A.label.kernel c (j.bar hs))
    {d} (hd : 0 < d) (ds : d * Real.exp (s.a y).1.toAdd < (j.age - i.age)*j.band.lower) :
    w.cut d (bare g (L.axis x p)) ≤ w.cut d (bare g (L.axis (some y) q)) := by
  apply crossing fw hd
  obtain ⟨_,_,f⟩ := h.song
  filter_upwards [h.earlier p ne, h.later q, h.contact] with t a b contact
  have pos := mul_pos (s.pos t) hd
  have sd : s.Q t * d < (j.age - i.age)*j.band.lower * s.q y (s.Q t) := by
    rw [Sampling.q, ← mul_div_assoc]
    refine (lt_div_iff₀ (Real.exp_pos _)).mpr ?_
    rw [mul_assoc, mul_comm _ (s.Q t)]
    exact mul_lt_mul_of_pos_left ds (s.pos t)
  change s.read t d _ ≤ s.read t d _
  erw [Sampling.read, Sampling.read, a, b, f.swing, f.swing]
  let e := Recording.window f.good
  exact f.rhythm (s.z t).property (s.post x (s.index t)).property contact.1 hb hi hs
    (fun _ h => hm _ (f.good h)) fit n (e (L.shift (s.a y) q))
    (e (L.shift (s.a y) p)) hq hp pos sd

theorem mask (one : s.a y = 1) : Masked A x (some y) g w := by
  refine ⟨s.song.d.P, ?_⟩
  intro j i hb hi S hs hm c fit n q p hq hp d hd lt
  apply cross_after h fw ne hb hi hs hm fit n p q _ _ hd
  · simpa [one] using lt
  · simpa [one] using hp
  · simpa [one] using hq

theorem edge [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI] [A.Valid]
    {i j : Box (1/50)} (hb : i.band = j.band) (hi : i.age < j.age)
    {c} (fit : s.song.d.P * j.age < c) (hc : 0 ≤ c)
    {d} (hd : 0 < d) (lt : d < (j.age - i.age)*j.band.lower) :
    w.cut d (bare g (L.axis x (plate L A hc i))) ≤
      w.cut d (bare g (L.axis (some y) (plate L A hc j))) := by
  let t := (s.a y).1.toAdd
  have bands : (i.shift t).band = (j.shift t).band := by simp [Box.shift,hb]
  apply cross_after h fw ne bands hi MeasurableSet.univ (by simp) fit
    (A.tapeValid.neutral hc) _ _ _ _ hd
  · change _ < (j.age - i.age) * (j.band.shift t).lower
    rw [FBand.shift_lower, ← mul_assoc]
    exact mul_lt_mul_of_pos_right lt (Real.exp_pos _)
  · rw [shift, ambient]
    rfl
  · rw [shift, ambient]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
