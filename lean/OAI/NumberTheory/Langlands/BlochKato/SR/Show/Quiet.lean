module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Show.Burst
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.Probability.Langlands.Cov.Order
import OAI.NumberTheory.Langlands.BlochKato.SR.Show.Solist

/-!
# Cold wire

Solo private echo. At the arena seat use paired marker insertions.
One invisible column forces response small if private marker log is low.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

open EN Lab Cal _root_.MeasureTheory Filter
open scoped Topology GroupTheory.Langlands.FastLie

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}


open scoped _root_.Matrix ComplexOrder _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Flies

namespace Recital

open Probability.Langlands

abbrev PairIndex n := Entries n ⊕ Entries n

variable (s : Solo T)
abbrev meterRack := s.poster.meter.kit n
abbrev both := s.kit.sum (meterRack s)
abbrev nilJoin := (Join.nil s.kit).swap

abbrev plate i : Gate
    ((T.reg i T.nil).lab.prod (Cal.Strip (T.Letter i) (PairIndex n)))
    (T.plus i s.kit).lab :=
  ((Gate.refl _).prod (Cal.Strip.sew ..).symm).trans <|
    (Gate.assoc ..).symm.trans ((T.pack i (nilJoin s)).prod (.refl _))

abbrev socket i : Port (T.plus i s.kit) (PairIndex n) (T.Letter i) :=
  Port.right.pull (plate s i).symm.toEquiv

lemma shift (i x v) :
    (socket s i).shift x v =
      ((x.1.1,x.1.2 + v ∘ Sum.inl),x.2 + v ∘ Sum.inr) := rfl

lemma move i : Moves (T.plus i s.kit) (socket s i) :=
  fun v => ⟨((0,v ∘ Sum.inl), v ∘ Sum.inr),fun x =>
    Prod.ext (Prod.ext (add_zero x.1.1).symm rfl) rfl⟩

abbrev raw := Show.seat s.A (s.A.g.o T.nil)
abbrev set : T.Rep s.kit := fun i => T.ins i (nilJoin s) (raw s i) 1


abbrev strikeState i (P : Cov.Point (PairIndex n)) :=
  push (plate s i) (raw s i ⊗ₑ T.chart i (both s) P)

abbrev level (n) (r : ℝ) : PairIndex n → ℝ := Sum.elim 0 (fun _ => r)

lemma strike_diag i r :
    strikeState s i (Cov.diag (level n r)) =
      dial (set s) (atLog s.poster.meter r) i := by
  have e (Q) : T.chart i (both s) (Cov.Point.prod 1 Q) =
      push (Cal.Strip.sew ..)
        (T.chart i s.kit 1 ⊗ₑ T.chart i (meterRack s) Q) :=
    (T.loom i).split ..
  rw [level, ← Cov.prod_diag,Cov.diag_zero,strikeState,e,plate,push_trans,push_prod,
    push_symm_push,push_refl,push_trans,push_assoc_symm,push_prod,push_refl]
  rfl


abbrev minus (R : Type) [CommRing R] (n : ℕ) :
    Matrix (PairIndex n) (Entries n) R :=
  tail R Sum.inr - tail R Sum.inl

lemma inject_minus (R : Type) [CommRing R] (n : ℕ) (v : Entries n → R) :
    minus R n *ᵥ v = Sum.elim (-v) v := by
  funext i
  cases i <;> simp [minus, tail, Matrix.mulVec, dotProduct,
    Matrix.one_apply]

lemma mute_read i g x v :
    s.read i g ((socket s i).shift x (minus (T.Letter i) n *ᵥ v)) = s.read i g x := by
  rw [inject_minus,shift]
  unfold Solo.read
  change ?_ + (x.1.2 + -v) + (x.2 + v) = _
  abel

lemma mute j i z x v :
    noteLeg s.poster j i z x ((socket s i).shift x (minus (T.Letter i) n *ᵥ v)) = 0 := by
  change _ * Tone.single (A := (T.plus i s.kit).lab) (s.read i _) 1 x _ = 0
  rw [Tone.single, ite_eq_left (mute_read ..).symm, mul_zero]

lemma wire {I : Type} {U : UFrame I} (l : Lantern T U) :
    l.circuit (meterRack s).stack (both s).stack (fun i => minus (l.Letter i) n)
      ((sel Sum.inr - (1:Cap n) * sel Sum.inl)ᴴ) := by
  have m : l.circuit (meterRack s).stack s.kit.stack 1 1 := l.level s.o (.central _) 1 s.l
  have colR := tail_cable l (Stack.maps_inr s.kit.stack (meterRack s).stack)
  have colL := l.circuit.mul (tail_cable l (Stack.maps_inl s.kit.stack (meterRack s).stack)) m
  refine l.circuit.congr (l.circuit.sub colR colL) (Eventually.of_forall fun i => ?_) ?_
  · rw [Pi.one_apply,Matrix.mul_one]
    rfl
  · rw [Matrix.one_mul,Matrix.mul_one,Matrix.conjTranspose_sub]
    rfl

lemma right_rate {a} {F : Cov.Point (PairIndex n) → ℝ} {d}
    (h : Readout a F d) (r : ℝ) :
    HasDerivAt (fun x => F (Cov.diag (level n (r-x))) * a)
      (tally a F (level n r) Sum.inr) 0 := by
  have eq (x : ℝ) : level n (r-x) = level n r - x • level n 1 := by
    funext i
    cases i <;> simp [level]
  simp_rw [eq]
  convert h.rate (level n r) (level n 1) using 1
  simp [Fintype.sum_sum_type,tally,ink,level]


lemma cold [Hearing] [Compression] (q : Warmup s.A) (ha : 0 < s.α) (r) (j) (w : (booth s j).Spot) :
    bpm s j w r ≤ heat s j w * weight 0 r (1 : Cap n) := by
  let b := booth s j
  let t := noteLeg s.poster j
  let l := b.lamp w
  have valid : b.vigil.Valid := q.legVigil ..
  have badge := (Launch.bill s q.toRunning ha.le).badge j
  have fit := Bus.song_fit valid badge w (fun i => socket s i.1) (fun _ => move s _)
  let F := l.snap (fun i => strikeState s i.1) (b.song w t)
  have m := (valid.spot w).gate (both s).stack (fun i => raw s i.1) (fun i => plate s i.1)
  have resp : Reaction l.circuit (both s).stack (fun i => socket s i.1) (b.song w t)
      (heat s j w) F := m.response fit
  have pos := (valid.spot w).rate.pos
  have read := readout resp pos

  let M := atLog s.poster.meter r
  have e x :
      b.heard t w (dial (set s) M) (dial (set s) (warmBy M x)) =
      F (Cov.diag (level n (r-x))) * speed n - F (Cov.diag (level n r)) * speed n := by
    refine w.eval_eq ((m.sees fit.toModerate (Cov.diag (level n r))
      (Cov.diag (level n (r-x)))).congr fun i => ?_)
    change l.w.K (b.song w t) i (strikeState s i.1 _) - l.w.K (b.song w t) i (strikeState s i.1 _) = _
    rw [strike_diag,strike_diag]
    rfl

  have sep : Apart T (set s) (seat s) 0 := by
    have z := q.ins (nilJoin s) (s.A.g.o T.nil) 1
    rw [q.law.ins_o] at z
    exact z
  have eq : bpm s j w r = tally (speed n) F (level n r) Sum.inr := by
    refine ((q.leg ..).beat_close badge _ M sep w).trans ?_
    change b.beat t w (set s) M = _
    simp only [Bus.beat,e]
    exact ((right_rate read r).sub_const _).deriv
  have h := tally_upper resp pos (z := level n r)
    (a := Sum.inr) (b := Sum.inl) (s := r) (u := 0)
    (fun _ => rfl) (fun _ => rfl) (wire s l)
    (fun _ ht => Eventually.of_forall fun _ _ _ => (mute ..).trans_le ht.le)
  rw [eq,mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left
    (read.cap ((mul_comm ..).trans (speed_one T)) _ _) (weight_nonneg ..))


variable [Hearing] [Compression]

lemma play {Y : Sky T} (e : Entree Y) : Start Y := by
  intro δ hd α ha
  obtain ⟨r,rh⟩ := light_weight n (by positivity : 0 < δ/(4*α))
  refine ⟨r,fun b c => ?_⟩
  obtain ⟨cut,h⟩ := silence T b c (by positivity : 0 < δ/2/(2*α))
  refine ⟨cut,?_⟩
  rintro p s seat room rfl rfl rfl far
  have q := seat.symm ▸ e.intro p
  constructor
  · intro j w
    exact (cold s q ha r j w).trans (mul_le_mul_of_nonneg_left rh
      (((Launch.bill s q.toRunning ha.le).badge j).val_nonneg w))
  · intro N j
    refine blast s N j q.toGood ha room (fun z hz => ?_)
    rw [← le_div_iff₀ (by positivity)]
    apply h
    exact le_neg.mpr (hz.trans far)

end Recital

theorem red_from [Hearing] [Compression] (h : Solist) : Red := by
  intro K _ _ _ n m B S T Y ready
  have e := entree ready
  exact ⟨(h ready).1 (Recital.cue e (travels (e.intro 0).toRunning) (Recital.play e)),
    fun priv => (h ready).2 (Chorale.chorus e priv (Chorale.play ready.toStable))⟩

theorem red [Hearing] [Compression] [Assay.Law] : Red :=
  red_from solist

end OAI.NumberTheory.Langlands.BlochKato.SR.Show
