module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj.Pace
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Solo

/-!
# Probe letting a point on the disk vary after lag

At cost-parameter Q for lag contact; the solo is canonically fixed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Audio

open VTraj Filter FundamentalCurve

variable [GenericKit.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [Evaluators T.K]
  [Wires.ExtensionKit.{0,0}] {L : T.Lock} [L.CanFold]
  {S : Store.{0}} {Book : ChartBook S} {M : PackOn Book B.R.N}
  {J : Type} [Finite J] {I : Type} (w : Audio L)

@[instance_reducible] def probe (lamp : Lantern M w.V) (U : UFrame I) (y : J)
    (k : I → J → ℤ) (Q : I → ℝ) (pos : ∀ i, 0 < Q i)
    (z : I → Cyc.Pt w.d.p) : Sampling L M J U where
  song := w
  a := 1
  Λ := J → ℤ
  lag := (jet J).u
  k := id
  solo := w.r.solo y
  index := k
  Q := Q
  pos := pos
  z := z
  lamp := fun _ => lamp

theorem probe_good {A : T.Atlas} (hw : w.Good A)
    (lamp : Lantern M w.V) {U : UFrame I} (y : J) {x k Q z}
    (h : Pace U x k Q z) (pos) :
    (w.probe lamp U y k Q pos z).Good A (some x) y where
  song := hw
  tie := rfl
  escape := .of_escapes (jet J).escapes y
  placements := w.r.solo_ok y
  fog P hP := by
    have hu r : (w.probe lamp U y k Q pos z).q y r = r := by
      change r / Real.exp 0 = r
      rw [Real.exp_zero, div_one]
    simp only [hu] at hP
    refine h P (hP.mono fun l hl => ?_)
    filter_upwards [hl,eventually_gt_atTop (Cyc.v (Cyc.base w.d.p (l x)))] with r hr hr'
    obtain ⟨V,hV⟩ := mist_eq_fog hr'
    rw [hV]
    exact hr _ ⟨V.good, V.deep, V.pos, V.small, V.contact_iff⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Audio
