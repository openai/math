module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Tracing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Perch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Kick

/-!
# Tracing a shot
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink

open ED Scale Filter Horizontal
open Y hiding badge

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {A : Aura K} {R : Rates K} {χ : Chime K d}
variable (r : A.Rink R χ)
variable (I : Batch)
variable (x : ℕ)
variable (p : d → GaussRat)
variable (v : Place ℚ)
variable (u : RowSeq I ℝ)
variable (t : A.T.Obj (A.volley I))

def ray : A.Tracing I := fun ω i =>
  r.hit _ x p v (u _ i) (A.T.rep t ω i)

variable {r I x p v u} {h : HB I}

variable (hx : r.active x) (hp : OnPitch χ p)
variable (hh : 1 ≤ h) (hu : Draw h u)

include hh hu

lemma perch_lane : r.Lane I x v u (banner x v u) where
  qp := hu.qp
  ok := by
    filter_upwards [(HB.draw_one.le hu).mp hh] with _ hn i using ⟨hn _,rfl⟩

variable (s : A.StageLights R) (q : QBatch I)

include hx hp

lemma throw_trace :
    let tab := A.perch_table (x := x) (v := v) hh hu
    s.Traces q tab
      ((s.readEtch q tab).symm
        (r.throwMap I x p v u _ t))
      (r.ray I x p v u t) := by
  refine (s.traces_symm q _ _).like ?_
  exact throwMap_ae (v := v) hx hp (perch_lane hh hu) t

variable {t}
omit hx hp hh in
lemma follow_ray {u' : RowSeq I ℝ} (hu' : Draw h u')
    {i : HD I K} {f g} {ta : A.Tableau i f} (tb : A.Tableau i g) {y}
    (k : s.Traces q ta y (r.ray I x p v u t)) :
    s.Traces q tb y (r.ray I x p v u' t) := by
  refine (k.rise tb le_rfl).like ?_
  filter_upwards [A.T.eventually ((hu.eq hu').mp rfl)] with ω hw j
  unfold ray
  rw [hw]

variable {k : HB I} {w : RowSeq I ℝ}

lemma ray_gap (hk : h ≤ k) (hw : Draw k w) :
    ∀ᶠ ω in A.T.env, ∀ i, r.ray I x p v w t ω i - r.ray I x p v u t ω i ∈
      A.D.X (dark _) ((banner (K := K) x v w (A.T.idx ω) i -
        pennon x v u _ i).1) := by
  filter_upwards [A.T.eventually ((HB.draw_one.le hu).mp hh),
    A.T.eventually ((hu.le hw).mp hk)] with ω hi hk i
  exact (r.laws _).plays.compat hx hp (flash_pos _) v (hi i) (hk i) _

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink
