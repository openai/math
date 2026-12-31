module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Skies
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom

/-! Clearance suffices for Flightpath. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Studio Gait Filter
open scoped NNReal _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {J : Type}
  {D : Cadre K} {dye : D.Pigment} (B : Braid D dye)
  (T : TanShift D.E) (S : Finset (Place ℚ))

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K] [Fintype J]
variable {epochIndex : Unit} [epoch : Epoch epochIndex]

variable (rad : Echo.Radar K J)
  (sky : Skies B T S)
  (U : Scale.Zoom T.target)

namespace Trip.Tower

variable {B T S rad} {t : Trip K} {A : Finset ℕ}

def Clear (w : t.Tower B T S rad A) : Prop :=
  ∀ b, (w.loft sky b).Permit U (fun n => Fin (n+1))

variable {sky U} {w : t.Tower B T S rad A}

lemma Clear.perform (c : w.Clear sky U)
    {z} (hz : z ∈ (t.hall B T rad A).tame)
    (dx : dark t.d B T t.x z) (dy : dark t.d B T t.y z)
    (growth : shelter t.d B T t.y (t.a*t.r) z)
    (crude : ∀ j, Within B T t.R (marked t.d B T t.x t.y t.h z j)) :
    T.target.Force (t.due D.b (Fintype.card J) B.loudness) (fun a => ∀ j,
      Within B T (t.estimate B.loudness) (a • marked t.d B T t.x t.y t.h z j)) := by
  refine insist hz (fun b a bu => ?_)
  let W := w.loft sky b
  have r : W.Ready (a • z) := by
    refine ⟨⟨bu,dx.act a,dy.act a⟩, fun j => ?_, growth.act a⟩
    rw [W.center_act]
    exact (crude j).act _
  have size : ∀ᶠ n in Scale.uf.f, n+1 ≤ Nat.card (Fin (n+1)) := by simp
  exact (W.fly sky.ok w.vld sky.sane size (c b) r).imp fun e h j => by
    have h := h j
    rw [← mul_smul,W.center_act] at h
    exact h


lemma Clear.perform_full (c : w.Clear sky U) (one : t.μ = 1)
    {z} (hz : z ∈ (t.hall B T rad A).tame)
    (dx : dark t.d B T t.x z) (dy : dark t.d B T t.y z)
    (growth : shelter t.d B T t.y (t.a*t.r) z)
    (crude : ∀ j, Within B T t.R (lamp t.d B T t.x t.h z j)) :
    T.target.Force (t.due D.b (Fintype.card J) B.loudness) (fun a => ∀ j,
      Within B T (t.estimate B.loudness) (a • lamp t.d B T t.x t.h z j)) := by
  have l := Stair.level sky.ok w.vld.port (w.vld.full one).symm
  refine (c.perform hz dx dy growth (fun j => (l _ _).mpr (crude j))).imp fun a h j => ?_
  apply (l _ _).mp
  erw [act_map]
  exact h j

end Trip.Tower

def Clearance : Prop :=
  ∀ a μ : ℝ, 1 ≤ a → 0 < μ → μ ≤ 1 → ∃ C : ℕ,
    ∀ (t : Trip K), t.a = a → t.μ = μ → t.C = C →
      ∀ {A} (w : t.Tower B T S rad A), w.Clear sky U

variable {B T S rad sky U}

theorem Clearance.fly (c : Clearance B T S rad sky U) : Flightpath B T S rad where
  long {a V} ha _ := by
    obtain ⟨C,all⟩ := c a 1 ha zero_lt_one le_rfl
    obtain ⟨L,good,bound⟩ := long_roof (Fintype.card J) B.loudness C V
    refine ⟨L,good,?_⟩
    intro d A x y h H z pl ax ay ne wx wy ph nh vol ready hz dx dy growth
    refine insist (lamp_tame sky pl hz x h) ?_
    intro b m fee
    let t : Trip K := ⟨d,x,y,h,a,1,C,1,max 1 b,H⟩
    have v : t.Valid D.b :=
      ⟨pl.b,pl.toValid,ne,ph,wx,wy.ge,fun _ => wy,ha,
        zero_lt_one,le_rfl,zero_lt_one,le_max_left ..,nh⟩
    have w : t.Tower B T S rad A := ⟨v,pl,ax,ay,ready⟩
    have pay : shelter t.d B T t.y (t.a*t.r) (m • z) := by
      rw [show t.r=1 from rfl, mul_one]
      exact growth.act m
    have zm : m • z ∈ (t.hall B T rad A).tame :=
      (t.hall B T rad A).tame.smul_mem (T.target.of m) hz
    have crude (j) : Within B T t.R (lamp d B T x h (m • z) j) := by
      rw [lamp_act]
      apply Within.mono _ (le_max_right 1 (b:ℝ))
      rw [Within, show (b:ℝ).toNNReal = b by simp]
      exact fee j
    have paid := (all t rfl rfl rfl w).perform_full rfl zm (dx.act m) (dy.act m) pay crude
    have vol : boxVol D.b t.τ ≤ V*h := by rw [v.full rfl]; exact vol
    obtain ⟨due,hi⟩ := bound (s := t.s) (R := t.R) (zero_le_one.trans v.unit)
      (by positivity) vol nh
    exact (paid.mono due).imp fun a h' j => by
      rw [mul_smul, ←lamp_act]
      exact (h' j).mono hi
  back {a V ε} {h} ha hv pe ph := by
    obtain ⟨μ,pμ,lμ,pay⟩ := back_roof (Fintype.card J) B.loudness
      (by positivity : 0 ≤ V*h) (show 1 ≤ Real.sqrt h by simpa using ph) pe
    obtain ⟨C,all⟩ := c a μ ha pμ lμ.le
    obtain ⟨L,good,bound⟩ := pay C
    refine ⟨L,good,?_⟩
    intro d A x y r R z pl ax ay ne wx wy pr le vol ready hz dx dy growth crude
    let t : Trip K := ⟨d,y,x,h,a,μ,C,r,R,0⟩
    have v : t.Valid D.b :=
      ⟨pl.b,pl.toValid,ne.symm,ph,wy.ge,wx,fun f => (lμ.ne f).elim,ha,pμ,lμ.le,pr,le,le_rfl⟩
    have w : t.Tower B T S rad A := ⟨v,pl,ay,ax,ready⟩
    have paid := (all t rfl rfl rfl w).perform hz dy dx growth crude
    obtain ⟨due,hi⟩ := bound vol pr le
    exact (paid.mono due).imp fun _ h' j => (h' j).mono hi

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
