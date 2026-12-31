module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.FlyAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Trip.Watch

/-! A bounded auditorium as watch. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Studio Gait Filter
open scoped NNReal _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {J : Type}
  {D : Cadre K} {dye : D.Pigment} (B : Braid D dye)
  (T : TanShift D.E) (S : Finset (Place ℚ))

structure Skies : Prop where
  ok : B.Endorsed T
  sane : dye.OK
  cut {d : Desk K} : d.Plays D S → ∀ {x} {z : d.Ray B T x},
    d.Clips B T x z → ∀ {i k : ℕ}, i ≤ k →
      B.cut T (d.sun x k) (d.sun x i) (spur (d.sun x k) x i)
        (d.crop B T x k z) = d.crop B T x i z
  tame {d : Desk K} : d.Plays D S → ∀ {x} {z : d.Ray B T x},
    (∀ k, z k ∈ (B.cloud T _).tame) → ∀ i : ℕ,
      d.crop B T x i z ∈ (B.cloud T _).tame


section

variable (d : Desk K)

lemma lamp_act (x h : ℕ) (z : Screen d B T J) (j : J) (a : T.target.M) :
    lamp d B T x h (a • z) j = a • lamp d B T x h z j :=
  act_map (d.crop B T x h) a (fun k => z x k j)

lemma marked_act (x y h : ℕ) (z : Screen d B T J) (j : J) (a : T.target.M) :
    marked d B T x y h (a • z) j = a • marked d B T x y h z j := by
  rw [marked,lamp_act,act_map]
  rfl

variable {B T d} {z : Screen d B T J} {x : ℕ}

lemma dark.act (h : dark d B T x z) (a : T.target.M) : dark d B T x (a • z) :=
  fun j => (h j).smul a

lemma shelter.act {r} (h : shelter d B T x r z) (a : T.target.M) :
    shelter d B T x r (a • z) := fun i hi j => by
  rw [lamp_act]
  exact Within.act (h i hi j) _

end

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K] [Fintype J]

variable {B T S} {rad : Echo.Radar K J}

lemma lamp_tame (sky : Skies B T S)
    {d : Desk K} (pl : d.Plays D S) {A} {z : Screen d B T J}
    (h : z ∈ ((d.orchestra B T rad).auditorium A).tame)
    (x i : ℕ) :
    lamp d B T x i z ∈ (ACloud.pi (fun _ => B.cloud T _)).tame := by
  refine ACloud.pi_tame_finite _ Finset.univ _ (fun j _ => ?_) ?_
  · exact sky.tame pl
      (z := fun k => z x k j) (fun k => (d.chord B T rad A ⟨z,h⟩ (x,k) j).2) i
  · simp

namespace Trip

variable (B T S rad) (t : Trip K)

structure Tower (A : Finset ℕ) : Prop where
  vld : t.Valid D.b
  plays : t.d.Plays D S
  x : t.x ∈ A
  y : t.y ∈ A
  ready : (t.d.concerto B T rad).Ready A (tests 0.06)

abbrev hall (A : Finset ℕ) : ACloud T.target (Screen t.d B T J) :=
  (t.d.orchestra B T rad).auditorium A

variable {B T S rad t} {A}
  (tower : t.Tower B T S rad A)

namespace Tower

include tower

lemma ball (b) :
    (t.hall B T rad A).ball b =
      (t.d.concerto B T rad).Ball A (tests 0.06) b :=
  tower.ready.ball b

lemma clips {b z} (hz : z ∈ (t.hall B T rad A).ball b)
    (x) (j : J) :
    t.d.Clips B T x (fun k => z x k j) := by
  rw [tower.ball] at hz
  let C := t.d.concerto B T rad
  have h := (C.tune_ball.mp (C.stage_ball.mp hz.1 x)).2
  intro _ _ le
  exact congrFun (h le) j

def loft (sky : Skies B T S) (b : ℝ≥0) : t.Watch B T J (Screen t.d B T J) where
  eye i k z j := lamp t.d B T i k z j
  act a i l z j := lamp_act B T t.d i l z j a
  safe := {z | z ∈ (t.hall B T rad A).ball b ∧
    dark t.d B T t.x z ∧ dark t.d B T t.y z}
  stable a _ h := ⟨(t.hall B T rad A).stable b a h.1,h.2.1.act a,h.2.2.act a⟩
  pull _ h i _ _ le j := sky.cut tower.plays (tower.clips h.1 i j) le

end Tower
end Trip

lemma insist {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
    {A : ACloud E X} {x} (h : x ∈ A.tame)
    {c : ℝ} {P : E.M → Prop}
    (f : ∀ b a, a • x ∈ A.ball b → E.Force c (fun d => P (d*a))) :
    E.Force c P := by
  have l : Tendsto (fun e => e+c) (𝓝[>] (0:ℝ)) (𝓝 c) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
      ((show Tendsto id (𝓝 (0:ℝ)) _ from tendsto_id).add_const c))
  have ev : ∀ᶠ e in 𝓝[>] (0:ℝ), E.Force (e+c) P := by
    filter_upwards [self_mem_nhdsWithin] with e he
    obtain ⟨b,g⟩ := A.mem_tame.mp h _ (ENNReal.ofReal_pos.mpr he)
    exact Point.Force.bind ⟨le_of_lt he,g⟩ (f b)
  exact ⟨ge_of_tendsto l (ev.mono fun _ h => h.1),
    ge_of_tendsto (ENNReal.tendsto_ofReal l) (ev.mono fun _ h => h.2)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
