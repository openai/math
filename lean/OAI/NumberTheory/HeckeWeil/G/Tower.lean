module
public import OAI.NumberTheory.HeckeWeil.G.Pareto
public import OAI.NumberTheory.HeckeWeil.G.Install

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Web

namespace Scene

variable {P : Type} {ν : P → ℝ} {F : Frame} {A B : F}
variable {S T V : Scene ν F}

/-- A sequence installing new flips, and locking old queries. -/
structure Tower (ν : P → ℝ) (F : Frame) where
  node : ℕ → Scene ν F
  jump (n : ℕ) : Arrow (node n) (node (n + 1))
  pres (n : ℕ) : (jump n).Pres n
  installs (n : ℕ) : (jump n).Installs n
  lock (n : ℕ) : (jump n).Lock n

section
variable [RescaleAPI.{1}] [ResetAPI]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}] [SpectatorAPI]

lemma exists_tower (S : Scene ν F) :
    ∃ d : Tower ν F, Nonempty (Arrow S (d.node 0)) := by
  have step (n : ℕ) (S : Scene ν F) :
      ∃ T, ∃ a : Arrow S T, a.Pres n ∧ a.Installs n ∧ a.Lock n := by
    obtain ⟨V, b, hb, hl⟩ := Pareto.lock S n
    obtain ⟨T, c, hc, hi⟩ := exists_installs V n
    exact ⟨_, _, hb.trans hc, hi.pre b, hl.trans hc⟩
  choose N a p i l using step
  let D : ℕ → Scene ν F := Nat.rec S N
  exact ⟨⟨D, fun n => a n (D n), fun n => p n (D n), fun n => i n (D n),
    fun n => l n (D n)⟩, ⟨Arrow.refl S⟩⟩

end

namespace Tower

variable (d : Tower ν F) {n m : ℕ}

/-- Precompose with the arrows between levels. -/
def back (a : Arrow (d.node m) S) (h : n ≤ m) : Arrow (d.node n) S :=
  Nat.decreasingInduction (motive := fun n _ => Arrow (d.node n) S)
    (fun k _ => (d.jump k).trans) a h

lemma back_self (a : Arrow (d.node m) S) : d.back a le_rfl = a :=
  Nat.decreasingInduction_self ..

lemma back_jump (a : Arrow (d.node m) S) (h : n + 1 ≤ m) :
    d.back a (show n ≤ m by omega) = (d.jump n).trans (d.back a h) :=
  Nat.decreasingInduction_succ_left ..

lemma back_pres {a : Arrow (d.node m) S} (ha : a.Pres m) (h : n ≤ m) :
    (d.back a h).Pres n := by
  induction h using Nat.decreasingInduction with
  | self => rwa [back_self]
  | of_succ k h ih =>
    rw [d.back_jump _ h]
    exact (d.pres k).trans (ih.weaken (Nat.le_succ k))

lemma back_normal {a : Arrow (d.node m) S} (ha : a.White) (h : n ≤ m) :
    ∀ ⦃x : (d.node n).st.X ((d.node n).r A)⦄, Center x →
      Normal ((d.back a h).gen.pt x) := by
  induction h using Nat.decreasingInduction with
  | self => rw [back_self]; exact fun _ => ha.normal
  | of_succ k h ih =>
    rw [d.back_jump _ h]
    exact fun _ hx => ih ((d.jump k).gen.center hx)

/-- Cocone (compatibility on centers). -/
structure Cocone (T : Scene ν F) where
  leg (n : ℕ) : Arrow (d.node n) T
  pres (n : ℕ) : (leg n).Pres n
  gen (n : ℕ) {A : F} {x : (d.node n).st.X ((d.node n).r A)} (hx : Center x) :
    (leg (n + 1)).gen.pt ((d.jump n).gen.pt x) = (leg n).gen.pt x
  loc (n : ℕ) (v : P) {A : F} {x : (d.node n).st.Y v ((d.node n).r A)} (hx : Center x) :
    ((leg (n + 1)).loc v).pt (((d.jump n).loc v).pt x) = ((leg n).loc v).pt x

def Cocone.post {d : Tower ν F} (b : d.Cocone T) (a : Arrow T V) (ha : a.White) :
    d.Cocone V where
  leg n := (b.leg n).trans a
  pres n := (b.pres n).trans (fun _ _ => ha.sync _)
  gen n _ _ hx := congrArg a.gen.pt (b.gen n hx)
  loc n v _ _ hx := congrArg (a.loc v).pt (b.loc n v hx)

open Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.CAT UL
variable [RescaleAPI.{1}] [ResetAPI]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

lemma cocone : ∃ T, Nonempty (d.Cocone T) := by
  let U := Ultra.standard
  choose W w hw using fun (i : White.I) => exists_white (d.node i.down)
  let p (n : ℕ) : G.Patch U := ⟨fun i => n ≤ i.down, Ultra.down.eventually
    (eventually_ge_atTop n)⟩
  let a (n : ℕ) (i) (hi : p n i) := d.back (w i) (show n ≤ i.down from hi)
  choose b hb using fun (n : ℕ) => Ultra.exists_arrow_of_normal (p n) (a n) (by
    intro i hi A x hx
    exact d.back_normal (hw i) hi hx)
  refine ⟨_, ⟨b, ?_, ?_, ?_⟩⟩
  · exact fun n _ hm => (hb n).sync (.of_forall fun i hi =>
      d.back_pres (a := w i) (fun _ _ => (hw i).sync _) hi hm)
  · intro n A x hx
    refine Region.ext <| ((hb (n + 1)).gen ((d.jump n).gen.center hx)).eq_of_ae
      ((hb n).gen hx) ?_
    filter_upwards [(p (n + 1)).often, (p n).often] with i hi him
    simp only [Ultra.aGen, dite_eq_left hi, dite_eq_left him, a, d.back_jump _ hi]
    rfl
  · intro n v A x hx
    refine ((hb (n + 1)).loc v (((d.jump n).loc v).center hx)).eq_of_ae
      ((hb n).loc v hx) ?_
    filter_upwards [(p (n + 1)).often, (p n).often] with i hi him
    simp only [Ultra.aLoc, dite_eq_left hi, dite_eq_left him, a, d.back_jump _ hi]
    rfl

end OAI.NumberTheory.HeckeWeil.G.Scene.Tower
