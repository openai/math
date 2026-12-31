module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Listen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Twine
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.WatchOps

/-!
# Encoder API

Encoding messages into lattice experiments with thermal noise.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab LatticeModifications Compression

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Geo finiteKit}
variable {M A : Lab finiteKit} {Λ : Period ι}

def wire {B : Lab finiteKit} (e : A ≃ B) : Gate A B := ⟨e,True.intro⟩

def stamp (Λ : Period ι) : Λ.rat →+ GG ι := Λ.ml.subtype.comp Λ.coords.symm.toAddMonoidHom

def Dial.talk (d : Dial ι H) (z : Watch Λ A) : A → d.D :=
  d.J.catalyst.q ∘ stamp Λ ∘ z.read

/-- Miss (catalyst reset discrepancy) bounded by e, uniformly after
arbitrary amplifications. -/
def Flush (d : Dial ι H) (z : Watch Λ A) (x : State H A) (e : ℝ) : Prop :=
  ∀ (C : ALab finiteKit) (s : State H C.lab), Caps C s 0 d.t →
    ∀ (f : Λ.rat →+ C) (Q : Lab finiteKit) (r : Q → C),
      (∀ {A : Lab finiteKit} (w : Watch Λ A) (y : State H A),
        Heard d.D (d.talk w) d.t d.x y →
        Heard C (fun i : A.prod Q => f (w.read i.1) + r i.2) d.t s (y ⊗ₑ anchor H Q d.t)) →
      dist (heat (.snd ..)
          (listen C (fun i : A.prod Q => f (z.read i.1) + r i.2) s) d.t)
        ((x ⊗ₑ anchor H Q d.t) ⊗ₑ anchor H C.lab d.t) ≤ e

/-- Wrap absorbs masks. -/
def Watch.Wrap (z : Watch Λ A) (R η : ℝ) : Prop :=
  ∀ {B : Lab finiteKit} (w : Watch Λ B), w.Bound R →
    ∃ e : Gate (A.prod B) (A.prod B),
      4 * √((FinLaw.unif (A.prod B)).entropy
        (fun i => (z.join w).read i - z.read (e i).1)) ≤ η

structure Board (ι : Type) [Fintype ι] (M A : Lab finiteKit) where
  b : Box ι
  smooth : Option (Smooth ι M)
  Q : Lab finiteKit
  V : Lab finiteKit

namespace Board
variable (s : Board ι M A)

abbrev N := s.b.noise.lab
abbrev ctl := (s.N.prod M).prod s.V
abbrev U := A.prod s.Q
abbrev braid : Braid := ⟨M,s.U,s.V⟩
abbrev loom (C : Lab finiteKit) := s.braid.loom C s.N

abbrev mold (H : Geo finiteKit) (t : ℝ) : State H s.ctl :=
  s.b.state H s.smooth t ⊗ₑ 0

abbrev latch := s.ctl → Equiv.Perm s.U
abbrev twist (f : s.latch) : Gate (s.ctl.prod s.U) (s.ctl.prod s.U) :=
  wire (Equiv.prodCongrRight f)

/-- Control and input, catalyst on the right. -/
def side (C : Lab finiteKit) :
    Gate (s.loom C).reg ((s.ctl.prod s.U).prod C) := wire
  ⟨fun ((a,n),m,u,v) => ((((n,m),v),u),a),
   fun ((((n,m),v),u),a) => ((a,n),m,u,v),fun _ => rfl,fun _ => rfl⟩

def inject (f : s.latch) (t : ℝ) (x : State H A) :=
  push (s.twist f).symm (s.mold H t ⊗ₑ x ⊗ₑ anchor H s.Q t)

def start (f : s.latch) (C : Lab finiteKit) (t : ℝ) (x : State H A) :=
  push (s.side C).symm (s.inject f t x ⊗ₑ anchor H C t)

end Board

structure Recipe (ι : Type) [Fintype ι] (M A : Lab finiteKit) where
  s : Board ι M A
  f : s.latch

def Loom.after : List Loom.Step := [.one,.two,.wash]

def Recipe.output (r : Recipe ι M A) (t : ℝ) (x : State H A) : State H M :=
  (r.s.loom finiteKit.unit).run Loom.after t (r.s.start r.f _ t x)

def Encoded (m : Msg ι Unit M) (j : Bow ι) (z : Watch Λ A) (r : Recipe ι M A) (η : ℝ) : Prop :=
  ∀ {H : Geo finiteKit} (d : Dial ι H) (w : ℝ), d.Good w → d.J.J = Λ.ml →
    ∀ (x : State H A) (e : ℝ), Flush d z x e →
      dist (j.live d m) (r.output d.t x) ≤ η * d.scale w + e

class EncoderAPI : Prop where
  build {ι : Type} [Fintype ι] [DecidableEq ι] (W : Width ι)
    {M : Lab finiteKit} {m : Msg ι Unit M} (hm : m.Valid)
    (v : Twine ι) {R η : ℝ} (hr : 0 ≤ R) (he : 0 < η) :
    ∃ (u : Twine ι) (S : ℝ), ∀ {Λ : Period ι}, IsML Λ.ml → Λ.Net R →
      ∀ {B : Lab finiteKit} (g : Watch Λ B), g.Bound R →
      ∃ (A : Lab finiteKit) (z : Watch Λ A) (r : Recipe ι M A),
        z.Bound S ∧ g.Grows z ∧ z.Wrap R η ∧ Encoded m ⟨u,v⟩ z r η

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Wiring certificate for an encoder
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab LatticeModifications Compression

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Geo finiteKit}
variable {M A : Lab finiteKit} {Λ : Period ι}

variable {Q : Lab finiteKit}

abbrev rack (m : Msg ι Unit M) (P : Pasture m.σ) (v : Twine ι)
    (A Q : Lab finiteKit) : Board ι M A :=
  ⟨P.b,m.smooth,Q,v.A⟩

def radio (z : Watch Λ A) (q : Q → GG ι) (i : A.prod Q) := stamp Λ (z.read i.1) + q i.2

abbrev Pasture.mix {m : Msg ι Unit M} (P : Pasture m.σ) (v : Twine ι)
    (n : Msg ι Unit (rack m P v A Q).braid.Y)
    (i : (rack m P v A Q).ctl × (A.prod Q)) :=
  n.m (i.1.1.2,i.2,i.1.2) + P.noise i.1.1.1

class DiagramAPI : Prop where
  encode {ι : Type} [Fintype ι] [DecidableEq ι] {M A Q : Lab finiteKit} {Λ : Period ι}
    {m : Msg ι Unit M} (hm : m.Valid) (j : Bow ι)
    {P : Pasture m.σ} {δ} (k : P.Ready δ)
    {n : Msg ι Unit (rack m P j.v A Q).braid.Y} (hit : P.Hit n)
    (p : Piece (A.prod Q) j.u.A) {e}
    (mend : Mend ((j.msg m).pull (Braid.side p (.all _)).y) n e)
    (z : Watch Λ A) {q : Q → GG ι} (rep : Transversal Λ.ml P.field q)
    (f : (rack m P j.v A Q).latch) {ρ}
    (hp : 4 * √((FinLaw.unif _).entropy (P.mix j.v n - fun i => radio z q (f i.1 i.2))) ≤ ρ) :
    Encoded m j z ⟨rack m P j.v A Q,f⟩ (tug ι e + sleeve ι δ + ρ)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab LatticeModifications Compression

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Geo finiteKit}
variable {M A : Lab finiteKit} {Λ : Period ι}

lemma stamp_mem (x : Λ.rat) : stamp Λ x ∈ Λ.ml := (Λ.coords.symm x).property

lemma Encoded.mono {m : Msg ι Unit M} {j : Bow ι} {z : Watch Λ A} {r : Recipe ι M A} {η η' : ℝ}
    (h : Encoded m j z r η) (k : η ≤ η') : Encoded m j z r η' :=
  fun d w g eq x e l => (h d w g eq x e l).trans (by gcongr; exact g.scale)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
