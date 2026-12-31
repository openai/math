module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Signal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Signal.Shorter
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Glassware
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Couple

/-!
# Forwarding Signals

Gear witness pair uses ground test (beam) at modulus m and
tolerance t, typically a function of gear frequency p. At Zoom this
is "Received". Compare with a "Link" at Zoom modulus: Blip test for
each output, with transferred error bounded in a specified sense.

This isolates the representative, tuple, and coefficient-reduction steps;
in particular we can combine a Zoom-precision Link with a
de-smudging lemma to transfer down to the Gear tolerance and modulus.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Signal

open scoped Echo.High

open Scale Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} (Z : Zoom D.E)
  (I : ℕ → Type) (d : ℕ → ℕ →₀ Pole K)

abbrev Hold := Z.Obj fun n => I n → (D.tower (d n)).Full
abbrev Bits := Z.Obj fun n => I n → D.X (dark n) (d n)

variable {I} {J : Type} [Fintype J]
  (s : ℕ → Signal K) (r : Echo.Radar K J) (dye : D.Pigment)
  (m : ℕ → ℕ) [∀ n, NeZero (m n)] (t : ℕ → ℝ)
  (u : J → Hold Z I (fun n => (s n).a)) (v : J → Hold Z I (fun n => (s n).b))

def Received : Prop :=
  ∀ᶠ ω in Z.env, ∀ i, (s _).beam r dye (m (Z.idx ω)) (t (Z.idx ω))
    (fun j => Z.rep (u j) ω i) (fun j => Z.rep (v j) ω i)

def Link (B : Set (Bits Z I (fun n => (s n).v))) : Prop :=
  ∀ j, ∃ e ∈ B, ∀ᶠ ω in Z.env, ∀ i, (s _).hum r (mg (Z.idx ω)) j
    (fun k => Z.rep (u k) ω i) (fun k => Z.rep (v k) ω i) (Z.rep e ω i)

def Tight : Set (Bits Z I d) :=
  {e | ∀ᶠ ω in Z.env, ∀ i, Z.rep e ω i ∈ dye.onBox (mg _) (d _) (t (Z.idx ω))}

private lemma lift_here (B : Set (Bits Z I (fun n => (s n).v)))
    (st : ∀ᶠ n in uf.f, D.E.Stable (dye.onBox (mg n) (s n).v (t n)))
    (low : Tight Z (fun n => (s n).v) dye t ⊆ B) :
    Received Z s r dye mg t u v → Link Z s r u v B := by
  obtain ⟨u,rfl⟩ := (Z.decant I J _).surjective u
  obtain ⟨v,rfl⟩ := (Z.decant I J _).surjective v
  intro recv j
  let test (n) : Set (((J → (D.tower (s n).a).Full) ×
      (J → (D.tower (s n).b).Full)) × D.X (dark n) (s n).v) :=
    {p | p.2 ∈ dye.onBox (mg n) (s n).v (t n) ∧ (s n).hum r (mg n) j p.1.1 p.1.2 p.2}
  have stable : ∀ᶠ n in uf.f, D.E.Stable (test n) :=
    st.mono fun _ h g _ hp => ⟨h g hp.1,act hp.2 g⟩
  obtain ⟨e,he⟩ := Couple.fetch Z test stable u v (by
    filter_upwards [recv, Z.rep_decant I J _ u, Z.rep_decant I J _ v] with ω h a b i
    specialize h i j
    simp_rw [a,b] at h
    exact h)
  refine ⟨e,low (he.mono fun _ h i => (h i).1),?_⟩
  filter_upwards [he,Z.rep_decant I J _ u, Z.rep_decant I J _ v] with ω h a b i
  simp_rw [a,b]
  exact (h i).2

variable {Z s r dye m t u v}
  {B : Set (Bits Z I (fun n => (s n).v))}

lemma lift
    (red : ∀ᶠ n in uf.f, ∃ p : mg n ∣ m n, Set.MapsTo ((D.tower (s n).v).red p)
      (dye.onBox (m n) (s n).v (t n)) (dye.onBox (mg n) (s n).v (t n)))
    (st : ∀ᶠ n in uf.f, D.E.Stable (dye.onBox (mg n) (s n).v (t n)))
    (low : Tight Z (fun n => (s n).v) dye t ⊆ B)
    (recv : Received Z s r dye m t u v) : Link Z s r u v B := by
  apply lift_here _ _ _ _ _ _ _ _ st low
  filter_upwards [Z.eventually red,recv] with ω h b i
  obtain ⟨p,h⟩ := h
  exact shorter (b i) p h

lemma result (link : Link Z s r u v B)
    (down : ∀ e ∈ B, ∀ᶠ ω in Z.env, ∃ p : m (Z.idx ω) ∣ mg (Z.idx ω),
      ∀ i, (D.tower _).red p (Z.rep e ω i) ∈ dye.onBox _ _ (t (Z.idx ω))) :
    Received Z s r dye m t u v := by
  simp only [Received, beam, forall_comm (α := I _) (β := J)]
  apply eventually_all.mpr
  intro j
  obtain ⟨e,he,w⟩ := link j
  filter_upwards [down e he,w] with ω h g i
  obtain ⟨p,h⟩ := h
  exact ⟨_,h i,reduce (g i) p⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Signal
