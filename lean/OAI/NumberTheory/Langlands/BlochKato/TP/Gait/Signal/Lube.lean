module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Signal.Forward
public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Braid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Modulus
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit.Desmudge

/-!
# Taking gear errors up and down in modulus

Compare a plain modular tolerance test with error smudged at
zoom modulus (allow denominator and QP factor).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Signal

open scoped Echo.High

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

open Scale Studio Filter Amp

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} (B : Braid D dye)
  {I : ℕ → Type} {Z : Zoom D.E}

variable (Z I dye) in
def Slide (d : ℕ → ℕ →₀ Pole K) (r : HR) :
    Set (Bits Z I d) :=
  {v | Z.Smudge (fun n s => {x | ∀ i, x i ∈ dye.onBox (mg n) (d n) s}) r v}

include B

section

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

private lemma raise {m : ℕ} [NeZero m] {d} {a b : ℝ} (ha : 1 ≤ a) (ab : a ≤ b) :
    dye.onBox m d a ⊆ dye.onBox m d b := by
  rintro x hx
  obtain ⟨y, hy, rfl⟩ := ((B.bass_ok d).image m ha).symm.subset hx
  exact (B.bass_ok d).proj m (ha.trans ab) ((B.bass d).mono ha ab hy)

private lemma sink {d} {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Headroom m)
    {r : HR} (hr : 1 ≤ r) {t : ℕ → ℝ}
    (above : ∀ c, QP c → c * r ≤ uf.cls t)
    {e} (he : e ∈ Slide dye I Z d r) :
    ∀ᶠ ω in Z.env, ∃ p : m (Z.idx ω) ∣ mg (Z.idx ω),
      ∀ i, (D.tower _).red p (Z.rep e ω i) ∈ dye.onBox _ _ (t (Z.idx ω)) := by
  have ch : (1 : ℝ) ≤ B.C := by exact_mod_cast (one_le_two.trans B.two_le)
  let R n a := {x : I n → D.X (dark n) (d n) | ∃ p : m n ∣ mg n,
    ∀ i : I n, (D.tower (d n)).red p (x i) ∈ dye.onBox _ _ a}
  have h : Z.Low R r e := by
    refine Digit.desmudge ch hm (.of_forall ?_) hr he
    intro n k kp h a b ha hb le x hx
    refine ⟨dvd_of_mul_left_dvd h, fun i => ?_⟩
    exact Digit.drop (B.bass_ok _) (le_of_eq (congrArg Nat.cast (B.bass_C _)))
      kp h ha hb le (hx i)
  obtain ⟨s, c, hs, _, hc, le, h⟩ := h
  have st : s ≤ᶠ[uf.f] t := le.trans (above c hc)
  filter_upwards [Z.mem_set.mp h, Z.eventually hs, Z.eventually st]
    with ω ⟨p, hx⟩ hs le
  exact ⟨p, fun i => raise B hs le (hx i)⟩

end

variable {J : Type} [Fintype J]
  {s : ℕ → Signal K} {r : Echo.Radar K J}
  {m : ℕ → ℕ} [∀ n, NeZero (m n)] {t : ℕ → ℝ} {b : HR}
  {u : J → Hold Z I (fun n => (s n).a)} {v : J → Hold Z I (fun n => (s n).b)}

lemma link_slide (hm : ∀ᶠ n in uf.f, mg n ∣ m n)
    (ht : ∀ᶠ n in uf.f, 1 ≤ t n) (below : uf.cls t ≤ b)
    (h : Received Z s r dye m t u v) :
    Link Z s r u v (Slide dye I Z _ b) := by
  refine lift ?_ ?_ ?_ h
  · filter_upwards [hm,ht] with n p t
    exact ⟨p, (B.bass_ok _).red p t⟩
  · exact ht.mono fun n t => ((B.bass_ok _).compact _ t).stable
  · intro e he
    exact Gauge.smudge_of_low ⟨t, 1, ht, zero_le_one, qp_one, by rwa [one_mul], he⟩

lemma received_slide (hm : Headroom m)
    (hb : 1 ≤ b) (above : ∀ c, QP c → c * b ≤ uf.cls t)
    (h : Link Z s r u v (Slide dye I Z _ b)) :
    Received Z s r dye m t u v :=
  result h fun _ he => sink B hm hb above he

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Signal
