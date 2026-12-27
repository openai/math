module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.Fold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BSD.P3
open P2 WeilGroup

variable {p : Nat.Primes}
open Phase

/-- Late enough that the reader depth `b` costs at most `ε` to transport. -/
def Late (b : ℝ) (s : Seam) (ε : ℝ) : Prop :=
  ∀ x : TimeAxis, s x ≠ 0 → b / x.R ≤ ε

structure Tracks (b : ℝ) {n : ℕ} (B : PhaseBlock p n) (f : Duration p)
    (P : Pole) (s : Seam) (ε : ℝ) : Prop where
  pin : RefinedPole.localPart p P = P
  pin_nonneg : 0 ≤ P
  compact : s.Compact
  nonneg : 0 ≤ s
  mass_eq : P.width + s.mu = mass f
  tol : 0 ≤ ε
  late : Late b s ε
  cap : ∃ h : Phase p → ℝ, Continuous h ∧
    (∫ q, |h q - f q|) ≤ ε ∧
    ∀ r ∈ B.phases, ∀ q : Phase p, P (.inl q.place.1) + foldAt s r q ≤ h q

/-- A seam on i/j guards two refined pins, one on each axis, by triangles
for stamps on sufficiently fine reader blocks. -/
def TriangleF (f g : Duration p) (E : Seam) : Prop :=
  ∀ b, 0 < b → ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ B : PhaseBlock p n,
    ∃ s t : Seam, Tracks b B f 0 s ε ∧ Tracks b B g 0 t ε ∧
      Profile.Triangle s.transpose t.transpose E

/-- A refined pin on i guards a seam i/j and refined pin on j. -/
def SideF (E : Seam) (f g : Duration p) : Prop :=
  ∀ b, 0 < b → ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ B : PhaseBlock p n,
    ∃ s t : Seam, Tracks b B f 0 s ε ∧ Tracks b B g 0 t ε ∧ Profile.Triangle E.transpose s t

/-- Offline approximation, prior to implanting into the reader. -/
structure Packet (f : Duration p) (s : Seam) (ε : ℝ) : Prop where
  compact : s.Compact
  nonneg : 0 ≤ s
  mass_eq : s.mu = mass f
  approx : (∫ q : Phase p, |fold s q - f q|) < ε


variable {f g : Duration p} {b ε δ : ℝ} {n m : ℕ} {B : PhaseBlock p n}
  {P Q : Pole} {s t : Seam}

lemma Late.mono (h : Late b s ε) (k : ε ≤ δ) : Late b s δ :=
  fun x hx => (h x hx).trans k

lemma Late.add (h : Late b s ε) (k : Late b t ε) : Late b (s+t) ε := by
  intro x hx
  by_cases z : s x = 0
  · exact k x (by simpa [z] using hx)
  · exact h x z

lemma Tracks.mono (h : Tracks b B f P s ε) (k : ε ≤ δ) : Tracks b B f P s δ :=
  { h with
    tol := h.tol.trans k
    late := h.late.mono k
    cap := let ⟨_,hc,hi,hr⟩ := h.cap; ⟨_,hc,hi.trans k,hr⟩ }

lemma Tracks.restrict (h : Tracks b B f P s ε)
    {A : PhaseBlock p m} (k : A.phases ⊆ B.phases) : Tracks b A f P s ε :=
  { h with
    cap := let ⟨_,hc,hi,hr⟩ := h.cap; ⟨_,hc,hi,fun _ ha => hr _ (k ha)⟩ }

lemma Tracks.raise {hn : n ≤ m} {A : PhaseBlock p m}
    (h : Tracks b (A.lower hn) f P s ε) : Tracks b A f P s ε :=
  h.restrict (A.phases_lower hn)

lemma cap_integrable (f : Duration p) {a : Phase p → ℝ} (h : Continuous a) :
    Integrable (fun q => |a q - f q|) :=
  ((h.integrable_of_hasCompactSupport (.of_compactSpace _)).sub f.integrable).abs

lemma Tracks.add (h : Tracks b B f P s ε) (k : Tracks b B g Q t δ) :
    Tracks b B (f+g) (P+Q) (s+t) (ε+δ) where
  pin := by rw [map_add, h.pin, k.pin]
  pin_nonneg := add_nonneg h.pin_nonneg k.pin_nonneg
  compact := h.compact.add k.compact
  nonneg := add_nonneg h.nonneg k.nonneg
  mass_eq := by
    rw [map_add, ← h.mass_eq, ← k.mass_eq, Pole.width_add, Seam.toProfile_add, Profile.mu_add]
    exact add_add_add_comm _ _ _ _
  tol := add_nonneg h.tol k.tol
  late := (h.late.mono (le_add_of_nonneg_right k.tol)).add
    (k.late.mono (le_add_of_nonneg_left h.tol))
  cap := by
    obtain ⟨a,ac,ai,ah⟩ := h.cap; obtain ⟨d,dc,di,dh⟩ := k.cap
    refine ⟨fun q => a q + d q, ac.add dc, ?_, ?_⟩
    · apply le_trans _ (add_le_add ai di)
      rw [← integral_add (cap_integrable f ac) (cap_integrable g dc)]
      apply integral_mono_ae (cap_integrable _ (ac.add dc))
        ((cap_integrable f ac).add (cap_integrable g dc))
      filter_upwards [Lp.coeFn_add f g] with q hq
      rw [hq]
      change |a q + d q - (f q + g q)| ≤ _
      rw [add_sub_add_comm]
      exact abs_add_le _ _
    · intro r hr q
      rw [Pole.add_apply]
      change _ + foldAt (fun x => s x + t x) r q ≤ _
      rw [foldAt_add (DeckInt.continuous s.smooth.continuous h.compact.hasCompactSupport)
        (DeckInt.continuous t.smooth.continuous k.compact.hasCompactSupport),
        add_add_add_comm]
      exact add_le_add (ah _ hr q) (dh _ hr q)

/-- Ordinary stamp; apply when the duration comes from an ordinary local pole. -/
lemma Tracks.ordinary (b : ℝ) (B : PhaseBlock p n)
    (hp : RefinedPole.localPart p P = P) (h : 0 ≤ P)
    (hc : Continuous (fun q : Phase p => P (.inl q.place.1)))
    (hf : ∀ᵐ q, f q = P (.inl q.place.1))
    (hm : mass f = P.width) : Tracks b B f P 0 0 where
  pin := hp
  pin_nonneg := h
  compact := .zero
  nonneg := le_refl _
  mass_eq := by simp [hm]
  tol := le_rfl
  late := fun _ hx => (hx rfl).elim
  cap := by
    refine ⟨_, hc, ?_, ?_⟩
    · exact le_of_eq (integral_eq_zero_of_ae (hf.mono fun _ e => by simp [e]))
    · intros; simp [foldAt]

lemma Tracks.zero (b : ℝ) (B : PhaseBlock p n) : Tracks b B 0 0 0 0 :=
  Tracks.ordinary b B (map_zero _) le_rfl continuous_const (by simp) (by simp)

lemma Packet.mono (h : Packet f s ε) (k : ε ≤ δ) : Packet f s δ :=
  { h with approx := h.approx.trans_le k }

end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
