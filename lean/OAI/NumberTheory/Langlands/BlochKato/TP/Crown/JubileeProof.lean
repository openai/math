module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Jubilee

/-! Accrediting projection and width recovery along with the other conclusions. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio CMP FIN _root_.Filter REC

private lemma festoon
    {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
    {L : Type} [AddCommGroup L] [Module E.R L]
    {G : Gallery E} {g : Gaze E X} {r w : ℕ} {Δ : Type}
    (P : Board → Prop)
    {A : Board → Type} (gift : ∀ b, A b → Prop)
    (out : ∀ b, A b → ∀ D, (G.vial b D).Parcel X Δ)
    (h : ∀ᶠ b in boards, P b ∧
      ∀ α, gift b α → ∀ᶠ D in atTop, Secure g (G.vial b D) (out b α D))
    (ac : G.Accredited g Δ r w) (cry : g.Crystal L w) :
    ∀ᶠ b in boards, P b ∧
      ∀ α, gift b α → ∀ y, ∀ᶠ i in depths,
        Accord g Δ (G.display b y i) G.exam w r ∧ LinkAt g (out b α i.1) (G.test b y i) := by
  filter_upwards [h, ac] with b hb good
  refine ⟨hb.1, fun α ha y ↦ ?_⟩
  have secure : ∀ᶠ i in depths, Secure g (G.vial b i.1) (out b α i.1) :=
    (hb.2 α ha).mono fun _ h ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ h
  filter_upwards [secure, good y] with i hs hi
  exact ⟨hi.1, hi.1.linkAt cry (hi.2 _ hs)⟩

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d} {A : Aura K} {e : Court A.S} {S : Finset VPlace}
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {r : ℕ} {m : I → Mode c J} {z : Zenith R c.χ A e}
  {tr : Routes c S} {a : Axes A.b} {f : Orb z.sound c.q S} {d₀ : Dress e tr}

theorem Triumph.picnic [DecidableEq d] [Nonempty Δ] [Nonempty ι]
    (t : Triumph True r m z tr a f d₀) (cert : Certified R) (fest : ManifestAPI K)
    (header : Header R c) :
    Picnic r m z tr a f d₀ := by
  obtain ⟨_, cry, _⟩ := t.rosettes
  refine ⟨?_, fest _ (d₀.main.festivity a)⟩
  exact festoon (Presents z tr a f d₀) (Gift a f d₀) (fun _ α ↦ α.output)
    (cert.certify z tr a f d₀ header) t.accredited cry

variable [LibraryAPI K]

private lemma orbLore (tr : Routes c S) {v : Rotor K p J} {w : ℕ}
    (sound : v.Sound) (lesser : v.Lesser c.q)
    (price : ∀ a : Axes A.b, (f.gaze a v).mass = w) :
    f.Lore v w := by
  refine LibraryAPI.library (p := A.panel) ?_ ?_
  · exact ⟨⟨_, (here tr.safe).property, here_ne tr.safe⟩, A.D.pos,
      (z.sound.nation p f.I).xUse, f.works.league sound lesser, f.works.snip⟩
  · refine ⟨e.ready.rendered.one, by simp, ?_⟩
    intro x x' hx hx'
    obtain ⟨a, rfl, rfl⟩ := Axes.pick e.ready.rendered hx hx'
    obtain ⟨y, hy, ne, _⟩ := a.other a.hx
    exact ⟨a.J, ⟨a.x, a.hx, y, hy, ne⟩, a.hx, a.hy, price a⟩

theorem celebrate [PaletteAPI K] (cert : Certified R) (fest : ManifestAPI K) :
    JubileeAPI R := by
  intro p _ Δ ι d _ _ _ _ _ _ _ _ c I J _ _ _ _ A e S r m z tr f d₀ solo header trials
  refine ⟨trials,
    orbLore (z := z) tr tr.legal.sound tr.legal.lesser (fun a ↦ (trials a).prize.mass), ?_,
    f.weave tr.legal solo, fun a ↦ (trials a).picnic cert fest header⟩
  intro i
  refine orbLore (z := z) tr (solo.good i).sound (solo.good i).lesser fun a ↦ ?_
  obtain ⟨_, _, seals⟩ := (trials a).seals
  exact (seals i).exact_mass

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
