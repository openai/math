module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Presents
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Afloat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Archive
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.DemandAPI

/-!
# From demand to production

Given a Request from the solution side, we can supply gifts on
sufficiently large boards.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Filter TP

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio CX

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d}
  {A : Aura K} {e : Court A.S} {S : Finset CMP.VPlace}

open Arc
local notation "gaz" => (Gazette.mk (A.S.spools.warp p) S : Gazette K A.S.E p)

def Request (c : Cargo K p Δ ι d) (a : Axes A.b) {h : A.Sound R}
    (f : Orb h c.q S) : Prop :=
  ∃ v t, (gaz).Tarnish c.R.P v ∧ (gaz).Tarnish (Routes.tate c).P t ∧
    (gaz).OpenSource A.T a.J (fun δ : ↥a.J × NNReal => δ.1.val) a.z v t Δ
      (fun δ => Arc.read δ.1.val δ.2 ∘ₗ Carousel.stamp) Carousel.peek Carousel.mute
      (Carousel.coin (spin := f.spin) (Δ := Δ) (S := S) (f.fleet.roll c.R))

private lemma Axes.sibling {b : ℕ → ℝ} (a : Axes b) (x : ↥a.J) :
    x.val ∈ a.J ∧ ∃ y ∈ a.J, x.val ≠ y ∧ b y = 1 := by
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (a.J.erase x.val).card by
    rw [Finset.card_erase_of_mem x.property, a.card]; decide)
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hy
  exact ⟨x.property,y,mem,ne.symm,a.wide _ mem⟩

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] [Fintype d] in
open ENV.Shader in
private lemma square_tarnish {t}
    (ht : (gaz).Tarnish (Routes.tate c).P t) :
    (gaz).Tarnish (square ℚ p c.n) (fun x y a n _ _ => t x y a n ((),()) ((),())) := by
  intro x y ne a card
  filter_upwards [ht x y ne a card] with n hn i j
  cases i; cases j
  have eq : (fun σ => (Routes.tate c).P σ ((),()) ((),())) =
      (fun σ => square ℚ p c.n σ () ()) := funext (Routes.tate_square c)
  exact eq ▸ hn ((),()) ((),())

theorem Request.offer [OpenSupplyAPI] {z : Zenith R c.χ A e} {tr : Routes c S}
    {a : Axes A.b} {f : Orb z.sound c.q S}
    (req : Request c a f) (d₀ : Dress e tr) :
    ∀ᶠ b in FIN.boards, Presents z tr a f d₀ b := by
  obtain ⟨v,t,hv,ht,source⟩ := req
  filter_upwards [OpenSupplyAPI.supply A.T e.ready.toPrimed e.chord e.strong
    (pin_mem tr.safe) (tr.safe.arch _) (e.lighthouse.aglow p)
    d₀.main.seated.toCrew d₀.seatedPlus d₀.seatedMinus
    (square_sound tr.safe _) tr.pos d₀.inj a.card] with b pay
  constructor
  exact pay a.z a.hz v t hv (square_tarnish ht)
    (fun δ => a.sibling _) source Carousel.unit
    (fun _ x _ y ne _ card => Carousel.coin_unit x y ne card)

open Armor Fabric

/-- Demand via a ticket prepared for embarkation. -/
theorem Request.inlet [PaletteAPI K] [ForestTheorem]
    (z : Zenith R c.χ A e) (tr : Routes c S) (a : Axes A.b)
    (f : Orb z.sound c.q S)
    {v : Roll (A.reef p f.I).F (Δ × ι)}
    {t : Roll (A.reef p f.I).F MonoT}
    {tx : Roll (A.salt f.I).X MonoT}
    (archive_v : Archive A.S A.T S c.R.P v)
    (archive_t : Archive A.S A.T S (Routes.tate c).P t)
    (glide : t.Glides (Envoy S)) (glidex : tx.Glides (Envoy S))
    (tk : Embark A.quay a.J a.z (v.right Δ) t tx
      (A.reef p f.I).spin Carousel.stamp
      (Carousel.coin (spin := f.spin) (S := S) (f.fleet.roll c.R))) :
    Request c a f := by
  classical
  have bay : Bay A.quay S a.J a.z := {
    wet := ⟨_, Finset.mem_erase.mpr ⟨here_ne tr.safe, pin_mem tr.safe⟩⟩
    white := a.wide
    spare := a.hz
    wide := a.bz
  }
  have nation := z.sound.nation p f.I
  have answer := tk.source (s := A.S) (T := A.T) (p := p)
    (X := (A.salt f.I).X) (ι := ↥a.J × NNReal) (pick := fun δ => δ.1.val)
    (ρ := c.R.P) (χ := (Routes.tate c).P) (mute := Carousel.mute)
    (fun _ _ => Carousel.mute.stamp) bay nation.pUse nation.xUse
    glide glidex e.strong tr.sound tr.tate_sound archive_v archive_t
    (fun δ => δ.1.property) (fun δ => δ.2)
  exact answer

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
