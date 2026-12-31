module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Outpost

/-!
# Season booking

The whole finite menu for any fixed bounded pitch window.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.Filter Set

def interior (μ : Mission) (x : ℝ) := Ioo (x-(tinyWidth μ).w) (x+(tinyWidth μ).w)

lemma interior_open (μ x) : IsOpen (interior μ x) := isOpen_Ioo

lemma cover (μ n) :
    ∃ u : Finset ℝ, Deck.window n ⊆ ⋃ x ∈ u, interior μ x :=
  isCompact_Icc.elim_finite_subcover (interior μ) (interior_open μ)
    (fun x _ => mem_iUnion.mpr ⟨x,sub_lt_self _ (tinyWidth μ).pos,
      lt_add_of_pos_right _ (tinyWidth μ).pos⟩)

structure Season (μ : Mission) (n : ℕ) where
  centers : Finset ℝ
  covers : Deck.window n ⊆ ⋃ x ∈ centers, interior μ x
  K : Keyboard μ
  campaigns : Campaigns

lemma season {μ : Mission} (K : Keyboard μ) (c : Campaigns) (n) :
    Nonempty (Season μ n) :=
  let ⟨_,h⟩ := cover μ n
  ⟨⟨_,h,K,c⟩⟩

namespace Season

variable {μ : Mission} {n : ℕ} (s : Season μ n)

abbrev Order := Fin (maximum μ)

def Order.of (r : Face μ) (i : Fin (rank μ r)) : Order (μ := μ) :=
  ⟨i,i.isLt.trans_le (rank_le μ r)⟩

abbrev Act := Option (s.centers × Order (μ := μ))

def peak : s.Act → Peak
| none => Peak.far
| some (x,i) => Peak.onward x i

abbrev out (a) := (output μ (s.peak a)).hoop s.K

def bank : Bank s.K where
  common := (input μ).hoop s.K
  warm := (horizon μ).warm s.K ordinary
  I := s.Act × Order (μ := μ)
  extra ai := (extra μ (s.peak ai.1) ai.2.val).hoop s.K
  hot ai := (echo (s.peak ai.1) ai.2.val).warm s.K four
  engines := s.campaigns

variable (a : s.Act)

lemma all_shifts : AllShifts s.bank (s.out a) :=
  ⟨⟨outgoing s.K _⟩,fun ai => ⟨crossing s.K _ (s.peak ai.1) ai.2.val⟩⟩

def showBridge : BridgeShow s.bank (vertical s.K (s.peak a)) where
  toFooting := Vault.footing s.K (s.peak a)
  axis := (Vault.shared s.K _).seen two
  third r i := by
    rcases Nat.eq_zero_or_pos i.val with e|e
    · rw [e]
      exact ⟨none,⟨Vault.lower s.K _⟩⟩
    exact ⟨some (a,Order.of r i),⟨Vault.higher s.K _ e (Order.of r i).isLt.le⟩⟩

def booking : Booking s.bank (s.out a) where
  shift := outgoing s.K (s.peak a)
  vertical := vertical s.K (s.peak a)
  axis := s.showBridge a
  third := outgoing_bill s.K (s.peak a)

def preludeAt (x : s.centers) : Prelude s.bank (Outpost.hoop s.K x) where
  a := Outpost.axis s.K
  w := Outpost.belts s.K x
  mild := ⟨Outpost.valid s.K x, Outpost.reverse s.K x⟩
  g := (localPath μ x).voice
  seen := (localPath μ x).seen s.K _ (Outpost.lit s.K x)
  f := (localWave μ).chime μ
  notes := (Outpost.shared s.K x).notes
  p _ i := i.p
  flag _ e := e.mono fun _ l => (Outpost.shared s.K x).flag l
  size N _ e := ((Outpost.size μ N).and e).mono fun _ ⟨h,l⟩ =>
    h _ ((Outpost.shared s.K x).mem l)
  third r i :=
    ⟨_, ⟨s.booking (some (x, Order.of r i))⟩, ⟨Outpost.coupon s.K x (Order.of r i).isLt⟩⟩

lemma hall {x} (m : x ∈ Deck.window n) :
    ∃ y, x ∈ interior μ y ∧ Nonempty (Prelude s.bank (Outpost.hoop s.K y)) :=
  let ⟨y,h,e⟩ := mem_iUnion₂.mp (s.covers m)
  ⟨_,e,⟨s.preludeAt ⟨y,h⟩⟩⟩

lemma stage (e : Audience s.bank n)
    (h : ∀ i, Transmits ((horizon μ).hoop s.K i ordinary)) :
    Stage s.bank n where
  toAudience := e
  sends := h false
  returns := ⟨s.out none,h true,⟨s.booking none⟩,s.all_shifts none⟩

end Season

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
