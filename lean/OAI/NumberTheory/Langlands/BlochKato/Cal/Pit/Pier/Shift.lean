module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Layout

/-!
# Leap itinerary

Booking a shift from the shared input or any auxiliary input.
Also issuing the vertical-axis third from the shared-input shift.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.Filter

structure Travel (μ : Mission) where
  x : Wave
  g : Grain
  y : Peak
  r : Width
  span : x.r.w + (narrow μ).w < r.w

variable {μ : Mission} (K : Keyboard μ)

namespace Travel

variable (d : Travel μ)

abbrev start := d.x.path μ false d.g
abbrev stop := output μ d.y
abbrev via : Wave := ⟨d.r, d.x.pk.joint d.y⟩

lemma hoard :
    ∀ᶠ k in home.f, Arc.Hoard (d.via.pool μ k)
      (d.start.run k) (d.stop.run k) d.r := by
  filter_upwards [d.via.site μ] with k h
  refine ⟨d.span, ?_⟩
  rw [Wave.center_eq, Wave.center_eq]
  exact (Peak.joint_center d.x.pk μ d.y k) ▸ h

abbrev belts : Belts (d.start.hoop K).band (d.stop.hoop K).band :=
  fun k => leap _ _ (d.via.pool μ k)

lemma passage : Passage K (d.belts K) d.start d.stop d.via 1 where
  lit := .of_forall fun _ => leap_left.caught
  shared _ := rfl
  revisit := .of_forall fun _ => leap_revisit
  bias := by
    change (d.y.bias : ℤ) =
      ↑(d.x.pk.bias + 1 * d.y.bias : ℕ) * 1 + - (d.x.pk.bias : ℤ)
    push_cast
    ring

def shift : Shift (d.start.hoop K) (d.stop.hoop K) where
  receives := (target μ d.y).receives K _
  w := d.belts K
  bridges t := by
    refine ⟨?_,.of_forall fun _ => rfl⟩
    unfold Valid
    filter_upwards [d.x.flares_at μ false d.g t,
      (target μ d.y).flares_at μ true ordinary t,d.hoard] with _ f g h
    exact leap_valid f g h
  f := d.via.chime μ
  notes := (d.passage K).shared.notes
  g := d.start.voice
  seen := d.start.seen K _ (d.passage K).lit
  off := (d.passage K).shift

end Travel

abbrev express (μ : Mission) (y : Peak) : Travel μ :=
  ⟨horizon μ,ordinary,y,span μ,span_fits μ⟩

variable (y : Peak)

/-- Shared-input shift. -/
def outgoing : Shift ((input μ).hoop K) ((output μ y).hoop K) :=
  (express μ y).shift K

/-- From any auxiliary input. -/
def crossing (z n) : Shift ((extra μ z n).hoop K) ((output μ y).hoop K) :=
  Travel.shift K ⟨echo z n,four,y,wide,wide_fits μ⟩

abbrev vertical := (vault μ y).vertical K two

lemma outgoing_third :
    ∃ C, ∀ᶠ k in home.f, ((outgoing K y).w k).Third
      ((vertical K y).band k) ((vault μ y).find K two k) C := by
  have p := breadth_pos μ (narrow μ)
  refine ⟨2 / breadth μ (narrow μ), ?_⟩
  filter_upwards [(express μ y).hoard,(horizon μ).outer μ false ordinary,
    (target μ y).outer μ true ordinary] with k h f g
  refine leap_third (v := (vault μ y).pole μ true two k) f g h ?_ (by positivity) ?_
  · change grain ordinary k + grain ordinary k ≤ 2 * small k
    rw [grain_one,two_mul]
  · change (2 * small k)^2 ≤ _ * ((grain ordinary k * breadth μ (narrow μ)) *
      (grain ordinary k * breadth μ (narrow μ)))
    rw [grain_one]
    apply le_of_eq
    field_simp

def outgoing_bill :
    Playbill (outgoing K y).w (vertical K y) (outgoing K y).f where
  c := (vault μ y).find K two
  quotes := Quotes.third _ (outgoing_third K y).choose_spec
  seen := ((express μ y).passage K).shared.seen two


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
