module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Venue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.ShiftRaw

/-!
# Seats: venue metric lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat H2 CategoryTheory MonoidalCategory
open Mat hiding pull pull_one
open Band
open scoped Classical

variable {I J K R : Type} [Nonempty I] [Field K] {M : Menu I} [CommRing R] [CharZero R]
  {X Y Z W X' Y' Z' : M.rig R}

namespace Venue

variable (v : Venue J K M R)

def ideal (X : M.rig R) (x : v.Bands X) : Set (v.Bands X) :=
  {y | v.Valid X y ∧ gain v.axis (v.lot X) y 1 x = 0}

/-- Seat: a metric lattice point. -/
def Seat (X : M.rig R) :=
  {s : Set (v.Bands X) // ∃ x, v.Valid X x ∧ s = v.ideal X x}

instance : PartialOrder (v.Seat X) := by unfold Seat; infer_instance

def usher (X : M.rig R) {x} (hx : v.Valid X x) : v.Seat X :=
  ⟨v.ideal X x,x,hx,rfl⟩

variable {v}

structure Holds (s : v.Seat X) (x : v.Bands X) : Prop where
  ok : v.Valid X x
  seated : s = v.usher X ok

theorem holds_usher (v : Venue J K M R) (X : M.rig R) {x} (hx : v.Valid X x) :
    Holds (v.usher X hx) x := ⟨hx,rfl⟩

namespace Seat

theorem exists_rep (s : v.Seat X) : ∃ x, Holds s x := by
  obtain ⟨_,hx,e⟩ := s.property
  exact ⟨_,hx,Subtype.ext e⟩

def rep (s : v.Seat X) := s.exists_rep.choose

theorem holds (s : v.Seat X) : Holds s s.rep := s.exists_rep.choose_spec

def sum (s : v.Seat X) := v.total X s.rep

end Seat

variable {s t u : v.Seat X} {x y z : v.Bands X}

namespace Holds

section

variable (hx : Holds s x) (hy : Holds t y)
include hx hy

theorem eq (h : x = y) : s = t := by subst y; rw [hx.seated,hy.seated]

theorem le_iff :
    s ≤ t ↔ gain v.axis (v.lot X) x 1 y = 0 := by
  rw [hx.seated,hy.seated]
  change v.ideal X x ⊆ v.ideal X y ↔ _
  refine ⟨fun h => (h (a:=x) ⟨hx.ok,by simp [gain.one]⟩).2, ?_⟩
  rintro h z ⟨hz,g⟩
  have ha := v.hub.limited_one (v.shape X)
  refine ⟨hz, le_antisymm ?_ (gain.nonneg hz hy.ok ha)⟩
  simpa [g,h] using gain.mm hz hx.ok hy.ok ha ha

theorem le (h : x ≤ y) : s ≤ t :=
  (hx.le_iff hy).mpr (gain.vanishes (by simpa))

theorem le_iff_sup :
    s ≤ t ↔ v.total X (x ⊔ y) = v.total X y := by
  rw [hx.le_iff hy,gain.one,sup_comm,sub_eq_zero]

theorem le_iff_inf :
    s ≤ t ↔ v.total X (x ⊓ y) = v.total X x := by
  rw [hx.le_iff hy,gain.loss hx.ok hy.ok (v.hub.limited_one _),pull_one,sub_eq_zero,eq_comm]

theorem total_le (h : s ≤ t) : v.total X x ≤ v.total X y :=
  ((hx.ok.mono (hx.ok.sup hy.ok) le_sup_left).trans_eq ((hx.le_iff_sup hy).mp h))


theorem total_eq (h : s = t) : v.total X x = v.total X y :=
  (hx.total_le hy h.le).antisymm (hy.total_le hx h.ge)

theorem eq_of (h : s ≤ t) (e : v.total X x = v.total X y) : s = t :=
  h.antisymm <| (hy.le_iff_sup hx).mpr (by rw [sup_comm,(hx.le_iff_sup hy).mp h,e])

end

theorem sum (hx : Holds s x) : s.sum = v.total X x := s.holds.total_eq hx rfl

/-- Enlargement that spends no value. -/
theorem grow (hx : Holds s x) (hy : v.Valid X y) (h : x ≤ y) (e : v.total X x = v.total X y) :
    Holds s y := ⟨hy,hx.eq_of (v.holds_usher ..) (hx.le (v.holds_usher ..) h) e⟩

end Holds

theorem strict_sum : StrictMono (Seat.sum : v.Seat X → ℝ) :=
  fun s t h => (s.holds.total_le t.holds h.le).lt_of_ne (fun e => h.ne (s.holds.eq_of t.holds h.le e))

/-! ## Lattice -/

theorem sup_char (hx : Holds s x) (hy : Holds t y) :
    v.usher X (hx.ok.sup hy.ok) ≤ u ↔ s ≤ u ∧ t ≤ u := by
  have hh := v.holds_usher X (hx.ok.sup hy.ok)
  refine ⟨fun h => ⟨(hx.le hh le_sup_left).trans h,(hy.le hh le_sup_right).trans h⟩,?_⟩
  obtain ⟨z,hz⟩ := u.exists_rep
  rintro ⟨h,k⟩
  rw [hh.le_iff_sup hz,sup_assoc]
  have hz' := hz.grow (hy.ok.sup hz.ok) le_sup_right ((hy.le_iff_sup hz).mp k).symm
  rw [(hx.le_iff_sup hz').mp h,hz'.total_eq hz rfl]

theorem inf_char (hx : Holds s x) (hy : Holds t y) :
    u ≤ v.usher X (hx.ok.inf hy.ok) ↔ u ≤ s ∧ u ≤ t := by
  have hh := v.holds_usher X (hx.ok.inf hy.ok)
  refine ⟨fun h => ⟨h.trans (hh.le hx inf_le_left),h.trans (hh.le hy inf_le_right)⟩,?_⟩
  obtain ⟨z,hz⟩ := u.exists_rep
  rintro ⟨h,k⟩
  rw [hz.le_iff_inf hh,← inf_assoc]
  have h' := v.holds_usher X (hz.ok.inf hx.ok)
  have hk := (h'.le hz inf_le_left).trans k
  rw [(h'.le_iff_inf hy).mp hk,(hz.le_iff_inf hx).mp h]

instance : Lattice (v.Seat X) where
  sup s t := v.usher X (s.holds.ok.sup t.holds.ok)
  inf s t := v.usher X (s.holds.ok.inf t.holds.ok)
  le_sup_left s t := ((sup_char s.holds t.holds).mp le_rfl).1
  le_sup_right s t := ((sup_char s.holds t.holds).mp le_rfl).2
  sup_le s t _ h k := (sup_char s.holds t.holds).mpr ⟨h,k⟩
  inf_le_left s t := ((inf_char s.holds t.holds).mp le_rfl).1
  inf_le_right s t := ((inf_char s.holds t.holds).mp le_rfl).2
  le_inf _ s t h k := (inf_char s.holds t.holds).mpr ⟨h,k⟩

theorem Holds.sup (hx : Holds s x) (hy : Holds t y) :
    Holds (s ⊔ t) (x ⊔ y) :=
  ⟨hx.ok.sup hy.ok, le_antisymm
    (sup_le_iff.mpr ((sup_char hx hy).mp le_rfl))
    ((sup_char hx hy).mpr ⟨le_sup_left,le_sup_right⟩)⟩

theorem Holds.inf (hx : Holds s x) (hy : Holds t y) :
    Holds (s ⊓ t) (x ⊓ y) :=
  ⟨hx.ok.inf hy.ok, le_antisymm
    ((inf_char hx hy).mpr ⟨inf_le_left,inf_le_right⟩)
    (le_inf_iff.mpr ((inf_char hx hy).mp le_rfl))⟩

theorem Holds.larger (hx : Holds s x) (hy : Holds t y) (h : s ≤ t) :
    Holds t (x ⊔ y) := (sup_eq_right.mpr h) ▸ hx.sup hy

theorem Holds.both (hx : Holds s x) (hy : Holds s y) :
    ∃ z, Holds s z ∧ x ≤ z ∧ y ≤ z := ⟨_,hx.larger hy le_rfl,le_sup_left,le_sup_right⟩

/-! ## Descent of operations -/

theorem desc (f : v.Bands X → v.Bands Y)
    (ok : ∀ {x}, v.Valid X x → v.Valid Y (f x))
    (mono : Monotone f)
    (val : ∀ {x y}, v.Valid X x → v.Valid X y → x ≤ y → v.total X x = v.total X y →
      v.total Y (f x) = v.total Y (f y)) (hx : Holds s x) :
    Holds (v.usher Y (ok s.holds.ok)) (f x) := by
  obtain ⟨z,hz,xz,rz⟩ := hx.both s.holds
  have eq {w} (hw : Holds s w) (wz : w ≤ z) :
      v.usher Y (ok hw.ok) = v.usher Y (ok hz.ok) :=
    ((v.holds_usher Y (ok hw.ok)).grow (ok hz.ok) (mono wz)
      (val hw.ok hz.ok wz (hw.total_eq hz rfl))).seated
  exact ⟨ok hx.ok,(eq s.holds rz).trans (eq hx xz).symm⟩


theorem desc₂ (f : v.Bands X → v.Bands Y → v.Bands Z)
    (ok : ∀ {x y}, v.Valid X x → v.Valid Y y → v.Valid Z (f x y))
    (mono : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → f x y ≤ f x' y')
    (val : ∀ {x x' y y'}, v.Valid X x → v.Valid X x' → v.Valid Y y → v.Valid Y y' →
      v.total X x = v.total X x' → v.total Y y = v.total Y y' →
      v.total Z (f x y) = v.total Z (f x' y'))
    {t : v.Seat Y} {y} (hx : Holds s x) (hy : Holds t y) :
    Holds (v.usher Z (ok s.holds.ok t.holds.ok)) (f x y) := by
  have h := desc (f x) (ok hx.ok) (fun _ _ => mono le_rfl)
    (fun a b _ => val hx.ok hx.ok a b rfl) hy
  have k := desc (fun w => f w t.rep) (fun a => ok a t.holds.ok)
    (fun _ _ g => mono g le_rfl)
    (fun a b _ e => val a b t.holds.ok t.holds.ok e rfl) hx
  exact ⟨ok hx.ok hy.ok,k.seated.trans h.seated⟩

/-! ## Shifted -/

def liftBy (c) (s : v.Seat X) := v.usher X (s.holds.ok.raise c)

theorem Holds.lift (hx : Holds s x) (c) : Holds (liftBy c s) (raise c x) :=
  desc _ (fun h => h.raise c) (raise_mono c) (fun h k _ e => by
    unfold total at *
    rw [h.value_raise,k.value_raise,e]) hx

instance : Zero (v.Seat X) := ⟨v.usher X (Ready.origin (v.fits X))⟩


theorem holds_zero (v : Venue J K M R) (X : M.rig R) :
    Holds (0 : v.Seat X) (blank _ _) := v.holds_usher X _

instance : Shifted (v.Seat X) where
  mass := 1
  vol s := s.sum / wt X
  shift := liftBy
  mass_nonneg := zero_le_one
  vol_mono _ _ h := div_le_div_of_nonneg_right (strict_sum.monotone h) (wt_pos _).le
  vol_modular s t := by
    obtain ⟨x,hx⟩ := s.exists_rep
    obtain ⟨y,hy⟩ := t.exists_rep
    rw [add_comm,← add_div,← add_div,(hx.inf hy).sum,(hx.sup hy).sum,hx.sum,hy.sum]
    exact congrArg (· / _) (hx.ok.modular hy.ok)
  shift_zero s := (s.holds.lift _).eq s.holds s.holds.ok.raise_zero
  shift_shift _ _ s := ((s.holds.lift _).lift _).eq (s.holds.lift _) (s.holds.ok.raise_raise ..)
  vol_shift _ s := by
    obtain ⟨x,hx⟩ := s.exists_rep
    rw [(hx.lift _).sum,hx.sum]
    unfold total
    rw [hx.ok.value_raise,v.size_wt,add_div,mul_div_cancel_right₀ _ (wt_pos _).ne',mul_one]
  shift_mono {_ d s t} h k :=
    (s.holds.lift _).le ((s.holds.larger t.holds k).lift _)
      ((s.holds.ok.raise_le h).trans (raise_mono d le_sup_left))

theorem Holds.shift (hx : Holds s x) (c) : Holds (shift c s) (raise c x) := hx.lift c

theorem Holds.vol (hx : Holds s x) :
    vol s = v.total X x / wt X := by rw [← hx.sum]; rfl

instance : Based (v.Seat X) := ⟨by rw [(v.holds_zero X).vol,total,bill_blank (v.fits X),zero_div]⟩


theorem Holds.gap (hx : Holds s x) (hy : Holds t y) :
    gap s t = gain v.axis (v.lot X) x 1 y / wt X := by
  rw [H2.gap,sup_comm,(hy.sup hx).vol,hy.vol,gain.one,sub_div]

theorem Holds.call (hx : Holds s x) (hy : Holds t y) (c) :
    H2.gap s (H2.Shifted.shift c t) = curve v.axis (v.lot X) x 1 y (-c) / wt X := by
  rw [← gap_shift_shift (-c),shift_shift,neg_add_cancel,shift_zero]
  exact (hx.shift _).gap hy

/-- Strict volume at seats. -/
theorem strict_vol : StrictMono (vol : v.Seat X → ℝ) :=
  fun _ _ h => div_lt_div_of_pos_right (strict_sum h) (wt_pos _)

instance : FiniteArea (v.Seat X) where
  integrable_gap t s := by
    obtain ⟨x,hx⟩ := s.exists_rep
    obtain ⟨y,hy⟩ := t.exists_rep
    simp only [hx.call hy]
    exact (curve.tail_neg hx.ok hy.ok (v.hub.limited_one _) 0).integrable.div_const _

instance : MetricSpace (v.Seat X) := areaMetric strict_vol

instance : Loose (v.Seat X) := areaLoose strict_vol
instance : Tight (v.Seat X) := areaTight strict_vol

end Venue
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
