module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Width.RampaAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.ReelsAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Tune
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sunlight

/-!
# Two eyes and a spectator

Preparation for Tree: choose the pair of active axes together
with a spare axis. We vary the width there by spectator twists.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree

open Gait Studio

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} {J : Type} [Fintype J]
  {d : Desk K} {B : Braid D dye} {T : TanShift D.E} {r : Echo.Radar K J}
  {S : Finset (Place ℚ)}

structure Forest (d : Desk K) (B : Braid D dye) (T : TanShift D.E)
    (r : Echo.Radar K J) (S : Finset (Place ℚ)) where
  eye : Fin 2 → ℕ
  distinct : Function.Injective eye
  one i : d.width (eye i) = 1
  x : ℕ
  spare i : eye i ≠ x
  fresh : d.b x = 1
  blank : d.v x = 0
  pl : d.Plays D S
  inf_mem : Place.infinite default ∈ S
  width : Width.Law B T S r
  result {e : Desk K} : e.Plays D S → (e.tactus B T r).Result
  endorse : B.Endorsed T
  k : ℕ
  kpos : 0 < k
  rpm (f) : Spins D.b x f → Spins.On (spin B T J x f) k (k * boxVol D.b (f 0))

namespace Forest

variable (F : Forest d B T r S)

def eyes : Finset ℕ := Finset.univ.image F.eye

def roll (v : Pin) : Desk K := d.tune F.x (Pole.pin K v)

theorem mem (i) : F.eye i ∈ F.eyes := Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem see {y} (h : y ∈ F.eyes) : ∃ i, F.eye i = y := by
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
  exact ⟨i,e⟩

theorem idle : F.x ∉ F.eyes := by
  intro h
  obtain ⟨i,e⟩ := F.see h
  exact F.spare i e

theorem many : 2 ≤ F.eyes.card := by
  simp [eyes, Finset.card_image_of_injective _ F.distinct]

theorem roll_zero : F.roll 0 = d := by
  rw [roll, map_zero, ← F.blank, Desk.tune_self]

theorem axis (v) : (F.roll v).v F.x = Pole.pin K v := by simp [roll, Desk.tune]

theorem off (v) {y} (h : y ≠ F.x) : (F.roll v).v y = d.v y := by
  simp [roll, Desk.tune, Finsupp.update_apply, h]

theorem fresh' : D.b F.x = 1 := by rw [← F.pl.b, F.fresh]

theorem span_width (v) : (F.roll v).width F.x = span v := by
  rw [roll, Desk.tune_width, F.fresh, Pole.width_pin]; rfl

theorem one_width (v i) : (F.roll v).width (F.eye i) = 1 :=
  (d.tune_width_ne (F.spare i) _).trans (F.one i)

variable {v u p : Pin}

theorem plays (pos : 0 < span v) : (F.roll v).Plays D S where
  toValid := F.pl.toValid.tune (by rw [F.fresh, Pole.width_pin]; exact pos)
  b := F.pl.b
  seats := F.pl.seats

theorem infinite (v) : Place.infinite default ∈ (F.roll v).S := by
  change _ ∈ d.S
  rw [F.pl.seats]
  exact F.inf_mem

theorem shared (le : u ≤ v) (i) : (F.roll u).Shared (F.eye i) (F.roll v) where
  pins := rfl
  basis := rfl
  le := d.tune_v_le F.x (by simpa)
  keep := by rw [F.off _ (F.spare i), F.off _ (F.spare i)]

theorem step (pos : 0 < span u) (le : u ≤ v) :
    Width.Step D S F.eyes F.x (F.roll u) (F.roll v) where
  src := F.plays pos
  dst := F.plays (pos.trans_le (span_mono le))
  many := F.many
  idle := F.idle
  off _ h := by rw [F.off _ h, F.off _ h]
  le := by simpa [F.axis]

theorem splitAt (c : Clip v u p) (s : 0 < span (v-p)) :
    REC.Split (D.b F.x) ((F.roll u).v F.x) ((F.roll (v-p)).v F.x) ((F.roll v).v F.x) := by
  rw [F.axis, F.axis, F.axis, F.fresh']
  constructor
  · rw [← map_sub, ← map_sub, sub_sub_cancel, RR.Apart, ← Pole.pin_inf, c.off, map_zero]
  · rw [← map_sub, ← map_sub, sub_sub_cancel]
    change 1 + Pole.width (Pole.pin K v) =
      Pole.width (Pole.pin K (v-u)) + Pole.width (Pole.pin K p)
    rw [Pole.width_pin, Pole.width_pin, Pole.width_pin, ← c.eq, map_sub, span]
    ring
  · change 0 < 1 + Pole.width (Pole.pin K u)
    rw [Pole.width_pin]; exact c.pos
  · change 0 < 1 + Pole.width (Pole.pin K (v-p))
    rw [Pole.width_pin]; exact s

open Finsupp (single)

def trunk (v) := (F.roll v).v

def V := boxVol D.b (F.trunk 0)

theorem V_nonneg : 0 ≤ F.V := vol_nonneg D.pos _

theorem spins_trunk : Spins D.b F.x F.trunk where
  step v := by
    unfold trunk
    apply Finsupp.ext
    intro y
    by_cases h : y = F.x
    · subst y; simp [F.axis]
    · simp [F.off _ h, Ne.symm h]
  high := by
    rw [trunk, F.roll_zero, ← F.pl.b]
    exact fun i => (F.pl.warm i).le
  axis := by simp [trunk, boxWidth, F.axis, F.fresh']

theorem trunk_add (v p) :
    F.trunk (v+p) = F.trunk v + single F.x (Pole.pin K p) := by
  rw [F.spins_trunk.step (v+p), F.spins_trunk.step v, map_add, Finsupp.single_add, add_assoc]

private theorem eye_replace (i) (f : Pin → ℕ →₀ Pole K)
    (p : Pole K) (h : 0 ≤ Pole.width p)
    (hf : ∀ v, f v = (F.roll v).zero (F.eye i) + single (F.eye i) p) :
    Spins D.b F.x f ∧ boxVol D.b (f 0) = Pole.width p * F.V := by
  have eq (v) :
      f v = F.trunk v - single (F.eye i) (d.header (F.eye i)) + single (F.eye i) p := by
    rw [hf, Desk.zero, roll, d.tune_header (F.spare i)]
    rfl
  have off y (hy : y ≠ F.eye i) : boxWidth D.b (f 0) y = boxWidth D.b (F.trunk 0) y := by
    simp [boxWidth, eq, Ne.symm hy]
  have on : boxWidth D.b (f 0) (F.eye i) = Pole.width p := by
    rw [boxWidth, ← F.pl.b, hf, F.roll_zero, Finsupp.add_apply, Finsupp.single_eq_same,
      map_add, ← add_assoc, d.zero_width, zero_add]
  constructor
  · constructor
    · intro v
      rw [eq, eq, F.spins_trunk.step v]
      abel
    · intro y
      rcases eq_or_ne y (F.eye i) with rfl|ne
      · exact on ▸ h
      rw [off _ ne]
      exact F.spins_trunk.high y
    · rw [off _ (F.spare i).symm]; exact F.spins_trunk.axis
  · apply vol_axis D.pos h _ off
    have e : boxWidth D.b (F.trunk 0) (F.eye i) = 1 := by
      rw [trunk, F.roll_zero, ← F.pl.b]; exact F.one i
    rw [on, e, mul_one]

abbrev twig (i p v) := (F.roll v).pad (F.eye i) p

theorem spins_twig (i) {p} (h : 0 ≤ p) :
    Spins D.b F.x (F.twig i p) ∧ boxVol D.b (F.twig i p 0) = Pole.width p * F.V := by
  have h' : 0 ≤ Pole.width (d.outlay p) := by
    rw [d.outlay_width]
    simpa using Pole.width_mono h
  simpa only [d.outlay_width] using
    F.eye_replace i (F.twig i p) (d.outlay p) h' (fun _ => rfl)

abbrev row (i k v) := (F.roll v).page (F.eye i) k

theorem spins_row (i k) :
    Spins D.b F.x (F.row i k) ∧ boxVol D.b (F.row i k 0) = d.S.card * days k * F.V := by
  rw [← d.run_width]; exact F.spins_twig i (p := d.run k) (d.nice_run k).1

abbrev beam (i h v) := (F.roll v).sun (F.eye i) h

theorem spins_beam (i) {h} (hh : 0 ≤ h) :
    Spins D.b F.x (F.beam i h) ∧ boxVol D.b (F.beam i h 0) = h * F.V := by
  simpa only [d.gleam_width] using F.eye_replace i (F.beam i h)
    (d.gleam h) (by rwa [d.gleam_width]) (fun _ => rfl)

def purse : Purse where
  q := Pin.base (firstPlace d.S)
  nn := Pin.base_nonneg _
  one := Pin.width_base _
  off := by
    have h := congrArg Prod.fst (F.pl.toValid.gleam_glow (s := 1) (t := 1)
      (by norm_num) (by norm_num))
    simpa [Desk.gleam, glow] using h

theorem sun_trunk (v h) :
    (F.roll v).sun F.x h = F.trunk (F.purse.pay v h) := by
  rw [Purse.pay, F.trunk_add, Desk.sun, Desk.zero, Desk.header, F.span_width, sub_smul,
    map_sub, Finsupp.single_sub]
  change F.trunk v - single F.x (d.gleam (span v)) + single F.x (d.gleam h) =
    F.trunk v + (single F.x (d.gleam h) - single F.x (d.gleam (span v)))
  abel

theorem suffixDesk (v) {j} (h : 0 ≤ j) :
    (F.roll v).Suffix F.x j (F.roll (v+j • Pin.H)) :=
  ⟨rfl,rfl,h,F.trunk_add _ _⟩

end Forest
end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree
