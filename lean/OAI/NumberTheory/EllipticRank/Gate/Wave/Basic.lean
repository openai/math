module
public import OAI.NumberTheory.EllipticRank.Gate.Move.Pass

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
open Housing

variable (t : Theater) (r : Shard)

abbrev Spark := r.label → t.stock.Y → Dig
def pump : Station t.C (t.Spark r) :=
  Apex.Drum.fuel (t.space r) (t.fire 0) _

/-- Seat providing gate fuel. One bit for each fuel label on
each shard; thus shared across rows and lanes. -/
abbrev Mic := (t.lab r).Seat (t.pump r)

lemma pump_height : (t.lab r).ht (t.pump r) = 0 := by
  have e : (t.pump r).ready.ht = 0 := (Apex.Drum.fuel_open (t.space r) (t.fire 0) r.label).height
  rw [LEX.Env.ht,e,zero_div]

variable {r} (w : t.Mic r)

abbrev mic (i : t.RowLabel r) (y : t.stock.Y) : t.Ω r → Dig :=
  fun u => w.sym u i.1 y

lemma mic_typed (i y) : Typed (t.burner y) (t.mic w i y) :=
  Apex.Drum.fuel_typed (A := t.fire 0) w i.1 y

abbrev Note (r : Shard) := t.Ω r → (t.S r).Label

abbrev hall (i : t.RowLabel r) (z) := t.site i.2 (t.stock.color z)

/-- Send a register through one gate. -/
def wave (a : t.stock.Table) (f : t.Note r) : t.Note r :=
  fun u => (t.see _).symm fun (i,(z,k)) =>
    (∑ᶠ y, ∑ᶠ x, a z x y • beam (t.hall i z) (t.ear _ (i,x,k) f) (t.mic w i y)) u

lemma wave_note (a) (f : t.Note r) (i z k) :
    t.ear _ (i,z,k) (t.wave w a f) =
      ∑ᶠ y, ∑ᶠ x, a z x y • beam (t.hall i z) (t.ear _ (i,x,k) f) (t.mic w i y) := by
  funext; unfold ear wave; rw [AddEquiv.apply_symm_apply]

variable {t} {a : t.stock.Table} {f g : t.Note r}

lemma Tune.wave (h : t.Tune _ f) : t.Tune _ (t.wave w a f) := by
  rintro ⟨i,z,k⟩
  rw [wave_note]
  refine typed_fin fun y => typed_fin fun x => ?_
  exact (beam.typed _ (h.color _) (t.mic_typed w _ _).color).map (a z x y • ·)

lemma wave_live (h : t.Tune _ f) {τ : (t.lab r).Trace} {G : Exact (t.Ω r)}
    (l : τ.Live G f) (m : τ.Live G w.sym) :
    τ.Live G (t.wave w a f) := by
  refine ear_live ?_
  rintro ⟨i,z,k⟩
  rw [wave_note]
  refine live_fin fun y => live_fin fun x => ?_
  exact (beam.live _ (h.color _) (t.mic_typed w _ _).color
    (live_ear l _) (m.map fun q => q i.1 y)).map (a z x y • ·)

lemma wave_perm (π : (t.lab r).Perm) :
    t.wave (w.perm π) a (f ∘ π.act) = t.wave w a f ∘ π.act := by
  let := Fintype.ofFinite t.stock.slot
  let := Fintype.ofFinite t.stock.Y
  funext u
  unfold wave
  rw [Function.comp_apply]
  congr 1
  apply funext
  rintro ⟨i,z,k⟩
  simp only [finsum_eq_sum_of_fintype,Finset.sum_apply,Pi.smul_apply]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  exact congrArg (a z x y • ·) (congrFun (proj_perm (t.hall i z)
    (t.ear _ (i,x,k) f * lamp t.k (t.mic w i y)) π).symm u)

lemma wave_thrust (h : t.Tune _ f) (ha : Gate t.stock a)
    {d e c : ℝ} (eq : ∀ q ∈ Set.Icc (0:ℝ) (2*t.delta), c ≤ d*(1-q) + e*q)
    {R : Realm (t.space r)} (l : R.Held f d) (m : R.Held w.sym e) :
    R.Held (t.wave w a f) c := by
  refine ear_held ?_
  rintro ⟨i,z,k⟩
  rw [wave_note]
  refine holds_fin fun y => holds_fin fun x => ?_
  by_cases hx : a z x y = 0
  · rw [hx,zero_smul]; exact .zero
  refine (beam.holds _ (h _) (t.mic_typed w _ _) (held_ear l _) (m.map fun z => z i.1 y) ?_).map (a z x y • ·)
  intro p hp q hq hz u
  have r := (ha.range t.valid t.fits (t.offset_le _) hx hp hq hz u).2
  have j := eq _ ⟨Sector.nonneg hq, le_trans r <| mul_le_mul_of_nonneg_right
    (by gpay t) t.valid.delta_pos.le⟩
  change p none + q none = 1 at u
  rwa [← u,add_sub_cancel_right] at j

/-- Hear wave at input depth, paying for mismatch with mic depth. -/
lemma wave_fee (h : t.Tune _ f) (ha : Gate t.stock a) (d e : ℝ) (τ : (t.lab r).Trace) :
    τ.May (tap (t.wave w a f) d) (tap f d + tap w.sym e) (|d-e| * t.leak) := by
  let c := d - |d-e| *(2*t.delta)
  have eq : ∀ q ∈ Set.Icc (0:ℝ) (2*t.delta), c ≤ d*(1-q) + e*q := by
    intro q hq
    dsimp [c]
    linarith only [mul_le_mul (le_abs_self (d-e)) hq.2 hq.1 (abs_nonneg _)]
  have low : c ≤ d := by gpay geometry t unfold [c]
  refine (((h.wave (a := a) w).cheap.climb τ low).trans (may ?_)).mono ?_
  · simp only [tap,Realm.has_add,Realm.has_tap]
    exact fun _ m => wave_thrust w h ha eq m.1 m.2
  · rw [show d - c = |d-e| *(2*t.delta) by dsimp [c]; ring]
    gpay both t [t.S_rate r] unfold [Stage.leak]

lemma leak_small (t : Theater) : t.leak ≤ t.s^5 := by
  gpay both t unfold [Stage.leak]
