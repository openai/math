module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Reed

/-!
# A short dyadic dial
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function
open scoped _root_.Topology Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}

structure Mesh (O : Octave K F.v) (J : Finset ℕ) (h : ℝ) where
  room : F.Room O J
  n : ℕ
  pos : 0 < h
  big : 8 * h ≤ F.v.period
  short : O.step n ≤ chip h J

theorem mesh {O : Octave K F.v} {J h} (R : F.Room O J)
    (p : 0 < h) (g : 8 * h ≤ F.v.period) : Nonempty (F.Mesh O J h) :=
  (O.step_lim.eventually (ge_mem_nhds (chip_pos p J))).exists.elim fun _ e => ⟨R,_,p,g,e⟩

end Oven

namespace Oven.Mesh

open Studio Filter Function
open scoped _root_.Topology Classical
open Finset Octave.Tile
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K]
  {F : Oven K} [F.Oiled] {O : Octave K F.v} {J : Finset ℕ} {h : ℝ}
  (M : F.Mesh O J h)
  {s : Finset ℕ} {i j : ℕ}

abbrev C := O.Bit M.n

def dial : Dial M.C h where
  start b := b.1.val * O.step M.n
  period := F.v.period
  pos := M.pos
  big := M.big

abbrev tile (b : M.C × ℤ) : O.Tile := ⟨M.n,b.1,b.2⟩

abbrev S (u : Tape M.C) : Stripe O := ⟨fun i => M.tile (u i)⟩
abbrev base (c : ℕ → M.C) := M.S (fun i => (c i,0))

section
omit [F.Oiled]

variable (u : Tape M.C) {x y : ℝ} {w : Win} {X : ShortFan h}

theorem near (hx : x ∈ ((M.S u).tile i).zone) (hy : y ∈ ((M.S u).tile j).zone) :
    |x-y-M.dial.lag u i j| ≤ chip h J := by
  change M.dial.time (u i) ≤ x ∧ x ≤ M.dial.time (u i) + O.step M.n at hx
  change M.dial.time (u j) ≤ y ∧ y ≤ M.dial.time (u j) + O.step M.n at hy
  unfold Dial.lag
  rw [abs_le]; constructor <;> linarith [M.short]

theorem alone (f : ∀ t, 0 < w t → |t - M.dial.lag u i j| ≤ 2*h) :
    ((M.S u).tile i).Alone ((M.S u).tile j) w := by
  intro k ne x hx y hy p
  have q := footprint_sub (S := {t | |t-M.dial.lag u i j| ≤ 2*h}) (isClosed_le (by fun_prop) (by fun_prop)) f p
  have a : |x-y+k*F.v.period-M.dial.lag u i j| ≤ 2*h := q
  exact ne (O.around rfl (by
    linarith [chip_bound M.pos J,M.big,M.pos,abs_le.mp (M.near u hx hy),abs_le.mp a]) (by
    linarith [chip_bound M.pos J,M.big,M.pos,abs_le.mp (M.near u hx hy),abs_le.mp a]))

theorem bare (g : M.dial.Hit J u X.val) (hi : i ∈ X.val.leaves) :
    ((M.S u).tile i).Alone ((M.S u).tile X.val.root) (X.val.win i) :=
  M.alone u fun _ => M.dial.arm_close X.property g hi

variable (k : Face J s)

theorem high (i) (H : ℝ) : ∀ᶠ n in atTop,
    ∀ x ∈ ((M.S u).tile i).zone, ∀ y ∈ ((M.S u).tile (s.min' k.ne)).zone,
      H < exp x * (M.dial.star k.ne u n).val.win i (x-y) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (H / exp ((M.S u).tile i).lo))] with n hn x hx y hy
  rw [M.dial.star_hi]
  · exact ((div_lt_iff₀' (Real.exp_pos _)).mp hn).trans_le
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.1) (by positivity))
  exact (M.near u hx hy).trans ((show chip h J ≤ zoom h J by
    unfold chip; linarith [zoom_pos M.pos J]).trans (zoom_anti M.pos k.sub))

theorem tall (r : ℕ → ℝ) :
    ∃ n, ∀ i ∈ s,
      ((M.S u).tile i).Tall ((M.S u).tile (s.min' k.ne)) (r i)
        ((M.dial.star k.ne u n).val.win i) := by
  refine Eventually.exists (f := atTop) ((eventually_all_finset s).mpr fun i _ => ?_)
  exact (M.high u k i (r i)).mono fun _ hx _ => hx

theorem bounded (n) :
    ∃ r > 0, ∀ i ∈ s,
      ((M.S u).tile i).Short ((M.S u).tile (s.min' k.ne)) r ((M.dial.star k.ne u n).val.win i) := by
  refine ((eventually_gt_atTop 0).and ((eventually_all_finset s).mpr fun i _ => ?_)).exists
  filter_upwards [eventually_ge_atTop (exp ((M.S u).tile i).hi * n)] with r hr
  constructor
  · intro x hx y _
    exact (mul_le_mul_of_nonneg_left (M.dial.star_top ..) (Real.exp_pos _).le).trans
      ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.2) (by positivity)).trans hr)
  · exact M.alone u fun _ f => (M.dial.star_pos _ _ f).trans (by
      linarith [zoom_bound M.pos s,M.pos])

theorem ping {a : ℕ → M.C}
    (g : ¬ ((M.base a).tile i).Obscure ((M.base a).tile j) Set.univ w) :
    ∃ y, 0 < w y ∧ ∃ n : ℤ,
      |y - (M.dial.start (a i) - M.dial.start (a j) + n * M.dial.period)| ≤ 2 * chip h J := by
  by_contra! e
  apply g
  intro k _ x hx y hy p
  let d := M.dial.start (a i) - M.dial.start (a j)
  have q : 2 * chip h J ≤ |x-y+k*F.v.period-(d+k*F.v.period)| :=
    footprint_sub (S := {z | 2 * chip h J ≤ |z-(d+k*F.v.period)|})
      (isClosed_le (by fun_prop) (by fun_prop)) (fun _ h => (e _ h k).le) p
  rw [add_sub_add_right_eq_sub] at q
  have b : |x-y-d| ≤ chip h J := by
    simpa [d,Dial.lag,Dial.time] using M.near (fun l => (a l,0)) hx hy
  linarith [chip_pos M.pos J]

end

abbrev band (s) (a) := (M.base a).band s

variable {a b : ℕ → M.C}

theorem same (h : Match s a b) : M.band s a = M.band s b :=
  prod_congr rfl fun i hi =>
    show (M.tile (a i,0)).key i = (M.tile (b i,0)).key i from by rw [h i (mem_erase.mp hi).2]

theorem ortho (p : F.Row s) (h : ¬ Match s a b) :
    M.band s a * M.band s b = 0 := by
  unfold Match at h
  push Not at h
  obtain ⟨i,hi,e⟩ := h
  have r : (((M.base a).tile i).key i * ((M.base b).tile i).key i) = 0 :=
    (apart e 0).zero ⟨p.sub hi,p.ne hi⟩
  rw [band,band,←(Key.le _ _).mp ((M.base a).through hi (p.ne hi)),
    ←(Key.le _ _).mp ((M.base b).through hi (p.ne hi)),mul_mul_mul_comm,r,mul_zero]

theorem detect {x y : F.Y} (p : F.Row s)
    (h : ∀ a, (M.band s a).op x = (M.band s a).op y) : x = y := by
  induction s using Finset.induction with
  | empty => simpa [band,Stripe.band] using h (fun _ => (0,1))
  | @insert i s hi ih =>
    refine ih (p.mono (subset_insert ..)) fun a => ?_
    have f := mem_insert_self i s
    have g := Octave.Tile.sum ⟨p.sub f,p.ne f⟩ O M.n 0
    rw [←g ((M.band s a).op x),←g ((M.band s a).op y)]
    refine sum_congr rfl fun b _ => ?_
    have l := h (update a i b)
    rw [band,(M.base _).step hi (p.ne f),Key.mul_apply,Key.mul_apply] at l
    have e : M.band s (update a i b) = M.band s a :=
      M.same fun _ t => update_of_ne (ne_of_mem_of_not_mem t hi) _ _
    have r : (M.base (update a i b)).tile i = M.tile (b,0) :=
      show M.tile _ = _ from by simp
    unfold band at e
    rwa [e,r] at l

abbrev showpiece (u : Tape M.C) := (M.S u).display M.room

def panel : F.Panel J M.dial where
  sector s a := (M.band s a).op
  matchSector _ m := congrArg Key.op (M.same m)
  select p _ a := Key.through ((M.base a).anti p)
  ortho p g x := by rw [←Key.mul_apply,M.ortho (M.room.mono p) g]; rfl
  ext p := M.detect (M.room.mono p)
  stable p m a := (M.base a).keeps_folio (M.room.mono p) m
  quiet p h a := (M.base a).quiet (M.room.mono p) h
  contact p a _ x g _ hi := M.ping ((M.base a).heard (M.room.mono p) x g hi)
  art u := (M.showpiece u).rig
  through u {_} p x := by
    rw [(M.showpiece u).photo]; exact Key.through ((M.S u).anti (M.room.mono p).sub) x
  sharp u {_} p {_} hx := by rw [(M.showpiece u).photo]; exact (M.S u).sharp_folio (M.room.mono p) hx
  shape u {_} p m := by rw [(M.showpiece u).photo]; exact (M.showpiece u).shape p m
  fine u {s} k w := by
    obtain ⟨n,h⟩ := M.tall u k (fun i => w ((M.showpiece u).rig.B.mark i) +
      w ((M.showpiece u).rig.B.mark (s.min' k.ne)))
    exact ⟨n,fun _ hx => (M.showpiece u).fine (X := (M.dial.star k.ne u n).val) k.sub w (fun _ hi => h _ (mem_erase.mp hi).2) hx⟩
  coarse u {_} k n := by
    obtain ⟨r,y,g⟩ := M.bounded u k n
    exact ⟨r,fun _ hi ne _ hx h =>
      (M.showpiece u).coarse (X := (M.dial.star k.ne u n).val) k.sub (mem_erase.mpr ⟨ne,hi⟩) (g _ hi) y hx h⟩

end Oven.Mesh
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
