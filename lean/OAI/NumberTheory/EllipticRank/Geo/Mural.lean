module

public import OAI.NumberTheory.EllipticRank.Geo.Solo
public import OAI.NumberTheory.EllipticRank.Geo.Band

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

/-- Array of per-label phases (indices not bounded here). -/
abbrev Stanza (p : Stage) := ℕ → ℕ → Tones p

namespace Step

variable (f : Step p) (t : Stanza p)

/-- Amplifier. Column and row determined by digit bands. -/
def amp : Recipe p := fun y c r =>
  f.solo (t (r/f.r.R) (c/f.r.C)) y (c%f.r.C) (r%f.r.R)

theorem amp_off {y : Flash p} (h : y.step ≠ f) (c r) : f.amp t y c r = none :=
  ite_eq_right fun e => h e.1

private theorem divBand {k w : ℕ} (h : k < w) (i : ℕ) : (i*w+k)/w = i :=
  band_part ⟨Nat.le_add_right ..,by simpa⟩

private theorem modBand {k w : ℕ} (h : k < w) (i : ℕ) : (i*w+k)%w = k := by
  simp [mul_comm i,Nat.mod_eq_of_lt h]

theorem amp_shift (y) (i j) {c r : ℕ} (hc : c < f.r.C) (hr : r < f.r.R) :
    f.amp t y (j*f.r.C+c) (i*f.r.R+r) = f.solo (t i j) y c r := by
  rw [amp,divBand hc,divBand hr,modBand hc,modBand hr]

theorem plugX₁ : FitsBand f.s f.a 0 f.r.C :=
  ⟨_,_,f.source,(zero_add _).trans_le f.r.C_fit⟩

theorem plugX₂ (j : Fin f.r.cols) : FitsBand f.s f.a (j.val*f.r.C) f.r.C :=
  ⟨_,_,f.source,(band_fit _ j).trans f.r.good_fit⟩

theorem plugZ₁ : FitsBand f.t f.a 0 f.r.R :=
  ⟨_,_,f.target,(zero_add _).trans_le f.r.R_fit⟩

theorem plugZ₂ (i : Fin p.rows) : FitsBand f.t f.a (i.val*f.r.R) f.r.R :=
  ⟨_,_,f.target,(band_fit _ i).trans f.r.rows_fit⟩

/-- Switch embedding input palette at j-th band. -/
def plugX (j) := ferry f.plugX₁ (f.plugX₂ j)

/-- Switch embedding output palette at i-th band. -/
def plugZ (i) := ferry f.plugZ₁ (f.plugZ₂ i)

theorem plugX_src (j) : (f.plugX j).src = Seat f.input := ribbon_zero f ..
theorem plugZ_src (i) : (f.plugZ i).src = Seat f.output := ribbon_zero f ..

theorem plugX_unique (i j) (x) (h : (f.plugX i).dst x) (g : (f.plugX j).dst x) : i = j :=
  Fin.ext ((band_part h.2).symm.trans (band_part g.2))

theorem plugX_head (i) (x) (h : (f.plugX i).dst x) : Seat f.head x := by
  have b := h.2
  refine ⟨h.1.1,h.1.2,(show f.a.read x.tape < i.val*f.r.C+f.r.C from ?_).trans_le
    (band_fit _ i)⟩
  exact (Nat.sub_lt_iff_lt_add' b.1).mp b.2

theorem head_mul : stake f.head = f.r.cols * stake f.input := by
  rw [head,input,f.clip_stake f.source f.r.good_fit,f.clip_stake f.source f.r.C_fit,
    Rise.good,Nat.cast_mul]; ring

open Band Recipe

private theorem band_eval (i : Fin p.rows) (j : Fin f.r.cols) (x z : Slot p)
    (hx : ribbon f.s f.a 0 f.r.C x) (hz : ribbon f.t f.a 0 f.r.R z)
    (y : Label p) :
    (f.amp t).table f
      (go f.a 0 (i.val*f.r.R) z)
      (go f.a 0 (j.val*f.r.C) x) y =
    (f.solo (t i j)).table f z x y := by
  cases y with
  | inl => rfl
  | inr y =>
    have gx := goes (f.plugX₂ j) hx
    have gz := goes (f.plugZ₂ i) hz
    have char (x z) : Path f x y z ↔ y.Valid f ∧ Resident y.1 f.s x ∧ Resident y.1 f.t z ∧
        f.a.wipe x.tape = f.a.wipe z.tape := by
      constructor
      · rintro ⟨_,_,_,_⟩; exact ⟨‹_›,‹_›,‹_›,‹_›⟩
      · rintro ⟨_,_,_,_⟩; constructor <;> assumption
    have eq : Path f (go f.a 0 (j.val*f.r.C) x) y (go f.a 0 (i.val*f.r.R) z) ↔ Path f x y z := by
      rw [char,char,gx.1,gz.1]
      simp [go]
    simp only [inr,eq,jump,gx.2,gz.2,key,Nat.sub_zero,
      f.amp_shift t y _ _ (band_zero.mp hx.2) (band_zero.mp hz.2)]
    simp [go]

/-- Amplified recipe on these bands gives solo with specified phases. -/
theorem block_note (i j) :
    p.stock.post (f.plugZ i).rev.op
      (p.stock.pre ((f.amp t).table f) (f.plugX j).op) =
    (f.solo (t i j)).table f := by
  funext z x y
  rw [Switch.post,Switch.pre]
  have support (ne : (f.solo (t i j)).table f z x y ≠ 0) :
      (f.plugX j).src x ∧ (f.plugZ i).rev.dst z := by
    change _ ∧ (f.plugZ i).src z
    rw [plugX_src,plugZ_src]
    rw [←Recipe.full (f.solo (t i j))] at ne
    exact (f.solo_edge _ _ ne).1
  split_ifs with hz hx
  · exact f.band_eval t i j x z hx hz y
  · exact (not_ne_iff.mp (fun ne => hx (support ne).1)).symm
  · exact (not_ne_iff.mp (fun ne => hz (support ne).2)).symm

end Step

abbrev ScriptBook (p : Stage) := Step p → Stanza p

/-- Combined recipe: slice per step, installing its amplified array. -/
def mural (t : ScriptBook p) : Recipe p :=
  fun y => y.step.amp (t y.step) y

theorem slice_mural (t : ScriptBook p) (f : Step p) :
    (mural t).slice f = f.amp (t f) := by
  funext y i j
  rw [Recipe.slice,Recipe.filter]
  split
  · subst f; rfl
  · exact (f.amp_off _ ‹_› i j).symm

end OAI.NumberTheory.EllipticRank.Geo
