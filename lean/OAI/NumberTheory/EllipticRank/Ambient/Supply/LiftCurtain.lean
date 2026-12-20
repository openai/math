module

public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Roller
public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Tempo
public import OAI.NumberTheory.RankCircuits.Frost.Granule

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Rect

open Frost Real NumberField Module DeskTheory Usher

variable {K L J : Type} [Field K] [NumberField K] {S : Scene}
  {P : Setup K S} {α : Type}

local notation "D" => (finrank ℚ K : ℝ)
local notation "C" => (D * Nat.card L)
local notation "ΣK" => Gal(K/ℚ)

variable [Fintype L] [Fintype J] (a : Cols K L J) (d : 𝓞 K) (k : Kit K)
variable {s : Stamp} {n : ℕ} {c g v top : ℝ} {u : J → ℝ}

namespace Roller
variable (r : Roller P L J)

def output (t : r.α) (i : r.I) (σ : ΣK) : Rod K L :=
  r.pads t i σ - form a d σ (r.rods t i)

/-- Its coordinate chart. -/
abbrev coords := r.I × ΣK × L × Arch K

def value (t : r.α) (j : r.coords) : ℤ :=
  k.coord L (r.output a d t j.1 j.2.1) j.2.2

lemma output_eq {t t'} (h : ∀ j, r.value a d k t j = r.value a d k t' j) :
    r.output a d t = r.output a d t' :=
  funext fun _ => funext fun _ => (k.coord L).injective (funext fun j => h (_, _, j))

lemma ent_inj : Function.Injective (fun t => (r.rods t, r.output a d t)) := by
  intro t t' h
  obtain ⟨e,q⟩ := Prod.mk.inj h
  refine r.inj _ _ e (funext fun i => funext fun σ => ?_)
  simpa [output,e] using congrFun (congrFun q i) σ

variable [IsGalois ℚ K]

omit [Fintype J] in
lemma card_coords : (Nat.card r.coords : ℝ) = Nat.card r.I * (C * D) := by
  simp only [coords,Nat.card_prod,IsGalois.card_aut_eq_finrank]
  simp [Arch,Embeddings.card,mul_assoc]

end Roller

/-- Roller setting for a stamp, columns and denominator. -/
structure Loom (P : Setup K S) (k : Kit K) (s : Stamp) (n : ℕ) (c g : ℝ) (u : J → ℝ) (v top : ℝ)
    (a : Cols K L J) (d : 𝓞 K) extends Roller P L J where
  room : Room a d u v top
  ample : g ≤ curtain k J top g
  ready : toRoller.Ready k s n c g u v (curtain k J top g)

variable {a d k}
namespace Loom

local notation "W" => (curtain k J top g)
variable (r : Loom P k s n c g u v top a d)

abbrev z := r.toRoller.output a d
abbrev coord := r.toRoller.value a d k

lemma diameter (t t') (j : r.toRoller.coords) :
    |(r.coord t j : ℝ) - (r.coord t' j : ℝ)| < exp (W + exp (-g)) := by
  rcases j with ⟨i,σ,p⟩
  have hz (t) : |(k.coord L (form a d σ (r.rods t i)) p : ℝ)| ≤ exp (W - g - 4) :=
    r.room.size (r.ready.bound t i) σ p
  have dp := (r.ready.pad t i σ p).diam (r.ready.pad t' i σ p)
  simp only [coord, Roller.value, Roller.output, map_sub, Pi.sub_apply, Int.cast_sub]
  suffices exp W + 2*exp (W-g-4) ≤ exp (W+exp (-g)) by
    rw [abs_lt]
    constructor <;> linarith [abs_lt.mp dp,abs_le.mp (hz t),abs_le.mp (hz t')]
  rw [exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
  rw [mul_add, mul_one, add_comm (exp W), ← exp_add]
  gcongr
  apply le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp 4 by linarith [add_one_le_exp 4])
    (exp_pos _).le)
  rw [← exp_add]
  apply exp_le_exp.mpr
  linarith

def supplement (m : ℕ) t j :=
  chunk m (W+exp (-g)) (r.coord t j)

lemma det {m} (hm : 0 < m) {t t'} (e : r.supplement m t = r.supplement m t')
    (h : ∀ j, (r.coord t j : ZMod m) = r.coord t' j) : r.z t = r.z t' :=
  r.toRoller.output_eq a d k fun j =>
    chunk_sep hm (r.diameter t t' j) (congrFun e j) (h j)

variable [Grading P] [IsGalois ℚ K]

lemma supply (m : ℕ) (h : g ≤ W - log m) :
    r.x.H (r.supplement m) ≤ Nat.card r.I * (C*D) * (W - log m + 2*exp (-g)) := by
  rw [← r.toRoller.card_coords]
  exact chunk_cost _ _ h _

def gap : ℝ :=
  C*D*(W + 2*exp (-g)) - r.x.H r.z / Nat.card r.I

lemma gap_nonneg : 0 ≤ r.gap := by
  rw [gap, sub_nonneg, div_le_iff₀' (Nat.cast_pos.mpr Nat.card_pos),← mul_assoc]
  apply (r.x.ctx.ent_mono (g := r.supplement 1)
    (fun _ _ e => r.det one_pos e (fun _ => Subsingleton.elim ..))).trans
  simpa using r.supply 1 (by simpa using r.ample)

variable [PrismAPI]

def readout := r.x.reveal r.z

def load : Batch P k n s a d u v where
  I := r.I
  α := r.α
  x := r.readout.k
  f := r.rods
  tag i := by
    intro σ j
    let m := hue P n s σ
    have pad := m.carry (show m.check _ _ from r.ready.tag i σ j)
      (r.readout.kernel.carry.comp (fun t => r.pads t i σ j))
    have erased := r.readout.kernel.vanish.comp (fun z => z i σ j)
    have tag := m.sub pad (m.vanish erased)
    change m.check r.readout.k (fun t => form a d σ (r.rods t i) j)
    convert tag using 1
    funext t
    simp [z, Roller.output]
  bound i t := r.ready.bound t i

lemma floor_gap :
    C*((∑ j, u j) + v - bill s n g D - D*(2*exp (-g))) + r.gap ≤ r.load.floor := by
  have size : r.readout.k.e ≤ r.readout.k.H r.rods := by
    rw [← r.readout.k.H_inj (r.toRoller.ent_inj a d)]
    apply (r.readout.k.ctx.ent_pair_le _ r.z).trans_eq
    change r.readout.k.H _ + r.readout.k.H r.z = _
    rw [r.readout.kernel.trivial,add_zero]
  change _ ≤ r.readout.k.H _ / Nat.card r.I
  apply le_trans _ (div_le_div_of_nonneg_right size (by positivity))
  rw [r.readout.kernel.e,sub_div,gap]
  linarith only [r.ready.ent]

lemma floor_low :
    C*((∑ j, u j) + v - bill s n g D - D*(2*exp (-g))) ≤ r.load.floor :=
  (le_add_of_nonneg_right r.gap_nonneg).trans r.floor_gap

lemma rebate (q : Flow.Request P.flow) :
    r.load.price + q.rebate r.x.ctx r.z / Nat.card r.I ≤ C * dutyB k s n c g W := by
  apply le_trans _ r.ready.ht
  have l := r.readout.kernel.ht q
  have p := r.readout.kernel.nonneg
  rw [Load.price]
  change r.readout.k.ht / Nat.card r.I + _ ≤ _
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [l,p]) (Nat.cast_nonneg _)

lemma price : r.load.price ≤ C * dutyB k s n c g W := by
  let q : Flow.Request P.flow := ⟨∅, fun _ => 0, fun _ _ => le_rfl⟩
  simpa [Flow.Request.rebate,q] using r.rebate q

end Loom

lemma spin_loom [PrismAPI] [Grading P] [IsGalois ℚ K] [Nonempty L]
    (pack : Sharp.Packets P c) (hn : 0 < s.m n)
    (hg : 1 ≤ g) (hd : Room a d u v top) :
    Nonempty (Loom P k s n c g u v top a d) := by
  have := hd.nn
  have l : top + g + 10 ≤ curtain k J top g := curtain_ge
  obtain ⟨r,ready⟩ := spin (L := L) k s hn pack u v
    (show 10 ≤ curtain k J top g by linarith) hg
  exact ⟨⟨r,hd,by linarith,ready⟩⟩

end Rect
end OAI.NumberTheory.EllipticRank.Casting
