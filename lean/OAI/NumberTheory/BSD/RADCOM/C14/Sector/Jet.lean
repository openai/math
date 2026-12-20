module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
public import OAI.NumberTheory.BSD.RADCOM.C14.Sector.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Finite
import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction

/-!
# Even sectors of unary jet packets

The rank formulas for generic packets and their local specializations
yield directness of the *dual* sectors, both generic and local.
-/

set_option maxHeartbeats 80000

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) [W.Coords] (E : Curve) (t : ℝ)
  {w : ℝ} {ι : Type} [Fintype ι] {P : ι → E.Point KB}

@[expose] public def jetSector (w : ℝ) {ι : Type} [Fintype ι] (P : ι → E.Point KB) :
    Sector W ι :=
  ⟨W.unary t w, fun i => (W.η.ob (W.unary t w)).perp
    (W.jet E t w (P i) (w / Fintype.card ι))⟩

public theorem unaryRegister (hw : 0 < w) : W.Register (W.unary t w) :=
  ⟨W.neutral_unary .., by rw [W.r_unary, max_eq_left hw.le]; exact hw⟩

section
variable [BackAPI] {C : Sheet} {X : C.Ob} (q : C.Charge)

private theorem span (U : ι → C.Cut) (hz : meets X.full U = ⊥) :
    Finset.univ.sup (fun i => X.perp (U i)) = X.back.full := by
  refine le_antisymm (Finset.sup_le (fun i _ => X.perp_le _)) ?_
  rw [← X.perp_bot, Ob.perp_le_iff, ← hz]
  rw [le_meets_fin_iff]
  exact ⟨X.orth_le _, fun i => Ob.perp_le_iff.mp
    (Finset.le_sup (f := fun i => X.perp (U i)) (Finset.mem_univ i))⟩

/-- Charge criterion works in both generic and coherent/back sheets. -/
private theorem direct [Nonempty ι] (U : ι → C.Cut)
    (s : q.Strict X.full) (hu : ∀ i, U i ≤ X.full)
    (len : ∀ i, q.obj X - q (U i) = q.obj X / Fintype.card ι)
    (h : q (meets X.full U) = 0) :
    Direct X.back (fun i => X.perp (U i)) := by
  have hz : meets X.full U = ⊥ := by
    by_contra ne
    exact (s (Set.mem_Iic.mpr bot_le) (Set.mem_Iic.mpr (meets_fin_le_self ..))
      (bot_lt_iff_ne_bot.mpr ne)).ne (q.zero.trans h.symm)
  have e := span U hz
  refine ⟨Finset.supIndep_of_val_le_below q.back e.le q.back.zero
    (fun _ _ _ _ => q.back.val _ _) ?_ ?_, e⟩
  · intro V hv ne
    have k : X.orth V < X.full := by
      refine (X.orth_le V).lt_of_ne ?_
      intro e
      exact ne (by rw [← Ob.perp_orth hv, e, X.perp_full])
    have l := s (Set.mem_Iic.mpr k.le) Set.self_mem_Iic k
    rwa [q.orth hv, q.full, sub_lt_self_iff] at l
  · rw [e, q.back.full, q.back_obj]
    refine le_of_eq ?_
    calc
      _ = ∑ _i : ι, q.obj X / Fintype.card ι :=
        Finset.sum_congr rfl (fun i _ => (q.back_perp (hu i)).trans (len i))
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀]
        positivity

end

variable [Nonempty ι]

local notation "A" => W.unary t w
local notation "X" => W.η.ob A
local notation "d" => w / (Fintype.card ι : ℝ)
local notation "J" => (fun i => W.jet E t w (P i) d)

private theorem sum_width (hw : 0 < w) : (∑ _i : ι, max d 0) = w := by
  rw [max_eq_left (by positivity), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀]
  positivity

variable [JetLaw]

private theorem site_length (hw : 0 < w) (i : ι) :
    W.r A - len (J i) = W.r A / Fintype.card ι := by
  have dw : d ≤ w :=
    div_le_self hw.le (by exact_mod_cast Fintype.card_pos (α := ι))
  rw [W.len_jet, max_eq_left (by positivity : 0 ≤ d), max_eq_left (sub_nonneg.mpr dw),
    W.r_unary, max_eq_left hw.le, sub_sub_cancel]

variable [BackAPI]

public theorem jetSector_even (hw : 0 < w) (hi : Function.Injective P) :
    (jetSector W E t w P).Even := by
  have h (i) : W.Reg A (J i) := W.reg_jet ..
  refine { bundle := W.bundle_unary ..
           regular := ?_
           direct := ?_
           register := unaryRegister W t hw
           len := ?_ }
  · intro i
    change W.Regular A ((X).perp (J i))
    refine ⟨⟨W.bundle_unary .., (X).perp_le _⟩, ?_⟩
    rw [Ob.orth_perp (h i).le]; exact h i
  · refine direct (Length.charge _) («X» := X) J (fun _ _ _ _ l => strictMono_len l)
      (fun i => (h i).le) (site_length W E t hw) ?_
    change len (meets (X).full J) = 0
    rw [W.len_meets_jet E t w hi (fun _ => d), sum_width hw, sub_self, max_self]
  · intro i
    exact (Ob.len_perp (h i).le).trans (site_length W E t hw i)

public theorem jetSector_here (hw : 0 < w) (hi : Function.Injective P)
    (hP : ∀ i, P i ∈ E.dyadic) {p : Nat.Primes} (hp : E.Good p) :
    (jetSector W E t w P).Here (W.place p) where
  bar_direct {h} hh := by
    let v := W.place p
    have r (i) : W.Reg A (J i) := W.reg_jet ..
    have e : (jetSector W E t w P).bar v h =
        fun i => (v.red h A).perp (v.spec h A (J i)) := by
      funext i
      rw [← Ob.orth_perp (r i).le]
      rfl
    rw [e]
    apply direct W.charge (fun i => v.spec h A (J i)) (v.tor_red hh A).strict
      (fun i => (W.extended p).spec_le hh (r i).toHost)
    · intro i
      rw [W.charge_obj, v.d_red hh (W.bundle_unary ..),
        (W.extended p).charge_spec hh (r i).toHost, ← mul_sub, site_length W E t hw i,
        ← mul_div_assoc]
    · exact (W.charge_meets_spec_jet E t w hp hh hi hP (fun _ => d)).trans
        (by rw [sum_width hw, sub_self, max_self, mul_zero])

end OAI.NumberTheory.BSD.RADCOM.C14
