module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Time
public import OAI.NumberTheory.BSD.RADCOM.C02.Mark

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.CT
open OAI.NumberTheory.HeckeWeil.G
open OAI.NumberTheory.BSD.RADCOM.Mark hiding frame

variable {τ : Type}

abbrev incl (A : Mark.frame frame τ) : Mark.frame (Rows.frame Coord) τ := (input A.1, A.2)

abbrev inclGate {A B : Mark.frame frame τ} (g : A ⟶ᵍ B) : incl A ⟶ᵍ incl B :=
  (inputGate g.1, g.2)

/-- Restriction of a web. -/
@[instance_reducible] def restriction (W : Web (Mark.frame (Rows.frame Coord) τ)) :
    Web (Mark.frame frame τ) where
  Pt A := W (incl A)
  act g := W.act (inclGate g)
  ten {A B} := W.ten (A := incl A) (B := incl B)
  act_id {A} := W.act_id (A := incl A)
  act_seq g h := W.act_seq (inclGate g) (inclGate h)
  act_par g h := W.act_par (inclGate g) (inclGate h)
  act_swap {A B} := W.act_swap (A := incl A) (B := incl B)
  act_assoc {A B C} := W.act_assoc (A := incl A) (B := incl B) (C := incl C)
  act_unitor {A} := W.act_unitor (A := incl A)
  act_zero g := W.act_zero (inclGate g)
  dist_act g := W.dist_act (inclGate g)
  ten_zero A B := W.ten_zero (incl A) (incl B)
  dist_ten_r {A B} := W.dist_ten_r (A := incl A) (B := incl B)

variable (W : Web (Mark.frame (Rows.frame Coord) τ)) [Lat W]

instance restrictionLat : Lat (restriction W) where
  comparison A := CompleteCat.comparison (W := W) (incl A)
  complete A := CompleteCat.complete (W := W) (incl A)
  kit A := LatData.kit (W := W) (incl A)
  rate_one A := Lat.rate_one (W := W) (incl A)
  act_inf g := Lat.act_inf (W := W) (inclGate g)
  act_shift g := Lat.act_shift (W := W) (inclGate g)
  inf_ten {A B} := Lat.inf_ten (W := W) (A := incl A) (B := incl B)
  sup_ten {A B} := Lat.sup_ten (W := W) (A := incl A) (B := incl B)
  shift_ten {A B} := Lat.shift_ten (W := W) (A := incl A) (B := incl B)

instance [AllTight W] : AllTight (restriction W) where
  tight {A} := AllTight.tight (W := W) (A := incl A)

instance [TrivialCenter W] : TrivialCenter (restriction W) where
  center {A} := TrivialCenter.center (W := W) (A := incl A)

instance [Loose W] : Loose (restriction W) where
  lstk I {A} := lstk (W := W) (A := incl A) I
  lmix I {A} := lmix (W := W) (A := incl A) I
  lstk_inf I {A} := Loose.lstk_inf (W := W) (A := incl A) I
  lstk_sup I {A} := Loose.lstk_sup (W := W) (A := incl A) I
  lstk_shift I {A} := Loose.lstk_shift (W := W) (A := incl A) I
  dist_lstk I {A} := Loose.dist_lstk (W := W) (A := incl A) I
  lstk_const I {A} := Loose.lstk_const (W := W) (A := incl A) I
  lstk_ten I {A B} := Loose.lstk_ten (W := W) (A := incl A) (B := incl B) I
  ctrl_lstk I {A B} g :=
    Loose.ctrl_lstk (W := W) (A := incl A) (B := incl B) I (fun i => inputGate (g i))
  perm_lstk I J {A} := Loose.perm_lstk (W := W) (A := incl A) I J
  fuse_lstk I J {A} := Loose.fuse_lstk (W := W) (A := incl A) I J
  lmix_id I {A} := Loose.lmix_id (W := W) (A := incl A) I
  lmix_trans I {A} := Loose.lmix_trans (W := W) (A := incl A) I
  lmix_inf I {A} := Loose.lmix_inf (W := W) (A := incl A) I
  lmix_shift I {A} := Loose.lmix_shift (W := W) (A := incl A) I
  dist_lmix I {A} := Loose.dist_lmix (W := W) (A := incl A) I
  lmix_act I {A B} g e :=
    Loose.lmix_act (W := W) (A := incl A) (B := incl B) I g (inclGate e)
  lmix_ten I {A B} := Loose.lmix_ten (W := W) (A := incl A) (B := incl B) I
  lmix_const I {A} := Loose.lmix_const (W := W) (A := incl A) I
  lmix_only I {A} := Loose.lmix_only (W := W) (A := incl A) I
  lshear_elim {A} := Loose.lshear_elim (W := W) (A := incl A)

theorem frame_full (A B : frame)
    (h : (ω : frame.Ω) → frame.L A ω ≃ frame.L B ω) :
    ∃ g : A ⟶ᵍ B, ∀ ω, frame.eval g ω = h ω :=
  ⟨fun ω => Equiv.ulift.symm.trans ((h ω).trans .ulift), fun _ => rfl⟩

open Filter

theorem fixed_perm (I J : Slots) (g : frame.copy I ⟶ᵍ frame.copy J) :
    ∃ e : I ≃ J, ∀ᶠ k in ui, inputGate g k = inputGate (frame.perm I J e) k := by
  by_contra he
  replace he := not_exists.mp he
  have h : ∀ e : I ≃ J, ∀ᶠ k in ui, inputGate g k ≠ e :=
    fun e => Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp (he e))
  obtain ⟨k,hk⟩ := (eventually_all.mpr h).exists
  exact hk _ rfl

end OAI.NumberTheory.BSD.RADCOM.CT
