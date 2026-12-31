module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData.Low
public import OAI.NumberTheory.Langlands.Bind
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Tariff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Component.FormLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.TariffBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Reframe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-! # Arithmetic degree lattices -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open FundamentalCurve Trop

variable {k B : Type} [Field k] [CommRing B] [Algebra k B]
variable {R : Arith} {X : R.G} {s : k →+* R.k} {ℓ : TorsionLength R}

/-- A rational action with many units. -/
public structure Form.On (L : Form X) (ρ : B →ₐ[k] R.End s X) : Prop where
  rat (b) : (L.meter s).rat (ρ b)
  many : ManyUnits k B

namespace Form.On

variable {L : Form X} {ρ : B →ₐ[k] R.End s X} (h : L.On ρ) (t : ℓ.Tariff)

def move (u : Bˣ) (M : L.Component) : L.Component :=
  ⟨M.val.reframe (KEnd.isoOf ρ u),
   (edist_triangle _ (L.reframe (KEnd.isoOf ρ u)) _).trans_lt
     (ENNReal.add_lt_top.mpr
       ⟨by rw [edist_reframe]; exact M.finite,
        (pole_hom_finite ..).mp (h.rat u)⟩)⟩

lemma move_inv (u : Bˣ) (M) : h.move u⁻¹ (h.move u M) = M := by
  apply Component.ext
  dsimp only [move]
  rw [← reframe_trans, KEnd.isoOf_inv]
  simp

lemma move_mono (u) : Monotone (h.move u) :=
  fun _ _ he => reframe_mono he _

def perm (u : Bˣ) : L.Component ≃o L.Component where
  toFun := h.move u
  invFun := h.move u⁻¹
  left_inv := h.move_inv u
  right_inv M := by simpa using h.move_inv u⁻¹ M
  map_rel_iff' {a b} :=
    show h.move u a ≤ h.move u b ↔ _ from
    ⟨fun he => by simpa [move_inv] using h.move_mono u⁻¹ he, fun he => h.move_mono u he⟩

public def lat : LatticeData k B L.Component where
  deg M := ℓ.deg M / R.rank X
  perm := h.perm
  binds M N := binds ρ M.val N.val
  manyUnits := h.many
  mono _ _ he := div_le_div_of_nonneg_right (t.mono he) (R.rank_nonneg _)
  modular M N := by rw [← add_div, ← add_div]; exact congrArg (· / _) (t.modular M N)
  perm_mul u v M := by
    apply Component.ext
    change M.val.reframe (KEnd.isoOf ρ (u*v)) = _
    rw [KEnd.isoOf_mul,reframe_trans]
    rfl
  shift u M N := by
    rw [← sub_div,← sub_div,t.sub,t.sub]
    exact congrArg (· / _) (t.reframe_delta (KEnd.isoOf ρ u) M.val N.val)
  unit_binds u M N := unit_binds ρ u M.val N.val

public section

lemma deg (M) : (h.lat t).deg M = ℓ.deg M / R.rank X := by rfl

lemma binds (M N) : (h.lat t).binds M N = Form.binds ρ M.val N.val := by rfl

lemma val_perm (u M) :
    ((h.lat t).perm u M).val = M.val.reframe (KEnd.isoOf ρ u) := by rfl

lemma delta (M N) :
    (h.lat t).δ M N = (ℓ.pole N M (aid X)).toReal / R.rank X := by
  rw [LatticeData.δ,deg,deg,t.aid,← sub_div,sup_comm]

lemma delta_perm (M N u) :
    (h.lat t).δ M ((h.lat t).perm u N) =
      (ℓ.pole N M (KEnd.hom (ρ u))).toReal / R.rank X := by
  rw [delta,val_perm,← t.hom_eq]
  rfl

lemma delta_base (u) :
    (h.lat t).δ L.base ((h.lat t).perm u L.base) = L.fee s ℓ (ρ u) :=
  h.delta_perm t L.base L.base u

lemma perm_agree {ℓ' : TorsionLength R} (t' : ℓ'.Tariff) :
    (h.lat t).perm = (h.lat t').perm := by rfl

variable (g : ℓ.FullTariff)

lemma full_deg (M) :
    (h.lat g.toTariff).deg M = (M.val.deg - L.deg) / R.rank X := by
  rw [deg,g.deg_eq]
  rfl

lemma full_permute (u M) :
    (h.lat g.toTariff).deg ((h.lat g.toTariff).perm u M) =
      (h.lat g.toTariff).deg M := by
  rw [full_deg _ g,full_deg _ g,val_perm,deg_reframe]

end
end Form.On
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
