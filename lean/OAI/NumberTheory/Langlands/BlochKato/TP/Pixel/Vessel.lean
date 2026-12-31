module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Fork
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Echo

/-!
# Pixel: contact-limited split bills

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]


variable (R : Rates K) {F G : Profile K} {l : LieQuotient K} {A H L : ℝ} {Y : Pin}

lemma rad_step {a z : TimeGroup K} (ha : exp |a.1.toAdd| ≤ A)
    (hb : exp |(a*z).1.toAdd| ≤ A) :
    exp |z.1.toAdd| ≤ A ^ 2 := by
  rw [show z.1.toAdd = (a*z).1.toAdd - a.1.toAdd by simp]
  rw [sq]
  refine (exp_le_exp.mpr (abs_sub ..)).trans ?_
  rw [exp_add]
  exact mul_le_mul hb ha (exp_pos _).le ((exp_pos _).le.trans hb)

lemma dry_separated (f : Bound l A H L F) (g : Bound l A H L G) (d : Dry F G) :
    Separated l (A ^ 2) (2*A*H) L F G :=
  .of_shape (one_le_pow₀ f.one_le) f.dual.toEdgeShape g.dual.toEdgeShape d.inf
    (fun _ _ a b => rad_step (f.region _ a) (g.region _ b))

variable [R.Valid]


def vessel (l : LieQuotient K) (A H L : ℝ) : Pin :=
  (2 : ℝ) • R.pail l A H L

lemma vessel_bill (a : 1 ≤ A) (h : 0 ≤ H) (u : 1 ≤ L)
    (s : Separated l A H L F G)
    (y : ∀ x : PinPoint, Light.Contact x.rational F G → vessel R l A H L x ≤ Y x) :
    PairBill F G Y := by
  intro x
  by_cases c : Light.Contact x.pinPoint.rational F G
  · exact ((R.pail_seal a h u s).smul 2 |>.shield x).increase (y _ c)
  · refine (SealAt.miss fun f z hz p q => c ?_).shield
    exact ⟨x,rfl,f,f*z,pos_of_mul_pos_right p (NNReal.coe_nonneg _),
      pos_of_mul_pos_right q (NNReal.coe_nonneg _),by simpa⟩

variable (l)

lemma vessel_nn (h : 0 ≤ H) (u : 1 ≤ L) : 0 ≤ vessel R l A H L :=
  smul_nonneg (by norm_num) (R.pail_nonneg l A h (zero_le_one.trans u))

lemma vessel_width (a : 1 ≤ A) (h : 0 ≤ H) (u : 1 ≤ L) :
    Pin.width (vessel R l A H L) ≤ 2 * (max 1 (R.price l) * A ^ 6 * H * L) := by
  rw [vessel,map_smul]
  exact mul_le_mul_of_nonneg_left (R.pail_bound l a h u) (by norm_num)

variable {l}


lemma cut_nn {p : Pin} (h : 0 ≤ p) (s) : 0 ≤ Pin.cut s p := by
  intro x; rw [Pin.cut_apply]; split <;> [exact h x; exact le_rfl]

lemma cut_le {p : Pin} (h : 0 ≤ p) (s) : Pin.cut s p ≤ p := by
  intro x; rw [Pin.cut_apply]; split <;> [exact le_rfl; exact h x]

lemma dry_bill (f : Bound l A H L F) (g : Bound l A H L G) (d : Dry F G) :
    ∃ y, 0 ≤ y ∧ PairBill F G y ∧
      (∀ x : PinPoint, y x ≠ 0 → Light.Contact x.rational F G) ∧
      Pin.width y ≤ 2 * (max 1 (R.price l) * (A^2)^6 * (2*A*H) * L) := by
  have a : 1 ≤ A^2 := one_le_pow₀ f.one_le
  have h := f.dual.height_nonneg
  have u := f.one_le_lip
  have nn := vessel_nn R l (A := A^2) h u
  let s := {v | Light.Contact v F G}
  refine ⟨_,cut_nn nn s,vessel_bill R a h u (dry_separated f g d)
    (fun x c => by rw [Pin.cut_apply, ite_eq_left (show x.rational ∈ s from c)]),
    ?_,(Pin.width_mono (cut_le nn s)).trans (vessel_width R l a h u)⟩
  intro x; rw [Pin.cut_apply]; split
  · exact fun _ => ‹x.rational ∈ s›
  · simp


include R in
lemma dry_gentle (f : Gentle F) (g : Gentle G) (d : Dry F G) :
    ∃ y, 0 ≤ y ∧ PairBill F G y ∧
      (∀ x : PinPoint, y x ≠ 0 → Light.Contact x.rational F G) := by
  obtain ⟨_,f,g⟩ := ((web_bound f).and (web_bound g)).exists
  obtain ⟨_,f,g⟩ := (f.and g).exists
  obtain ⟨_,n,h,c,_⟩ := dry_bill R f g d
  exact ⟨_,n,h,c⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
