module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Seesaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneCoin
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Thrust

/-!
# Estimating native penalties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Seesaw

open Filter Topology LatticeModifications PIT Supply
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I} {p : Lamps M} {m : I → Marker}

def Fleck (s : Station I) (p : Lamps M) (m : I → Marker) (a : I → ℝ) :=
  Tendsto (fun i => (p i).factor * a i / s.unit m i) s.U.f (𝓝 0)

lemma length_defect {C : Ac} [Abel C] [Measured C] {X : C} (U V : Sb X) :
    len C (U.defect V) = gap U V := by
  rw [gap,eq_sub_iff_add_eq]
  have h := (len C).sb_push_add V.proj U
  rw [Sb.ker_proj] at h; exact h

lemma Fleck.add {a b : I → ℝ} (h : Fleck s p m a) (k : Fleck s p m b) :
    Fleck s p m (fun i => a i + b i) := by
  simpa only [Fleck,mul_add,add_div,add_zero] using Tendsto.add h k

lemma Fleck.less {a b : I → ℝ} (h : Fleck s p m b) (nn : ∀ i, 0 ≤ a i)
    (lt : ∀ᶠ i in s.U.f, a i ≤ b i) : Fleck s p m a :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun i => div_nonneg (mul_nonneg (p i).pos.le (nn i))
      ((s.s i).unit_pos _).le)
    (lt.mono fun i k => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left k (p i).pos.le) ((s.s i).unit_pos _).le)

def Bottomed (s : Station I) (p : Lamps M) (m : I → Marker) (n : ℕ)
    {X : ∀ i, (p i).C} (T : ∀ i, Sb (X i)) :=
  Fleck s p m fun i => gap ((p i).film.foot _ n) (T i)

private lemma abs_small {X : ∀ i, (p i).C} {S T : ∀ i, Sb (X i)} {n}
    (h : Ble s p m S T)
    (foot : Bottomed s p m n T) :
    Fleck s p m (fun i => gap (S i) (T i)) := by
  have b := (Tendsto.const_mul (n:ℝ) h).add foot
  rw [mul_zero,add_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
    (fun i => div_nonneg (mul_nonneg (p i).pos.le (gap_nonneg ..))
      ((s.s i).unit_pos _).le) (fun i => ?_)
  dsimp only
  rw [← mul_div_assoc,← add_div, ← length_defect, ← length_defect]
  exact div_le_div_of_nonneg_right
    (Jetstream.Arena.ballast_bound _ _ _ le_rfl n) ((s.s i).unit_pos _).le

lemma small_arrears {X Y : ∀ i, (p i).C} {U : ∀ i, Sb (X i)} {V : ∀ i, Sb (Y i)}
    (f : ∀ i, Mor (X i) (Y i)) {n}
    (foot : Bottomed s p m n U)
    (cover : Ble s p m V (fun i => (f i).push (U i)))
    (ker : Small s p m (fun i => (f i).ker.obj)) :
    Fleck s p m (fun i => arrears (p:=(p i).film) (U i) (V i)) := by
  have h : Ble s p m (fun i => (f i).pull (V i)) U := by
    have u := Tendsto.add cover ker
    rw [add_zero] at u
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
      (fun i => div_nonneg ((p i).gap_nonneg ..) ((s.s i).unit_pos _).le) (fun i => ?_)
    rw [← add_div]
    refine div_le_div_of_nonneg_right (((p i).gap_show ..).trans (add_le_add
      ((p i).gap_mono (Mor.push_le_iff.mpr le_rfl) _) le_rfl)) ((s.s i).unit_pos _).le
  refine (abs_small h foot).less (fun _ => le_max_left ..) (.of_forall fun i => ?_)
  apply max_le (gap_nonneg ..)
  rw [sub_le_iff_le_add,add_comm]
  refine (gap_triangle ..).trans (add_le_add ?_ le_rfl)
  rw [← (f i).gap_gc]; exact gap_mono_left le_top _

/-- Native prices at the default file. -/
def filing (o : Office M D) (d : D) (i : I) (A : Tokens) : Prices (o.lamp i).film where
  X := (o.lamp i).eval (M.V i A)
  hot := (o.duo.hi d).signed i A (Office.file M i A)
  cold := (o.duo.lo d).signed i A (Office.file M i A)

variable {x : Qty} {A B Y : I → Tokens} {o : Office M D} {d : D}

private lemma file_auth {h : Heading D ι} [AddCommGroup D]
    (k : o.Fluent s h) (m : Mark s x A m) :
    Auth s A (fun i => Office.file M i (A i)) :=
  k.aboard.toFoundation.wealth.file (m.width.le.mono fun _ => le_trans m.white.nonneg)

private lemma file_order [AddCommGroup D] {h : Heading D ι} (k : o.Fluent s h)
    (z : h.live x d) (ma : Mark s x A m) (sp : RoleSpare s.U A) :
    Ble s o.lamp m (fun i => (filing o d i (A i)).cold) (fun i => (filing o d i (A i)).hot) := by
  have root := ((file_auth k ma).root k.aboard.toAdjusted ma sp).1
  have ord := k.regular.low (k.regular.zone z) _ _ root
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ord
    (fun i => div_nonneg ((o.lamp i).gap_nonneg ..) ((s.s i).unit_pos _).le)
    (fun i => div_le_div_of_nonneg_right ((o.lamp i).gap_push ..) ((s.s i).unit_pos _).le)

private lemma covered_put {p : Lamps M} {P : Plate p} {g : Coins M Y}
    (c : Covered s x P g)
    (ma : Mark s x A m) (sp : RoleSpare s.U A) (fit : Fits s A m Y)
    (eq : ∀ᶠ i in s.U.f, A i ∪ Y i = B i)
    {r t : ∀ i, Slip M i} (u : Auth s A r) (v : Auth s B t) :
    Ble s p m (fun i => P.signed i (B i) (t i))
      (fun i => ((p i).eye.map (put M i (A i) (Y i) (B i) (g i))).push
          (P.signed i (A i) (r i))) := by
  have v' : Auth s (fun i => A i ∪ Y i) t :=
    (v.and eq).mono fun _ ⟨a,b⟩ => by dsimp only; rwa [b]
  refine Tendsto.congr' ?_ (c A m ma sp fit _ _ u v')
  filter_upwards [eq] with i e
  rw [e]

variable [AddCommGroup D] {h : Heading D ι}

def BothFeet (o : Office M D) (s : Station I) (m) (n) (d) (A : I → Tokens) :=
  Bottomed s o.lamp m n (fun i => (filing o d i (A i)).cold) ∧
    Bottomed s o.lamp m n (fun i => (filing o d i (A i)).hot)

theorem filing_penalty [OpenWater]
    (k : o.Fluent s h) (z : h.live x d)
    {fee : Entry I D} (y : FreePulse s fee Y) {g} (v : Vacant s o.lamp (Y := Y) g)
    (ma : Mark s x A m) (mb : Mark s x B m)
    (sa : RoleSpare s.U A) (sb : RoleSpare s.U B)
    (eq : ∀ᶠ i in s.U.f, A i ∪ Y i = B i)
    (fit : Fits s A m Y)
    {n} (fa : BothFeet o s m n d A) (fb : BothFeet o s m n d B) :
    Fleck s o.lamp m (fun i => penalty (filing o d i (A i)) (filing o d i (B i)) n) := by
  have uw := y.toWordTag.approaches_word
  rw [y.blank.1] at uw
  have c := k.aboard.sail.coversVacant _ y.usage.toAllowed y.usage.spare.2 uw v x
  have q := (k.regular.stretch _ _ (k.regular.zone z) _ ma.white le_rfl).2
  have move (i) := covered_put (c _ (q i)) ma sa fit eq (file_auth k ma) (file_auth k mb)
  have ker := (v.mark ma fit eq).1
  have a := small_arrears _ fa.1 (move true) ker
  have b := small_arrears _ fa.2 (move false) ker
  exact (((abs_small (file_order k z ma sa) fa.2).add
    (abs_small (file_order k z mb sb) fb.2)).add (a.add b)).add fb.1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Seesaw
