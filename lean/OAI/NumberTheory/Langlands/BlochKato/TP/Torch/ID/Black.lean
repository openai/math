module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Night
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular

/-! Canonical darkness lattice from single places -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections FundamentalCurve Tower Arith TimeGroup Filter
open scoped Ac Topology

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}
  {r : ℝ} {t : Tape B.P r} {l : t.Label q.G} {w : ℝ}

variable {p d : Pin} {X Y : (t.T w).Cut}

/-- Patch through disjoint places. -/
lemma dots {F : LField} (P : Pin → Prop) (zero : P 0)
    (single : ∀ (v : Place F) (d : ℝ), 0 < d → P (dot F v d))
    (join : ∀ p q : Pin, 0 ≤ p → p.Through F → 0 ≤ q → q.Through F → p ⊔ q = p+q →
      P p → P q → P (p ⊔ q)) (hp : 0 ≤ p) (hf : p.Through F) : P p := by
  classical
  let D (v) := dot F v (p.down F v)
  let Q (s : Finset _) := ∑ v ∈ s, D v
  suffices ∀ s ⊆ (p.down F).support, 0 ≤ Q s ∧ (Q s).Through F ∧ P (Q s) by
    rw [←hf.expand]
    exact (this _ le_rfl).2.2
  intro s sub
  induction s using Finset.induction_on with
  | empty =>
    rw [show Q ∅ = 0 by simp [Q]]
    exact ⟨le_rfl,Pin.through_zero,zero⟩
  | @insert v s h ih =>
    obtain ⟨a,b,c⟩ := ih ((Finset.subset_insert _ _).trans sub)
    have g : 0 < p.down F v := lt_of_le_of_ne (hp _) (Ne.symm
      (Finsupp.mem_support_iff.mp (sub (Finset.mem_insert_self v s))))
    have u : 0 ≤ D v := dot_nn g.le
    have t : (D v).Through F := dot_through ..

    have e : D v ⊔ Q s = D v + Q s := Voice.ext fun x => by
      change max (D v x) (Q s x) = D v x + Q s x
      by_cases k : x.place F = v
      · have z : Q s x = 0 := by simp [Q,D,dot,k,mul_ite,h]
        rw [z,max_eq_left (show 0 ≤ D v x from u x),add_zero]
      · have z : D v x = 0 := by simp [D,dot,k]
        rw [z,max_eq_right (show 0 ≤ Q s x from a x),zero_add]
    rw [show Q (insert v s) = D v + Q s from Finset.sum_insert h,← e]
    exact ⟨u.trans le_sup_left,t.sup b,join _ _ u t a b e (single v _ g) c⟩

lemma black_bot (hp : 0 ≤ p) (big : w ≤ Pin.width p) : Black l w p ⊥ where
  clear := Bundle.d_bot _
  dark := fun _ a _ => .of_forall fun _ _ => shade_bot (smul_nonneg a.le hp)
  lower := by rw [max_eq_right (sub_nonpos.mpr big),mul_zero,Sb.rk_bot]

lemma dark_le_pin [B.Regular] (le : p ≤ d) (h : PinDark q l w d X) :
    PinDark q l w p X := fun _ a b =>
  (h _ a b).mono fun _ k r => shade_anti (smul_le_smul_of_nonneg_left le a.le) (k r)

variable (hl : (Level.lie q).IsTape l) (hw : 0 ≤ w) (hp : 0 ≤ p) (hd : 0 ≤ d)
include hl hw

section
variable [B.Regular]

lemma black_zero : Black l w 0 ⊤ where
  clear := by rw [Bundle.Clear,Bundle.d_top,(hl.tape.neutral hw).deg,EReal.coe_zero]
  dark := fun a _ _ => .of_forall fun _ _ => by rw [smul_zero]; exact shade_zero
  lower := by simp [hl.tape.rk_T hw,max_eq_left hw]


include hp hd

lemma black_inf (h : Black l w p X) (k : Black l w d Y) :
    (t.T w).Clear (X ⊓ Y) ∧ PinDark q l w (p ⊔ d) (X ⊓ Y) := by
  have c := clear_inf (hl.tape.neutral hw) h.clear k.clear
  refine ⟨c,fun a b z => ?_⟩
  filter_upwards [h.dark a b z,k.dark a b z] with f s u r
  have pp := smul_nonneg b.le hp
  have dd := smul_nonneg b.le hd
  rw [show a • (p ⊔ d) = a • p ⊔ a • d from Voice.ext fun x => mul_max_of_nonneg (p x) (d x) b.le]
  exact shade_join pp dd (shade_le pp (rat h.clear) (rat c) (s r) inf_le_left)
    (shade_le dd (rat k.clear) (rat c) (u r) inf_le_right)

lemma black_disj (h : Black l w p X) (k : Black l w d Y) (e : p ⊔ d = p+d) :
    Black l w (p ⊔ d) (X ⊓ Y) := by
  obtain ⟨c,s⟩ := black_inf hl hw hp hd h k
  refine ⟨c,s,?_⟩
  rw [e,map_add,mul_max_of_nonneg _ _ hl.tape.mult_pos.le,mul_zero]
  refine max_le ?_ (by rw [← Sb.rk_bot (X := (t.T w).gen)]; exact rk_mono bot_le)
  have m := hl.tape.mult_pos.le
  have u := (mul_le_mul_of_nonneg_left (le_max_left ..) m).trans h.lower
  have v := (mul_le_mul_of_nonneg_left (le_max_left ..) m).trans k.lower

  have a := (rk_mono (show X ⊔ Y ≤ ⊤ from le_top)).trans_eq (hl.tape.rk_T hw)
  linarith only [a,u,v,rk_sup_add_rk_inf X Y]

end

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [B.R.Ambient] [LevelSourceAPI] [KernelAPI] [FocusSlopeAPI]

lemma black_dots {F : LField}
    (get : ∀ (v : Place F) (d : ℝ), 0 < d → ∃ X, Black l w (dot F v d) X)
    (hp : 0 ≤ p) (hf : p.Through F) : Black l w p (kPin q l w p) := by
  have ex := dots (fun p => ∃ X, Black l w p X) ⟨_,black_zero hl hw⟩ get
    (fun _ _ a _ b _ e ⟨_,h⟩ ⟨_,k⟩ => ⟨_,black_disj hl hw a b h k e⟩) hp hf
  obtain ⟨_,h⟩ := ex
  exact h.canonical hl hw hp

omit hl hw

/-- Canonical cuts at all Lie stages of a tower attain darkness. -/
structure Grid (T : Tower B) : Prop where
  black {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
      (hl : (Level.lie q).IsTape l) {w : ℝ} (hw : 0 ≤ w)
      {p : Pin} (hp : 0 ≤ p) (fit : p.Fits q) : Black l w p (kPin q l w p)

namespace Grid

lemma zero (hl : (Level.lie q).IsTape l) (hw : 0 ≤ w) : kPin q l w 0 = ⊤ :=
  (black_zero hl hw).eq hl hw le_rfl

variable (g : Grid T) (hl : (Level.lie q).IsTape l) (hw : 0 ≤ w)
  (hp : 0 ≤ p) (fp : p.Fits q)
include g hl hw hp fp

omit g fp in
lemma bot (big : w ≤ Pin.width p) : kPin q l w p = ⊥ :=
  (black_bot hp big).eq hl hw hp

lemma anti (le : p ≤ d) (fd : d.Fits q) : kPin q l w d ≤ kPin q l w p := by
  have k := g.black hl hw (hp.trans le) fd
  exact (g.black hl hw hp fp).detect hl hw hp (night hl hw k.clear (dark_le_pin le k.dark))

lemma sup (hd : 0 ≤ d) (fd : d.Fits q) :
    kPin q l w (p ⊔ d) = kPin q l w p ⊓ kPin q l w d := by
  have fit := fp.sup fd
  refine le_antisymm (le_inf (g.anti hl hw hp fp le_sup_left fit)
    (g.anti hl hw hd fd le_sup_right fit)) ?_
  have b := hp.trans (le_sup_left (b := d))
  obtain ⟨c,s⟩ := black_inf hl hw hp hd (g.black hl hw hp fp) (g.black hl hw hd fd)
  exact (g.black hl hw b fit).detect hl hw b (night hl hw c s)

end Grid

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
