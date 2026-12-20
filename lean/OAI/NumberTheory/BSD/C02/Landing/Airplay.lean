module

public import OAI.NumberTheory.BSD.C02.Landing.Pitch
public import OAI.NumberTheory.BSD.C02.Spray.Read

/-!
# Emitting scored bases

From a core tape at the center to an actual change of basis acting on
the origin. We use internal scalar realizations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Landing

open Filter
open scoped Classical

universe u
variable {I : Type u} {K S : Type}

theorem dilate_core {A B : Slot} (C : Slot) (w : C → ℝ)
    (t : C → B → A → K) (s : ℝ) :
    (Spray.core C w t).dilate s = Spray.core C (fun j => s * w j) t := by
  simp [Spray.dilate, Spray.core, Format.atom, Format.rescore, Format.map, ExtendedRiemannHypothesis.View.map_atom]

variable [Field K]
variable {a : Atmos I K} {A B : Row I}

/-- Mist at center associated to scored columns. -/
@[implicit_reducible]
def flute (g : Change a A B) (p : Pitch A) : Mist a.U K 1 B :=
  .core _ A p (fun i j _ k => g.hom i k j)

theorem flute_center (g : Change a A B) (p : Pitch A) :
    (flute g p).Centered :=
  Eventually.of_forall fun _ => Format.supp_atom ..

private abbrev o (a : Atmos I K) (A : Row I) : Mist a.U K 1 A := .origin ..

private theorem o_val (i : I) (k j : A i) :
    ((o a A) i).val (k,()) () j = (if k = j then (1 : K) else 0) := by
  simp [Mist.origin, Spray.origin, Spray.core]
  exact if_congr (by rw [Prod.mk.injEq]; simp) rfl rfl

theorem flute_compare {g : Change a A B} {p : Pitch A} {b : ℝ}
    (hg : g.Integral) (hb : ∀ i j, |p i j| ≤ b) :
    (flute g p).Compare a b := by
  refine ⟨flute_center g p, ?_, ?_⟩
  · intro d hd
    filter_upwards [hg.1 _ (sub_pos.mpr hd)] with i hi
    refine ⟨Matrix.of fun j k => g.hom i k.1 j, ?_, ?_⟩
    · rintro j ⟨⟩ k
      change g.hom i k j = ∑ l : B i × Unit, g.hom i l.1 j * ((o a B) i).val l () k
      simp [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
      · rw [o_val, ite_eq_left rfl, mul_one]
      · intro l _ h; rw [o_val, ite_eq_right h, mul_zero]
    · rintro j ⟨k, ⟨⟩⟩
      refine (hi _ _).trans (WithBot.coe_le_coe.mpr ?_)
      change d - b ≤ d + 0 - p i j
      rw [add_zero]
      exact sub_le_sub_left ((le_abs_self _).trans (hb i j)) d
  · intro d hd
    filter_upwards [hg.2 _ (sub_pos.mpr hd)] with i hi
    refine ⟨Matrix.of fun k j => g.inv i j k.1, ?_, ?_⟩
    · rintro ⟨k, ⟨⟩⟩ ⟨⟩ l
      change ((o a B) i).val (k,()) () l =
        ∑ j : A i, g.inv i j k * g.hom i l j
      symm
      calc
        _ = (g.hom * g.inv) i l k :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = _ := by rw [g.hom_inv, Mat.one_apply, Matrix.one_apply, o_val]; exact if_congr eq_comm rfl rfl
    · rintro ⟨k, ⟨⟩⟩ j
      refine (hi _ _).trans (WithBot.coe_le_coe.mpr ?_)
      change d - b ≤ d + p i j - 0
      rw [sub_zero, sub_eq_add_neg]
      exact add_le_add le_rfl (abs_le.mp (hb i j)).1

private theorem post_val {p : Pitch A} (g : Change a A B) (z : Spin a p) (i : I)
    (j : A i) (k : B i) :
    ((o a A).post (z.change.trans g).hom i).val (j,()) () k =
      g.hom i k j * z i j := by
  change (∑ l : A i, (g.hom * z.mat) i k l * ((o a A) i).val (j,()) () l) = _
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [o_val, ite_eq_left rfl, mul_one, Spin.mul_apply']
  · intro l _ h; rw [o_val, ite_eq_right (Ne.symm h), mul_zero]

variable [CharZero K] [a.Air] {D : Catalog S}

private theorem shift_emit_zero (r : Read a D) (x : Mist a.U K 1 A) :
    r.P.shift (r.emit 1 x) 0 = r.emit 1 x := by
  rw [← r.emit_shift 1 x tendsto_const_nhds]
  apply r.emit_match
  filter_upwards with i
  exact Format.Match.of_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl)
    (fun j => (add_zero ((x i).fmt.score j)).symm) (fun _ => rfl)

theorem emit_flute (r : Read a D) (g : Change a A B) {p : Pitch A} (z : Spin a p) :
    r.emit 1 (flute g p) = r.P.act (z.change.trans g) (r.P.o 1 A) := by
  rw [Panel.act, ← r.emit_origin, ← r.emit_post]
  let y := (o a A).post (z.change.trans g).hom
  change _ = r.emit 1 y
  have hy : y.Centered := Eventually.of_forall fun _ => Format.supp_atom ..
  apply le_antisymm
  · rw [← shift_emit_zero r y]
    apply r.emit_center_le 1 (flute_center _ _) hy
    intro d hd
    filter_upwards [z.inv.upper d hd] with i hi
    refine ⟨Matrix.of (fun (j : A i) (l : A i × Unit) =>
      if l.1 = j then (z.inv i j : K) else 0), ?_, ?_⟩
    · rintro j ⟨⟩ k
      change g.hom i k j = ∑ l : A i × Unit,
        (if l.1 = j then (z.inv i j : K) else 0) * (y i).val l () k
      simp [Fintype.sum_prod_type]
      unfold y
      rw [post_val]
      simp [Spin.inv, mul_comm]
    · rintro j ⟨l, ⟨⟩⟩
      change (a.tariff i).scalar (if l = j then (z.inv i j : K) else 0) ≤ ↑(d + 0 - p i j)
      split
      · rw [add_zero, sub_eq_add_neg, add_comm d]; exact hi j
      · simp
  · rw [← shift_emit_zero r (flute _ _)]
    apply r.emit_center_le 1 hy (flute_center _ _)
    intro d hd
    filter_upwards [z.upper d hd] with i hi
    refine ⟨Matrix.of (fun (l : A i × Unit) (j : A i) =>
      if l.1 = j then (z i j : K) else 0), ?_, ?_⟩
    · rintro ⟨l, ⟨⟩⟩ ⟨⟩ k
      unfold y
      rw [post_val]
      change _ = ∑ j : A i, (if l = j then (z i j : K) else 0) * g.hom i k j
      simp [mul_comm]
    · rintro ⟨l, ⟨⟩⟩ j
      change (a.tariff i).scalar (if l = j then (z i j : K) else 0) ≤ ↑(d + p i j - 0)
      split
      · simpa only [sub_zero, add_comm d] using hi j
      · simp

end OAI.NumberTheory.BSD.C02.Landing
