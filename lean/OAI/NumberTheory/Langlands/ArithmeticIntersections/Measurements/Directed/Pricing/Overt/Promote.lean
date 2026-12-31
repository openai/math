module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Stage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Stroke

/-!
# Clock plan existence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Overt

open Combinatorics.Langlands.Crossing Splice

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {t : Timer I}

namespace Promote

variable {J K : Label I} {b : ℕ}
variable (p : ∀ i, Stage C (Stage.ww J K i) b)
variable {k : Kit C} {z : I → ℝ} {ε T R : ℝ}
variable (g : ∀ᶠ i in t.fl, (p i).Good k (t.N i) (z i) ε T R)

abbrev start (a : Bool) : Block I :=
  ⟨fun i => (space ((p i).u a)).box, fun i => log ((p i).u a)⟩

abbrev U : Duo I :=
  ⟨start p false,start p true⟩

include g in
lemma start_valid (a) : (start p a).Valid t := by
  refine ⟨size_iff_log.mpr ⟨0,?_⟩,R,g.mono fun _ h => h.upper a⟩
  filter_upwards [g] with i h
  simp only [card,sub_self,abs_zero]
  exact ⟨Nat.cast_pos.mpr (h.pos a),le_rfl⟩

variable (j : Fin b)

abbrev mid (a : Bool) (e : I → ℝ) : Block I :=
  ⟨fun i => (space (((p i).bin j).m a)).box,e⟩

abbrev lg (a) (i) := log (((p i).bin j).m a)

abbrev V (d : I → ℝ) : Duo I :=
  ⟨mid p j false (lg p j false),
   mid p j true ((U p).energy + d - lg p j false)⟩

include g in
lemma mid_valid (r : 0 ≤ R) (a) {e : I → ℝ}
    (close : ∀ᶠ i in t.fl, |lg p j a i - e i| ≤ R) :
    ∃ u, Flow.Valid t ⟨start p a,mid p j a e,u⟩ := by
  have h : ∀ᶠ i in t.fl, |(e - (start p a).energy) i| ≤ (R+R)*t.N i := by
    filter_upwards [close,g] with i c f
    rw [Pi.sub_apply, add_mul]
    exact (abs_sub_le (e i) (lg p j a i) _).trans (add_le_add
      (((abs_sub_comm ..).le.trans c).trans (le_mul_of_one_le_right r (t.N_ge i)))
      (f.linear j a))
  obtain ⟨u,rate⟩ := exists_rate h
  refine ⟨u,start_valid p g a,
    ⟨size_iff_log.mpr ⟨R,?_⟩,R+R+R,?_⟩,rate⟩
  · exact close.mono fun i c => by
      simp only [card]
      exact ⟨Nat.cast_pos.mpr (((p i).bin j).m_pos a),c⟩
  · filter_upwards [g,h] with i f hi
    have le : (e - (start p a).energy) i ≤ (R+R)*t.N i ^ 2 :=
      (abs_le.mp hi).2.trans (mul_le_mul_of_nonneg_left
        (by rw [sq]; exact le_mul_of_one_le_right (t.N_nonneg i) (t.N_ge i)) (add_nonneg r r))
    rw [Pi.sub_apply, sub_le_iff_le_add] at le
    rw [add_mul]
    exact le.trans (add_le_add le_rfl (f.upper a))

abbrev S : Label I :=
  ⟨fun i => Fin ((p i).bin j).k, fun _ => inferInstance⟩

include g in
lemma small (e : 0 < ε) : Small t (S p j) ε := by
  refine ⟨.of_plain ?_ (.of_forall fun _ => Nat.cast_nonneg _),e.le⟩
  filter_upwards [g] with i h
  simp only [Label.card, Nat.card_fin]
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr ((p i).bin j).k_pos)).mp (h.small j)

abbrev act {m n} (M : Matrix (Fin m) (Fin n) ℚ) :=
  M.submatrix (space m).index (space n).index

abbrev out (d : I → ℝ) (a b : ℝ) : Stroke J K (U p) (V p j d) :=
  ⟨S p j,a,b,fun i s x => act (((p i).bin j).first false s x),
    fun i s x => act (((p i).bin j).first true s x)⟩

abbrev back (d : I → ℝ) (a b : ℝ) : Stroke J K (V p j d) (U p) :=
  ⟨S p j,-a,-b,fun i s x => act (((p i).bin j).second false s x),
    fun i s x => act (((p i).bin j).second true s x)⟩

include g in
lemma path (r : 0 ≤ R) (e : 0 < ε) :
    ∃ f, Path t ε z (U p) (C := C) (J := J) (K := K) f ∧
      ∀ᶠ i in t.fl, ∀ x y, both C ((p i).bin j) x y = f i x y := by
  obtain ⟨o,h⟩ : ∃ o, ∀ᶠ i in t.fl, ((p i).bin j).rev = o := by
    have k : ∀ᶠ i in t.fl, ∃ o, ((p i).bin j).rev = o := .of_forall fun _ => ⟨_,rfl⟩
    obtain ⟨_,h⟩ := (frequently_exists (p := fun o i => ((p i).bin j).rev = o)).mp k.frequently
    exact ⟨_,h.eventually⟩
  let d := if o then -z else z
  have close : ∀ᶠ i in t.fl, |lg p j true i - (V p j d).B.energy i| ≤ R := by
    filter_upwards [g,h] with i f hi
    have s := f.total j
    rw [Fintype.sum_bool,hi,show (if o then -z i else z i) = d i by cases o <;> rfl] at s
    exact le_trans (le_of_eq (congrArg _ (by
      simp only [lg,Duo.energy,Pi.sub_apply,Pi.add_apply,Stage.shift]
      ring))) s
  obtain ⟨a,A⟩ := mid_valid p g j r false (e := lg p j false)
    (.of_forall fun _ => by simpa only [sub_self,abs_zero])
  obtain ⟨c,B⟩ := mid_valid p g j r true close
  have x : (out p j d a c).Valid t ε := ⟨small p g j e,A,B⟩
  have y : (back p j d a c).Valid t ε :=
    ⟨small p g j e, ⟨A.tgt,A.src,A.rate.symm⟩,⟨B.tgt,B.src,B.rate.symm⟩⟩
  have eq : (V p j d).energy = (U p).energy + d := add_sub_cancel ..
  cases o
  · refine ⟨_,.xy x y (by rw [eq,add_sub_cancel_left];rfl),?_⟩
    filter_upwards [h] with i hi _ _
    rw [both,hi]
    rfl
  · refine ⟨_,.yx y x (by
      rw [eq, show d = -z from rfl, ← sub_eq_add_neg, sub_sub_cancel]),?_⟩
    filter_upwards [h] with i hi _ _
    rw [both,hi]
    rfl

end Promote

theorem has_plans (op : OPlanResult.{0}) (t : Timer I) (k : Kit C) : HasPlans t k := by
  intro J K mj mk ε T z _ e h rz
  obtain ⟨R,b,p,r,g⟩ := Stage.exists_family op k mj mk e h rz
  choose bin path eq using fun j => Promote.path p g j (zero_le_one.trans r) e
  refine ⟨Promote.U p,⟨Promote.start_valid p g _,Promote.start_valid p g _⟩,
    b,bin,path,(fun i => (p i).err),?_,g.mono fun _ h => h.rank⟩
  filter_upwards [g,eventually_all.mpr eq] with i h eq x y
  refine Eq.trans ?_ ((h.identity x y).trans (congrArg (· + _)
    (finsum_congr fun j => eq j x y)))
  unfold diag
  split_ifs <;> rfl

end Overt

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
