module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Expand
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Product

/-!
# Paying for invoices by closing the recipe

A stage with a usable ready invoice can actually deliver; its
tickets are each available in the K economy, and the sum of their
credits is at most the stage price.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Desk

variable {lens : Unit} [Observer lens]

open Thin Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal NumberField Multiset
open Real (log)
open scoped Topology

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {T : Teller V} {m : ℕ} {L M : Type}
  [Finite L] [Nonempty L] [Finite M] [Nonempty M]

variable {x : Load T} {p : Past x m} {R : Root p L} {A : Stack V L}
/-- A choice of syntax. -/
structure Take (R : Root p L) (n : ℕ) where
  pos : x.I → Dial (Fin (n+1))
  at_pos i : Dial.clock (slot m) (pos i) = R.pos i
  q : Quiver V (Fin (n+1)) L
  reads : q.Reads R.code

namespace Take
variable {n : ℕ} (t : Take R n)

abbrev step : Literal.Step x.u where
  L := L
  proj := R.proj
  tail := Frame.seq (n+1)
  total := Frame.total_seq _
  pos := t.pos
  added := t.q
  reads := t.reads

def wire (g : ℕ) : t.step.frame.C → ℕ :=
  Sum.elim (p.assign g) (slot m)

lemma real (g) : t.step.frame.Realizes (t.wire g) := by
  rintro (a|a) (b|b) h
  · change x.frame.lt a b at h
    cases h with
    | earlier i h => exact p.real i g _ _ h
  · exact lt_of_lt_of_le (p.early a.1 g _) (Nat.le_add_right _ _)
  · exact False.elim h
  · exact Nat.add_lt_add_left h _

lemma upper (g c) : t.wire g c ≤ slot m (Fin.last n) := by
  rcases c with a|b
  · exact (p.early a.1 g _).le.trans (Nat.le_add_right _ _)
  · exact Nat.add_le_add_left (Fin.le_last b) _

lemma complete (k : p.Complete) (r) (h : t.step.frame.Realizes r) :
    ∃ g, ∀ i j, t.wire g i < t.wire g j ↔ r i < r j := by
  obtain ⟨g,c⟩ := k (r ∘ Sum.inl) (fun _ _ e => h _ _ e)
  refine ⟨g,?_⟩
  rintro (a|a) (b|b)
  · exact c a b
  · exact iff_of_true (t.real g _ _ trivial) (h _ _ trivial)
  · exact iff_of_false (t.real g (.inl b) (.inr a) trivial).not_gt
      (h (.inl b) (.inr a) trivial).not_gt
  · have mono : StrictMono (α := Fin (n+1)) (r ∘ Sum.inr) :=
      fun _ _ e => h _ _ e
    have mono' : StrictMono (α := Fin (n+1)) (t.wire g ∘ Sum.inr) :=
      fun _ _ e => t.real g _ _ e
    exact mono'.lt_iff_lt.trans mono.lt_iff_lt.symm

lemma pad (g σ) :
    t.step.file.pad (t.wire g) σ =
      (⨆ i, (((x.u i).page (p.wire i g) σ).vert
        ((R.pos i).read σ)).pull (R.pr i)) ⊔ t.q.board (σ ∘ slot m) := by
  rw [File.pad,t.step.file_q,Quiver.board_add,t.step.board_outputs,t.step.board_incoming]
  refine congrArg (· ⊔ _) (iSup_congr fun i => ?_)
  rw [Bundle.page,Pad.vert_vert,← t.at_pos,Dial.read,add_comm,← sub_eq_add_neg]
  rfl

omit [Nonempty L] [Nonempty M] in
private lemma mixed_vert (u : ℕ → Raster V M) (d : Scale → ℝ) (f : L → M) :
    mix (fun g σ => ((u g σ).vert (d σ)).pull f) =
      fun σ => (((mix u) σ).vert (d σ)).pull f := rfl

omit [Nonempty L] in
private lemma mixed_all {I : Type} [Finite I] (s : I → ℕ → Raster V L) (a : Raster V L) :
    mix (fun g σ => (⨆ j, s j g σ) ⊔ a σ) =
      (fun σ => ⨆ j, mix (s j) σ) ⊔ a := by
  funext σ q i
  rw [mix,Pi.sup_apply]
  have e (f : I → Pad V L) :
      ((⨆ j, f j) ⊔ a σ) q i = (⨆ j, f j q i) ⊔ a σ q i :=
    congrArg (· ⊔ a σ q i) (map_iSup_finite (fun s : Pad V L => s q i) rfl (fun _ _ => rfl) f)
  rw [e,e]; rfl

lemma mix_eq :
    mix (fun g => t.step.file.pad (t.wire g)) =
      R.scene ⊔ (fun σ => t.q.board (σ ∘ slot m)) := by
  refine (congrArg mix (funext fun g => funext (t.pad g))).trans
    ((mixed_all (fun j g σ => (((x.u j).page (p.wire j g) σ).vert
      ((R.pos j).read σ)).pull (R.pr j)) _).trans ?_)
  apply congrArg (· ⊔ _)
  exact funext fun σ => iSup_congr fun j =>
    congrFun (mixed_vert (fun g => (x.u j).page (p.wire j g)) _ _) σ

end Take

lemma Root.close {s C} (h : Ink m R.code s C) :
    ∀ᶠ n in atTop, ∃ t : Take R n,
      mix (fun g => t.step.file.pad (t.wire g)) = R.scene ⊔ s ∧
      t.step.file.cap ≤ x.cap + C := by
  filter_upwards [eventually_all.mpr R.late,h]
  rintro n l ⟨q,a,b,e⟩
  choose pos k using l
  refine ⟨⟨pos,k,q,a⟩,?_,?_⟩
  · rw [Take.mix_eq,← show (fun σ => q.board (σ ∘ slot m)) = s from funext e]
  · exact add_le_add (by simp [Load.cap,finsum_eq_sum_of_fintype]) b

variable {J : Type} [Fintype J] {c : ℝ}

/-- A usable roll can be cashed in via actual K deliveries. -/
lemma Paid.cash (h : Paid R A c) (v : J → Entry A)
    (r : Ready A (roll fun j => (v j).a))
    (u : Usable R (roll fun j => (v j).a)) {ε : ℝ} (he : 0 < ε) :
    ∃ a : ∀ j, Basket T (v j).t,
      ∑ j, (v j).n * (T.h (a j).u / (a j).n) ≤ c + ε := by
  choose d y mark e using fun j => (v j).on.vector
  simp_rw [e] at r u
  have late (j) : TailClock m (d j) := (u _ (on_roll _ j)).1
  obtain ⟨s,_,_,_,ink,plate,le,badge⟩ := h.made
  obtain ⟨B,live⟩ := r
  have tend : Tendsto (m + ·) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_left ..) tendsto_id
  obtain ⟨n,⟨t,mix',le'⟩,dry,dials⟩ :=
    ((Root.close ink).and ((tend.eventually live.dry).and
      (eventually_all.mpr late))).exists
  choose w k using dials
  have pay := T.deliver.pay t.step x.legal (fun j => (v j).t.vector (v j).n) (k := c + x.discount) ⟨
    slot m, Fin.last _, t.wire, t.real, fun _ _ => rfl, t.upper, t.complete h.complete, A,
    plate.trans mix'.symm, ⟨_,_,le'.trans le,badge⟩, w, y,
    fun j => (u _ (on_roll _ j)).2, by simpa only [k], B, by simp only [k]; exact ⟨live,dry⟩⟩ he
  obtain ⟨a,le⟩ := pay
  simp only [Load.discount,Finset.sum_sub_distrib] at le
  choose b w using fun j => unwrap (T := T) (v j).on.1 (a j)
  exact ⟨b, by simp_rw [w]; linarith⟩

lemma Paid.available (h : Paid R A c) {a t n} (on : Ticket.On t A n a)
    (r : Ready A {a}) (u : Usable R {a}) : t.Available T := by
  obtain ⟨f,_⟩ := h.cash (fun _ : Unit => ⟨_,_,_,on⟩)
    (by simpa [roll_single]) (by simpa [roll_single]) one_pos
  exact ⟨f ()⟩

lemma Paid.wealth (h : Paid R A c) (I : Invoice A)
    (r : Ready A I.cast) (u : Usable R I.cast) : T.value I.orders ≤ c := by
  obtain ⟨_,_,v,rfl⟩ := exists_roll I
  rw [Invoice.cast,map_roll] at r u
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨_,l⟩ := h.cash v r u he
  rw [Invoice.orders,map_roll,Teller.value_roll,finsum_eq_sum_of_fintype]
  exact (Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (T.credit_le _) (Nat.cast_nonneg _)).trans l

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
