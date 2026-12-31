module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Chime
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Script

/-!
# Radio: script operation on spot windows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]
variable {S T : List (ℝ →+o D)}
variable {K L : Set D} {a b c d : D} {s t : ℝ}


open Studio.Fabric

namespace Local

variable {F} {n : Pin →+o D}
namespace Clear

variable (h : Clear F n)
variable (k : Focus F n (⊤ : Spot p) K) (U : Spot p)

def bit : F.Op F K 0 :=
  Op.ofDiag (fun d => h.proj (k.allSeen d) U)
    (fun {_ _} le => h.proj_nat _ _ le (F.to_up _ le) U)

@[simp] theorem bit_diag (d) : (h.bit k U).diag d = h.proj (k.allSeen d) U := by
  erw [bit,Op.ofDiag_diag]

theorem restrict_bit (i : F.Covers K L) :
    (h.bit k U).restrict i = h.bit (k.restrict i) U := by
  apply Op.ext_diag
  intro d
  ext x
  obtain ⟨x,rfl⟩ := i.surj d x
  rw [Op.diag,Op.restrict_map_apply, ← Op.diag, bit_diag,bit_diag]
  exact h.proj_nat _ _ le_rfl (i.to d) U x

theorem idem_bit : IsIdempotentElem (h.bit k U) := by
  refine Op.ext_diag fun d => ?_
  erw [Op.mul_diag,bit_diag,proj_mul_self]

theorem proj_op {H : Fabric R D} (g : Clear H n)
    (src : F.Seen (timer p n) K c) (tgt : H.Seen (timer p n) K d)
    {r} (f : F.Op H K r) (le : c + r ≤ d) (x) :
    (f.map le).f ((h.proj src U).f x) = (g.proj tgt U).f ((f.map le).f x) := by
  refine h.proj_inter g src tgt _ ?_ U x
  intro V t _ y hy
  unfold Fabric.cut at hy ⊢
  rw [← Op.cut_res_apply,hy,map_zero]

/-- Centrality: bit commutes with every slot operation. -/
theorem bit_comm (f : F.Op F K 0) : Commute (h.bit k U) f := by
  refine Op.ext_diag fun d => ?_
  rw [Op.mul_diag,Op.mul_diag,bit_diag]
  symm
  ext x
  exact h.proj_op U h (k.allSeen d) (k.allSeen d) f (add_zero d).le x

end Clear
namespace Act

variable {G : Globe} (A : Act G F n) (cl : Clear F n)
variable (k : Focus F n (⊤ : Spot p) K)

def radio : ScriptWord p →+* F.Op F K 0 :=
  ScriptWord.eval (cl.bit k) (A.pen cl k)

@[simp] theorem radio_bit (U) : A.radio cl k (ScriptWord.bit U) = cl.bit k U := by
  rw [radio, ScriptWord.eval_bit]

@[simp] theorem radio_pen (i m) : A.radio cl k (ScriptWord.pen i m) = A.pen cl k i m := by
  rw [radio, ScriptWord.eval_pen]

theorem restrict_radio (i : F.Covers K L) (a) :
    (A.radio cl k a).restrict i = A.radio cl (k.restrict i) a := by
  change Op.restrictRing i _ = _
  induction a using ScriptWord.induction_word with
  | unit => rw [map_one,map_one,map_one]
  | spot => rw [radio_bit,radio_bit,Op.restrictRing_apply, cl.restrict_bit]
  | mark => rw [radio_pen,radio_pen,Op.restrictRing_apply, A.restrict_pen cl k _ _ _ (k.restrict i)]
  | sub a b ha hb => rw [map_sub,map_sub,ha,hb,map_sub]
  | mul a b ha hb => rw [map_mul,map_mul,ha,hb,map_mul]

theorem air : Stalks.Air (A.radio cl k) := by
  apply ScriptWord.air
  · intro U; rw [radio_bit]; exact cl.idem_bit k U
  · intro U _; rw [radio_bit]; exact cl.bit_comm k U _
  · intro U _ _; rw [radio_bit]; exact cl.bit_comm k U _
  · intros i j h m n
    rw [radio_pen,radio_pen]
    exact (A.pen_rel cl k).commute h m n

variable {H : Fabric R D} (B : Act G H n) (cl' : Clear H n)
variable (k' : Focus H n (⊤ : Spot p) K)
variable {r : D} {f : F.A ⟶d H.A}

theorem carry_pen (i m) (h : f.comp (A.run (G.op i m)) = (B.run (G.op i m)).comp f)
    (t : F.Carries H f r) (le : c+r ≤ d) (x) :
    ((t.op K).map le).f (((A.pen cl k i m).diag c).f x) =
      ((B.pen cl' k' i m).diag d).f (((t.op K).map le).f x) := by
  have w := k.arch cl (G.charge_nonneg i m)
  have w' := k'.arch cl' (G.charge_nonneg i m)
  have atc : F.Carries F (A.run (G.op i m)) (0 + G.fee n i m) := by
    rw [zero_add]; exact A.carries (G.pays_op i m)
  have atw := A.waived_zero cl k (G.near_op ⊤ i m)
  have btw := B.waived_zero cl' k' (G.near_op ⊤ i m)
  have fw : F.Waived H K f r := t.waived
  have both := fw.comp_aux w' atc
  have other := btw.comp fw
  have eq := both.op_eq (other.weaken (add_comm r 0).le) h
  rw [fw.op_comp_aux atw w w' atc both,
      ← btw.op_comp_pay fw (add_comm r 0).le, fw.op_carries t] at eq
  have u : c + (0+r) ≤ d := by simpa
  have e := congrArg (fun g => (Op.map g u).f x) eq
  rw [Op.pay_map, (t.op K).comp_map _ (add_zero c).le le, btw.op.comp_map _ le (add_zero d).le] at e
  exact e

def tune (d : D) : ScriptWord p →+* End (F.slot K d) :=
  (Op.diagRing d).comp (A.radio cl k)

theorem tune_eq (d a) : A.tune cl k d a = (A.radio cl k a).diag d := rfl

theorem tune_bit (d U) :
    A.tune cl k d (ScriptWord.bit U) = cl.proj (k.allSeen d) U := by
  rw [tune_eq, radio_bit, Clear.bit_diag]

theorem tune_pen (d i m) :
    A.tune cl k d (ScriptWord.pen i m) = (A.pen cl k i m).diag d := by
  rw [tune_eq, radio_pen]

theorem tune_up (le : c ≤ d) (a x) :
    (F.up K le).f ((A.tune cl k c a).f x) =
      (A.tune cl k d a).f ((F.up K le).f x) := by
  simp only [tune_eq,Op.diag,Op.post_apply,Op.pre_apply]

theorem tune_res (i : F.Covers K L) (d a x) :
    (i.map d).f ((A.tune cl k d a).f x) =
      (A.tune cl (k.restrict i) d a).f ((i.map d).f x) := by
  simp only [tune_eq,Op.diag,← A.restrict_radio cl k i,Op.restrict_map_apply]

open Filter

theorem tune_inter {s : Set ℕ}
    (h : ∀ i ∈ s, ∀ m, f.comp (A.run (G.op i m)) = (B.run (G.op i m)).comp f)
    (t : F.Carries H f r) (le : c+r ≤ d)
    {a} (ha : a ∈ ScriptWord.uses p s) (x) :
    ((t.op K).map le).f ((A.tune cl k c a).f x) =
      (B.tune cl' k' d a).f (((t.op K).map le).f x) := by
  revert x
  revert a
  refine @ScriptWord.induction_uses p _ s _ ?_ ?_ ?_ ?_ ?_
  · intro x; rw [map_one,map_one]; rfl
  · intro U x
    rw [tune_bit,tune_bit]
    exact cl.proj_op U cl' _ _ _ _ _
  · intro i hi m x
    rw [tune_pen,tune_pen]
    exact A.carry_pen cl k B cl' k' i m (h i hi m) t le x
  · intro a b ha hb x
    simp only [map_sub,Hom.sub_f,LinearMap.sub_apply,ha,hb]
  · intro a b ha hb x
    simp only [map_mul,Hom.mul_f,LinearMap.comp_apply,ha,hb]

theorem tune_natural
    (h : ∀ i m, f.comp (A.run (G.op i m)) = (B.run (G.op i m)).comp f)
    (t : F.Carries H f r) (le : c+r ≤ d) (a x) :
    ((t.op K).map le).f ((A.tune cl k c a).f x) =
      (B.tune cl' k' d a).f (((t.op K).map le).f x) := by
  obtain ⟨_,ha⟩ := ScriptWord.exists_level a
  exact A.tune_inter cl k B cl' k' (fun i _ => h i) t le ha x

theorem tune_fresh
    (h : ∀ᶠ i in atTop, ∀ m, f.comp (A.run (G.op i m)) = (B.run (G.op i m)).comp f)
    (t : F.Carries H f r) (le : c+r ≤ d) (S : Stalks p) (z : Light p) (x) :
    ∀ᶠ i in Stalks.filter p,
      ((t.op K).map le).f ((A.tune cl k c (S.script z i)).f x) =
        (B.tune cl' k' d (S.script z i)).f (((t.op K).map le).f x) := by
  obtain ⟨n,h⟩ := eventually_atTop.mp h
  filter_upwards [S.script_fresh n] with i hi
  exact A.tune_inter cl k B cl' k' (fun j (hj : j ∈ Set.Ioi n) => h j (le_of_lt hj)) t le (hi z) x

variable {A}

theorem Bright.radio_comm {m} {l : Lit p F m} (bright : A.Bright l)
    (w : F.AllSeen m K) (z a) :
    Commute (l.operator w z) (A.radio cl k a) := by
  obtain ⟨_,ha⟩ := ScriptWord.exists_level a
  refine ScriptWord.commutes _ _ ?_ ?_ ha
  · intro U
    rw [radio_bit]; exact (cl.bit_comm k U _).symm
  · intro i _ n
    rw [radio_pen]; exact ((bright.pen cl k i n).operator_comm w z).symm
