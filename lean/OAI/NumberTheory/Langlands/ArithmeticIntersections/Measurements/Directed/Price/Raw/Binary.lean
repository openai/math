module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Raw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Control
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Majority

/-!
# Coarse binary inequality from dominance
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

namespace Price.Raw

variable {H : Type} [Zero H] {p : Price C H} {good : C → Prop}
variable {A B : Ports C} {L K : Type}
  {F : Format (H × ℝ) L} {G : Format (H × ℝ) K}
  {f : L → Mor A.obj B.obj} {g : K → Mor A.obj B.obj}

variable (hp : p.Raw good) [Finite L] [Finite K]
include hp

private lemma duo_rule (hf : Allowed good A B F 0 f) (hg : Allowed good A B G 0 g) :
    let h := fun i : L × K => duo A B (f i.1) (g i.2)
    Allowed good A.double B.double (F.prod G) 0 h ∧
    p.val A.double B.double (F.prod G) 0 h = p.val A B F 0 f + p.val A B G 0 g := by
  have x := hp.base.good_pow hf.source Ports.two
  have y := hp.base.good_pow hf.target Ports.two
  exact ⟨⟨x, y, .const _, fun i =>
      A.fuses_zipTwo.symm.runs.seq (((hf.tensor hg).runs i).seq B.fuses_zipTwo.runs)⟩,
    (hp.base.via (hf.tensor hg) x y A.fuses_zipTwo.symm B.fuses_zipTwo).trans (hp.tensor hf hg)⟩

lemma binary (w : Finset (H × ℝ)) (hw : w.Nonempty) (x y : Shape) :
    ∃ c : ℝ, 0 ≤ c ∧
    ∀ {A B} {L} [Finite L] {F : Format (H × ℝ) L} {f g},
      Allowed good A B F 0 f → Allowed good A B F 0 g →
      A.On w → B.On w → F.On w → A.shape = x → B.shape = y →
      p.val A B F 0 (f + g) ≤ max (p.val A B F 0 f) (p.val A B F 0 g) + ↑c := by
  obtain ⟨c, hc, hc'⟩ := hp.dominance w hw x y
  refine ⟨c, hc, ?_⟩
  intro A B L _ F f g hf hg ha hb hwF hax hby
  obtain ⟨z, hz⟩ := hw
  let G : Format (H × ℝ) (Bool × L) := (Format.single z).prod F
  have hwG : G.On w := by
    intro a h i j
    refine ⟨(Format.single_eqAt ..).mpr (fun he => (h (he.symm ▸ hz)).elim), hwF h _ _⟩
  let u : Bool → _ := fun b => if b then g else f
  have hu (b) : Allowed good A B F 0 (u b) := by cases b <;> assumption
  let T := fun i : Bool × L => u i.1 i.2
  have hT : Allowed good A B G 0 T :=
    ⟨hf.source, hf.target, .const _, fun i => (hu _).runs _⟩
  have fold : p.val A B F 0 (f + g) ≤ p.val A B G 0 T := by
    let r := fun i : Bool × L => some i.2
    have eq : eraseSum r T = f + g := by
      classical
      let := Fintype.ofFinite L
      funext i
      simp [eraseSum, r, T, u, finsum_eq_sum_of_fintype, Fintype.sum_prod_type, add_comm]
    rw [← eq]
    exact hp.erase hT r (.total fun _ _ _ _ _ h => h.2)
  apply fold.trans
  by_cases hz' : p.val A B G 0 T = ⊥
  · rw [hz']; exact bot_le
  let V := fun b (i : Bool × L) => if i.1 = b then T i else 0
  have hv (b) : Allowed good A B G 0 (V b) := by
    refine ⟨hf.source, hf.target, .const _, fun i => ?_⟩
    unfold V
    split
    · exact hT.runs _
    · exact .zero _ _
  have price (b) : p.val A B G 0 (V b) = p.val A B F 0 (u b) := by
    refine hp.base.pad (hu b) (G := G) (g := V b) (.const 0)
      (fun i => (b,i)) ?_ (fun _ => rfl) (fun i => ite_eq_left rfl) ?_
    · simp [G]
    · rintro ⟨b',i⟩ h
      exact ite_eq_right fun he => h ⟨i, Prod.ext he.symm rfl⟩
  have rule := hc' (hp.duo_rule (hv false) hT).1 (hp.duo_rule (hv true) hT).1
    (hp.duo_rule hT hT).1 ha hb
    (fun _ h _ _ => ⟨hwG h _ _, hwG h _ _⟩) hax hby
    (powerDominated_duo A B G T Prod.fst z
      (fun _ _ h => (Format.single_eqAt ..).mp h.1 rfl) V
      (fun _ _ h => ite_eq_left h))
  rw [(hp.duo_rule hT hT).2, (hp.duo_rule (hv false) hT).2, (hp.duo_rule (hv true) hT).2,
    price, price, max_add_add_right, add_right_comm _ _ (c : WithBot ℝ),
    WithBot.add_le_add_iff_right hz'] at rule
  exact rule

end Price.Raw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
