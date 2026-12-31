module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.TablesAPI

/-!
# A joint gate is a stack
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type}

/-- A modest label can be coded in a wire block of first-order energy. -/
lemma code_block {t : Timer I} {L : Label I} (h : Modest t L) :
    ∃ (X : Block I) (r : ℝ),
      X.Valid t ∧ Rate t X.energy r ∧ Nonempty (∀ i, L i ↪ (X.box i).Ix) := by
  obtain ⟨a,ha⟩ := h
  let m (i : I) := Box.model (Option (L i))
  let e (i : I) := log (L.card i + 1)
  have pos (i) : 0 < L.card i + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  have size : Size t (fun i => (Nat.card (m i).box.Ix : ℝ)) e :=
    (size_exp t e).congr (.of_forall fun i => by
      dsimp only [e]
      rw [exp_log (pos i),Nat.card_congr (m i).index]
      let := Fintype.ofFinite (L i)
      simp [Label.card, Nat.card_eq_fintype_card])
  have b : 0 ≤ a+1 := by linarith [ha.nonneg]
  have d : 0 ≤ log 2 := log_nonneg (by norm_num)
  let M := log 2 + (a+1)
  have bound : ∀ᶠ i in t.fl, |e i| ≤ M * t.N i := by
    filter_upwards [ha.bound.plain (lt_add_one _)] with i hi
    have hn : 0 ≤ L.card i := Nat.cast_nonneg _
    rw [abs_of_nonneg (log_nonneg (show 1 ≤ L.card i + 1 by linarith))]
    have m : 1 ≤ exp ((a+1)*t.N i) := one_le_exp (mul_nonneg b (t.N_nonneg i))
    calc
      e i ≤ log 2 + (a+1)*t.N i := by
        unfold e
        rw [log_le_iff_le_exp (pos i), exp_add, exp_log (by norm_num : (0:ℝ)<2)]
        linarith
      _ ≤ M*t.N i := by
        unfold M; rw [add_mul (log 2)]
        gcongr
        exact le_mul_of_one_le_right d (t.N_ge i)
  obtain ⟨r,hr⟩ := exists_rate bound
  refine ⟨⟨fun i => (m i).box,e⟩,r,⟨size,M,?_⟩,hr,
    ⟨fun i => ⟨fun l => (m i).index.symm (some l),
      (m i).index.symm.injective.comp (Option.some_injective _)⟩⟩⟩
  filter_upwards [bound] with i hi
  exact (le_abs_self _).trans (hi.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (t.N_ge i) (by decide)) (add_nonneg d b)))

private lemma split_matrices {A B K L : Type} [Fintype A] [Fintype K]
    (f : L → Matrix B A ℚ) (key : L → K) (q : Setoid L)
    (h : ∀ l m, key l = key m → q.r l m → f l = f m) :
    ∃ (a : K → Matrix (A × K) A ℚ) (b : L → Matrix B (A × K) ℚ),
      (∀ l m, q.r l m → b l = b m) ∧ ∀ l, b l * a (key l) = f l := by
  classical
  obtain ⟨g,hg⟩ := Gate.descend (fun l => (key l,Quotient.mk q l)) f
    (fun l m e => h l m (congrArg Prod.fst e) (Quotient.exact (congrArg Prod.snd e)))
  refine ⟨fun k => Matrix.of fun j x => if j = (x,k) then 1 else 0,
    fun l => Matrix.of fun y j => g (j.2, Quotient.mk q l) y j.1,
    fun l m e => by simp only [show Quotient.mk q l = Quotient.mk q m from Quotient.sound e],
    fun l => ?_⟩
  ext y x
  simp [Matrix.mul_apply,hg]

variable {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable (w : World I C H) {L : Label I} (x : H) (a : ℝ) (p q : Info L)

/-- A joint gate at a single site is a stack there. -/
lemma joint_sim (m : Modest w.t L) :
    (agent w (x,a) (p ⊓ q)).Sim (stacked w x a a p q) := by
  obtain ⟨X,r,hX,hr,⟨enc⟩⟩ := code_block (p.modest m)
  let key (i) := enc i ∘ p.read i
  apply Player.Sim.incl
  rintro S _ ⟨g,hg,hread,rfl⟩
  choose A B hB h using fun i s => split_matrices
    (g.m i s) (key i) (q i) (fun _ _ e d =>
      hread i s ⟨p.read_eq.mp ((enc i).injective e),d⟩)
  let u : Stack S L := ⟨g.src,g.src.prod X,g.tgt,
    r,g.rate-r,fun i s l => A i s (key i l), B⟩
  have k : Rate w.t (u.mid.energy - u.src.energy) r := by
    change Rate w.t (g.src.energy + X.energy - g.src.energy) r
    simpa only [add_sub_cancel_left] using hr
  have k' : Rate w.t (u.tgt.energy - u.mid.energy) u.rateB := by
    change Rate w.t (g.tgt.energy - u.mid.energy) (g.rate - r)
    have hh := k.symm.trans hg.rate
    rwa [add_comm, ← sub_eq_add_neg] at hh
  refine ⟨u,⟨⟨hg.src, hg.src.prod hX, k⟩, ⟨hg.src.prod hX,hg.tgt,k'⟩,
    fun i s _ _ e => congrArg (A i s) (congrArg (enc i) (p.read_eq.mpr e)),
    fun i s _ _ => hB i s _ _⟩, ?_⟩
  have eq : u.both = g := by
    change Gate.mk ⟨g.src,g.tgt,r+(g.rate-r)⟩
      (fun i s l => B i s l * A i s (key i l)) = g
    -- dependent field, present function of rate
    let G (r') : Gate S L := ⟨⟨g.src,g.tgt,r'⟩,g.m⟩
    exact (congrArg _ (funext fun i => funext fun s => funext (h i s))).trans
      (congrArg G (add_sub_cancel ..))
  calc
    g.offer C (x,a) = u.both.offer C (x,a) := by rw [eq]
    _ = u.offer C x a a :=
      congrArg (fun z => { u.offer C x a a with bill := z }) (mul_add ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
