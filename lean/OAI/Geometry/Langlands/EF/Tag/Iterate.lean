module

public import OAI.Geometry.Langlands.EF.Tag.StepAPI
import OAI.Geometry.Langlands.EF.CheapRules
import OAI.Geometry.Langlands.EF.PrecisionLemmas
import OAI.Geometry.Langlands.EF.Tag.Stock.StockOps
import OAI.Geometry.Langlands.EF.DSLClosure

/-!
# Iterating the tag replacements

Use a complete schedule to go from the original worker tensor to
a plan at the bottom of the ladder. The schedule and one-step theorem
do all the work here; we just have to set up the initial plan and
verify the accumulated error. With the rendering lemma this gives
tag removal.
-/

namespace OAI.Geometry.Langlands.EF.Tag

open Filter

variable {s : Scale} {k : ℕ} {β : Type}

namespace Err

variable {I : Type} [Finite I] {F G : (I → Pin s k β) → ℚ}
variable {p p' : ℝ} {h h' n n' : ℤ}

lemma zero : Err s k p h n (fun _ : I → Pin s k β => 0) := by
  intro b
  exact ⟨fun _ => 0, .zero, fun _ => .zero _, fun _ => by rw [sub_zero]; exact .zero _⟩

lemma congr (hf : Err s k p h n F) (e : ∀ x, F x = G x) : Err s k p h n G :=
  funext e ▸ hf

lemma mono (hf : Err s k p h n F) (hp : p ≤ p') (hh : h ≤ h') (hn : n' ≤ n) :
    Err s k p' h' n' F := by
  intro b
  obtain ⟨z, c, t, e⟩ := hf b
  exact ⟨z, c.mono hp, fun a => (t a).mono hh, fun a => (e a).mono hn⟩

lemma reindex {I' : Type} [Finite I'] (hf : Err s k p h n F) (j : I → I') :
    Err s k p h n (fun x => F (x ∘ j)) := by
  intro b
  obtain ⟨z, c, t, e⟩ := hf (b ∘ j)
  exact ⟨_, c.pull (fun _ y => y ∘ j), fun _ => t _, fun a => e (fun i => a i ∘ j)⟩

private lemma cheapAdd {A : Type} [Finite A] {y z : (Axis k → A) → ℚ}
    (hy : Cheap p y) (hz : Cheap p z) : Cheap (p + 2 * k) (fun a => y a + z a) := by
  have h (b : Bool) : Cheap p (if b then y else z) := by
    cases b
    · exact hz
    · exact hy
  simpa using Cheap.sum h (n := 1) (by simp)

lemma add (hf : Err s k p h n F) (hg : Err s k p h n G) :
    Err s k (p + 2 * k) (h + 1) (n - 1) (fun x => F x + G x) := by
  intro b
  obtain ⟨y, cy, ty, ey⟩ := hf b
  obtain ⟨z, cz, tz, ez⟩ := hg b
  refine ⟨_, cheapAdd cy cz, fun a => (ty a).add (tz a), fun a => ?_⟩
  rw [add_sub_add_comm]
  exact (ey a).add (ez a)

end Err

namespace Schedule

variable {f H : ℕ} {d η : ℝ}

lemma addr_card : Nat.card (Addr s) = s.T := by
  rw [Bits.card, s.T_eq]
  simp [Addr]

lemma addr_workers (a : Schedule s k f H d) : Nonempty (Addr s ≃ Workers s) := by
  have dvd : s.H ∣ s.T := by
    rw [← a.size a.J le_rfl]
    exact a.replicas.trans (dvd_mul_right ..)
  apply Finite.card_eq.mp
  rw [addr_card, Workers, Nat.card_prod, s.card_lane, Scale.Core, Nat.card_fin,
    Nat.mul_div_cancel' dvd]

lemma zero_cost : ∃ j : s.Cost, s.exp j = 0 := by
  have hpos : 0 < s.h ^ 2 := by
    rw [s.h_eq, s.b_eq, s.t_eq]
    positivity
  have h : 2 ^ (s.h ^ 2 - 1) < (2 : ℕ) ^ (s.h ^ 2) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨BitVec.ofNat _ (2 ^ (s.h ^ 2 - 1)), ?_⟩
  rw [Scale.exp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Int.natCast_pow, Nat.cast_ofNat, sub_self]

variable [Bits β] (a : Schedule s k f H d) {R : Pin s k β → ℤ}

lemma initial (hr : HasTag s.h s.h (s.r * s.t ^ 4) (s.r * s.t ^ 4) R) :
    ∃ p : Plan s k β (a.m 0) (a.b 0),
      p.Good (a.q 0) H ∧ Ready s (a.q 0) (a.b 0) H (a.stock 0) p.cell ∧
        ∀ x, p.eval x = ∏ᶠ i, (R (x i) : ℚ) := by
  have hm := a.size 0 (Nat.zero_le _)
  have h := a.start R hr
  rw [a.b₀] at hm h ⊢
  rw [mul_one] at hm
  obtain ⟨e⟩ : Nonempty (Fin (a.m 0) ≃ Addr s) :=
    Finite.card_eq.mp (by rw [Nat.card_fin, addr_card, hm])
  obtain ⟨z, hz⟩ := zero_cost (s := s)
  let p : Plan s k β (a.m 0) 1 :=
    { D := Unit, S := Unit
      cell := fun x => R (x.2 0)
      desc := fun _ => (true, z, fun i => ((), fun _ => e i)) }
  refine ⟨p, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · change width Unit ≤ _
    simp
  · change width Unit ≤ _
    simp
  · exact (TC.rewire (.const _)).mono (Nat.zero_le _)
  · intro w _
    change (s.exp z).natAbs ≤ _
    simp [hz]
  · exact Stock.Makes.rewire (T := R) (f := fun x : Unit × (Fin 1 → Pin s k β) => x.2 0)
      h ((Rewire.eval _).comp .snd)
  · intro x
    change (∑ᶠ _ : Unit, (2 : ℚ) ^ s.exp z * ∏ᶠ i, (R (x (e i)) : ℚ)) = _
    rw [hz, zpow_zero, finsum_unique, one_mul]
    symm
    rw [← finprod_comp_equiv e]

lemma descend (step : StepAt s k f H d η)
    (hr : HasTag s.h s.h (s.r * s.t ^ 4) (s.r * s.t ^ 4) R) (i : ℕ) (hi : i ≤ a.J) :
    ∃ p : Plan s k β (a.m i) (a.b i),
      p.Good (a.q i) H ∧ Ready s (a.q i) (a.b i) H (a.stock i) p.cell ∧
        Err s k ((2 * (k : ℝ) - 2 * η) * s.e + 2 * k * i)
          ((s.e : ℤ) * s.t ^ 9 + i) ((s.e : ℤ) * s.t - i)
          (fun x => (∏ᶠ j, (R (x j) : ℚ)) - p.eval x) := by
  induction i with
  | zero =>
    obtain ⟨p, g, rdy, ev⟩ := a.initial hr
    exact ⟨p, g, rdy, Err.zero.congr fun x => by rw [ev, sub_self]⟩
  | succ i ih =>
    have h : i ≤ a.J := Nat.le_of_succ_le hi
    obtain ⟨p, g, rdy, err⟩ := ih h
    obtain ⟨p', g', rdy', err'⟩ := step _ _ _ _ _ (a.lo i h) (a.hi i h)
      (a.size i h) (a.m_succ i hi) (a.b_succ i hi) β p _ g (a.expand i hi p.cell rdy)
    rw [← a.q_succ i hi] at g' rdy'
    have both := err.add (err'.mono (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity)) (sub_le_self _ (by positivity)))
    refine ⟨p', g', rdy', ?_⟩
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Nat.cast_succ,
      ← add_assoc, ← sub_sub]
    exact both.congr fun x => sub_add_sub_cancel ..

end Schedule

public structure Margin (s : Scale) (k : ℕ) (η : ℝ) (c : ℕ) : Prop where
  price : 2 * (k : ℝ) * s.n ≤ η * s.e
  height : s.e * s.t ^ 9 + s.n ≤ s.e ^ 2
  prec : c * s.e + s.n ≤ s.e * s.t

@[expose] public def Margins : Prop :=
  ∀ (L k : ℕ), 100 ≤ L → ∀ η : ℝ, 0 < η →
    ∀ c : ℕ, ∀ᶠ n in atTop, Margin ⟨L, n⟩ k η c

lemma Schedule.at_scale {f H : ℕ} {d η : ℝ} {c : ℕ}
    (a : Schedule s k f H d) (step : StepAt s k f H d η)
    (render : RenderAt s k H) (margin : Margin s k η c) :
    At s k η c := by
  intro β _ w R hr
  obtain ⟨p, g, rdy, err⟩ := a.descend step hr a.J le_rfl
  obtain ⟨e⟩ := a.addr_workers
  obtain ⟨o, good, ev⟩ := render β w _ _ _ (a.size a.J le_rfl) a.replicas
    (a.hi _ le_rfl) p g (a.finish _ rdy) e
  refine ⟨o, good, (((err.reindex e).congr ?_).mono ?_ ?_ ?_)⟩
  · intro x
    rw [ev]
    congr 1
    symm
    rw [← finprod_comp_equiv e]
    rfl
  · have h := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a.short)
      (by positivity : 0 ≤ 2 * (k : ℝ))).trans margin.price
    calc
      _ ≤ (2 * (k : ℝ) - 2 * η) * s.e + η * s.e := by gcongr
      _ = _ := by ring
  · exact_mod_cast (Nat.add_le_add_left a.short _).trans margin.height
  · apply le_sub_iff_add_le.mpr
    exact_mod_cast (Nat.add_le_add_left a.short _).trans margin.prec

public theorem iterate (margins : Margins) (step : StepTheorem)
    (renders : Renders) (hk : 1 ≤ k) (sched : Schedules k) :
    Theorem k := by
  intro L hL
  obtain ⟨f, H, d, hf, hH, hd, a⟩ := sched L hL
  obtain ⟨η, hη, s⟩ := step L k f H hL hk hf hH d hd
  refine ⟨η, hη, fun c => ?_⟩
  filter_upwards [a, s, renders L k H hL, margins L k hL η hη c] with n ⟨a⟩ s r m
  exact a.at_scale s r m

end OAI.Geometry.Langlands.EF.Tag
