module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Frame.Box
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Request

/-!
# Grid arithmetic
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Thin

open Filter MeasureTheory NumberField
open Real (log exp)
open scoped RealInnerProductSpace ENNReal

namespace Grid

variable (g : Grid)

def frame : Film.Frame (𝓞 g.F) where
  Index := g.index
  nonempty := (Nat.card_pos_iff.mp (g.card.symm ▸ g.F.d_pos)).1
  coord := g.basis.equivFun.toAddEquiv

lemma coord (i) (x) : g.frame.coord x i = g.basis.repr x i := rfl

lemma dim : Fintype.card g.frame.Index = g.d :=
  (Nat.card_eq_fintype_card.symm.trans g.card)

abbrev Die (N : ℕ) := g.frame.Letter N

lemma die_card (N) : Nat.card (g.Die N) = N ^ g.d := by
  rw [Nat.card_eq_fintype_card,g.frame.card_letter,g.dim]

lemma die_log (N) : log (Nat.card (g.Die N)) = g.d * log N := by
  rw [g.die_card, Nat.cast_pow, Real.log_pow]

lemma die_nonempty {N} (hn : 0 < N) : Nonempty (g.Die N) :=
  ⟨⟨0,.zero hn⟩⟩

variable {L : Type*}

def Base (x : L → 𝓞 g.F) (N : ℕ) := ∀ l, g.frame.InBox N (x l)

lemma die_base (N) : g.Base (Subtype.val : g.Die N → _) N := fun i => i.prop

variable {g} {x y : L → 𝓞 g.F} {N : ℕ}

lemma Base.box (hx : g.Base x N) : g.Box x N := by
  intro i
  exact ⟨0,fun l => by rw [zero_add]; exact hx l i⟩


lemma Box.translate (h : g.Box x N) :
    ∃ a, g.Base (x - fun _ => a) N := by
  choose c hc using h
  refine ⟨g.frame.coord.symm c, fun l i => ?_⟩
  erw [Pi.sub_apply, map_sub, AddEquiv.apply_symm_apply, Pi.sub_apply, g.coord]
  have := hc i l
  rcases this with ⟨_,_⟩
  constructor <;> omega

lemma Base.comp (h : g.Base x N) {M : Type*} (f : M → L) :
    g.Base (x ∘ f) N := fun _ => h _

lemma Base.mono (h : g.Base x N) {K} (le : N ≤ K) : g.Base x K :=
  fun l => (h l).mono le

lemma Base.add (h : g.Base x N) {K} (k : g.Base y K) : g.Base (x+y) (N+K) :=
  fun l => (h l).add (k l)

lemma Base.smul (h : g.Base x N) {B : ℕ} (hb : 0 < B) : g.Base (B • x) (B*N) := by
  intro l i
  obtain ⟨u,v⟩ := h l i
  rw [Pi.smul_apply, map_nsmul, Pi.smul_apply, nsmul_eq_mul,Nat.cast_mul]
  exact ⟨by positivity, mul_lt_mul_of_pos_left v (by positivity)⟩

def quo (g : Grid) (B : ℕ) (x : 𝓞 g.F) :=
  g.frame.coord.symm (fun i => g.frame.coord x i / (B : ℤ))

@[simp] lemma quo_coord (B : ℕ) (u) (i) :
    g.frame.coord (g.quo B u) i = g.frame.coord u i / (B : ℤ) := by simp [quo]


lemma Base.quo (h : g.Base x N) {K B : ℕ} (hb : 0 < B) (hk : N ≤ K*B) :
    g.Base (g.quo B ∘ x) K := by
  intro l i
  rw [Function.comp_apply,quo_coord]
  exact ⟨Int.ediv_nonneg (h l i).1 (by positivity),
    (Int.ediv_lt_of_lt_mul (by positivity) ((h l i).2.trans_le (by exact_mod_cast hk)))⟩

lemma quo_add {B : ℕ} (hb : 0 < B) (u v : 𝓞 g.F) :
    g.quo B (u + B • v) = g.quo B u + v := by
  apply g.frame.coord.injective
  ext i
  rw [quo_coord,map_add,map_add,map_nsmul, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, quo_coord, nsmul_eq_mul, Int.add_mul_ediv_left _ _ (by positivity)]

lemma quo_small {u} (h : g.frame.InBox N u) : g.quo N u = 0 := by
  apply g.frame.coord.injective
  ext i
  rw [quo_coord, map_zero]
  exact Int.ediv_eq_zero_of_lt (h i).1 (h i).2

def rem (g : Grid) (B : ℕ) (u : 𝓞 g.F) := u - B • g.quo B u

lemma rem_small {B : ℕ} (hb : 0 < B) (u : 𝓞 g.F) : g.frame.InBox B (g.rem B u) := by
  intro i
  rw [rem,map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply,quo_coord,nsmul_eq_mul,
    ← Int.emod_def]
  exact ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩

lemma rem_add {u} (hu : g.frame.InBox N u) (hn : 0 < N) (v) :
    g.rem N (u + N • v) = u := by
  rw [rem,quo_add hn,quo_small hu,zero_add,add_sub_cancel_right]

/-- Modular two summand split identities, with binary carry. -/
lemma Base.split (hx : g.Base x N) (hy : g.Base y N) (hn : 0 < N) :
    ∃ z c, g.Base z N ∧ z = g.rem N ∘ (x-y) ∧ y = g.rem N ∘ (x-z) ∧
      g.Base c 2 ∧ c = g.quo N ∘ (y+z) ∧ y+z = x + N • c := by
  let z := g.rem N ∘ (x-y)
  have hz : g.Base z N := fun _ => rem_small hn _
  let c := -(g.quo N ∘ (x-y))
  have eq : y+z = x + N • c := by
    funext l
    change _ + g.rem N (_-_) = _ + N • (-g.quo N (_-_))
    rw [rem,smul_neg]
    abel
  have k : g.quo N ∘ (y+z) = c := by
    rw [eq]; funext l
    rw [Function.comp_apply,Pi.add_apply,Pi.smul_apply,quo_add hn,quo_small (hx l),zero_add]
  refine ⟨z,c,hz,rfl,?_,by rw [← k]; exact (hy.add hz).quo hn (by omega), k.symm,eq⟩
  rw [show x-z = y + N • (-c) by rw [smul_neg]; linear_combination (norm := abel) -eq]
  exact funext fun l => (rem_add (hy l) hn _).symm

end Grid

end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
