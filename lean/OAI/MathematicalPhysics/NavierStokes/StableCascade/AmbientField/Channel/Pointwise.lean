module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Basic
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedbackStatement
public import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
public import OAI.Analysis.AsymptoticField.ValuationHistory.Retime

/-!
# Atmosphere channels: assembly calculus

`Tape` asserts the existence of a priced stage delivering a modeled
history with prescribed value and push formulas. All intermediate
stages only need to admit the input ball (radius U), and are
billed—price and value on that ball—at U to an integer power.
We keep track of that integer, as the assembly can then use fairly
liberal depth without spending many exponent comparisons.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology

namespace AmbientField
open Analysis.AsymptoticField
open scoped FastCol
variable [Scale] [p : Params]

namespace Channel
open RegularStages

variable {X Y Z : VS} {r m n : ℕ}

abbrev U := Budget.fee 929

section
omit [Scale]

lemma one_le : 1 ≤ U := Real.one_le_exp (zero_le_one.trans (Budget.one_le_vp _))
lemma pow_le (n : ℕ) : 1 ≤ U ^ n := one_le_pow₀ one_le
lemma pow_nn (n : ℕ) : 0 ≤ U ^ n := zero_le_one.trans (pow_le n)

end

/-- A stage at cost increment `n` on an input ball of level `r`. -/
structure Cheap (r n : ℕ) (f : X ⇝ Y) : Prop where
  reg : f.Reg (U ^ n)
  ok {x} : ‖x‖ ≤ U ^ r → f.Ok x
  fee {x} : ‖x‖ ≤ U ^ r → ‖f.out x‖ ≤ U ^ (r + n)

namespace Cheap

variable {f : X ⇝ Y}

lemma mono (h : Cheap r m f) (le : m ≤ n) : Cheap r n f :=
  ⟨h.reg.mono (pow_le_pow_right₀ one_le le), h.ok,
    fun hx => (h.fee hx).trans (pow_le_pow_right₀ one_le (Nat.add_le_add_left le _))⟩

lemma id (X) : Cheap 1 0 (Arrow.id : X ⇝ X) :=
  ⟨Arrow.reg_id.mono (pow_le _), fun _ => trivial, fun hx => hx⟩

lemma const {y : Y.X} (hy : ‖y‖ ≤ U) : Cheap 1 0 (Arrow.const (A := X) y) :=
  ⟨(Arrow.reg_const _).mono (pow_le _), fun _ => trivial, fun _ =>
    hy.trans_eq (pow_one _).symm⟩

lemma pair (h : Cheap r m f) {g : X ⇝ Z} (k : Cheap r m g) : Cheap r m (f.prod g) :=
  ⟨h.reg.prod k.reg, fun hx => ⟨h.ok hx, k.ok hx⟩,
    fun hx => max_le (h.fee hx) (k.fee hx)⟩

lemma fst {g : X ⇝ Y ×ₚ Z} (h : Cheap r m g) : Cheap r m (Arrow.fst.comp g) :=
  ⟨h.reg.fst, fun hx => ⟨h.ok hx, trivial⟩, fun hx => le_trans (norm_fst_le _) (h.fee hx)⟩

lemma snd {g : X ⇝ Y ×ₚ Z} (h : Cheap r m g) : Cheap r m (Arrow.snd.comp g) :=
  ⟨h.reg.snd, fun hx => ⟨h.ok hx, trivial⟩, fun hx => le_trans (norm_snd_le _) (h.fee hx)⟩

lemma then_apply (h : Cheap r m f) {g : Y ⇝ Z} (k : Cheap (r + m) n g) :
    Cheap r (m + n) (g.comp f) where
  reg := (k.reg.comp h.reg).mono (by rw [← pow_add, add_comm])
  ok hx := ⟨h.ok hx, k.ok (h.fee hx)⟩
  fee hx := (k.fee (h.fee hx)).trans_eq (by rw [add_assoc])

lemma linear {L} (k : Arrow.Lin X Y L (U ^ n)) : Cheap r n (Arrow.lin L) where
  reg := k.reg
  ok _ := trivial
  fee hx := (k.bound _).trans ((mul_le_mul_of_nonneg_left hx (pow_nn _)).trans_eq
    (by rw [← pow_add, add_comm]))

lemma lin (h : Cheap r m f) {L} (k : Arrow.Lin Y Z L 1) :
    Cheap r m ((Arrow.lin L).comp f) :=
  h.then_apply (.linear (n := 0) (by rwa [pow_zero]))

lemma bi {g} (k : Arrow.Bi X Y Z g 1) : Cheap m m (Arrow.bi (U ^ m) g) where
  reg := (k.reg (pow_le _)).mono (one_mul _).le
  ok hx := hx
  fee {x} hx := by
    rw [pow_add]
    exact (k.bound ..).trans (mul_le_mul
      ((one_mul _).le.trans ((norm_fst_le x).trans hx)) ((norm_snd_le x).trans hx)
      (norm_nonneg _) (pow_nn _))

end Cheap

omit [Params] in
/-- A value space usable for modeled histories. -/
structure Depot where
  X : Type
  raw : RepresentativeSequence Type
  [model : Model X raw]
  [norms : NormedAddCommGroup X]
  [space : NormedSpace 𝓡 X]
  [rawNorm : ∀ i, NormedAddCommGroup (raw i)]
  [rawSpace : ∀ i, NormedSpace ℝ (raw i)]
  [priced : ModelNorm X raw]

namespace Depot

attribute [instance] model norms space rawNorm rawSpace priced

abbrev of (X : Type) {raw : RepresentativeSequence Type} [Model X raw] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] [∀ i, NormedAddCommGroup (raw i)]
    [∀ i, NormedSpace ℝ (raw i)] [ModelNorm X raw] : Depot := { X, raw }

abbrev cell (A : Depot) : VS := VS.of A.X
abbrev line (A : Depot) : VS := VS.of (MCad A.X)
abbrev pair (A B : Depot) : Depot := of (A.X × B.X)

end Depot

variable {A B : Depot}

abbrev Time := Hyper ℝ

/-! Generic principle, used both here and in Beam: pointwise action
of a qualified arrow on a modeled history (only on tapes lying
within qualification at every time). -/

section
omit [Params]

def record (A B : Depot) (f : A.cell ⇝ B.cell) : A.line ⇝ B.line where
  Ok x := ∀ t, f.Ok (x t)
  out := MCad.post f.out
  push x d := MCad.post (Function.uncurry f.push) (MCad.prod x d)

variable {f : A.cell ⇝ B.cell} {L : ℝ}

lemma record_out (hf : f.Reg L) {x} (hx : (record A B f).Ok x) (t) :
    (record A B f).out x t = f.out (x t) :=
  MCad.post_apply_of_mem hf.ni hx t

lemma record_push (hf : f.Reg L) {x} (hx : (record A B f).Ok x) (d t) :
    (record A B f).push x d t = f.push (x t) (d t) := by
  refine (MCad.post_apply_of_mem hf.ni_push (f := MCad.prod x d) ?_ t).trans ?_
  · intro u; rw [MCad.prod_apply]; exact hx u
  · rw [MCad.prod_apply]

private lemma eval_sub (x y : A.line.X) (t : Time) : ‖x t - y t‖ ≤ ‖x - y‖ := by
  rw [← MCad.sub_apply]
  exact MCad.norm_apply_le _ _

lemma record_reg (hf : f.Reg L) : (record A B f).Reg L := by
  have safe {x y} (hx : (record A B f).Ok x) (hy : ‖y - x‖ ≤ L⁻¹) :
      (record A B f).Ok y := fun t => hf.safe (hx t) ((eval_sub ..).trans hy)
  refine ⟨hf.one, MCad.niOn_post hf.ni, safe, ?_, ?_⟩
  · intro x hx
    apply Arrow.exists_clm _ _ hf.nonneg
    · exact fun d e => MCad.ext fun t => by
        rw [record_push hf hx, MCad.add_apply, MCad.add_apply, record_push hf hx,
          record_push hf hx, hf.push (hx t), map_add]
    · exact fun c d => MCad.ext fun t => by
        rw [record_push hf hx, MCad.smul_apply, MCad.smul_apply, record_push hf hx,
          hf.push (hx t), map_smul]
    · refine fun d => MCad.norm_le fun t => ?_
      rw [record_push hf hx]
      exact (hf.norm_push (hx t) _).trans
        (mul_le_mul_of_nonneg_left (MCad.norm_apply_le _ _) hf.nonneg)
  · intro x y hx hy
    refine MCad.norm_le fun t => ?_
    have le := eval_sub y x t
    rw [MCad.sub_apply, MCad.sub_apply, record_out hf (safe hx hy),
      record_out hf hx, record_push hf hx, MCad.sub_apply]
    exact (hf.taylor (hx t) (le.trans hy)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) le _) (sq_nonneg _))

end

lemma Cheap.recorded {f : A.cell ⇝ B.cell} (h : Cheap r n f) :
    Cheap r n (record A B f) := by
  have ok {x : A.line.X} (hx : ‖x‖ ≤ U ^ r) : (record A B f).Ok x :=
    fun t => h.ok ((MCad.norm_apply_le ..).trans hx)
  refine ⟨record_reg h.reg, ok, fun hx => MCad.norm_le fun t => ?_⟩
  rw [record_out h.reg (ok hx)]
  exact h.fee ((MCad.norm_apply_le ..).trans hx)

/-! ## Tape calculus -/

abbrev real := Depot.of 𝓡

def Tape (X : VS) (A : Depot) (n : ℕ)
    (F : X.X → Time → A.X) (F' : X.X → X.X → Time → A.X) : Prop :=
  ∃ f : X ⇝ A.line, Cheap 1 n f ∧ (∀ x t, f.out x t = F x t) ∧
    ∀ x d t, f.push x d t = F' x d t

lemma Cheap.tape (A : Depot) {f : X ⇝ A.line} (h : Cheap 1 m f) :
    Tape X A m (fun x t => f.out x t) (fun x d t => f.push x d t) :=
  ⟨_, h, fun _ _ => rfl, fun _ _ _ => rfl⟩

omit [Params] in
private lemma hold (A : Depot) : Arrow.Lin A.cell A.line MCad.const 1 := by
  rw [← MCad.coe_constₗᵢ, ← LinearIsometry.coe_toContinuousLinearMap]
  refine Arrow.lin_clm _ le_rfl ?_ MCad.constₗᵢ.norm_toContinuousLinearMap_le
  rw [LinearIsometry.coe_toContinuousLinearMap, MCad.coe_constₗᵢ]; exact MCad.ni_const

omit [Params] in
lemma zip (A B : Depot) :
    Arrow.Lin (A.line ×ₚ B.line) (A.pair B).line
      (fun z => MCad.prod (X := A.X) (Y := B.X) z.1 z.2) 1 where
  one := le_rfl
  ni := MCad.ni_prod
  bound _ := by rw [one_mul, MCad.norm_prod]; exact le_rfl
  add a b := MCad.ext fun _ => by
    change MCad.prod (X := A.X) (Y := B.X) (a.1 + b.1) (a.2 + b.2) _ = _
    simp only [MCad.prod_apply, MCad.add_apply]
    rfl
  smul r a := MCad.ext fun _ => by
    change MCad.prod (X := A.X) (Y := B.X) (r • a.1) (r • a.2) _ = _
    simp only [MCad.prod_apply, MCad.smul_apply]
    rfl

lemma Cheap.hold (A : Depot) {f : X ⇝ A.cell} (h : Cheap 1 m f) :
    Tape X A m (fun x _ => f.out x) (fun x d _ => f.push x d) :=
  ⟨_, h.lin (Channel.hold A), fun _ _ => MCad.const_apply ..,
    fun _ _ _ => MCad.const_apply ..⟩

namespace Tape

variable {F : X.X → Time → A.X} {D : X.X → X.X → Time → A.X}

lemma mono (h : Tape X A m F D) (le : m ≤ n) : Tape X A n F D := by
  obtain ⟨_, hf, h⟩ := h
  exact ⟨_, hf.mono le, h⟩

lemma congr (h : Tape X A m F D) {G D'}
    (e : ∀ x t, F x t = G x t) (d : ∀ x v t, D x v t = D' x v t) :
    Tape X A m G D' := by
  rwa [← show F = G from funext₂ e, ← show D = D' from funext₃ d]

lemma const (X : VS) (A : Depot) (f : A.line.X) (h : ‖f‖ ≤ U) :
    Tape X A 0 (fun _ t => f t) (fun _ _ _ => 0) :=
  ⟨_, Cheap.const h, fun _ _ => rfl, fun _ _ t => MCad.zero_apply t⟩

lemma pair (h : Tape X A m F D) {G D'} (k : Tape X B m G D') :
    Tape X (A.pair B) m (fun x t => (F x t, G x t)) (fun x d t => (D x d t, D' x d t)) := by
  obtain ⟨_, hf, e, d⟩ := h
  obtain ⟨_, hg, e', d'⟩ := k
  refine ⟨_, (hf.pair hg).lin (zip A B), fun x t => ?_, fun x v t => ?_⟩
  · beta_reduce; rw [← e, ← e']
    exact MCad.prod_apply ..
  · beta_reduce; rw [← d, ← d']
    exact MCad.prod_apply ..

/-- Routing a tape through a priced pointwise gate. To keep the
readout formulas even outside qualification, require flexibility to
relax the gate qualification there (at no specified price). -/
lemma through (h : Tape X A m F D) {g : A.cell ⇝ B.cell} (k : Cheap (1 + m) n g)
    (relax : ∀ y : A.line.X, ∃ P L, ({ g with Ok := P }).Reg L ∧ ∀ t, P (y t)) :
    Tape X B (m + n) (fun x t => g.out (F x t))
      (fun x d t => g.push (F x t) (D x d t)) := by
  obtain ⟨f, hf, e, d⟩ := h
  refine ⟨_, hf.then_apply k.recorded, fun x t => ?_, fun x v t => ?_⟩
  · obtain ⟨_, _, r, y⟩ := relax (f.out x)
    beta_reduce
    rw [← e]
    exact record_out r y t
  · obtain ⟨_, _, r, y⟩ := relax (f.out x)
    beta_reduce
    rw [← d, ← e]
    exact record_push r y _ t

lemma post (h : Tape X A m F D) {r} (k : Arrow.Lin A.cell B.cell r (U ^ n)) :
    Tape X B (m + n) (fun x t => r (F x t)) (fun x d t => r (D x d t)) :=
  h.through (.linear k) fun _ => ⟨_, _, k.reg, fun _ => trivial⟩

lemma clm (h : Tape X A m F D) (B : Depot) (L : A.X →L[𝓡] B.X)
    (hi : NearlyInternal L) (hl : ‖L‖ ≤ U) :
    Tape X B (m + 1) (fun x t => L (F x t)) (fun x d t => L (D x d t)) :=
  h.post (B := B) (Arrow.lin_clm (A := A.cell) (B := B.cell)
     L (pow_le 1) hi (hl.trans_eq (pow_one _).symm))

lemma bil {C : Depot} {G E} (h : Tape X A m F D) (k : Tape X B m G E) {g}
    (b : Arrow.Bi A.cell B.cell C.cell g 1) :
    Tape X C (m + (1 + m)) (fun x t => g (F x t) (G x t))
      (fun x d t => g (D x d t) (G x t) + g (F x t) (E x d t)) :=
  (h.pair k).through (.bi b) fun y =>
    ⟨_, _, b.reg (le_max_left 1 ‖y‖), fun t =>
      (MCad.norm_apply_le (X := (A.pair B).X) y t).trans (le_max_right ..)⟩

variable {G : X.X → Time → A.X} {E : X.X → X.X → Time → A.X}

lemma add (h : Tape X A m F D) (k : Tape X A m G E) :
    Tape X A m (fun x t => F x t + G x t) (fun x d t => D x d t + E x d t) :=
  (h.pair k).post (B := A) (r := fun z => z.1 + z.2) (n := 0) (by
    rw [pow_zero]; exact Arrow.lin_add A.cell)

lemma sub (h : Tape X A m F D) (k : Tape X A m G E) :
    Tape X A m (fun x t => F x t - G x t) (fun x d t => D x d t - E x d t) :=
  (h.pair k).post (B := A) (r := fun z => z.1 - z.2) (n := 0) (by
    rw [pow_zero]; exact Arrow.lin_sub A.cell)

lemma smul {c dc} (k : Tape X real m c dc) (h : Tape X A m F D) :
    Tape X A (m + (1 + m)) (fun x t => c x t • F x t)
      (fun x d t => dc x d t • F x t + c x t • D x d t) :=
  k.bil h (Arrow.bi_smul A.cell)

lemma before (h : Tape X A m F D) (s : Time) :
    Tape X A m (fun x t => if t < s then F x t else 0)
      (fun x d t => if t < s then D x d t else 0) := by
  have k : Arrow.Lin A.line A.line (MCad.before s) 1 :=
    Arrow.lin_clm (A := A.line) (B := A.line) (MCad.before s) le_rfl
      (NearlyInternalOn.before NearlyInternalOn.id (NearlyInternalOn.const _)) (MCad.norm_before s)
  obtain ⟨_, hf, e, d⟩ := h
  refine ⟨_, hf.lin k, ?_, ?_⟩
  · exact fun x t => by beta_reduce; rw [← e]; exact MCad.before_apply ..
  · exact fun x v t => by beta_reduce; rw [← d]; exact MCad.before_apply ..

lemma splice (h : Tape X A m F D) (k : Tape X A m G E) (s : Time) :
    Tape X A m (fun x t => if t < s then F x t else G x t)
      (fun x d t => if t < s then D x d t else E x d t) :=
  (((h.sub k).before s).add k).congr (fun _ _ => by split <;> simp)
    (fun _ _ _ => by split <;> simp)

lemma cut (h : Tape X A m F D) (a b : Time) :
    Tape X A m (fun x t => if a ≤ t ∧ t < b then F x t else 0)
      (fun x d t => if a ≤ t ∧ t < b then D x d t else 0) := by
  have k := h.before b
  refine (k.sub (k.before a)).congr ?_ ?_
  all_goals
    intros
    simp only [← not_lt, ite_and]
    split_ifs <;> simp

end Tape
end Channel

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
