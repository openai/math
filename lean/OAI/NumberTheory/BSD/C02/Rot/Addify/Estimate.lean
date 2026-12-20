module

public import OAI.NumberTheory.BSD.C02.Rot.Addify.Invoice
public import OAI.NumberTheory.BSD.C02.Rot.Core.Complete
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor

/-!
## Addification for envelopes

`Estimate.draw`: below an estimated pricing book, can draw an additive
price attaining on any chosen target, with reservoir property.

`Draw.perfect`: the result is a perfect price.

`Draw.lower`: contextual lower bounds (on multiplying by some tensor) pass
to the draw. In particular, any wires that added at full price in the estimate
will retain full price.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot
open HeckeWeil.T Transcendence Tensor Schanuel.TensorPrice
open scoped Classical

variable {E K X Y Z : Type} [Field K] [Finite X] [Finite Y] [Finite Z]
variable {d : E → E → ℝ} {C : Tariff K} {q p : Book E K}

/-- Minimal pricing rules (no geometry and no product rule). -/
structure Ordered (C : Tariff K) (q : Book E K) : Prop where
  val_eq_bot {X : Type} [Finite X] {L : Layout E X} {T : X → K} : q.val L T = ⊥ ↔ T = 0
  val_mv {X Y : Type} [Finite X] [Finite Y] {L : Layout E X} {M : Layout E Y}
      {A : Matrix Y X K} (h : IsLocal L M A) (T) :
    q.val M (mv A T) ≤ q.val L T + C.feeOp A

/-- Rules for an envelope. Compared to perfect prices:
subadditive instead of additive (still power-additive);
binary sum upper bound with spectator instead of perfect splitting law. -/
structure Estimate (d : E → E → ℝ) (C : Tariff K) (q : Book E K) : Prop extends Ordered C q where
  tmul_le {X Y : Type} [Finite X] [Finite Y] (L : Layout E X) (M : Layout E Y) (T U) :
    q.val (L.prod M) (tmul T U) ≤ q.val L T + q.val M U
  power {X : Type} [Finite X] (L : Layout E X) (T) (n : ℕ) :
    q.val (L.pow n) (tpow T n) = n • q.val L T
  move {X Y : Type} [Finite X] [Finite Y] (L : Layout E Y) (a b : E) (T) :
    q.val ((Layout.atom b X).prod L) T ≤
      q.val ((Layout.atom a X).prod L) T + ↑(d a b * Real.log (Nat.card X))
  binary {s : Finset E} (hs : s.Nonempty) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {X Y : Type} [Finite X] [Finite Y] {L : Layout E X},
      L.supp ⊆ s → ∀ (M : Layout E Y) (T U A),
        q.val (L.prod M) (tmul (T+U) A) ≤
          max (q.val (L.prod M) (tmul T A)) (q.val (L.prod M) (tmul U A)) + ↑c

namespace Ordered

variable (h : Ordered C q)
include h

lemma val_zero (L : Layout E X) : q.val L 0 = ⊥ := h.val_eq_bot.mpr rfl

lemma coe_real (L : Layout E X) {T} (hT : T ≠ 0) : ↑(q.real L T) = q.val L T := by
  rw [Book.real]
  cases e : q.val L T with
  | bot => exact (hT (h.val_eq_bot.mp e)).elim
  | coe _ => rfl

lemma val_smul (L : Layout E X) (a : K) (T) :
    q.val L (a • T) = C.scalar a + q.val L T := by
  have f (a : K) T : q.val L (a • T) ≤ C.scalar a + q.val L T := by
    have h0 := h.val_mv (IsLocal.diagonal (L.pure_const a)) T
    rw [mv_diagonal] at h0
    rw [add_comm]
    exact h0.trans (add_le_add le_rfl (C.feeOp_diagonal (fun _ => le_rfl)))
  apply le_antisymm (f a T)
  by_cases ha : a = 0
  · simp [ha]
  have h0 := add_le_add_right (f a⁻¹ (a • T)) (C.scalar a)
  rwa [inv_smul_smul₀ ha, ← add_assoc, ← C.scalar_mul, mul_inv_cancel₀ ha,
    C.scalar_one, zero_add] at h0

lemma pull {L : Layout E X} {M : Layout E Y} {f : Y → X} (hf : M.Local L f)
    (inj : Function.Injective f) (T) :
    q.val M (T ∘ f) ≤ q.val L T := by
  let := Fintype.ofFinite X
  let A := (1 : Matrix X X K).submatrix f id
  have e : T ∘ f = mv A T := by
    ext; simp [mv_apply, A, Matrix.one_apply]
  have eq {i x} (hne : A i x ≠ 0) : f i = x := by simpa [A, Matrix.one_apply] using hne
  rw [e]
  refine (h.val_mv ((IsLocal.one L).submatrix hf L.local_id) T).trans
    (add_le_of_nonpos_right (show C.feeOp A ≤ 0 from ?_))
  apply C.feeOp_sparse
  · exact fun _ _ _ hi hj => (eq hi).symm.trans (eq hj)
  · exact fun _ _ _ hi hj => inj ((eq hi).trans (eq hj).symm)
  · intro i x; by_cases g : f i = x <;> simp [A, Matrix.one_apply, g]

lemma iso {L : Layout E X} {M : Layout E Y} {T U}
    (f : X ≃ Y) (hf : L.Local M f) (e : ∀ x, T x = U (f x)) :
    q.val L T = q.val M U := by
  apply le_antisymm
  · rw [funext e]; exact h.pull hf f.injective U
  · have : U = T ∘ f.symm := funext fun y => by simp [e]
    rw [this]; exact h.pull hf.symm f.symm.injective T

lemma entry {L : Layout E X} {M : Layout E Y} (T U) (y : Y) :
    q.val L T + C.scalar (U y) ≤ q.val (L.prod M) (tmul T U) := by
  let f : X → X × Y := fun x => (x,y)
  have e : U y • T = tmul T U ∘ f := funext fun x => mul_comm ..
  rw [add_comm, ← h.val_smul, e]
  have hf : L.Local (L.prod M) f := fun i _ _ r => ⟨r, M.refl i y⟩
  exact h.pull hf (fun _ _ b => congrArg Prod.fst b) _

end Ordered

abbrev quoteRaw (p : Book E K) (x : Raw K E) := p.val x.lay x.val

/-- Basic form of addification including the reservoir property. -/
structure Draw (q p : Book E K) : Prop where
  le {X : Type} [Finite X] (L : Layout E X) (T) : p.val L T ≤ q.val L T
  val_eq_bot {X : Type} [Finite X] {L : Layout E X} {T : X → K} : p.val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y] (L : Layout E X) (M : Layout E Y) (T U) :
    p.val (L.prod M) (tmul T U) = p.val L T + p.val M U
  reservoir (s : Finset (Raw K E)) (ε : ℝ) (he : 0 < ε) :
    ∃ a : Raw K E, a.val ≠ 0 ∧ ∀ x ∈ s,
      quoteRaw q (x.prod a) ≤ quoteRaw p x + quoteRaw p a + ↑ε

namespace Estimate

private abbrev Live (K E : Type) [Field K] := nonZeroDivisors (Obj K E)

private def pack (x : Raw K E) : Live K E :=
  if h : x.val = 0 then 1 else ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr (Raw.obj_ne.mpr h)⟩

variable {x y : Raw K E}

private lemma unpack (hx : x.val ≠ 0) : (pack x).val = x.obj := by rw [pack, dite_eq_right hx]

private lemma lift (a : Live K E) : ∃ x : Raw K E, x.val ≠ 0 ∧ a = pack x := by
  obtain ⟨x,e⟩ := a.val.exists_rep
  have hx := Raw.obj_ne.mp (e.symm ▸ nonZeroDivisors.ne_zero a.property : x.obj ≠ 0)
  exact ⟨x,hx,Subtype.ext ((unpack hx).trans e).symm⟩

private lemma mul (hx : x.val ≠ 0) (hy : y.val ≠ 0) :
    (x.prod y).val ≠ 0 ∧ pack x * pack y = pack (x.prod y) := by
  have h : (x.prod y).val ≠ 0 :=
    Raw.obj_ne.mp (mul_ne_zero (Raw.obj_ne.mpr hx) (Raw.obj_ne.mpr hy))
  exact ⟨h,Subtype.ext ((congrArg₂ (· * ·) (unpack hx) (unpack hy)).trans (unpack h).symm)⟩

variable (h : Estimate d C q)
include h

private lemma bill : ∃ (l : Live K E → ℝ) (f : Invoice l),
    ∀ (x : Raw K E), x.val ≠ 0 → ↑(f.cost (pack x)) = quoteRaw q x := by
  let value : Obj K E → WithBot ℝ := Quotient.lift (quoteRaw q) (by
    rintro x y (⟨f,hf,e⟩|⟨hx,hy⟩)
    · exact h.iso f hf e
    · simp [quoteRaw, hx, hy, h.val_zero])
  let c (a : Live K E) := (value a.val).unbotD 0
  have read (x : Raw K E) (hx : x.val ≠ 0) : ↑(c (pack x)) = quoteRaw q x := by
    dsimp only [c]
    rw [unpack hx]
    exact h.coe_real _ hx
  have ex (b : Live K E) : ∃ r : ℝ, ∀ a, c a + r ≤ c (a*b) := by
    obtain ⟨y,hy,rfl⟩ := lift b
    obtain ⟨i,hi⟩ := Raw.exists_ne (Raw.obj_ne.mpr hy)
    cases e : C.scalar (y.val i) with
    | bot => exact (hi (C.scalar_eq_bot.mp e)).elim
    | coe r =>
      refine ⟨r,fun a => ?_⟩
      obtain ⟨x,hx,rfl⟩ := lift a
      rw [← WithBot.coe_le_coe, WithBot.coe_add, (mul hx hy).2,
        read _ (mul hx hy).1, read _ hx, ← e]
      exact h.entry _ _ i
  choose l hl using ex
  refine ⟨l, ⟨c, ?_, ?_, fun a b => hl b a⟩, read⟩
  · intro a b
    obtain ⟨x,hx,rfl⟩ := lift a
    obtain ⟨y,hy,rfl⟩ := lift b
    rw [← WithBot.coe_le_coe, WithBot.coe_add, (mul hx hy).2, read _ (mul hx hy).1,
      read _ hx, read _ hy]
    exact h.tmul_le ..
  · intro a n
    obtain ⟨x,hx,rfl⟩ := lift a
    have hn : (x.power n).val ≠ 0 := by
      rw [← Raw.obj_ne, Raw.power_obj]; exact pow_ne_zero _ (Raw.obj_ne.mpr hx)
    have e : pack x ^ n = pack (x.power n) := by
      apply Subtype.ext
      change (pack x).val ^ n = _
      rw [unpack hx, unpack hn, Raw.power_obj]
    rw [← nsmul_eq_mul, ← WithBot.coe_eq_coe, WithBot.coe_nsmul, e, read _ hn, read _ hx]
    exact h.power ..

theorem draw (L : Layout E X) (T) : ∃ p, Draw q p ∧ p.val L T = q.val L T := by
  obtain ⟨l,f,rf⟩ := bill h
  obtain ⟨g,step,eq,add⟩ := f.addify (pack (.of L T))
  let p : Book E K := ⟨fun M U => if U = 0 then ⊥ else ↑(g.cost (pack (.of M U)))⟩
  have rg (x : Raw K E) (hx : x.val ≠ 0) : ↑(g.cost (pack x)) = quoteRaw p x :=
    (ite_eq_right hx).symm
  have rm (x y : Raw K E) : quoteRaw p (x.prod y) = quoteRaw p x + quoteRaw p y := by
    by_cases hx : x.val = 0
    · rw [quoteRaw, quoteRaw, Raw.prod_zero_left hx, hx]; simp [p]
    by_cases hy : y.val = 0
    · rw [quoteRaw, quoteRaw, quoteRaw, Raw.prod_zero_right hy, hy]; simp [p]
    rw [← rg _ (mul hx hy).1, ← (mul hx hy).2, add, WithBot.coe_add, rg _ hx, rg _ hy]
  refine ⟨p,⟨?_, ?_, fun L M T U => rm (.of L T) (.of M U), ?_⟩, ?_⟩
  · intro X _ M U
    dsimp only [p]
    split
    · exact bot_le
    · rename_i hu
      exact (WithBot.coe_le_coe.mpr (step.le _)).trans_eq (rf (.of M U) hu)
  · intros; simp [p]
  · intro s ε he
    obtain ⟨a,_,ha⟩ := step.reservoir (s.image pack) ε he
    obtain ⟨y,hy,rfl⟩ := lift a
    refine ⟨y,hy,fun x hx => ?_⟩
    by_cases h0 : x.val = 0
    · rw [quoteRaw, Raw.prod_zero_left h0, h.val_zero]; exact bot_le
    rw [← rf _ (mul h0 hy).1, ← (mul h0 hy).2, ← rg _ h0, ← rg _ hy,
      ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe, mul_comm, add_comm (g.cost _)]
    exact ha (pack x) (Finset.mem_image_of_mem _ hx)
  · dsimp only [p]
    split
    · exact (h.val_eq_bot.mpr ‹_›).symm
    · rename_i ht
      rw [eq]; exact rf (.of L T) ht

end Estimate

lemma wb_le_eps {x y : WithBot ℝ} (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ↑ε) : x ≤ y := by
  cases y with
  | bot => simpa using h 1 one_pos
  | coe y =>
    cases x with
    | bot => exact bot_le
    | coe x =>
      simp only [← WithBot.coe_add, WithBot.coe_le_coe] at h ⊢
      exact le_of_forall_pos_le_add h

namespace Draw

variable (s : Draw q p)
include s

lemma max_transfer (x y z : Raw K E) (u : WithBot ℝ)
    (b : ∀ a, quoteRaw q (x.prod a) ≤ max (quoteRaw q (y.prod a)) (quoteRaw q (z.prod a)) + u) :
    quoteRaw p x ≤ max (quoteRaw p y) (quoteRaw p z) + u := by
  refine wb_le_eps fun ε he => ?_
  obtain ⟨a,ha,f⟩ := s.reservoir {y,z} ε he
  rw [← WithBot.add_le_add_iff_right
    (show quoteRaw p a ≠ ⊥ from mt s.val_eq_bot.mp ha)]
  calc
    _ = quoteRaw p (x.prod a) := (s.val_tmul ..).symm
    _ ≤ quoteRaw q (x.prod a) := s.le ..
    _ ≤ _ := b a
    _ ≤ _ := add_le_add (max_le_max (f y (by simp)) (f z (by simp))) (le_refl u)
    _ = _ := by rw [max_add_add_right, max_add_add_right]; ac_rfl

lemma transfer (x y : Raw K E) (u : WithBot ℝ)
    (b : ∀ a, quoteRaw q (x.prod a) ≤ quoteRaw q (y.prod a) + u) :
    quoteRaw p x ≤ quoteRaw p y + u := by
  simpa using s.max_transfer x y y u (by simpa)

lemma lower (L : Layout E X) (T) (c : WithBot ℝ)
    (b : ∀ {Y : Type} [Finite Y] (M : Layout E Y) (A),
      c + q.val M A ≤ q.val (L.prod M) (tmul T A)) :
    c ≤ p.val L T := by
  refine wb_le_eps fun ε he => ?_
  obtain ⟨a,ha,f⟩ := s.reservoir {.of L T} ε he
  rw [← WithBot.add_le_add_iff_right
    (show quoteRaw p a ≠ ⊥ from mt s.val_eq_bot.mp ha), add_right_comm (p.val _ _) _ _]
  exact ((add_le_add le_rfl (s.le ..)).trans (b ..)).trans (f (.of L T) (by simp))

lemma ordered (h : Estimate d C q) : Ordered C p where
  val_eq_bot := s.val_eq_bot
  val_mv := by
    intro X Y _ _ L M A hA T
    refine s.transfer (.of M (mv A T)) (.of L T) _ fun a => ?_
    have ha : mv (1 : Matrix a.X a.X K) a.val = a.val := by
      let := Fintype.ofFinite a.X
      ext; simp [mv_apply, Matrix.one_apply]
    have f := h.val_mv (hA.kron (IsLocal.one a.lay)) (tmul T a.val)
    rw [mv_kron_tmul, ha] at f
    exact f.trans (add_le_add le_rfl (C.feeOp_kron_one A))

lemma general (h : Estimate d C q) : General d C p where
  val_eq_bot := s.val_eq_bot
  val_smul := (s.ordered h).val_smul
  val_mv := (s.ordered h).val_mv
  val_tmul := s.val_tmul
  move := by
    intro X Y _ _ L a b T
    let M z := (Layout.atom z X).prod L
    refine s.transfer (.of (M b) T) (.of (M a) T) _ fun x => ?_
    let e := Equiv.prodAssoc X Y x.X
    have eq z : quoteRaw q ((Raw.of (M z) T).prod x) =
        q.val ((Layout.atom z X).prod (L.prod x.lay)) (tmul T x.val ∘ e.symm) := by
      apply h.iso e
      · exact fun _ _ _ g => ⟨g.1.1,g.1.2,g.2⟩
      · intro x; rfl
    rw [eq, eq]
    exact h.move ..

theorem perfect (h : Estimate d C q) : Perfect d C p := by
  refine ⟨s.general h, fun {v} hv => ?_⟩
  obtain ⟨c,hc,b⟩ := h.binary hv
  have hlog : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  let w := c / Real.log (3/2)
  have hw : 0 ≤ w := div_nonneg hc hlog.le
  have cw : w * Real.log (3/2) = c := div_mul_cancel₀ c hlog.ne'
  refine (s.general h).split hv (w := w) ⟨hw, ?_⟩
  intro X I _ _ L hL T r hr
  suffices ∀ u : Finset I, p.val L (∑ i ∈ u, T i) ≤ r + ↑(w * Real.log u.card) by
    simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using this Finset.univ
  have binary A B : p.val L (A+B) ≤ max (p.val L A) (p.val L B) + ↑c :=
    s.max_transfer (.of L (A+B)) (.of L A) (.of L B) _ (fun a => b hL a.lay A B a.val)
  intro u
  induction u using Finset.strongInductionOn with
  | _ u ih =>
  rcases lt_trichotomy u.card 1 with e|e|hu
  · rw [Finset.card_eq_zero.mp (by omega : u.card = 0), Finset.sum_empty,
      s.val_eq_bot.mpr rfl]
    exact bot_le
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp e
    simpa using hr i
  have step (t : Finset I) (ht : t ⊆ u) (hp : 0 < t.card) (hsize : 3*t.card ≤ 2*u.card) :
      p.val L (∑ i ∈ t, T i) + ↑c ≤ r + ↑(w * Real.log u.card) := by
    have ne : t ≠ u := by rintro rfl; omega
    refine (add_le_add (ih t (Finset.ssubset_iff_subset_ne.mpr ⟨ht,ne⟩)) le_rfl).trans ?_
    rw [add_assoc, ← WithBot.coe_add, ← cw, ← mul_add, ← Real.log_mul (by positivity)
      (by norm_num)]
    refine add_le_add le_rfl (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) ?_) hw))
    rw [mul_comm, div_mul_eq_mul_div, div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast hsize
  obtain ⟨t,ht,e⟩ := Finset.exists_subset_card_eq (Nat.div_le_self u.card 2)
  have f := Finset.card_sdiff_of_subset ht
  rw [← Finset.sum_sdiff ht]
  apply (binary ..).trans
  rw [← max_add_add_right]
  exact max_le (step _ Finset.sdiff_subset (by omega) (by omega))
    (step t ht (by omega) (by omega))

end Draw

end OAI.NumberTheory.BSD.C02.Rot
