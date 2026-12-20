module
public import OAI.NumberTheory.BSD.C02.Fiscal.Glow
public import OAI.NumberTheory.BSD.C02.Rot.PF

/-!
# Archimedean contextual ledger

An asset depending on a label is represented by a sequence of finite
tensors, read modulo asymptotic comparison in all price contexts.
Similar to RankCircuits.Aero.Asset.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill.Sun
open Transcendence.Tensor Filter Rot
open scoped Classical

variable {α β : Type} {t : ℕ+}

/-- A post at one temperature. Also used as a context. -/
structure Post (α : Type) where
  X : Type
  [fin : Finite X]
  loc : Layout Site X
  val : X → α → ℂ

attribute [instance] Post.fin

namespace Post

@[simps] abbrev make {X : Type} [Finite X] (L : Layout Site X) (f : X → α → ℂ) :
    Post α where
  X := X
  loc := L
  val := f

@[simps!] abbrev scalar (z : ℂ) : Post α :=
  make (Layout.subsingle Site Unit) (fun _ _ => z)

@[simps!] abbrev prod (D E : Post α) : Post α :=
  make (D.loc.prod E.loc) (fun x a => D.val x.1 a * E.val x.2 a)

@[simps!] abbrev pre (f : β → α) (D : Post α) : Post β :=
  make D.loc fun x b => D.val x (f b)

@[simps!] abbrev scale (c : ℂ) (D : Post α) : Post α :=
  make D.loc fun x a => c * D.val x a

def total (D : Post α) (x : D.X) : ℂ := ∑ᶠ a, D.val x a

variable (P : Warm t)

def eval (D : Post α) := P.val D.loc D.total
def real (D : Post α) := P.real D.loc D.total

lemma total_eq [Fintype α] (D : Post α) (x : D.X) :
    D.total x = ∑ a, D.val x a := finsum_eq_sum_of_fintype _

lemma eval_eq {D : Post α} (h : D.total ≠ 0) :
    D.eval P = ↑(D.real P) := (P.general.coe_real _ h).symm

lemma eval_eq_bot {D : Post α} : D.eval P = ⊥ ↔ D.total = 0 :=
  P.general.val_eq_bot

lemma eval_iso {D E : Post α} (e : D.X ≃ E.X) (hl : D.loc.Local E.loc e)
    (h : ∀ x a, D.val x a = E.val (e x) a) : D.eval P = E.eval P := by
  apply P.general.val_iso e
  · intro s x y
    refine ⟨fun h => hl s h, fun hxy => ?_⟩
    simpa using hl.symm s hxy
  intro x; simp only [total, h]

lemma eval_extend (D E F : Post α) :
    ((D.prod E).prod F).eval P = (D.prod (E.prod F)).eval P :=
  eval_iso P (.prodAssoc ..) (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩) (fun _ _ => mul_assoc ..)

lemma eval_unit (D : Post α) :
    (D.prod (scalar 1)).eval P = D.eval P :=
  eval_iso P (.prodPUnit _) (fun _ _ _ h => h.1) (fun _ _ => mul_one _)

lemma total_scale (c : ℂ) (D : Post α) : (D.scale c).total = c • D.total :=
  funext fun _ => (mul_finsum _ _).symm

lemma eval_scale (c : ℝ) (D : Post α) :
    (D.scale (glow t c)).eval P = D.eval P + c := by
  rw [eval, total_scale, P.general.val_smul, scalar_glow, add_comm]; rfl

lemma eval_scale_pair (c : ℝ) (D E : Post α) :
    ((D.scale (glow t c)).prod E).eval P = (D.prod E).eval P + c := by
  rw [← eval_scale]
  exact eval_iso P (.refl _) (fun _ _ _ h => h) (fun _ _ => mul_assoc ..)

lemma eval_base [Finite α] [Nonempty α] :
    (scalar 1 : Post α).eval P = ↑(vol t α) := by
  let := Fintype.ofFinite α
  have e : ((scalar 1 : Post α).total ()) = glow t (vol t α) := by
    rw [glow, vol, mul_div_cancel₀ _ (by positivity), Real.exp_log (by exact_mod_cast Nat.card_pos)]
    simp [total_eq, Nat.card_eq_fintype_card]
  rw [eval, ← P.general.vval_view, P.general.vval_subsingleton, e, scalar_glow]

end Post

abbrev Roll (α : Type) := Ix → Post α

/-- Comparison uniform in prices and contexts. -/
def Test (D E : Roll α) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ d in tailF, ∀ (P : Warm d.t) (C : Post α),
    ((D d).prod C).eval P ≤ ((E d).prod C).eval P + ε

lemma test_of {D E : Roll α} (h : ∀ᶠ d in tailF, ∀ (P : Warm d.t) (C : Post α),
    ((D d).prod C).eval P ≤ ((E d).prod C).eval P) :
    Test D E :=
  fun _ hε => h.mono fun _ he P C =>
    (he P C).trans (le_add_of_nonneg_right (WithBot.coe_nonneg.mpr hε.le))

lemma Test.refl (D : Roll α) : Test D D :=
  test_of (.of_forall fun _ _ _ => le_rfl)

lemma Test.trans {D E F : Roll α} (h : Test D E) (g : Test E F) : Test D F := by
  intro ε hε
  filter_upwards [h (half_pos hε), g (half_pos hε)] with d hd gd P C
  apply (hd P C).trans
  apply (add_le_add (gd P C) le_rfl).trans
  rw [add_assoc, ← WithBot.coe_add, add_halves]

structure Floor (α : Type) where
  carrier : Type 1
  [order : PartialOrder carrier]
  mint : Roll α → carrier
  surj : Function.Surjective mint
  le {D E} : mint D ≤ mint E ↔ Test D E

opaque venue (α : Type) : Floor α := {
  carrier := Set.range fun E : Roll α => { D | Test D E }
  mint E := ⟨_, E, rfl⟩
  surj := by rintro ⟨_, E, rfl⟩; exact ⟨_,rfl⟩
  le := by
    intro D E
    change ({X | Test X D} : Set (Roll α)) ⊆ {X | Test X E} ↔ Test D E
    exact ⟨fun h => h (Test.refl _), fun h _ g => Test.trans g h⟩
}

def Ledger (α : Type) := (venue α).carrier

instance : PartialOrder (Ledger α) := (venue α).order

def mint : Roll α → Ledger α := (venue α).mint

lemma mint_surj : Function.Surjective (mint (α := α)) := (venue α).surj

def Ledger.roll (x : Ledger α) : Roll α := (mint_surj x).choose

@[simp] lemma mint_roll (x : Ledger α) : mint x.roll = x := (mint_surj x).choose_spec

variable {D E : Roll α}

lemma mint_le : mint D ≤ mint E ↔ Test D E := (venue α).le

lemma mint_eq (h : ∀ᶠ d in tailF, ∀ (P : Warm d.t) (C : Post α),
    ((D d).prod C).eval P = ((E d).prod C).eval P) :
    mint D = mint E :=
  le_antisymm (mint_le.mpr (test_of (h.mono fun _ he P C => (he P C).le)))
    (mint_le.mpr (test_of (h.mono fun _ he P C => (he P C).ge)))

lemma mint_iso (e : ∀ d, (D d).X ≃ (E d).X)
    (hl : ∀ d, (D d).loc.Local (E d).loc (e d))
    (hv : ∀ d x a, (D d).val x a = (E d).val (e d x) a) :
    mint D = mint E := by
  refine mint_eq (.of_forall fun d P C => ?_)
  apply Post.eval_iso P ((e d).prodCongr (.refl _))
  · exact fun s _ _ h => ⟨hl d s h.1,h.2⟩
  · exact fun _ _ => congrArg₂ (· * ·) (hv ..) rfl

private lemma mint_comm (D E : Roll α) :
    mint (fun d => (D d).prod (E d)) = mint (fun d => (E d).prod (D d)) :=
  mint_iso (fun _ => .prodComm ..) (fun _ _ _ _ h => ⟨h.2,h.1⟩) (fun _ _ _ => mul_comm ..)

private lemma mint_mono (h : mint D ≤ mint E) (F : Roll α) :
    mint (fun d => (D d).prod (F d)) ≤ mint (fun d => (E d).prod (F d)) := by
  rw [mint_le] at h ⊢
  intro ε hε
  filter_upwards [h hε] with d hd P C
  rw [Post.eval_extend, Post.eval_extend]
  exact hd P _

private lemma mint_congr (h : mint D = mint E) (F : Roll α) :
    mint (fun d => (D d).prod (F d)) = mint (fun d => (E d).prod (F d)) :=
  le_antisymm (mint_mono h.le _) (mint_mono h.ge _)

instance : Zero (Ledger α) := ⟨mint fun _ => Post.scalar 1⟩
instance : Add (Ledger α) := ⟨fun x y => mint fun d => (x.roll d).prod (y.roll d)⟩

lemma mint_zero : mint (fun _ => Post.scalar 1) = (0 : Ledger α) := rfl

lemma mint_prod (D E : Roll α) : mint (fun d => (D d).prod (E d)) = mint D + mint E := by
  change _ = mint fun d => ((mint D).roll d).prod ((mint E).roll d)
  rw [mint_congr (mint_roll (mint D)), mint_comm D _,
    mint_comm D _, mint_congr (mint_roll (mint E))]

instance : AddCommMonoid (Ledger α) where
  nsmul := nsmulRec
  zero_add x := by
    obtain ⟨_,rfl⟩ := mint_surj x
    rw [← mint_zero, ← mint_prod]
    exact mint_iso (fun _ => .punitProd _) (fun _ _ _ _ h => h.2) (fun _ _ _ => one_mul _)
  add_zero x := by
    obtain ⟨_,rfl⟩ := mint_surj x
    rw [← mint_zero, ← mint_prod]
    exact mint_iso (fun _ => .prodPUnit _) (fun _ _ _ _ h => h.1) (fun _ _ _ => mul_one _)
  add_comm x y := by
    obtain ⟨_,rfl⟩ := mint_surj x
    obtain ⟨_,rfl⟩ := mint_surj y
    rw [← mint_prod, ← mint_prod, mint_comm]
  add_assoc x y z := by
    obtain ⟨_,rfl⟩ := mint_surj x
    obtain ⟨_,rfl⟩ := mint_surj y
    obtain ⟨_,rfl⟩ := mint_surj z
    simp only [← mint_prod]
    exact mint_iso (fun _ => .prodAssoc ..)
      (fun _ _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩) (fun _ _ _ => mul_assoc ..)

instance : IsOrderedAddMonoid (Ledger α) where
  add_le_add_left x y h z := by
    obtain ⟨_,rfl⟩ := mint_surj x
    obtain ⟨_,rfl⟩ := mint_surj y
    obtain ⟨_,rfl⟩ := mint_surj z
    simp only [← mint_prod]
    exact mint_mono h _

/-- Price-dependent only on the index (temperature and cutoff). -/
def bill : (Ix → ℝ) →+ Ledger α where
  toFun c := mint fun d => Post.scalar (glow d.t (c d))
  map_zero' := by simp only [Pi.zero_apply, glow_zero, mint_zero]
  map_add' c c' := by
    rw [← mint_prod]
    exact mint_iso (fun _ => (Equiv.prodPUnit _).symm)
      (fun _ _ _ _ _ => ⟨trivial,trivial⟩)
      (fun _ _ _ => glow_add ..)

/-- Fixed price. -/
def coin : ℝ →+ Ledger α where
  toFun a := bill fun _ => a
  map_zero' := bill.map_zero
  map_add' _ _ := bill.map_add _ _

lemma bill_const (a : ℝ) : bill (fun _ => a) = (coin a : Ledger α) := rfl

lemma mint_bill (c) : mint (fun d => Post.scalar (glow d.t (c d))) = (bill c : Ledger α) := rfl

lemma mint_scale (c : Ix → ℝ) (D : Roll α) :
    mint (fun d => (D d).scale (glow d.t (c d))) = mint D + bill c := by
  rw [add_comm, ← mint_bill, ← mint_prod]
  exact mint_iso (fun _ => (Equiv.punitProd _).symm)
    (fun _ _ _ _ h => ⟨trivial,h⟩) (fun _ _ _ => rfl)

lemma mint_pay {c : Ix → ℝ} :
    mint D ≤ mint E + bill c ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ d in tailF, ∀ (P : Warm d.t) (C : Post α),
        ((D d).prod C).eval P ≤ ((E d).prod C).eval P + ↑(c d + ε) := by
  rw [← mint_scale, mint_le]
  simp only [Test, Post.eval_scale_pair, WithBot.coe_add, add_assoc]

lemma Under.bill_le {x y : Ix → ℝ} (h : Under x y) : bill x ≤ (bill y : Ledger α) := by
  rw [← zero_add (bill x), ← zero_add (bill y), ← mint_zero, ← mint_scale x, mint_pay]
  intro ε hε
  filter_upwards [h hε] with d hd P C
  rw [Post.eval_scale_pair]
  exact add_le_add le_rfl (WithBot.coe_le_coe.mpr hd)

@[gcongr] lemma coin_mono : Monotone (coin (α := α)) :=
  fun _ _ h => (Under.const_iff.mpr h).bill_le

lemma coin_nonneg {c} (h : 0 ≤ c) : 0 ≤ (coin c : Ledger α) :=
  (map_zero coin).symm.trans_le (coin_mono h)

lemma bill_limit {x : Ix → ℝ} {a} (h : Tendsto x tailF (nhds a)) :
    bill x = (coin a : Ledger α) :=
  le_antisymm (Under.of_limit h).bill_le (Under.of_limit' h).bill_le

lemma cash_move {A : Type} [AddCommGroup A] (f : A →+ Ledger α)
    {x y : Ledger α} (c : A) :
    x + f c ≤ y ↔ x ≤ y + f (-c) := by
  constructor
  · intro h
    simpa [add_assoc, ← map_add] using add_le_add_left h (f (-c))
  · intro h
    simpa [add_assoc, ← map_add] using add_le_add_left h (f c)

lemma cash_cancel {A : Type} [AddCommGroup A] (f : A →+ Ledger α)
    {x y : Ledger α} (c : A) :
    x + f c ≤ y + f c ↔ x ≤ y := by
  rw [cash_move, add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]

section

variable [Finite α] [Finite β]

def Post.push (f : β → α) (C : Post β) : Post α :=
  .make C.loc fun x a => ∑ᶠ b, if f b = a then C.val x b else 0

lemma Post.eval_pre (P : Warm t) (f : β → α) (D : Post α) (C : Post β) :
    ((D.pre f).prod C).eval P = (D.prod (C.push f)).eval P := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  unfold eval
  congr 1
  funext x
  simp only [push, total_eq,
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

lemma mint_pre_mono (f : β → α) (h : mint D ≤ mint E) :
    mint (fun d => (D d).pre f) ≤ mint (fun d => (E d).pre f) := by
  rw [mint_le] at *
  intro ε hε
  filter_upwards [h hε] with d hd P C
  rw [Post.eval_pre P f, Post.eval_pre P f]
  exact hd P _

lemma mint_pre_roll (f : β → α) (D : Roll α) :
    mint (fun d => ((mint D).roll d).pre f) = mint (fun d => (D d).pre f) :=
  le_antisymm (mint_pre_mono f (mint_roll _).le) (mint_pre_mono f (mint_roll _).ge)

def pre (f : β → α) : Ledger α →+o Ledger β where
  toFun x := mint fun d => (x.roll d).pre f
  monotone' := fun _ _ h => mint_pre_mono f (by simpa)
  map_zero' := by rw [← mint_zero, mint_pre_roll]; rfl
  map_add' x y := by
    obtain ⟨_,rfl⟩ := mint_surj x
    obtain ⟨_,rfl⟩ := mint_surj y
    rw [← mint_prod, mint_pre_roll, mint_pre_roll, mint_pre_roll, ← mint_prod]

lemma pre_mint (f : β → α) (D : Roll α) :
    pre f (mint D) = mint fun d => (D d).pre f :=
  mint_pre_roll f D

@[simp] lemma pre_bill (f : β → α) (c) : pre f (bill c) = bill c := by
  rw [← mint_bill, pre_mint]
  rfl

@[simp] lemma pre_coin (f : β → α) (a) : pre f (coin a) = coin a :=
  pre_bill f _

lemma Post.eval_equiv (P : Warm t) (f : β ≃ α) (D : Post α) :
    (D.pre f).eval P = D.eval P := by
  unfold eval
  congr 1
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  funext x
  rw [total_eq, total_eq]
  exact f.sum_comp _

lemma Post.eval_prod (P : Warm t) (D : Post α) (E : Post β) :
    ((D.pre Prod.fst).prod (E.pre Prod.snd)).eval P = D.eval P + E.eval P := by
  rw [eval, eval, eval, ← P.general.val_tmul]
  congr 1
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  funext x
  simp [total_eq, tmul, Finset.sum_mul_sum, Fintype.sum_prod_type]

end

section Fits
open RankCircuits

lemma eval_le {c : Ix → ℝ} (h : mint D ≤ mint E + bill c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in tailF, ∀ P : Warm d.t, (D d).eval P ≤ (E d).eval P + ↑(c d + ε) := by
  filter_upwards [mint_pay.mp h hε] with d hd P
  simpa only [Post.eval_unit] using hd P (.scalar 1)

variable {F : NF} (R : Rot.PF F) (σ : Arch F)

/-- Mean price as a function of limit index. Always defined, but for
interpretation we use it only on nonnegative ledger elements. -/
def rate (D : Roll α) (d : Ix) :=
  (R.arch d.t σ).avg (fun i => (D d).real (R.warm d.t σ i))

lemma Post.bounded (D : Post α) :
    Mean.Bounded (fun i => D.real (R.warm t σ i)) :=
  R.bounded_warm t σ _ _

/-- Real budget for asymptotic mean price. -/
def Fits (x : Ledger α) (a : ℝ) : Prop :=
  Under (rate R σ x.roll) (fun _ => a)

variable [Finite α] [Nonempty α]
variable {x y : Ledger α} {a b : ℝ}

include R σ in
lemma eventually_total (h : 0 ≤ mint D) :
    ∀ᶠ d in tailF, (D d).total ≠ 0 := by
  rw [← mint_zero] at h
  filter_upwards [mint_le.mp h zero_lt_one] with d hd
  obtain ⟨i⟩ := (R.arch d.t σ).nonempty
  intro hz
  have b := hd (R.warm d.t σ i) (.scalar 1)
  rw [Post.eval_unit, Post.eval_unit, Post.eval_base, (Post.eval_eq_bot _).mpr hz,
    WithBot.bot_add, le_bot_iff] at b
  exact WithBot.coe_ne_bot b

lemma rate_pay (hx : 0 ≤ mint D) (hy : 0 ≤ mint E) {c : Ix → ℝ} (h : mint D ≤ mint E + bill c) :
    Under (rate R σ D) (fun d => rate R σ E d + c d) := by
  intro ε hε
  filter_upwards [eval_le h hε, eventually_total R σ hx, eventually_total R σ hy] with d hd hD hE
  simp only [Post.eval_eq _ hD, Post.eval_eq _ hE, ← WithBot.coe_add, WithBot.coe_le_coe] at hd
  simpa only [rate, Mean.add, Mean.const, add_assoc] using (R.arch d.t σ).mono
    ((D d).bounded R σ) (((E d).bounded R σ).add (.const _)) (fun i => hd _)

lemma rate_mono (hx : 0 ≤ mint D) (h : mint D ≤ mint E) :
    Under (rate R σ D) (rate R σ E) := by
  simpa using rate_pay R σ hx (hx.trans h) (c := 0) (by simpa)

lemma fits_mint (hx : 0 ≤ mint D) :
    Fits R σ (mint D) a ↔ Under (rate R σ D) (fun _ => a) :=
  ⟨fun h => (rate_mono R σ hx (mint_roll _).ge).trans h,
    fun h => (rate_mono R σ (by simpa) (mint_roll _).le).trans h⟩

lemma rate_base : Tendsto (rate R σ (fun _ => (Post.scalar 1 : Post α))) tailF (nhds 0) := by
  have h : Tendsto (fun d => vol d.t α) tailF (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_cast_t
  refine h.congr' ?_
  filter_upwards [eventually_total R σ (mint_zero (α := α)).ge] with d hd
  refine ((R.arch d.t σ).const _).symm.trans ?_
  apply congrArg _ (funext fun i => ?_)
  rw [← WithBot.coe_eq_coe, ← Post.eval_eq _ hd, Post.eval_base]

lemma rate_nonneg (hx : 0 ≤ mint D) : Under (fun _ => 0) (rate R σ D) :=
  (Under.of_limit' (rate_base R σ)).trans (rate_mono R σ mint_zero.ge hx)

lemma fits_zero : Fits R σ (0 : Ledger α) 0 :=
  (fits_mint R σ mint_zero.ge).mpr (Under.of_limit (rate_base R σ))

variable {R σ}

lemma Fits.nonneg (h : Fits R σ x a) (hx : 0 ≤ x) : 0 ≤ a :=
  Under.const_iff.mp ((rate_nonneg R σ (by simpa)).trans h)

lemma Fits.mono (h : Fits R σ y a) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Fits R σ x a :=
  (rate_mono R σ (by simpa) (by simpa)).trans h

omit [Finite α] [Nonempty α] in
lemma Fits.weaken (h : Fits R σ x a) (hab : a ≤ b) : Fits R σ x b :=
  Under.trans h (Under.const_iff.mpr hab)

lemma Fits.pay (h : Fits R σ y a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y + coin b) :
    Fits R σ x (a+b) :=
  (rate_pay R σ (by simpa) (by simpa) (c := fun _ => b) (by rw [mint_roll, mint_roll]; exact hxy)).trans
    (Under.add h (Under.refl _))

variable [Finite β] [Nonempty β]

lemma fits_pre (e : β ≃ α) (hx : 0 ≤ x) :
    Fits R σ (pre e x) a ↔ Fits R σ x a := by
  obtain ⟨D,rfl⟩ := mint_surj x
  have he : 0 ≤ pre e (mint D) := by simpa using (pre e).monotone' hx
  rw [pre_mint] at he ⊢
  rw [fits_mint _ _ he, fits_mint _ _ hx]
  have g (d) (P : Warm d.t) : ((D d).pre e).real P = (D d).real P :=
    congrArg (WithBot.unbotD 0) (Post.eval_equiv P e (D d))
  unfold rate; simp only [g]

private lemma prod_split {p q : Ix → ℝ}
    (hp : Under (fun _ => 0) p) (hq : Under (fun _ => 0) q) :
    Under (fun d => p d + q d) (fun _ => a) ↔
      ∃ b c, Under p (fun _ => b) ∧ Under q (fun _ => c) ∧ b + c ≤ a := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨b,hb⟩ := hp.exists_limit (b := a) (by simpa using h.sub hq)
    refine ⟨b, a-b, Under.of_limit hb, ?_, by rw [add_sub_cancel]⟩
    simpa using h.sub (Under.of_limit' hb)
  · rintro ⟨_,_,hb,hc,ha⟩
    exact (hb.add hc).trans (Under.const_iff.mpr ha)

lemma fits_prod (hx : 0 ≤ x) {y : Ledger β} (hy : 0 ≤ y) :
    Fits R σ (pre Prod.fst x + pre Prod.snd y) a ↔
      ∃ b c, Fits R σ x b ∧ Fits R σ y c ∧ b + c ≤ a := by
  have both : 0 ≤ pre Prod.fst x + pre Prod.snd y :=
    add_nonneg (by simpa using (pre _).monotone' hx) (by simpa using (pre _).monotone' hy)
  obtain ⟨D,rfl⟩ := mint_surj x
  obtain ⟨E,rfl⟩ := mint_surj y
  rw [pre_mint, pre_mint, ← mint_prod] at both ⊢
  simp only [fits_mint _ _ both, fits_mint _ _ hx, fits_mint _ _ hy,
    ← prod_split (rate_nonneg R σ hx) (rate_nonneg R σ hy)]
  let J (d) := ((D d).pre Prod.fst).prod ((E d).pre Prod.snd)
  have h : ∀ᶠ d in tailF, rate R σ J d = rate R σ D d + rate R σ E d := by
    filter_upwards [eventually_total R σ hx, eventually_total R σ hy, eventually_total R σ both]
      with d hd he hj
    unfold rate
    rw [← Mean.add]
    apply congrArg _ (funext fun i => ?_)
    rw [← WithBot.coe_eq_coe, WithBot.coe_add, ← Post.eval_eq _ hd,
      ← Post.eval_eq _ he, ← Post.eval_eq _ hj, Post.eval_prod]
  exact ⟨(Under.of_eventually (h.mono fun _ e => e.ge)).trans,
    (Under.of_eventually (h.mono fun _ e => e.le)).trans⟩

end Fits

end OAI.NumberTheory.BSD.C02.Mill.Sun
