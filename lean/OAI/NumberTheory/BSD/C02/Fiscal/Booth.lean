module
public import OAI.NumberTheory.BSD.C02.Fiscal.Ledger

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill.Sun
open Transcendence.Tensor HeckeWeil.T Rot Filter
open scoped Classical Kronecker

variable {α β : Type} {X Y Z : Ix → Type}

section
variable [Finite α]

lemma eval_kernel {D E : Post α} {t : ℕ+} (P : Warm t) (C : Post α)
    (A : Matrix E.X D.X ℂ) (hl : IsLocal D.loc E.loc A)
    (hv : ∀ y a, E.val y a = ∑ᶠ x, A y x * D.val x a) :
    (E.prod C).eval P ≤ (D.prod C).eval P + (tariff t).feeOp A := by
  have he : (E.prod C).total = mv (A ⊗ₖ (1 : Matrix C.X C.X ℂ)) (D.prod C).total := by
    let := Fintype.ofFinite α
    let := Fintype.ofFinite D.X
    rw [mv_kron_one]
    funext x
    simp only [Post.total_eq, mv_apply, hv, finsum_eq_sum_of_fintype,
      Finset.sum_mul, mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [Post.eval, he]
  exact (P.general.val_mv (hl.kron (.one _)) _).trans
    (add_le_add le_rfl ((tariff t).feeOp_kron_one A))

lemma kernel_pay {D E : Roll α} (hd : Thin fun d => (D d).X) (he : Thin fun d => (E d).X)
    {c : Ix → ℝ}
    (h : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ d in tailF, ∃ A : Matrix (E d).X (D d).X ℂ,
      IsLocal (D d).loc (E d).loc A ∧ (∀ y x, Spot d.t (A y x) (c d + ε)) ∧
      ∀ y a, (E d).val y a = ∑ᶠ x, A y x * (D d).val x a) :
    mint E ≤ mint D + bill c := by
  rw [mint_pay]
  intro ε hε
  filter_upwards [h (half_pos hε), (he.prod hd).bound (half_pos hε)] with d he hb P C
  obtain ⟨A,hl,hc,hv⟩ := he
  refine (eval_kernel P C A hl hv).trans (add_le_add le_rfl ((feeOp_le hc).trans ?_))
  rw [WithBot.coe_le_coe, add_assoc]
  exact add_le_add le_rfl ((add_le_add le_rfl hb).trans_eq (add_halves ε))

lemma kernel {D E : Roll α} (hd : Thin fun d => (D d).X) (he : Thin fun d => (E d).X)
    (h : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ d in tailF, ∃ A : Matrix (E d).X (D d).X ℂ,
      IsLocal (D d).loc (E d).loc A ∧ (∀ y x, Spot d.t (A y x) ε) ∧
      ∀ y a, (E d).val y a = ∑ᶠ x, A y x * (D d).val x a) :
    mint E ≤ mint D := by
  simpa using kernel_pay (c := 0) hd he (by simpa using h)

end

section

variable [∀ d, Finite (X d)]

def kiosk (p : Site) (A : ∀ d, α → X d → ℂ) : Ledger α :=
  mint fun d => .make (.atom p _) (fun i a => A d a i)

lemma kiosk_unit (p : Site) : kiosk p (fun _ (_ : α) (_ : Unit) => 1) = 0 :=
  mint_iso (E := fun _ => .scalar 1) (fun _ => .refl _) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ => rfl)

lemma kiosk_sum {I : Type} [Fintype I] (p : Site) (A : I → ∀ d, α → X d → ℂ) :
    ∑ i, kiosk p (A i) = kiosk p (fun d a (x : I → X d) => ∏ i, A i d a (x i)) := by
  rcases isEmpty_or_nonempty I with h|⟨⟨i⟩⟩
  · rw [Finset.univ_eq_empty, Finset.sum_empty]
    symm
    rw [← mint_zero]
    exact mint_iso (fun _ => Equiv.ofUnique ..) (fun _ _ _ _ _ => trivial) (by simp)
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, kiosk_sum, kiosk, kiosk, ← mint_prod]
  symm
  apply mint_iso (fun d => .piSplitAt i (fun _ => X d))
  · exact fun _ _ _ _ h => ⟨fun e => congrFun (h e) i, fun e => funext fun _ => congrFun (h e) _⟩
  · exact fun _ _ _ => Fintype.prod_eq_mul_prod_subtype_ne _ i
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (fun h => h rfl)

lemma kiosk_add [∀ d, Finite (Y d)] (p : Site)
    (A : ∀ d, α → X d → ℂ) (B : ∀ d, α → Y d → ℂ) :
    kiosk p A + kiosk p B = kiosk p (fun d a (x : X d × Y d) => A d a x.1 * B d a x.2) := by
  rw [kiosk, kiosk, ← mint_prod]
  exact mint_iso (fun _ => .refl _) (fun _ _ _ _ h e => Prod.ext (h.1 e) (h.2 e)) (fun _ _ _ => rfl)

lemma kiosk_move {X : Type} [Finite X] (p q : Site) (A : Ix → α → X → ℂ) :
    kiosk q A ≤ kiosk p A + coin (rho p q * Real.log (Nat.card X)) := by
  rw [kiosk, kiosk, ← bill_const, mint_pay]
  intro ε hε
  exact .of_forall fun _ P _ =>
    (P.general.move _ p q _).trans
      (add_le_add le_rfl (WithBot.coe_le_coe.mpr (le_add_of_nonneg_right hε.le)))

def token (p : Site) [Finite β] (f : α → β) : Ledger α :=
  kiosk p (fun _ a i => if f a = i then 1 else 0)

lemma token_pair {γ : Type} [Finite β] [Finite γ] (p : Site) (f : α → β) (g : α → γ) :
    token p f + token p g = token p (fun a => (f a,g a)) := by
  unfold token
  rw [kiosk_add]
  congr 1
  funext _ _ ⟨_,_⟩
  simp [ite_and]
  split_ifs <;> rfl

lemma token_unit (p : Site) : token p (fun _ : α => ()) = 0 := by
  simpa [token] using kiosk_unit (α := α) p

variable [Finite α]

def stamp (p : Site) (f : α → β) : Ledger α :=
  token p (Set.rangeFactorization f)

lemma kiosk_token [Finite β] (p : Site) (f : α → β) (A : ∀ d, α → X d → ℂ)
    (hx : Thin X) {c : Ix → ℝ}
    (ha : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ d in tailF, (∀ a b, f a = f b → A d a = A d b) ∧
      ∀ a i, Spot d.t (A d a i) (c d + ε)) :
    kiosk p A ≤ token p f + bill c := by
  unfold token kiosk
  apply kernel_pay
  · exact Thin.const β
  · exact hx
  dsimp
  intro ε hε
  filter_upwards [ha hε] with d hd
  refine ⟨Matrix.of (fun y i => if h : ∃ a, f a = i then A d h.choose y else 0), .atom ..,
    fun y i => ?_, fun y a => ?_⟩
  · rw [Matrix.of_apply]
    split
    · exact hd.2 _ _
    · exact spot_zero ..
  · let := Fintype.ofFinite β
    have e : ∃ b, f b = f a := ⟨_,rfl⟩
    simpa [finsum_eq_sum_of_fintype, dite_eq_left e] using congrFun (hd.1 _ _ e.choose_spec.symm) y

lemma kiosk_stamp (p : Site) (f : α → β) (A : ∀ d, α → X d → ℂ)
    (hx : Thin X) {c : Ix → ℝ}
    (ha : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ d in tailF, (∀ a b, f a = f b → A d a = A d b) ∧
      ∀ a i, Spot d.t (A d a i) (c d + ε)) :
    kiosk p A ≤ stamp p f + bill c :=
  kiosk_token p _ A hx (fun _ hε => (ha hε).mono fun _ hd =>
    ⟨fun _ _ h => hd.1 _ _ (congrArg Subtype.val h), hd.2⟩)

variable {γ : Type}

lemma token_mono [Finite β] [Finite γ] (p : Site) {f : α → β} {g : α → γ}
    (h : ∀ a b, g a = g b → f a = f b) : token p f ≤ token p g := by
  have : token p f ≤ token p g + bill 0 := by
    refine kiosk_token p g _ (.const _) (fun ε hε => .of_forall fun d => ?_)
    refine ⟨fun a b e => by rw [h _ _ e], fun a i => ?_⟩
    rw [Pi.zero_apply, zero_add]
    split
    · exact (spot_one _).mono hε.le
    · exact spot_zero ..
  simpa using this

lemma token_eq [Finite β] (p : Site) {f : α → β} {g : α → γ}
    (h : ∀ a b, f a = f b ↔ g a = g b) : token p f = stamp p g :=
  le_antisymm
    (token_mono p fun _ _ e => (h _ _).mpr (congrArg Subtype.val e))
    (token_mono p fun _ _ e => Subtype.ext ((h _ _).mp e))

lemma token_stamp [Finite β] (p : Site) (f : α → β) : token p f = stamp p f :=
  token_eq p fun _ _ => Iff.rfl

lemma stamp_pair (p : Site) (f : α → β) (g : α → γ) :
    stamp p f + stamp p g = stamp p (fun a => (f a,g a)) := by
  change token _ _ + token _ _ = _
  rw [token_pair]
  exact token_eq p (fun _ _ => by simp [Subtype.ext_iff])

lemma stamp_eq (p : Site) {f : α → β} {g : α → γ}
    (h : ∀ a b, f a = f b ↔ g a = g b) : stamp p f = stamp p g :=
  token_eq p (fun _ _ => Subtype.ext_iff.trans (h _ _))

lemma stamp_absorb (p : Site) {f : α → β} {g : α → γ}
    (h : ∀ a b, f a = f b → g a = g b) : stamp p f + stamp p g = stamp p f := by
  rw [stamp_pair]
  exact stamp_eq p (fun _ _ => by simp; exact h _ _)

lemma stamp_unit (p : Site) : stamp p (fun _ : α => ()) = 0 := by
  rw [← token_stamp, token_unit]

lemma stamp_nonneg (p : Site) (f : α → β) : 0 ≤ stamp p f :=
  (token_unit p).symm.trans_le (token_mono p fun _ _ _ => rfl)

lemma stamp_move (p q : Site) (f : α → β) :
    stamp q f ≤ stamp p f + coin (rho p q * Real.log (Nat.card (Set.range f))) :=
  kiosk_move p q _

lemma pre_stamp [Finite γ] (p : Site) (f : α → β) (g : γ → α) :
    pre g (stamp p f) = stamp p (f ∘ g) := by
  calc
    _ = token p (Set.rangeFactorization f ∘ g) := by
      unfold stamp token kiosk; rw [pre_mint]; rfl
    _ = _ := token_eq p (fun _ _ => Subtype.ext_iff)

open RankCircuits in
lemma fits_stamp_id [Nonempty α] {F : NF} (R : Rot.PF F) (σ : Arch F) (p : Site) :
    Fits R σ (stamp p (@id α)) 0 := by
  have hn := stamp_nonneg p (@id α)
  rw [← token_stamp] at hn ⊢
  let D : Post α := .make (.atom p α) (fun i a => if a = i then 1 else 0)
  change Fits R σ (mint fun _ => D) 0
  rw [fits_mint R σ (show 0 ≤ mint (fun _ => D) from hn)]
  intro ε hε
  have he := eventually_total R σ (show 0 ≤ mint (fun _ => D) from hn)
  let := Fintype.ofFinite α
  filter_upwards [he, (Thin.const α).bound hε] with d hd hv
  refine (R.arch d.t σ).le_const (D.bounded R σ) fun i => ?_
  rw [← WithBot.coe_le_coe, ← Post.eval_eq _ hd]
  have h (x) : Spot d.t (D.total x) 0 := by
    have : D.total x = 1 := by simp [D, Post.total_eq]
    rw [this]
    exact spot_one _
  exact ((R.warm d.t σ i).general.atom_upper p D.total).trans
    ((mass_le h).trans (WithBot.coe_le_coe.mpr (add_le_add le_rfl hv)))

end

section

abbrev BeamData (α : Type) (X Y : Ix → Type) := ∀ d, α → X d → Y d → ℂ

variable [∀ d, Finite (X d)] [∀ d, Finite (Y d)]

@[simps!]
abbrev beamPost (p q : Site) (A : BeamData α X Y) (d : Ix) : Post α :=
  .make ((Layout.atom p _).prod (Layout.atom q _)) (fun x a => A d a x.1 x.2)

def beam (p q : Site) (A : BeamData α X Y) : Ledger α :=
  mint (beamPost p q A)

lemma beam_swap (p q : Site) (A : BeamData α X Y) :
    beam p q A = beam q p (fun d a j i => A d a i j) :=
  mint_iso (fun _ => .prodComm ..) (fun _ _ _ _ h => ⟨h.2,h.1⟩) (fun _ _ _ => rfl)

lemma beam_kiosk (p : Site) (A : BeamData α X Y) :
    beam p p A = kiosk p (fun d a (x : X d × Y d) => A d a x.1 x.2) :=
  mint_iso (fun _ => .refl _) (fun _ _ _ _ h e => Prod.ext (h.1 e) (h.2 e)) (fun _ _ _ => rfl)

lemma beam_congr {p q : Site} {A B : BeamData α X Y}
    (h : ∀ᶠ d in tailF, ∀ a i j, A d a i j = B d a i j) :
    beam p q A = beam p q B := by
  refine mint_eq ?_
  filter_upwards [h] with d hd P C
  refine Post.eval_iso P (.refl _) (fun _ _ _ h => h) ?_
  exact fun _ _ => congrArg₂ (· * ·) (hd ..) rfl

variable [Finite α]

lemma beam_stamp (p : Site) (f : α → β) (A : BeamData α X Y)
    (hx : Thin X) (hy : Thin Y) {c : Ix → ℝ}
    (ha : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ d in tailF, (∀ a b, f a = f b → A d a = A d b) ∧
      ∀ a i j, Spot d.t (A d a i j) (c d + ε)) :
    beam p p A ≤ stamp p f + bill c := by
  rw [beam_kiosk]
  exact kiosk_stamp _ _ _ (hx.prod hy) (fun _ hε =>
    (ha hε).mono fun _ h => ⟨fun _ _ e => by rw [h.1 _ _ e], fun _ _ => h.2 ..⟩)

lemma beam_cheap (p : Site) (A : ∀ d, X d → Y d → ℂ)
    (hx : Thin X) (hy : Thin Y) {c : Ix → ℝ}
    (ha : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ d in tailF, ∀ i j, Spot d.t (A d i j) (c d + ε)) :
    beam p p (fun d (_ : α) => A d) ≤ bill c := by
  rw [← zero_add (bill c), ← stamp_unit p]
  apply beam_stamp _ _ _ hx hy
  exact fun _ hε => (ha hε).mono fun _ h => ⟨fun _ _ _ => rfl, fun _ => h⟩

lemma fuse [∀ d, Fintype (Z d)] (hx : Thin X) (hz : Thin Z) (hy : Thin Y)
    (p q r : Site) (A : BeamData α X Z) (B : BeamData α Z Y) :
    beam p r (fun d a i j => ∑ k, A d a i k * B d a k j) ≤
      beam p q A + beam q r B := by
  unfold beam
  rw [← mint_prod]
  apply kernel
  · exact (hx.prod hz).prod (hz.prod hy)
  · exact hx.prod hy
  dsimp
  intro ε hε
  refine .of_forall fun d => ?_
  let := Fintype.ofFinite (X d)
  let := Fintype.ofFinite (Y d)
  refine ⟨Matrix.of (fun y x =>
    (if (x.1.1,x.2.2) = y then 1 else 0) * (if x.1.2 = x.2.1 then 1 else 0)), ?_, ?_, ?_⟩
  · simp only [IsLocal, Matrix.of_apply]
    apply Layout.Pure.mul
    · apply Layout.pure_eq (M := (Layout.atom p (X d)).prod (Layout.atom r (Y d)))
      · exact fun _ _ _ h => ⟨h.2.1.1,h.2.2.2⟩
      · exact Layout.local_fst _ _
    · apply Layout.pure_eq (M := Layout.atom q (Z d))
      · exact fun _ _ _ h => h.2.1.2
      · exact fun _ _ _ h => h.2.2.1
  · intro y x
    rw [Matrix.of_apply, spot_iff]
    split_ifs <;> simp <;> positivity
  · rintro ⟨i,j⟩ a
    simp [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, ite_and]

variable [∀ d, Fintype (Z d)] {p q : Site}

/-- Edit the left leg, paying a bill. To edit the right leg, swap. -/
lemma beam_edit {A : BeamData α Z Y} {B : BeamData α X Y}
    (hx : Thin X) (hz : Thin Z) (hy : Thin Y) {c : Ix → ℝ}
    (M : ∀ d, X d → Z d → ℂ)
    (hm : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ d in tailF, ∀ i k, Spot d.t (M d i k) (c d + ε))
    (he : ∀ᶠ d in tailF, ∀ a i j, B d a i j = ∑ k, M d i k * A d a k j) :
    beam p q B ≤ beam p q A + bill c := by
  rw [add_comm]
  exact (beam_congr he).trans_le ((fuse hx hz hy p p q (fun d _ => M d) A).trans
    (add_le_add (beam_cheap _ M hx hz hm) le_rfl))

end

section

variable {I : Type} [Fintype I] {t : ℕ+} (P : Warm t)

/-- Warm price of a scored wire at base sites, via direct sum splitting. -/
lemma val_cord (p q : Base) (w : I → ℝ) :
    P.val (Layout.wire (loc p) (loc q) I) (fun x =>
      if x.1 = x.2 then glow t (w x.1) else 0) =
    ExtendedRiemannHypothesis.soft (dist p q + (tariff t).c) (fun i => w i) := by
  have h := P.general.split_ghz (P.perfect.split (s := {loc p, loc q}) (by simp))
    (fun i => glow t (w i))
  simp only [scalar_glow, P.pair] at h
  have e : (fun x : I × I => if x.1 = x.2 then glow t (w x.1) else 0) =
      ExtendedRiemannHypothesis.View.push (fun i => (i,i)) (fun i => glow t (w i)) := by
    funext ⟨i,j⟩
    rw [ExtendedRiemannHypothesis.View.push_apply, Finset.sum_eq_single i]
    · simp
    · intro _ _ ne; simp [ne]
    · simp
  rw [e, ← h]
  symm
  apply P.general.vval_encode
  intro s x y
  simp [ghzView, Layout.wire, or_imp]

lemma eval_uniform (C : Post α) (L : Layout Site I) (T : I → ℂ) :
    ((Post.make L (fun i _ => T i)).prod C).eval P =
      P.val L T + C.eval P := by
  rw [Post.eval, Post.eval, ← P.general.val_tmul]
  congr 1
  funext x
  exact (mul_finsum _ _).symm

end

section

variable [∀ d, Fintype (X d)] [∀ d, Nonempty (X d)]

lemma beam_wire (p q : Base) (w : ∀ d, X d → ℝ) (hx : Thin X) :
    beam (loc p) (loc q) (fun d (_ : α) i j =>
      if i = j then glow d.t (w d i) else 0) =
    bill (fun d => pool (dist p q) (w d)) := by
  let D := beamPost (loc p) (loc q) (fun d (_ : α) i j =>
    if i = j then glow d.t (w d i) else 0)
  let cost (d) := pool (dist p q) (w d)
  change mint D = bill cost
  let E (d : Ix) : Post α := .scalar (glow d.t (cost d))
  have hD (d) (P : Warm d.t) C :
      ((D d).prod C).eval P = ExtendedRiemannHypothesis.soft (dist p q + (tariff d.t).c) (fun i => w d i) + C.eval P := by
    rw [← val_cord P]
    exact eval_uniform P C _ _
  have hE (d) (P : Warm d.t) C :
      ((E d).prod C).eval P = ↑(cost d) + C.eval P := by
    unfold E Post.scalar
    rw [eval_uniform, ← P.general.vval_view, P.general.vval_subsingleton, scalar_glow]
  change mint D = mint E
  apply le_antisymm
  · refine mint_le.mpr fun ε hε => ?_
    filter_upwards [hx.bound hε] with d hd P C
    rw [hD, hE, add_right_comm, ← WithBot.coe_add]
    exact add_le_add ((soft_pool_ge dist_nonneg ..).trans
      (WithBot.coe_le_coe.mpr (add_le_add le_rfl hd))) le_rfl
  · refine mint_le.mpr (test_of (.of_forall fun d P C => ?_))
    rw [hD, hE]
    exact add_le_add (soft_pool_le dist_nonneg ..) le_rfl

/-- Thread the left beam leg down a cord. -/
lemma beam_send [∀ d, Finite (Y d)] [Finite α] (p q : Base) (r : Site) (w : ∀ d, X d → ℝ)
    (A : BeamData α X Y) (hx : Thin X) (hy : Thin Y) :
    beam (loc p) r (fun d a i j => glow d.t (w d i) * A d a i j) ≤
      beam (loc q) r A + bill (fun d => pool (dist p q) (w d)) := by
  rw [add_comm, ← beam_wire p q w hx]
  simpa using fuse hx hx hy (loc p) (loc q) r (fun d (_ : α) i j =>
    if i = j then glow d.t (w d i) else 0) A

end

end OAI.NumberTheory.BSD.C02.Mill.Sun
