module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Hand
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Pin

/-!
# Basic operations with cards and hands

In particular:
* `Setup.full` instance
* `Caged`, `Live` API
* `Hand`: respecting `Iso`, tax
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.HeckeWeil.T.Gen

variable {K : Type} [Field K] {C : Tariff K}
  {R A : Type}

lemma exists_ne_T {g : Gen K R} (h : g.T ≠ 0) : ∃ r x, g.T r x ≠ 0 := by
  contrapose! h
  ext; exact h _ _

lemma T_ne {g : Gen K R} {r x} (h : g.T r x ≠ 0) : g.T ≠ 0 :=
  fun e => h (congrArg (fun m => m r x) e)

lemma rows_T_ne_iff (g : Gen K R) {f : A → R} (hf : Function.Surjective f) :
    (g.rows f).T ≠ 0 ↔ g.T ≠ 0 := by
  constructor
  · intro h
    obtain ⟨a,x,h⟩ := exists_ne_T h
    exact T_ne (r := f a) (x := x) h
  · intro h
    obtain ⟨r,x,h⟩ := exists_ne_T h
    obtain ⟨a,rfl⟩ := hf r
    exact T_ne (r := a) (x := x) h

lemma prod_T_ne_iff (g : Gen K R) (h : Gen K A) :
    (g.prod h).T ≠ 0 ↔ g.T ≠ 0 ∧ h.T ≠ 0 := by
  constructor
  · intro p
    obtain ⟨⟨r,a⟩,⟨x,y⟩,p⟩ := exists_ne_T p
    obtain ⟨q,u⟩ := mul_ne_zero_iff.mp (show g.T r x * h.T a y ≠ 0 from p)
    exact ⟨T_ne q, T_ne u⟩
  · rintro ⟨p,q⟩
    obtain ⟨r,x,p⟩ := exists_ne_T p
    obtain ⟨a,y,q⟩ := exists_ne_T q
    exact T_ne (r := (r,a)) (x := (x,y)) (mul_ne_zero p q)

lemma wire_T_ne (K R : Type) [Field K] [Finite R] [Nonempty R] (p : Plane) :
    (wire K R p).T ≠ 0 := by
  let r := Classical.arbitrary R
  refine T_ne (r := r) (x := r) ?_
  simp [wire]

lemma Iso.ne_iff {g h : Gen K R} {e} (he : g.Iso h e) : g.T ≠ 0 ↔ h.T ≠ 0 := by
  constructor
  · intro p
    obtain ⟨r,x,p⟩ := exists_ne_T p
    rw [he.tensor] at p
    exact T_ne p
  · intro p
    obtain ⟨r,x,p⟩ := exists_ne_T p
    rw [he.symm.tensor] at p
    exact T_ne p

lemma iso_wire_prod [Finite R] [Finite A] {Z : Type} [Finite Z]
    (e : R × A ≃ Z) (p : Plane) :
    Iso (((wire K R p).prod (wire K A p)).rows e.symm) (wire K Z p) e := by
  refine ⟨?_, fun _ => add_zero 0, ?_⟩
  · intro q x y
    change R × A at x y
    change ((q = p → x.1 = y.1) ∧ (q = p → x.2 = y.2)) ↔ (q = p → e x = e y)
    rw [← forall_and, e.apply_eq_iff_eq, Prod.ext_iff]
  · intro r x
    change R × A at x
    change (if (e.symm r).1 = x.1 then (1 : K) else 0) *
      (if (e.symm r).2 = x.2 then 1 else 0) =
      (if r = e x then 1 else 0)
    simp [← Equiv.symm_apply_eq, Prod.ext_iff, ite_and]
    split_ifs <;> rfl

lemma iso_wire [Finite R] [Finite A] (e : R ≃ A) (p : Plane) :
    Iso ((wire K R p).rows e.symm) (wire K A p) e := by
  refine ⟨fun _ _ _ => forall_congr' fun _ => e.apply_eq_iff_eq.symm, fun _ => rfl, ?_⟩
  intro r x
  change R at x
  change (if e.symm r = x then (1 : K) else 0) = (if r = e x then 1 else 0)
  simp [Equiv.symm_apply_eq]

end OAI.NumberTheory.HeckeWeil.T.Gen

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} {I : Type 1} {u : Ultrafilter I}
  {R A : I → Type} {g : ∀ i, Gen K (R i)} {h : ∀ i, Gen K (A i)}
  {τ : Type} {D : Decor τ} {L M : Layout τ}

lemma Caged.mono (hg : Caged u g) (p : ∀ᶠ i in u, (h i).supp ⊆ (g i).supp) : Caged u h :=
  let ⟨b,q⟩ := hg; ⟨b,p.mp (q.mono fun _ hi e x hx => hi x (e hx))⟩

lemma Caged.translate (hg : Caged u g) (v : Plane) :
    Caged u (fun i => (g i).move (· - v)) := by
  obtain ⟨b,hb⟩ := hg
  refine ⟨b + ‖v‖, hb.mono fun i hi x hx => ?_⟩
  change x ∈ ((g i).view.map _).supp at hx
  rw [View.supp_map] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact (norm_sub_le y v).trans (add_le_add_left (hi y hy) _)

lemma caged_const {X : Type} (g : Gen K X) : Caged u (fun _ => g) := by
  obtain ⟨b,hb⟩ := ((show g.supp.Finite from g.view.fin).image (‖·‖)).bddAbove
  exact ⟨b, Eventually.of_forall fun _ _ h => hb ⟨_,h,rfl⟩⟩

variable [Field K]

lemma caged_wire (K : Type) [Field K] (u : Ultrafilter I)
    (R : I → Type) [∀ i, Finite (R i)] (p : Plane) :
    Caged u (fun i => Gen.wire K (R i) p) :=
  ⟨‖p‖, Eventually.of_forall fun i _ h =>
    le_of_eq (congrArg _ (View.supp_atom p (R i) h))⟩

lemma caged_origin [∀ i, Finite (R i)] : Caged u (origin K R) := caged_wire ..

lemma caged_idCard (K : Type) [Field K] (u : Ultrafilter I) (D : Decor τ) (L) :
    Caged u (fun _ => D.idCard K L) := caged_const _

lemma live_origin [∀ i, Finite (R i)] [∀ i, Nonempty (R i)] : Live u (origin K R) :=
  Eventually.of_forall fun _ => Gen.wire_T_ne _ _ _

lemma live_idCard (K : Type) [Field K] (u : Ultrafilter I) (D : Decor τ) (L) :
    Live u (fun _ => D.idCard K L) :=
  Eventually.of_forall fun _ => Gen.wire_T_ne _ _ _

lemma Caged.prod (hg : Caged u g) (hh : Caged u h) :
    Caged u (fun i => (g i).prod (h i)) := by
  obtain ⟨a,ha⟩ := hg
  obtain ⟨b,hb⟩ := hh
  refine ⟨max a b, (ha.and hb).mono fun i hi p hp => ?_⟩
  rcases View.supp_prod (g i).view (h i).view hp with hg|hh
  · exact le_max_of_le_left (hi.1 p hg)
  · exact le_max_of_le_right (hi.2 p hh)

omit [Field K] in
lemma Caged.rows (hg : Caged u g) (f : ∀ i, A i → R i) :
    Caged u (fun i => (g i).rows (f i)) := hg

lemma Caged.joint [∀ i, Fintype (R i)] {y : ∀ i, Gen K (R i × D.Let L)}
    (hg : Caged u g) (hy : Caged u y) (J : ℝ) :
    Caged u (D.joint J g y) :=
  (hg.translate (J • D.dir)).prod hy

lemma live_prod_iff :
    Live u (fun i => (g i).prod (h i)) ↔ Live u g ∧ Live u h := by
  simp only [Live, Gen.prod_T_ne_iff, eventually_and]

variable {a : I → Card K D L} {b : I → Card K D M}

lemma Caged.mul (ha : Caged u a) (hb : Caged u b) :
    Caged u (fun i => D.prod (a i) (b i)) := ha.prod hb

lemma live_mul_iff :
    Live u (fun i => D.prod (a i) (b i)) ↔ Live u a ∧ Live u b := by
  rw [← live_prod_iff]
  exact eventually_congr (Eventually.of_forall fun i =>
    Gen.rows_T_ne_iff _ (pack L M D.alpha).symm.surjective)

lemma Live.mul (ha : Live u a) (hb : Live u b) :
    Live u (fun i => D.prod (a i) (b i)) := live_mul_iff.mpr ⟨ha,hb⟩

omit [Field K] in
lemma Caged.rename (ha : Caged u a) (e : Hom L M) :
    Caged u (fun i => D.rename e (a i)) := ha

lemma live_rename_iff (e : Hom L M) :
    Live u (fun i => D.rename e (a i)) ↔ Live u a := by
  exact eventually_congr (Eventually.of_forall fun i =>
    Gen.rows_T_ne_iff _ (e.relabel D.alpha).symm.surjective)

variable [CharZero K] {S : Setup K I} {s : Spec S}

instance Setup.full (S : Setup K I) (i : I) : (S.C i).Full := ⟨fun h => (S.na i h).elim⟩

lemma Spec.eventually_fst (s : Spec S) {p : I → Prop} :
    (∀ᶠ x : S.Pair in s.u, p (Sigma.fst x)) ↔ ∀ᶠ i in S.u, p i := by rw [← s.map]; rfl

lemma Spec.mkMoney_const (s : Spec S) (c : ℝ) :
    s.mkMoney (fun _ => c) = Money.cast s.u c := rfl

lemma coe_unbotD {α : Type*} {x : WithBot α} (h : x ≠ ⊥) (a : α) : ↑(x.unbotD a) = x := by
  cases x
  · contradiction
  · rfl

namespace Hand

variable (F : Hand s D) {a' : I → Card K D L}

lemma val_cash (ha : Caged S.u a) (la : Live S.u a) :
    F.val a = ↑(F.cash a) := (coe_unbotD ((F.ne_bot ha).mpr la) _).symm

lemma val_tax (L : Layout τ) :
    F.val (fun _ => D.idCard K L) = ↑(F.tax L) :=
  F.val_cash (caged_idCard ..) (live_idCard ..)

lemma cheaper_zero (ha : Caged S.u a) (ha' : Caged S.u a')
    (le : ∀ᶠ i in S.u, Gen.Cheaper (S.C i) (a i) (a' i) 0) : F.val a ≤ F.val a' := by
  simpa only [Spec.mkMoney_const, map_zero, WithBot.coe_zero, add_zero]
    using F.cheaper (c := fun _ => 0) ha ha' le

lemma val_congr (ha : Caged S.u a) (ha' : Caged S.u a')
    (eq : a =ᶠ[S.u] a') : F.val a = F.val a' :=
  le_antisymm
    (F.cheaper_zero ha ha' (eq.mono fun _ h => by rw [h]; exact .refl _))
    (F.cheaper_zero ha' ha (eq.mono fun _ h => by rw [h]; exact .refl _))

lemma val_iso [ScoreAPI] (ha : Caged S.u a) (ha' : Caged S.u a')
    (he : ∀ᶠ i in S.u, ∃ e, Gen.Iso (a i) (a' i) e) : F.val a = F.val a' :=
  le_antisymm
    (F.cheaper_zero ha ha' (he.mono fun _ e => e.choose_spec.cheaper))
    (F.cheaper_zero ha' ha (he.mono fun _ e => e.choose_spec.symm.cheaper))

end Hand

/-! ## Splitting wires -/

omit [CharZero K] in
lemma Decor.iso_idCard (D : Decor τ) (K : Type) [Field K] (L M) :
    Gen.Iso (D.prod (D.idCard K L) (D.idCard K M)) (D.idCard K _)
      (pack L M D.alpha) := by
  exact Gen.iso_wire_prod _ _

namespace Hand

variable [ScoreAPI] (F : Hand s D)

lemma tax_append (L M : Layout τ) :
    F.tax (L ++ₗ M) = F.tax L + F.tax M := by
  apply WithBot.coe_injective
  rw [WithBot.coe_add, ← val_tax, ← val_tax, ← val_tax, ← F.prod
    (caged_idCard ..) (caged_idCard ..)]
  exact F.val_iso (caged_idCard ..) ((caged_idCard ..).mul (caged_idCard ..))
    (Eventually.of_forall fun _ => ⟨_, (D.iso_idCard ..).symm⟩)

lemma tax_rename (e : Hom L M) : F.tax L = F.tax M := by
  apply WithBot.coe_injective
  rw [← val_tax, ← val_tax, ← F.rename (caged_idCard ..) e]
  exact F.val_iso ((caged_idCard ..).rename e) (caged_idCard ..)
    (Eventually.of_forall fun _ => ⟨_, Gen.iso_wire (e.relabel D.alpha) 0⟩)

lemma tax_empty : F.tax Layout.empty = 0 := by
  have h := F.tax_rename (Hom.left Layout.empty)
  simpa only [F.tax_append, add_eq_right] using h

end Hand
end OAI.NumberTheory.BSD.RADCOM.Stamp
