module

public import OAI.NumberTheory.BSD.C02.Rot.General

/-! Variants of `OAI.NumberTheory.HeckeWeil.T.Core` lemmas generalized to arbitrary site types. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rot
open HeckeWeil.T

/-! ## Book -/

section Book

open Transcendence Tensor
open ExtendedRiemannHypothesis (View IsBlock soft)
open scoped Classical

variable {E K X Y : Type}
variable [Field K] {d : E → E → ℝ}
variable {C : Tariff K}
variable [Finite X] [Finite Y]

namespace General

variable {p : Book E K} (h : General d C p)

include h

lemma map {F : Type} {d' : F → F → ℝ} {f : F → E}
    (hf : ∀ x y, d (f x) (f y) ≤ d' x y) : General d' C (p.map f) where
  val_eq_bot := h.val_eq_bot
  val_tmul _ _ _ _ := by simp only [Book.map, Layout.map_prod, h.val_tmul]
  val_smul _ := h.val_smul _
  val_mv ha := h.val_mv (ha.map f)
  move _ _ _ _ := by
    simp only [Book.map, Layout.map_prod, Layout.map_atom]
    exact (h.move ..).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_right (hf ..) (log_natCard_nonneg _))))

lemma val_zero (L : Layout E X) : p.val L 0 = ⊥ := h.val_eq_bot.mpr rfl

lemma val_ne (L : Layout E X) {T} (hT : T ≠ 0) : p.val L T ≠ ⊥ :=
  mt h.val_eq_bot.mp hT

lemma coe_real (L : Layout E X) {T} (hT : T ≠ 0) : ↑(p.real L T) = p.val L T := by
  rw [Book.real]
  cases e : p.val L T with
  | bot => exact (h.val_ne L hT e).elim
  | coe _ => rfl

lemma real_zero (L : Layout E X) : p.real L 0 = 0 := by rw [Book.real, h.val_zero]; rfl

lemma mono_mv {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K}
    (hA : IsLocal L M A) (ha : C.feeOp A ≤ 0) (T) :
    p.val M (mv A T) ≤ p.val L T :=
  (h.val_mv hA T).trans (add_le_of_nonpos_right ha)

end General

end Book

/-! ## View -/

section View

open Transcendence Tensor
open ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K X Y Z : Type} {d : E → E → ℝ} [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X] [Finite Y] [Finite Z]

namespace General

variable (h : General d C p)
include h

private lemma match_le {L : Layout E X} {M : Layout E Y} {f : Z → X} {g : Z → Y}
    {T : Z → K} (r : ∀ i, T i ≠ 0 → ∀ j, T j ≠ 0 → ∀ a,
      L.rel a (f i) (f j) ↔ M.rel a (g i) (g j)) :
    p.val M (View.push g T) ≤ p.val L (View.push f T) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Z
  obtain ⟨A, hA, ha, e⟩ := match_local f g (Function.support T) r C
  have hm : View.push g T = mv A (View.push f T) := by
    ext y
    rw [View.push_apply, mv_apply, Finset.sum_congr rfl (fun x _ => mul_comm (A y x) _),
      View.sum_push_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h0 : T z = 0
    · simp [h0]
    · simp [e z h0]
  rw [hm]
  exact h.mono_mv hA ha _

lemma val_match {L : Layout E X} {M : Layout E Y} {f : Z → X} {g : Z → Y}
    {T : Z → K} (r : ∀ i, T i ≠ 0 → ∀ j, T j ≠ 0 → ∀ a,
      L.rel a (f i) (f j) ↔ M.rel a (g i) (g j)) :
    p.val L (View.push f T) = p.val M (View.push g T) :=
  le_antisymm (h.match_le fun i hi j hj a => (r i hi j hj a).symm) (h.match_le r)

lemma vval_encode (f : X → Y) {V : View E X} {M : Layout E Y}
    (r : ∀ a x y, V.rel a x y ↔ M.rel a (f x) (f y)) (T) :
    p.vval V T = p.val M (View.push f T) :=
  h.val_match fun _ _ _ _ _ => (V.rel_layout_encode ..).trans (r ..)

lemma vval_view (L : Layout E X) (T) : p.vval L.view T = p.val L T := by
  rw [h.vval_encode (M := L) id (fun _ _ _ => Iff.rfl), View.push_id]

lemma vval_push {V : View E X} {W : View E Y} {f : X → Y} {T : X → K}
    (r : ∀ x, T x ≠ 0 → ∀ y, T y ≠ 0 → ∀ a, V.rel a x y ↔ W.rel a (f x) (f y)) :
    p.vval V T = p.vval W (View.push f T) := by
  unfold Book.vval View.expand
  rw [View.push_push]
  exact h.val_match fun x hx y hy a => by
    simp only [Function.comp_apply, View.rel_layout_encode, r x hx y hy]

lemma vval_comap (W : View E Y) (f : X → Y) (T) :
    p.vval (W.comap f) T = p.vval W (View.push f T) :=
  h.vval_push fun _ _ _ _ _ => Iff.rfl

lemma vval_congr {V W : View E X} {T : X → K}
    (r : ∀ x, T x ≠ 0 → ∀ y, T y ≠ 0 → ∀ a, V.rel a x y ↔ W.rel a x y) :
    p.vval V T = p.vval W T := by
  rw [h.vval_push (W := W) (f := id) r, View.push_id]

lemma vval_embed {V : View E X} {W : View E Y} {T : X → K} {U : Y → K}
    (f : X → Y) (hf : Function.Injective f)
    (r : ∀ x, T x ≠ 0 → ∀ y, T y ≠ 0 → ∀ a, V.rel a x y ↔ W.rel a (f x) (f y))
    (hm : ∀ x, T x = U (f x)) (hc : ∀ y, U y ≠ 0 → ∃ x, f x = y) :
    p.vval V T = p.vval W U := by
  rw [h.vval_push r]
  congr 1; ext y
  by_cases he : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := he
    rw [View.push_injective _ hf, hm]
  · rw [View.push_of_notMem _ _ he]
    exact (by_contra fun hn => he (hc y (Ne.symm hn)))

lemma vval_iso {V : View E X} {W : View E Y} {T : X → K} {U : Y → K}
    (f : X ≃ Y)
    (r : ∀ a x y, V.rel a x y ↔ W.rel a (f x) (f y))
    (hm : ∀ x, T x = U (f x)) :
    p.vval V T = p.vval W U :=
  h.vval_embed f f.injective (fun _ _ _ _ _ => r ..) hm fun y _ => f.surjective y

lemma val_iso {L : Layout E X} {M : Layout E Y} {T : X → K} {U : Y → K}
    (f : X ≃ Y)
    (r : ∀ a x y, L.rel a x y ↔ M.rel a (f x) (f y))
    (hm : ∀ x, T x = U (f x)) :
    p.val L T = p.val M U := by
  rw [← h.vval_view, ← h.vval_view]
  exact h.vval_iso f r hm

lemma vval_tmul (V : View E X) (W : View E Y) (T U) :
    p.vval (V.prod W) (tmul T U) = p.vval V T + p.vval W U := by
  rw [h.vval_encode (M := V.layout.prod W.layout) (Prod.map V.encode W.encode),
    View.push_tmul, h.val_tmul]
  · rfl
  · simp

lemma vval_smul (V : View E X) (a) (T) :
    p.vval V (a • T) = C.scalar a + p.vval V T := by
  rw [Book.vval, View.expand_smul, h.val_smul]; rfl

lemma vval_zero (V : View E X) : p.vval V 0 = ⊥ := by
  rw [Book.vval, View.expand_zero, h.val_zero]

lemma vval_eq_bot {V : View E X} (hv : V.Separates) {T} : p.vval V T = ⊥ ↔ T = 0 := by
  rw [Book.vval, h.val_eq_bot, hv.expand_eq_zero]

lemma vval_ne {V : View E X} (hv : V.Separates) {T} (hT : T ≠ 0) : p.vval V T ≠ ⊥ :=
  mt (h.vval_eq_bot hv).mp hT

lemma vval_map {F : Type} (f : F → E) (V : View F X) (T) :
    p.vval (V.map f) T = (p.map f).vval V T :=
  h.vval_encode (M := V.layout.map f) V.encode (by simp) T

lemma vval_subsingleton [Unique X] (V : View E X) (T) :
    p.vval V T = C.scalar (T default) := by
  have vs : V.Separates := fun _ _ _ => Subsingleton.elim ..
  have hu : p.vval V 1 = 0 := by
    have hm := h.vval_tmul V V 1 1
    have he : p.vval (V.prod V) (tmul (1 : X → K) 1) = p.vval V 1 := by
      apply h.vval_iso (Equiv.prodUnique _ _)
      · intro a x y; rw [Subsingleton.elim x y]; exact iff_of_true (View.refl ..) (View.refl ..)
      · simp
    rw [he] at hm
    exact (WithBot.add_left_inj (h.vval_ne vs one_ne_zero)).mp (hm.symm.trans (add_zero _).symm)
  have ht : T default • (1 : X → K) = T := by ext x; simp [Unique.eq_default x]
  calc
    _ = p.vval V (T default • 1) := by rw [ht]
    _ = _ := by rw [h.vval_smul, hu, add_zero]

lemma vval_single [DecidableEq X] (V : View E X) (x : X) (a : K) :
    p.vval V (Pi.single x a) = C.scalar a := by
  symm
  rw [← h.vval_subsingleton (⊥ : View E Unit) (fun _ => a)]
  refine h.vval_embed (fun _ => x) (fun _ _ _ => rfl) (by simp) (by simp) ?_
  intro y hy
  simp only [Pi.single_apply] at hy
  split at hy
  · exact ⟨(), by symm; assumption⟩
  · contradiction

lemma val_single [DecidableEq X] (L : Layout E X) (x : X) (a : K) :
    p.val L (Pi.single x a) = C.scalar a := by
  rw [← h.vval_view, h.vval_single]

end General

end View

/-! ## Times -/

section Times

open Transcendence Tensor
open ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K : Type} [Field K] {p : Book E K} {I X : Type}
variable [Finite X]

variable {d : E → E → ℝ} {C : Tariff K}
variable [Fintype I] {A : I → Type} [∀ i, Finite (A i)]

namespace General

variable (h : General d C p)
include h

lemma times : Times p where
  val_iso := h.val_iso
  val_tmul := h.val_tmul
  one _ := by rw [← h.vval_view, h.vval_subsingleton, Pi.one_apply, C.scalar_one]

lemma val_tpi (L : ∀ i, Layout E (A i)) (T) :
    p.val (Layout.pi L) (tpi T) = ∑ i, p.val (L i) (T i) :=
  h.times.val_tpi ..

lemma val_tpow (L : Layout E X) (T) (n : ℕ) :
    p.val (L.pow n) (tpow T n) = n • p.val L T :=
  h.times.val_tpow ..

lemma vval_pi (V : ∀ i, View E (A i)) (T) :
    p.vval (View.pi V) (tpi T) = ∑ i, p.vval (V i) (T i) := by
  rw [h.vval_encode (M := Layout.pi fun i => (V i).layout)
      (fun x i => (V i).encode (x i)) (by simp),
    View.push_tpi (fun i => (V i).encode), h.val_tpi]
  rfl

lemma vval_pow (V : View E X) (T) (n : ℕ) :
    p.vval (V.pow n) (tpow T n) = n • p.vval V T := by
  simp [View.pow, tpow, h.vval_pi]

lemma real_tmul {Y : Type} [Finite Y] (L : Layout E X) (M : Layout E Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    p.real (L.prod M) (tmul T U) = p.real L T + p.real M U := by
  apply WithBot.coe_injective
  rw [WithBot.coe_add, h.coe_real _ (ExtendedRiemannHypothesis.tmul_ne_zero hT hU),
    h.coe_real _ hT, h.coe_real _ hU, h.val_tmul]

lemma real_tpi (L : ∀ i, Layout E (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    p.real (Layout.pi L) (tpi T) = ∑ i, p.real (L i) (T i) := by
  apply WithBot.coe_injective
  rw [WithBot.coe_sum, h.coe_real _ (ExtendedRiemannHypothesis.tpi_ne_zero hT), h.val_tpi]
  exact Finset.sum_congr rfl fun i _ => (h.coe_real _ (hT i)).symm

end General

end Times

/-! ## Project -/

section Project

open Transcendence Tensor
open ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K X Y : Type} {d : E → E → ℝ} [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X]

namespace General

variable (h : General d C p)
include h

lemma val_mul {L : Layout E X} {d : X → K} (hd : L.Pure d)
    {c} (he : ∀ x, C.scalar (d x) ≤ c) (T : X → K) :
    p.val L (fun x => d x * T x) ≤ p.val L T + c := by
  rw [← mv_diagonal]
  exact (h.val_mv (.diagonal hd) T).trans (add_le_add le_rfl (C.feeOp_diagonal he))

lemma project {L : Layout E X} {B : Set X} (hb : Box L.view B) (T) :
    p.val L (B.indicator T) ≤ p.val L T := by
  rw [show B.indicator T = fun x => B.indicator (fun _ => (1 : K)) x * T x by
    ext; simp [Set.indicator]]
  apply (h.val_mul (box_pure hb) (c := 0) _ T).trans (add_zero _).le
  intro x; simp only [Set.indicator]; split <;> simp

lemma vproject {V : View E X} {B : Set X} (hb : Box V B) (T) :
    p.vval V (B.indicator T) ≤ p.vval V T := by
  obtain ⟨D, hd, rfl⟩ := hb.extend (W := V.layout.view) (f := V.encode)
    (fun _ _ _ e => (V.rel_layout_encode ..).mp e)
  unfold Book.vval View.expand
  rw [push_indicator]
  exact h.project hd _

lemma ventry {V : View E X} (hv : V.Separates) (T : X → K) (x) :
    C.scalar (T x) ≤ p.vval V T := by
  have eq : ({x} : Set X).indicator T = Pi.single x (T x) := by
    ext y
    by_cases e : y = x <;> simp [e]
  simpa only [eq, h.vval_single] using h.vproject (box_singleton hv x) T

lemma entry (L : Layout E X) (T : X → K) (x) : C.scalar (T x) ≤ p.val L T := by
  rw [← h.vval_view]
  exact h.ventry L.separates_view ..

lemma pure_upper {L : Layout E X} {T : X → K} (hT : L.Pure T) :
    p.val L T ≤ C.mass T := by
  let M := Layout.subsingle E Unit
  let A : Matrix X Unit K := Matrix.of fun x _ => T x
  have ha : IsLocal M L A := hT.pull (L.local_fst M)
  have e : mv A 1 = T := by ext; simp [mv_apply, A]
  have g := h.val_mv ha 1
  rw [e, h.times.one, zero_add] at g
  exact g.trans ((C.feeOp_bound _).trans (C.mass_equiv (Equiv.prodUnique X Unit) T).le)

lemma atom_upper (a : E) (T : X → K) : p.val (Layout.atom a X) T ≤ C.mass T :=
  h.pure_upper (Layout.at_atom a T).pure

lemma atom [C.Full] (a : E) (T : X → K) : p.val (Layout.atom a X) T = C.mass T := by
  apply le_antisymm (h.atom_upper ..)
  by_cases ht : T = 0
  · simp [ht]
  obtain ⟨U, hu, he⟩ := C.exists_norming ht
  let A : Matrix Unit X K := Matrix.of fun _ x => U x
  have hf : C.feeOp A ≤ C.mass U :=
    C.feeOp_rows (fun _ _ _ _ _ => rfl) fun _ => le_rfl
  apply (WithBot.add_le_add_iff_left (show C.mass U ≠ ⊥ by simpa)).mp
  rw [he, add_comm]
  exact (h.entry (Layout.atom a Unit) (mv A T) ()).trans
    ((h.val_mv (.atom ..) T).trans (add_le_add le_rfl hf))

lemma vatom [C.Full] (a : E) (T : X → K) : p.vval (View.atom a X) T = C.mass T := by
  rw [← Layout.view_atom, h.vval_view, h.atom]

end General

end Project

/-! ## Move -/

section Move

open Transcendence Tensor
open ExtendedRiemannHypothesis (View)
open scoped Classical Kronecker

variable {E K X Y Z : Type} {d : E → E → ℝ} [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X] [Finite Y]

namespace General

variable (h : General d C p)
include h

lemma change_copy (a b : E) (f : X → Y) :
    Change p (View.copy a f) (View.copy b f) (d a b * Real.log (Nat.card Y)) := by
  intro B T
  have e d : p.vval (View.copy d f ⊔ B) T = p.val ((Layout.atom d Y).prod B.layout)
      (View.push (fun x => (f x, B.encode x)) T) :=
    h.vval_encode _ (by simp) T
  rw [e, e]; exact h.move ..

lemma drop_copy (a : E) (f : X → Y) :
    Change p (View.copy a f) ⊥ (C.c * Real.log (Nat.card Y)) := by
  intro B T
  rw [bot_sup_eq]
  let A : Matrix Unit Y K := Matrix.of fun _ _ => 1
  let A' := A ⊗ₖ (1 : Matrix B.Space B.Space K)
  have ha : IsLocal ((Layout.atom a Y).prod B.layout)
      ((Layout.atom a Unit).prod B.layout) A' :=
    (IsLocal.atom a A).kron (.one _)
  have hc : C.feeOp A' ≤ ↑(C.c * Real.log (Nat.card Y)) :=
    (C.feeOp_kron_one A).trans (C.feeOp_rows (fun _ _ _ _ _ => rfl) fun _ => C.mass_one_bound)
  rw [h.vval_encode (V := B) (M := (Layout.atom a Unit).prod B.layout)
      (fun x => ((), B.encode x)) (by simp),
    h.vval_encode (M := (Layout.atom a Y).prod B.layout) (fun x => (f x, B.encode x))
      (by simp),
    ← mv_push (fun x => (f x, B.encode x)) _ A']
  · exact (h.val_mv ha _).trans (add_le_add le_rfl hc)
  · rintro x ⟨⟨⟩, z⟩; simp [A', A, Matrix.one_apply, eq_comm]

lemma drop_copies (s : Finset E) (f : X → Y) :
    Change p (View.copies s f) ⊥ (s.card * C.c * Real.log (Nat.card Y)) := by
  rw [View.copies_eq_sup, mul_assoc]
  simpa using Change.finset_sup s _ _ _ (fun a _ => h.drop_copy a f)

end General

variable {S : Type}

/-- Distance-times-log-alphabet movement charge. -/
def freightD (d : E → E → ℝ) (V : View S X) (f g : S → E) : ℝ :=
  ∑ a ∈ V.finite_supp.toFinset, d (f a) (g a) * logLeg V a

namespace General

variable (h : General d C p)
include h

lemma change_map (V : View S X) (f g : S → E) :
    Change p (V.map f) (V.map g) (freightD d V f g) := by
  rw [map_signals V f, map_signals V g]
  unfold freightD logLeg
  exact Change.finset_sup _ _ _ _ (fun a _ => h.change_copy _ _ _)

lemma vmove (V : View S X) (f g : S → E) (T) :
    p.vval (V.map g) T ≤ p.vval (V.map f) T + ↑(freightD d V f g) :=
  (h.change_map V f g).bound _

lemma map_move (L : Layout S X) (f g : S → E) (T) :
    p.val (L.map g) T ≤ p.val (L.map f) T + ↑(freightD d L.view f g) := by
  rw [← h.vval_view, ← h.vval_view]; exact h.vmove L.view f g T

lemma upper (o : E) (L : Layout E X) (T) :
    p.val L T ≤ C.mass T + ↑(freightD d L.view (fun _ => o) id) := by
  have hm := h.map_move L (fun _ => o) id T
  have e : L.map (fun _ => o) = Layout.atom o X := by
    ext a x y
    exact ⟨fun r e => L.separate (fun _ => r _ e.symm), fun r _ e =>
      (r e.symm).symm ▸ L.refl ..⟩
  rw [Layout.map_id, e] at hm
  exact hm.trans (add_le_add (h.atom_upper ..) le_rfl)

lemma ultra_drop (hc : ¬ C.arch) (V : View E X) : Change p V ⊥ 0 := by
  rw [← V.map_id, map_signals]
  have hd (a : E) := h.drop_copy (id a) (Quotient.mk (V.setoid a))
  simpa [C.c_nonarch hc] using Change.finset_sup V.finite_supp.toFinset _ _ _ (fun a _ => hd a)

lemma vmono (hc : ¬ C.arch) {V W : View E X} (hv : V ≤ W) (T) :
    p.vval V T ≤ p.vval W T := by
  simpa [sup_eq_left.mpr hv] using h.ultra_drop hc W V T

end General

end Move

end OAI.NumberTheory.BSD.C02.Rot
