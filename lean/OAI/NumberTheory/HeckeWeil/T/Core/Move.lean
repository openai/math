module
public import OAI.NumberTheory.HeckeWeil.T.Core.Project

/-!
# Changes of information including movement

Costs robust to arbitrary additional information add when merging
signals. Apply to movement, erasure and (in nonarch case) monotonicity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical Kronecker

variable {E K X Y Z : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X] [Finite Y]

/-- Cost for changing information, allowing arbitrary other information. -/
def Change (p : Book E K) (V W : View E X) (c : ℝ) : Prop :=
  ∀ (B : View E X) (T : X → K),
    p.vval (W ⊔ B) T ≤ p.vval (V ⊔ B) T + ↑c

namespace Change

variable {V W V' W' : View E X} {c c' : ℝ}
omit [NormedAddCommGroup E]

lemma bound (h : Change p V W c) (T) : p.vval W T ≤ p.vval V T + ↑c := by simpa using h ⊥ T

lemma refl (p : Book E K) (V : View E X) : Change p V V 0 := fun _ _ => by simp

lemma sup (h : Change p V W c) (h' : Change p V' W' c') :
    Change p (V ⊔ V') (W ⊔ W') (c + c') := by
  intro B T
  rw [WithBot.coe_add, ← add_assoc, sup_assoc V]
  refine le_trans ?_ (add_le_add (h _ T) le_rfl)
  rw [sup_assoc W, sup_left_comm W W', sup_left_comm W V']
  exact h' ..

lemma finset_sup {I : Type} (s : Finset I) (v w : I → View E X) (r : I → ℝ)
    (h : ∀ i ∈ s, Change p (v i) (w i) (r i)) :
    Change p (s.sup v) (s.sup w) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using refl p ⊥
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hi]
    exact (h i (by simp)).sup (ih (fun j hj => h j (by simp [hj])))

end Change

lemma mv_push [DecidableEq Z] (f : X → Y) (g : X → Z) (A : Matrix Z Y K) (T : X → K)
    (h : ∀ x z, A z (f x) = if g x = z then 1 else 0) :
    mv A (View.push f T) = View.push g T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  ext z
  rw [mv_apply, Finset.sum_congr rfl (fun y _ => mul_comm (A z y) _), View.sum_push_mul,
    View.push_apply]
  simp [h]

lemma Tariff.mass_one_bound (C : Tariff K) :
    C.mass (1 : X → K) ≤ ↑(C.c * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  cases isEmpty_or_nonempty X with
  | inl => simp [mass_eq]
  | inr => simp [mass_eq, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card]

namespace Rules

variable (h : Rules C p)
include h

lemma change_copy (a b : E) (f : X → Y) :
    Change p (View.copy a f) (View.copy b f) (dist a b * Real.log (Nat.card Y)) := by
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

end Rules

variable {S : Type}

/-- Log leg alphabet size at one site. -/
def logLeg (V : View S X) (a : S) : ℝ :=
  Real.log (Nat.card (Quotient (V.setoid a)))

/-- Distance-times-log-alphabet movement charge. -/
def freight (V : View S X) (f g : S → E) : ℝ :=
  ∑ a ∈ V.finite_supp.toFinset, dist (f a) (g a) * logLeg V a

omit [Finite X] in
lemma freight_continuous (V : View S X) :
    Continuous (fun fg : (S → E) × (S → E) => freight V fg.1 fg.2) := by
  unfold freight; fun_prop

omit [Finite X] in
lemma freight_comm (V : View S X) (f g : S → E) : freight V f g = freight V g f := by
  unfold freight; exact Finset.sum_congr rfl fun _ _ => by rw [dist_comm]

omit [Finite X] in
lemma freight_self (V : View S X) (f : S → E) : freight V f f = 0 := by simp [freight]

omit [NormedAddCommGroup E] [Finite X] in
lemma map_signals (V : View S X) (f : S → E) :
    V.map f = V.finite_supp.toFinset.sup (fun a => View.copy (f a) (Quotient.mk (V.setoid a))) := by
  ext b x y
  rw [View.rel_map, View.rel_finset_sup]
  exact ⟨fun h a _ e => Quotient.sound (h a e.symm), fun h a e => by
    by_cases ha : a ∈ V.supp
    · exact Quotient.exact (h a (V.finite_supp.mem_toFinset.mpr ha) e.symm)
    · exact V.rel_of_notMem ha ..⟩

namespace Rules

variable (h : Rules C p)
include h

lemma change_map (V : View S X) (f g : S → E) :
    Change p (V.map f) (V.map g) (freight V f g) := by
  rw [map_signals V f, map_signals V g]
  unfold freight logLeg
  exact Change.finset_sup _ _ _ _ (fun a _ => h.change_copy _ _ _)

lemma vmove (V : View S X) (f g : S → E) (T) :
    p.vval (V.map g) T ≤ p.vval (V.map f) T + ↑(freight V f g) :=
  (h.change_map V f g).bound _

lemma map_move (L : Layout S X) (f g : S → E) (T) :
    p.val (L.map g) T ≤ p.val (L.map f) T + ↑(freight L.view f g) := by
  rw [← h.vval_view, ← h.vval_view]; exact h.vmove L.view f g T

lemma upper (L : Layout E X) (T) :
    p.val L T ≤ C.mass T + ↑(freight L.view (fun _ => 0) id) := by
  have hm := h.map_move L (fun _ => 0) id T
  have e : L.map (fun _ => 0) = Layout.atom (0 : E) X := by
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

end Rules

end OAI.NumberTheory.HeckeWeil.T
