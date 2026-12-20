module

public import OAI.NumberTheory.BSD.C02.Mark.Cost
public import OAI.NumberTheory.BSD.C02.Shear.FmtPrice

/-!
# Ordinary prices with spectators

Joint convexity and movement for a scored format that occupies part of
the tensor; direct sums.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.HeckeWeil.T (Price Tariff width)

namespace OAI.NumberTheory.BSD.C02.Format

variable {S T E K : Type}

/-- Product on disjoint site sets. -/
@[implicit_reducible] def aside (F : Format S) (G : Format T) : Format (S ⊕ T) :=
  F.map Sum.inl * G.map Sum.inr

@[simp]
theorem rel_aside_left (F : Format S) (G : Format T) (s : S) (x y : F × G) :
    (aside F G).rel (Sum.inl s) x y ↔ F.rel s x.1 y.1 := by
  simp [aside]

@[simp]
theorem rel_aside_right (F : Format S) (G : Format T) (s : T) (x y : F × G) :
    (aside F G).rel (Sum.inr s) x y ↔ G.rel s x.2 y.2 := by
  simp [aside]

theorem rel_aside_map (F : Format S) (G : Format E) (p : S → E) (e : E)
    (x y : F × G) :
    ((aside F G).map (Sum.elim p id)).rel e x y ↔ (F.map p * G).rel e x y := by
  simp only [rel_map, Sum.forall, rel_aside_left, rel_aside_right,
    Sum.elim_inl, Sum.elim_inr, id_eq, forall_eq, rel_mul]

/-- Movement charge. -/
def stride [PseudoMetricSpace E] (F : Format S) (p q : S → E) : ℝ :=
  ∑ᶠ s, dist (p s) (q s) *
    Real.log (Nat.card (Quotient (F.view.setoid s)))

private theorem aside_card (F : Format S) (G : Format T) (s : S) :
    Nat.card (Quotient ((aside F G).view.setoid (Sum.inl s))) =
      Nat.card (Quotient (F.view.setoid s)) := by
  let z : G := Classical.ofNonempty
  let step := rel_aside_left F G s
  refine Nat.card_congr (Equiv.mk
    (Quotient.map Prod.fst (fun x y => (step x y).mp))
    (Quotient.map (fun x => (x,z)) (fun x y => (step (x,z) (y,z)).mpr))
    ?_ ?_)
  · exact fun x => Quotient.inductionOn x fun x =>
      Quotient.sound ((step (x.1,z) x).mpr (F.view.refl ..))
  · exact fun x => Quotient.inductionOn x fun _ => rfl

private theorem finsum_left (f : S ⊕ T → ℝ) (h : ∀ x, f (Sum.inr x) = 0) :
    ∑ᶠ s, f s = ∑ᶠ s, f (Sum.inl s) := by
  rw [← finsum_mem_range (Sum.inl_injective ..), finsum_mem_def]
  apply finsum_congr
  rintro (s | t)
  · exact (Set.indicator_of_mem (Set.mem_range_self _) f).symm
  · have hn : Sum.inr t ∉ Set.range (@Sum.inl S T) := by simp
    rw [Set.indicator_of_notMem hn, h]

theorem stride_aside [PseudoMetricSpace E] (F : Format S) (G : Format T)
    (p q : S → E) (r : T → E) :
    (aside F G).stride (Sum.elim p r) (Sum.elim q r) = F.stride p q := by
  unfold stride
  rw [finsum_left]
  · simp only [aside_card, Sum.elim_inl]
  · intro x
    rw [Sum.elim_inr, Sum.elim_inr, dist_self, zero_mul]

theorem stride_comm [PseudoMetricSpace E] (F : Format S) (p q : S → E) :
    F.stride p q = F.stride q p :=
  finsum_congr fun _ => by rw [dist_comm]

theorem stride_atom_unit [PseudoMetricSpace E] (A : Slot) (f : A → ℝ) (p q : Unit → E) :
    (atom () A f).stride p q = dist (p ()) (q ()) * Real.log (Fintype.card A) := by
  let r := (atom () A f).view.setoid ()
  have e : Quotient r ≃ A :=
    ⟨Quotient.lift id (fun _ _ h => h rfl), Quotient.mk r,
      fun x => Quotient.inductionOn x (fun _ => rfl), fun _ => rfl⟩
  rw [stride, finsum_unique, Nat.card_congr e, Nat.card_eq_fintype_card]

theorem emb_atom_map (A : Slot) (f : A → ℝ) (u : S) (p : S → E) :
    ((atom u A f).map p).Emb (atom (p u) A f) (Equiv.refl A) := by
  refine ⟨fun s x y => ?_, fun _ => rfl⟩
  rw [rel_atom, rel_map]
  simp only [rel_atom, Equiv.refl_apply]
  exact ⟨fun h _ ha he => h (ha.symm.trans (congrArg p he)), fun h he => h u he.symm rfl⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Field K] {c : Tariff K}
  (P : Price E c) [Price.ScoreRules]

section Movement

variable [c.Full]

theorem cost_move (F : Format S) (p q : S → E) (x : F → K) :
    (F.map p).cost P x ≤ (F.map q).cost P x + ↑(F.stride p q) := by
  rw [stride_comm]
  exact P.score_move F.sep F.valid q p x

theorem cost_aside_map (F : Format S) (G : Format E) (p : S → E) (x : F × G → K) :
    ((aside F G).map (Sum.elim p id)).cost P x = (F.map p * G).cost P x :=
  Match.cost_eq P (Match.of_equiv (Equiv.refl (F × G))
    (fun _ _ _ => (rel_aside_map ..).symm) (fun _ => rfl) (fun _ => rfl))

theorem cost_move_mul (F : Format S) (p q : S → E) (G : Format E) (x : F × G → K) :
    (F.map p * G).cost P x ≤ (F.map q * G).cost P x + ↑(F.stride p q) := by
  simpa only [cost_aside_map, stride_aside] using
    cost_move P (aside F G) (Sum.elim p id) (Sum.elim q id) x

theorem cost_move_atom (s t : E) (A : Slot) (f : A → ℝ) (F : Format E) (x : A × F → K) :
    (atom s A f * F).cost P x ≤ (atom t A f * F).cost P x +
      ↑(dist s t * Real.log (Fintype.card A)) := by
  have e (p : Unit → E) :
      ((atom () A f).map p * F).cost P x = (atom (p ()) A f * F).cost P x :=
    Match.cost_eq P (((emb_atom_map A f () p).prodCongr (emb_refl F)).match_equiv (fun _ => rfl))
  simpa only [e, stride_atom_unit] using
    cost_move_mul P (atom () A f) (fun _ => s) (fun _ => t) F x

theorem cost_comm (F G : Format E) (x : F × G → K) :
    (F * G).cost P x = (G * F).cost P (fun y => x (y.2, y.1)) :=
  Match.cost_eq P ((emb_comm F G).match_equiv (fun _ => rfl))

theorem cost_assoc (F G H : Format E) (x : (F × G) × H → K) :
    (F * G * H).cost P x = (F * (G * H)).cost P (fun y => x ((y.1, y.2.1), y.2.2)) :=
  Match.cost_eq P ((emb_assoc F G H).match_equiv (fun _ => rfl))

theorem cost_unassoc (F G H : Format E) (x : F × G × H → K) :
    (F * (G * H)).cost P x = (F * G * H).cost P (fun y => x (y.1.1, y.1.2, y.2)) :=
  (cost_assoc P F G H (fun y => x (y.1.1, y.1.2, y.2))).symm

theorem cost_move_atom_right (s t : E) (A : Slot) (f : A → ℝ) (F : Format E) (x : F × A → K) :
    (F * atom s A f).cost P x ≤ (F * atom t A f).cost P x +
      ↑(dist s t * Real.log (Fintype.card A)) := by
  rw [cost_comm P F, cost_comm P F]
  exact cost_move_atom ..

theorem cost_toReal (F : Format E) {x : F → K} (hx : x ≠ 0) :
    ↑(P.scoreReal F.view F.score x) = F.cost P x :=
  P.scoreReal_mk F.sep _ hx

end Movement

section Convex

theorem cost_joint (hna : ¬ c.arch) (F : Format S) {w v : F → ℝ}
    (hw : F.view.Score w) (hv : F.view.Score v)
    (s t : S → E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x : F → K) :
    ((F.rescore (a • w + b • v) ((hw.smul a).add (hv.smul b))).map
      (a • s + b • t)).cost P x ≤
    Cost.mixB a b (((F.rescore w hw).map s).cost P x)
      (((F.rescore v hv).map t).cost P x) := by
  have := c.full_of_nonarch hna
  by_cases hx : x = 0
  · refine Eq.trans_le ((cost_bot ..).mpr ?_) bot_le
    exact hx
  rw [← cost_toReal P _ hx, ← cost_toReal P _ hx, ← cost_toReal P _ hx, Cost.mixB_coe]
  exact WithBot.coe_le_coe.mpr (P.score_joint hna F.sep hw hv s t x ha hb hab)

theorem cost_joint_mul (hna : ¬ c.arch) (F : Format S) {w v : F → ℝ}
    (hw : F.view.Score w) (hv : F.view.Score v)
    (s t : S → E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (G : Format E) (x : F × G → K) :
    (((F.rescore (a • w + b • v) ((hw.smul a).add (hv.smul b))).map
      (a • s + b • t)) * G).cost P x ≤
    Cost.mixB a b ((((F.rescore w hw).map s) * G).cost P x)
      ((((F.rescore v hv).map t) * G).cost P x) := by
  have := c.full_of_nonarch hna
  let lift (r : F → ℝ) (y : F × G) := r y.1 + G.score y.2
  have hw' : (aside F G).view.Score (lift w) := (aside (F.rescore w hw) G).valid
  have hv' : (aside F G).view.Score (lift v) := (aside (F.rescore v hv) G).valid
  have hle := cost_joint P hna (aside F G) hw' hv'
    (Sum.elim s id) (Sum.elim t id) ha hb hab x
  have et : a • Sum.elim s id + b • Sum.elim t id =
      Sum.elim (a • s + b • t) (@id E) := by
    funext z
    cases z with
    | inl => rfl
    | inr z =>
      change a • z + b • z = z
      rw [← add_smul, hab, one_smul]
  rw [et] at hle
  rw [← cost_aside_map, ← cost_aside_map, ← cost_aside_map]
  refine Eq.trans_le ?_ hle
  have e : lift (a • w + b • v) = a • lift w + b • lift v := by
    funext y
    simp only [lift, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [add_add_add_comm (a • w y.1) (a • G.score y.2), ← add_smul, hab, one_smul]
  exact congrArg (fun r =>
    P.score ((aside F G).view.map (Sum.elim (a • s + b • t) id)) r x) e

theorem cost_map_mix (hna : ¬ c.arch) (F : Format S)
    (s t : S → E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (G : Format E) (x : F × G → K) :
    (F.map (a • s + b • t) * G).cost P x ≤
    Cost.mixB a b ((F.map s * G).cost P x) ((F.map t * G).cost P x) := by
  refine Eq.trans_le ?_ (cost_joint_mul P hna F F.valid F.valid s t ha hb hab G x)
  have e : F.score = a • F.score + b • F.score := by rw [← add_smul, hab, one_smul]
  exact congrArg (fun r => P.score ((F.map (a • s + b • t) * G).view)
    (fun y => r y.1 + G.score y.2) x) e

end Convex

section Direct

variable {J : Type} [Fintype J]

theorem cost_sum_le_soft (hna : ¬ c.arch) (F : Format E)
    {u : Finset E} (hu : u.Nonempty) (hsupp : F.supp ⊆ ↑u)
    (x : J → F → K) :
    F.cost P (∑ j, x j) ≤ ExtendedRiemannHypothesis.soft (width u) (fun j => F.cost P (x j)) := by
  have := c.full_of_nonarch hna
  simpa only [cost, c.c_nonarch hna, mul_zero, zero_mul, WithBot.coe_zero, add_zero]
    using P.score_sum_le F.sep F.valid hu hsupp x

theorem cost_sum_le [HeckeWeil.T.WidthRules] (hna : ¬ c.arch) (F : Format E)
    {u : Finset E} (hu : u.Nonempty) (hsupp : F.supp ⊆ ↑u)
    (x : J → F → K) {b : WithBot ℝ} (h : ∀ j, F.cost P (x j) ≤ b) :
    F.cost P (∑ j, x j) ≤ b + ↑(width u * Real.log (Fintype.card J)) :=
  (cost_sum_le_soft P hna F hu hsupp x).trans
    (ExtendedRiemannHypothesis.soft_le_add_log_card (HeckeWeil.T.width_nonneg u) h)

theorem cost_add_le [HeckeWeil.T.WidthRules] (hna : ¬ c.arch) (F : Format E)
    {u : Finset E} (hu : u.Nonempty) (hsupp : F.supp ⊆ ↑u)
    (x y : F → K) :
    F.cost P (x + y) ≤ max (F.cost P x) (F.cost P y) + ↑(width u * Real.log 2) := by
  simpa using cost_sum_le P hna F hu hsupp
    (fun b : Bool => if b then x else y) (b := max (F.cost P x) (F.cost P y))
    (by rintro (_|_) <;> simp)

theorem cost_sum_direct (hna : ¬ c.arch) (F : Format E)
    {u : Finset E} (hu : u.Nonempty) (hsupp : F.supp ⊆ ↑u)
    (x : J → F → K)
    (h : ∀ s ∈ u, ∀ i j t v, F.rel s t v → x i t ≠ 0 → x j v ≠ 0 → i = j) :
    F.cost P (∑ j, x j) = ExtendedRiemannHypothesis.soft (width u) (fun j => F.cost P (x j)) := by
  have := c.full_of_nonarch hna
  simpa only [cost, c.c_nonarch hna, add_zero] using P.score_direct F.sep F.valid hu hsupp x h

theorem cost_shared (hna : ¬ c.arch) {u : Finset E} (hu : u.Nonempty)
    (A : Slot) (f : A → ℝ) (x : A → K) :
    (shared u hu A f).cost P x = ExtendedRiemannHypothesis.soft (width u) (fun a => c.scalar (x a) + ↑(f a)) := by
  have := c.full_of_nonarch hna
  have h := P.score_ghz hu f x
  rw [c.c_nonarch hna, add_zero, Subsingleton.elim (Fintype.ofFinite A) A.fin] at h
  exact h

theorem cost_shared_ones (hna : ¬ c.arch) {u : Finset E} (hu : u.Nonempty)
    (A : Slot) :
    (shared u hu A).cost P (fun _ => 1) = ↑(width u * Real.log (Fintype.card A)) := by
  rw [cost_shared P hna]
  simp [ExtendedRiemannHypothesis.soft_const]

end Direct


@[implicit_reducible] def dilateOffset (F : Format E) (z : E) (s : ℝ) : Format E :=
  ((F.rescore (s • F.score) (F.valid.smul s)).map (s • ·)).map (· + z)

omit [Price.ScoreRules] in
theorem emb_map_map {S' : Type} (F : Format S) (p : S → T) (q : T → S') :
    ((F.map p).map q).Emb (F.map (fun x => q (p x))) (Equiv.refl F) := by
  refine ⟨fun s x y => ?_, fun _ => rfl⟩
  simp only [rel_map]
  exact ⟨fun h t e u hu => h u (hu.symm ▸ e), fun h u e => h _ e u rfl⟩

theorem cost_dilate_offset_mix (hna : ¬ c.arch) (F : Format E)
    (z : E) (s t : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (G : Format E) (x : F × G → K) :
    (F.dilateOffset z (a*s + b*t) * G).cost P x ≤
      Cost.mixB a b ((F.dilateOffset z s * G).cost P x)
        ((F.dilateOffset z t * G).cost P x) := by
  have := c.full_of_nonarch hna
  have e (u : ℝ) := Match.cost_eq P
    (((emb_map_map (F.rescore _ (F.valid.smul u)) (u • ·) (· + z)).prodCongr
      (emb_refl G)).match_equiv (t := x) (u := x) (fun _ => rfl))
  unfold dilateOffset
  rw [e, e s, e t]
  refine Eq.trans_le ?_ (cost_joint_mul P hna F (F.valid.smul s) (F.valid.smul t)
    (fun x => s • x + z) (fun x => t • x + z) ha hb hab G x)
  have ep : a • (fun x : E => s • x + z) + b • (fun x : E => t • x + z) =
      fun x => (a*s + b*t) • x + z := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul _ _ z, hab, one_smul,
      smul_smul, smul_smul, add_smul]
  rw [ep]
  refine Match.cost_eq P (Match.of_equiv (Equiv.refl (F × G))
    (fun _ _ _ => Iff.rfl) (fun y => ?_) (fun _ => rfl))
  simp only [score_mul, score_map, score_rescore, smul_smul, add_smul]
  rfl

end OAI.NumberTheory.BSD.C02.Format
