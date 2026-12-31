module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Deck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Layout.CompleteLayout
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# A local pair spot

Freeze all but two arithmetic axes, vary a pair of charges on these.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

open Pack Pad Spec

variable {P R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
variable [CommRing R] {n : ℕ}

namespace Pack

variable (e : Bool ↪ Fin n) (b : Flat n)

def spot (p : Bool → P) : Local P n :=
  (Function.extend e p (box b).1, (box (P:=P) b).2)

variable (p q : Bool → P)

@[simp] lemma spot_axis (i) : (spot e b p).1 (e i) = p i :=
  e.injective.extend_apply ..

lemma spot_other {i} (h : i ∉ Set.range e) :
    (spot e b p).1 i = Poles.box (b (.inl i)) :=
  Function.extend_apply' _ _ _ h

lemma spot_marker (k) : (spot e b p).2 k = b (.inr k) := rfl

lemma spot_inf : spot e b (p ⊓ q) = spot e b p ⊓ spot e b q := by
  apply Prod.ext
  · funext i
    by_cases h : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := h
      simp
    · simp [spot_other _ _ _ h]
  · exact (inf_idem _).symm

lemma spot_mono : Monotone (spot (P:=P) e b) := fun _ _ h =>
  inf_eq_left.mp (by rw [←spot_inf, inf_eq_left.mpr h])

lemma spot_add : spot e b (p+q) = spot e 0 p + spot e b q := by
  apply Prod.ext
  · funext i
    by_cases h : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := h
      simp
    · simp [spot_other _ _ _ h]
  · simp [spot]

lemma spot_box (p : Box) :
    ∃ c, spot e b (embed (P:=P) p) = box c := by
  refine ⟨Sum.elim (Function.extend e p (fun i => b (.inl i))) (fun k => b (.inr k)),
    Prod.ext (funext fun i => ?_) rfl⟩
  by_cases h : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := h
    simp [box, embed]
  · rw [spot_other _ _ _ h]
    simp [box, Function.extend_apply' _ _ _ h]

lemma spot_vol : ∃ f : ℝ, 0 ≤ f ∧ ∀ x : Bool → P,
    (Frame.plain _).vol (strip (spot e b x)) = Poles.vol x * f := by
  let t : Bool ↪ Axes n := e.trans (Function.Embedding.inl)
  refine ⟨∏ i ∈ (Finset.univ.map t)ᶜ, max ((b i).1+(b i).2) 0,
    Finset.prod_nonneg (fun i _ => le_max_right ..), ?_⟩
  intro x
  rw [Frame.vol, ←Finset.prod_mul_prod_compl (Finset.univ.map t),
    Finset.prod_map, Poles.vol_eq_prod]
  congr 1
  · simp [strip, t]
  apply Finset.prod_congr rfl
  rintro (i|k) hi
  · have hn : i ∉ Set.range e := by
      rintro ⟨j, rfl⟩
      exact (Finset.mem_compl.mp hi) (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    simp [strip, spot_other _ _ _ hn]
  · rfl

lemma slot_eq (x : P) :
    slot (e false) x b = spot e b (fun
      | false => x
      | true => Poles.box (b (.inl (e true)))) := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases h : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := h
    cases j <;> simp [slot, box]
  · rw [spot_other _ _ _ h]
    have hi : i ≠ e false := fun e => h ⟨_, e.symm⟩
    simp [slot, hi, box]

lemma slotInf {W : Local P n → AddSubgroup R} (hn : 2 ≤ n)
    (h : ∀ e b (p q : Bool → P), Layout.Unary false p → Layout.Unary false q →
      W (spot e b (p ⊓ q)) = W (spot e b p) ⊓ W (spot e b q)) :
    SlotInf W := by
  intro i b x y
  obtain ⟨e, rfl⟩ : ∃ e : Bool ↪ Fin n, i = e false := by
    let : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨⟨fun b => bif b then j else i, by rintro (_|_) (_|_) <;> simp [hj, hj.symm]⟩, rfl⟩
  let t (z : P) : Bool → P
    | false => z
    | true => Poles.box (b (.inl (e true)))
  have hu z : Layout.Unary false (t z) := ⟨_, rfl⟩
  rw [slot_eq, slot_eq, slot_eq, ←h _ _ _ _ (hu x) (hu y)]
  exact congrArg (fun z => W (spot e b z)) (show t (x ⊓ y) = t x ⊓ t y from
    funext fun | false => rfl | true => (inf_idem _).symm)

end Pack

variable [IsOrderedAddMonoid P]

/-- Pair-plate conditions *prior* to upgrading intersections. -/
structure Half (E : Point) [Module E.R R]
    (W : (Bool → P) → AddSubgroup R) (f : ℝ) : Prop where
  nonneg : 0 ≤ f
  mono : Monotone W
  meet (p q : Box) : W (embed p ⊓ embed q) = W (embed p) ⊓ W (embed q)
  compact (p) : E.Compact (W p : Set R)
  size (p) : E.h (W p : Set R) {0} = ENNReal.ofReal (Poles.vol p * f)

variable {A : Type} {fee : A → Flat n} {eqs : Set (Word A)}
variable {O : Output (Frame.plain (Axes n)) fee eqs False} {T : Local P n → O.X}

private theorem band_nonneg {I : Band} (hi : I.Pos) (d) : 0 ≤ bandMass I d :=
  div_nonneg (sub_nonneg.mpr (inv_anti₀ (pow_pos hi _) (by
    gcongr; exact I.lo_nonneg; exact I.lo_le_hi))) (Nat.cast_nonneg _)

lemma Projective.half (h : Projective O.M.B T)
    (he : ∀ p, O.E.Equivar (T p * ·))
    {I : Band} (hi : I.Pos) (e : Bool ↪ Fin n) (b : Flat n) :
    ∃ f, Half O.E (fun p => line O.M.B T I (spot e b p)) f := by
  obtain ⟨f, hf, hv⟩ := spot_vol (P:=P) e b
  refine ⟨f * bandMass I (Fintype.card (Axes n)), mul_nonneg hf (band_nonneg hi _),
    (h.line_mono I).comp (spot_mono e b), ?_, ?_, ?_⟩
  · intro p q
    obtain ⟨x, hx⟩ := spot_box (P:=P) e b p
    obtain ⟨y, hy⟩ := spot_box (P:=P) e b q
    rw [spot_inf, hx, hy, ←box_inf, h.line_plain, h.line_plain, h.line_plain, O.M.B.wire_inf]
  · intro p
    apply h.line_compact he
    have heq : O.E.Equivar (O.M.B.slice I) := by
      intro m x
      rw [O.M.B.slice_apply, O.cut_equivar, O.cut_equivar, ←smul_sub, O.M.B.slice_apply]
    exact O.stone.inter (O.stone.equalizer O.stone heq (.id _ _)) (O.compact _)
  · intro p
    rw [h.line_size he, ←mul_assoc, ←hv]
    exact O.price_plain I hi _

omit [IsOrderedAddMonoid P] in
lemma Projective.pays (h : Projective O.M.B T) (I : Band) (e : Bool ↪ Fin n)
    (b : Flat n) {x : O.X} (hst : O.M.B.Static x)
    {p} (hx : x ∈ deck O.M.B T (spot e 0 p)) (q y)
    (hy : y ∈ line O.M.B T I (spot e b q)) :
    x * y ∈ line O.M.B T I (spot e b (p+q)) := by
  rw [spot_add]
  exact ⟨hst.mul_mem_part hy.1, h.mul hx hy.2⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
