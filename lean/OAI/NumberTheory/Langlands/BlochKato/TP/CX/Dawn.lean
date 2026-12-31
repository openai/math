module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Duplex

/-!
# Rectangles with one negative width
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale Studio.Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
variable {I : Batch} {E : Point}


variable {p : Panel K} {d : HD I K} {y x : ℕ} {a b : HP I K}
variable {X P : Hull E I K}

local notation "W" => Bed.w (p.bed I)

/-- Rectangular stage, with y read negatively. -/
structure Dawn (p : Panel K) (d : HD I K) (y : ℕ) : Prop where
  rect : d.2 = 0
  high : ∀ i, y ≠ i → 0 ≤ (p.bed I).w d i
  cold : 0 ≤ -(p.bed I).w d y
  low : ∀ i, Enough ((p.bed I).w d i)
  enough : Enough (-(p.bed I).w d y)

namespace Dawn
variable (h : Dawn p d y)
include h

local notation "m" => -(W d y)


theorem mirror (ok : (p.bed I).OK) :
    ∃ e : HD I K, Zenith p e ∧
    W e y = m ∧ (∀ i, y ≠ i → W e i = W d i) ∧
    ∀ X : Hull E I K, p.Use X.F →
      Nonempty ((X.dot ∅ e 0) ≃ₗ[E.R] X.dot ∅ d 1) := by
  obtain ⟨b,hb,_,bw⟩ := ok.fresh 0 _ le_rfl h.cold
  obtain ⟨a,ha,q,aw⟩ := ok.fresh b _ hb h.cold
  change HP.width _ = m at aw bw
  let f := d + mark y a
  let e := f + mark y b
  have fw : W f y = 0 := by simp [f,Bed.w_add,aw]
  have ew : W e y = m := by simp [e,Bed.w_add,bw,fw]
  have other (i) (hi : y ≠ i) : W e i = W d i := by simp [e,f,Bed.w_add,hi]
  have ze : Zenith p e := by
    refine ⟨by simp [e,f,h.rect],fun i => ?_⟩
    by_cases hi : y = i
    · subst i; rw [ew]; exact h.cold
    rw [other i hi]; exact h.high i hi
  refine ⟨e, ze, ew, other, ?_⟩
  intro X u
  have zf : Zenith p f := by
    refine ⟨by simp [f,h.rect],fun i => ?_⟩
    by_cases hi : y = i
    · subst i; exact fw.ge
    simpa [f,Bed.w_add,hi] using h.high i hi
  have v := zf.gone u fw
  have row : X.F.Row ∅ {mark y a} d f := by
    simpa [f] using (X.F.monic_empty (mark_nonneg.mpr ha : 0 ≤ mark y a)).pierce.add d
  have fe : f ≤ e := le_add_of_nonneg_right (mark_nonneg.mpr hb)
  have move := (u.loom.covered y q).symm.waive.high fe le_rfl 0
  exact ⟨((X.spin.dots_res _ _ _).equiv (ze.single u ha (ew.trans aw.symm) 0)).trans
    (((X.spin.dots_up _ _ _).equiv move).symm.trans
      ((X.spin.dots_delta _ _ _ _ _ _).equiv
        ⟨row.delta_inj rfl (v _), row.delta_surj rfl (v _)⟩))⟩

theorem tie (bp : p.OK)
    (hp : p.Use P.F) (hx : p.Use X.F)
    (sp : Sticker p.P p.b P) (sx : Sticker p.P p.b X)
    (low : ∀ i, W d i ≪ₙ 1) (cool : m ≪ₙ 1) :
    Tie E (P.dot ∅ d 1) (X.dot ∅ d 1) := by
  obtain ⟨e,z,w,o,f⟩ := h.mirror (E := E) hx.loom.ok
  apply Tie.congr _ (f _ hp).some (f _ hx).some
  refine sp.tie sx bp z.rect z.high fun i => limited_probe (z.high _) ?_
  by_cases hi : y = i
  · subst i; rwa [w]
  rw [o i hi]; exact low i

theorem gone (bp : p.OK) (hx : p.Use X.F) (sx : Sticker p.P p.b X)
    (sl : m = slack ∨ ∃ i, y ≠ i ∧ W d i = slack) :
    X.dot ∅ d 1 = ⊥ := by
  obtain ⟨e,z,w,o,f⟩ := h.mirror (E := E) hx.loom.ok
  have : ∃ i, W e i = slack := by
    rcases sl with hz|⟨i,hi,hz⟩
    · exact ⟨_,w.trans hz⟩
    exact ⟨_,(o i hi).trans hz⟩
  obtain ⟨i,hi⟩ := this
  have lo (j) : Enough (W e j) := by
    by_cases hj : y = j
    · subst j; rw [w]; exact h.enough
    rw [o j hj]; exact h.low j
  have : Subsingleton (X.dot ∅ e 0) := by
    rw [sx.empty_slack bp z.rect z.high lo hi]; infer_instance
  have : Subsingleton (X.dot ∅ d 1) := (f _ hx).some.symm.injective.subsingleton
  exact bot_unique fun v hv => congrArg Subtype.val (Subsingleton.elim (⟨v,hv⟩ : X.dot ∅ d 1) 0)

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

theorem sub (ne : y ≠ x) (ha : 0 ≤ HP.width a) (le : HP.width a ≤ W d x) :
    Dawn p (d-mark x a) y := by
  constructor
  · simp [h.rect]
  · intro i hi
    by_cases xi : x = i
    · subst i; simpa [Bed.w_sub] using sub_nonneg.mpr le
    simpa [Bed.w_sub,xi] using h.high i hi
  · simpa [Bed.w_sub,ne.symm] using h.cold
  · intro i
    apply (h.low i).mono _ le_rfl
    by_cases xi : x = i <;> simp [Bed.w_sub,xi,ha]
  · simpa [Bed.w_sub,ne.symm] using h.enough

theorem add (ha : 0 ≤ HP.width a) (le : HP.width a ≤ m) :
    Dawn p (d+mark y a) y := by
  have neg : W (d+mark y a) y ≤ 0 := by simpa [Bed.w_add] using add_le_add_right le (W d y)
  constructor
  · simp [h.rect]
  · intro i hi; simpa [Bed.w_add,hi] using h.high i hi
  · exact neg_nonneg.mpr neg
  · intro i
    by_cases hi : y = i
    · subst i
      exact one_enough.mono (neg.trans zero_le_one) le_rfl
    simpa [Bed.w_add,hi] using h.low i
  · apply h.enough.mono _ le_rfl
    simp [Bed.w_add,ha]
end

variable (bp : p.OK) (hx : p.Use X.F) (sx : Sticker p.P p.b X)
  (ha : 0 ≤ a)
include bp hx sx ha

theorem mono (ne : y ≠ x) (w : HP.width a = W d x - slack) :
    Set.InjOn ((X.F.cut ∅ (mark x a) d).H 1) (X.dot ∅ d 1) := by
  have nn : 0 ≤ HP.width a := by simpa using HP.width_mono ha
  have g := (h.sub ne nn (w.trans_le (sub_le_self _ slack_nonneg))).gone bp hx sx
    (.inr ⟨x,ne,by simp [Bed.w_sub,w]⟩)
  intro v hv z hz he
  have row := (X.F.monic_empty (mark_nonneg.mpr ha : 0 ≤ mark x a)).pierce.sub_row d
  obtain ⟨t,ht,e⟩ := (X.spin.dots_up ∅ row.le 1).lift (sub_mem hv hz)
    ((row.short.exact_H 1 _).mp (by rw [map_sub]; exact sub_eq_zero.mpr he))
  have : t = 0 := show t ∈ (⊥ : Submodule E.R _) from g ▸ ht
  rw [this,map_zero] at e
  exact sub_eq_zero.mp e.symm

theorem lift (w : HP.width a = m - slack) :
    X.dot ∅ d 1 ≤ LinearMap.range
      (X.F.delta ∅ (insert (mark y a) ∅) d (d+mark y a) 0 1) := by
  have nn : 0 ≤ HP.width a := by simpa using HP.width_mono ha
  have g := (h.add nn (w.trans_le (sub_le_self _ slack_nonneg))).gone bp hx sx
    (.inl (by simp [Bed.w_add,w]))
  have row := (X.F.monic_empty (mark_nonneg.mpr ha : 0 ≤ mark y a)).pierce.add d
  intro v hv
  have hz : _ ∈ X.dot ∅ (d+mark y a) 1 := (X.spin.dots_up ∅ row.le 1).maps hv
  rw [g, Submodule.mem_bot] at hz
  obtain ⟨z,ez⟩ := (row.exact_delta_up (show (0:ℤ)+1=1 from rfl) v).mp hz
  exact ⟨z,ez⟩

end Dawn
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
