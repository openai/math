module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DiagonalPanel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wire.Marker
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Trim

/-!
# Fixed-width portraits and trimming

A portrait consists of compatible jets on a wire displaying the individual
or joint reference law (according to the number of coordinates).

Trimming enlarges this to a panel by imposing baseline depths, i.e.,
multiples of infinity divisors. It makes sense formally for all signed
widths; but we expect length and display laws only at widths dominated
by the original tuple.

After checking the formal properties (sheet and jet restrictions), we
prove the more substantial part that trimmed wires again have portraits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {ι : Type} {P : ι → Pencil}
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

attribute [local instance 2000] Preorder.smallCategory

namespace Panel

def ShiftsJets (T : Panel P C) : Prop :=
  ∀ {X Y : Rectangle ι} (h : X ≤ Y) (i x t),
    ((T.jet Y i x).level (t + (P i).baseline (Y.2 i - X.2 i) x)).pull (T.W.incl h) =
      (T.jet X i x).level t

lemma ShiftsJets.compat {T : Panel P C} (h : T.ShiftsJets) (a) :
    Wire.JetsCompat (T.jets a) := by
  intro p q e i x t
  rw [wire_incl]
  simpa using h (show (p,a) ≤ (q,a) from ⟨e,le_rfl⟩) i x t

end Panel

namespace Wire
variable {W : Wire C}

structure Portrait (u : Factorial) (A : ι → ℚ) (r : ℝ) (J : W.Jets P) : Prop where
  len : W.HasLengths r
  compat : JetsCompat J
  displays p : W.Displays P p (J p) u A r

variable (J : W.Jets P) (A : ι → ℚ)

/-- Simultaneous baseline meet, from widths A to a. -/
def base (a : ι → ℚ) (p : Pole) : Subobject (W.obj p) :=
  ⨅ i, ⨅ x, (J p i x).level ((P i).baseline (A i - a i) x)

lemma base_le (a p i x) :
    base J A a p ≤ (J p i x).level ((P i).baseline (A i - a i) x) :=
  iInf₂_le ..

lemma base_mono {a b} (h : a ≤ b) (p) : base J A a p ≤ base J A b p :=
  iInf₂_mono fun i x =>
    (J p i x).antitone ((P i).baseline_mono x (sub_le_sub_left (h i) _))

lemma base_inf (a b p) :
    base J A a p ⊓ base J A b p = base J A (a ⊓ b) p := by
  refine le_antisymm (le_iInf₂ fun i x => ?_) (le_inf
    (base_mono J A inf_le_left p) (base_mono J A inf_le_right p))
  rw [Pi.inf_apply]
  rcases le_total (a i) (b i) with h|h
  · rw [inf_eq_left.mpr h]
    exact inf_le_left.trans (base_le J A a p i x)
  · rw [inf_eq_right.mpr h]
    exact inf_le_right.trans (base_le J A b p i x)

namespace JetsCompat

variable {J}

lemma pull_base (k : JetsCompat J) (a) {p q} (h : p ≤ q) :
    (base J A a q).pull (W.incl h) = base J A a p := by
  simp only [base, Subobject.pull_iInf, k ..]

lemma push_base (k : JetsCompat J) (a) {p q} (h : p ≤ q) :
    (base J A a p).push (W.incl h) = W.cut h ⊓ base J A a q := by
  rw [← k.pull_base A a h]
  exact Subobject.push_pull ..

variable {X Y Z : Rectangle ι}

lemma mapsTo_base (k : JetsCompat J) (e : X ≤ Y) :
    Subobject.MapsTo (W.incl e.1) (base J A X.2 X.1) (base J A Y.2 Y.1) := by
  rw [Subobject.mapsTo_iff_le_pull, k.pull_base]
  exact base_mono J A e.2 _

lemma push_base_incl (k : JetsCompat J) (e : X ≤ Y) :
    (imageSubobject (k.mapsTo_base A e).restrict).push (base J A Y.2 Y.1).arrow =
      W.cut e.1 ⊓ base J A X.2 Y.1 := by
  rw [← Subobject.image_comp, Subobject.MapsTo.restrict_arrow]
  exact k.push_base A X.2 e.1

lemma pull_isMap {D E : C} (f : D ⟶ E) [Mono f] :
    Score.IsMap (Subobject.pull f) :=
  .of_continuous (fun _ _ => Subobject.pull_mono f) (continuous_pull f)
    (by rw [Subobject.pull_bot, Subobject.kernel_eq_bot_iff]; infer_instance) (by simp)

/-- Panel of trims. -/
@[instance_reducible]
def trim (k : JetsCompat J) : Panel P C where
  W := Sheet.ofIncl
    (fun X => base J A X.2 X.1)
    (fun e => (k.mapsTo_base A e).restrict)
    (by
      intro X
      apply (cancel_mono (base J A X.2 X.1).arrow).mp
      rw [Subobject.MapsTo.restrict_arrow, Sheet.incl_refl, Category.comp_id, Category.id_comp])
    (by
      intro X Y Z e f
      apply (cancel_mono (base J A Z.2 Z.1).arrow).mp
      rw [Category.assoc, Subobject.MapsTo.restrict_arrow, Subobject.MapsTo.restrict_arrow,
        ← Category.assoc, Subobject.MapsTo.restrict_arrow, Category.assoc, Sheet.incl_trans])
    (fun _ => inferInstance)
    (by
      intro X Y Z e f
      apply Subobject.push_injective (base J A Z.2 Z.1).arrow
      rw [Subobject.push_inf, k.push_base_incl A e, k.push_base_incl A f,
        k.push_base_incl A (inf_le_of_left_le e),
        inf_inf_inf_comm, W.meet, base_inf]
      rfl)
  jet X i x :=
    ((J X.1 i x).shift (-(P i).baseline (A i - X.2 i) x)).map _
      (pull_isMap (base J A X.2 X.1).arrow)

variable (k : JetsCompat J)

def trimArrow (X : Rectangle ι) : (k.trim A).W.obj X ⟶ W.obj X.1 :=
  (base J A X.2 X.1).arrow

instance (X) : Mono (k.trimArrow A X) :=
  inferInstanceAs (Mono (base J A X.2 X.1).arrow)

@[reassoc] lemma incl_trimArrow (e : X ≤ Y) :
    (k.trim A).W.incl e ≫ k.trimArrow A Y = k.trimArrow A X ≫ W.incl e.1 :=
  (k.mapsTo_base A e).restrict_arrow

lemma image_trimArrow (X) : imageSubobject (k.trimArrow A X) = base J A X.2 X.1 :=
  (imageSubobject_mono _).trans (base J A X.2 X.1).mk_arrow

lemma level_trim (X i x t) : ((k.trim A).jet X i x).level t =
    ((J X.1 i x).level (t + (P i).baseline (A i - X.2 i) x)).pull (k.trimArrow A X) := by
  rw [← sub_neg_eq_add]
  rfl

lemma shifts_trim : (k.trim A).ShiftsJets := by
  intro X Y e i x t
  rw [k.level_trim, k.level_trim, ← Subobject.pull_comp,
    k.incl_trimArrow, Subobject.pull_comp, k e.1, add_assoc, ← Pencil.baseline_add,
    show Y.2 i - X.2 i + (A i - Y.2 i) = A i - X.2 i by abel]

/-- Trimming as a morphism of wires. -/
def trimInc (a) : ((k.trim A).wire a).toFunctor ⟶ W.toFunctor where
  app p := k.trimArrow A (p,a)
  naturality _ _ e :=
    k.incl_trimArrow A (by exact ⟨leOfHom e, le_rfl⟩)

instance (a p) : Mono ((k.trimInc A a).app p) :=
  inferInstanceAs (Mono (k.trimArrow A (p,a)))

lemma image_trimInc (a p) : imageSubobject ((k.trimInc A a).app p) = base J A a p :=
  k.image_trimArrow A (p,a)

lemma len_trim (a p) : len (((k.trim A).wire a).obj p) = size (base J A a p) := rfl

lemma pull_cut_trimInc (a) {p q} (e : p ≤ q) :
    (W.cut e).pull ((k.trimInc A a).app q) = ((k.trim A).wire a).cut e := by
  apply Subobject.push_injective ((k.trimInc A a).app q)
  rw [Subobject.push_pull, k.image_trimInc, inf_comm]
  exact (k.push_base_incl A (show (p,a) ≤ (q,a) from ⟨e,le_rfl⟩)).symm

end JetsCompat
end Wire

namespace Panel

variable (T : Panel P C)
variable [Fintype ι]

structure Prints (u : Factorial) : Prop extends Laws T where
  displays (a : ι → ℚ) (ha : ∀ i, 0 < a i) p :
    (T.wire a).Displays P p (T.jet (p,a)) u a (Rectangle.factor a)

lemma Prints.portrait {T : Panel P C} {u} (h : T.Prints u) {a} (ha : ∀ i, 0 < a i) :
    Wire.Portrait u a (Rectangle.factor a) (T.jets a) :=
  ⟨h.toLaws.wire_lengths a, h.toLaws.restricts a, h.displays a ha⟩

end Panel

/-! ### Trimming law -/

variable [Fintype ι] [∀ i, (P i).IsArith] {u : Factorial}

namespace Wire.Portrait

open Rectangle

variable {W : Wire C} {J : W.Jets P} {r : ℝ} {A a : ι → ℚ}
  (h : Portrait u A r J) (hA : ∀ i, 0 < A i)

include h hA

lemma full (p i x) : (J p i x).level 0 = ⊤ := by
  apply eq_of_le_of_size_le le_top
  have := h.displays p (.atom (.jet i x)) 0
  rw [Term.eval,mark_jet,reference_jet_zero u P hA] at this
  rw [size_top,h.len,this]

lemma endpoint (p i x) : (J p i x).level (A i) = ⊥ := by
  apply size_eq_zero.mp
  have := h.displays p (.atom (.jet i x)) (A i)
  rw [Term.eval,mark_jet,reference_jet_end u P hA,mul_zero] at this
  exact this

lemma bounded (p i x) : (J p i x).Bounded := by
  refine ⟨0, A i, (Score.const_le_iff _).mpr (h.full hA ..), (Score.le_const_iff _).mpr ?_⟩
  exact bot_unique (((J p i x).strict_le_level _).trans (h.endpoint hA ..).le)

private lemma gate (a p) :
    ((trim P (A-a)).gate.eval (W.mark P p (J p))).level 0 = base J A a p :=
  level_trim_gate _ _ (h.full hA p)

lemma size_base (ha : a ≤ A) (p) :
    size (base J A a p) = r * (factor a / factor A) * p.width⁺ := by
  rw [← h.gate hA, h.displays, reference_trim_gate u P hA ha, mul_assoc]

lemma lengths_trim (ha : a ≤ A) :
    ((JetsCompat.trim A h.compat).wire a).HasLengths (r * (factor a / factor A)) :=
  fun p => h.size_base hA ha p

private lemma valid (ha : a ≤ A) (p) :
    let T := JetsCompat.trim A h.compat
    (trim P (A-a)).Valid ((JetsCompat.trimInc A h.compat a).app p)
      ((T.wire a).mark P p (T.jets a p)) (W.mark P p (J p)) := by
  intro T
  refine ⟨?_, Wire.mark_bounded _ _ _ _ (h.bounded hA p), ?_⟩
  · rw [h.gate hA,JetsCompat.image_trimInc A h.compat]
  · rintro (d | ⟨i,x⟩) t
    · rw [trim_lift_pin,Term.eval]
      by_cases hd : d.IsPin ∧ 0 < d
      · rw [mark_pin _ _ _ _ hd.1,mark_pin _ _ _ _ hd.1,
          depth_level (h.len.below p) hd.2,
          depth_level ((h.lengths_trim hA ha).below p) hd.2]
        exact JetsCompat.pull_cut_trimInc A h.compat ..
      · rw [mark_pin_of_neg _ _ _ _ hd, mark_pin_of_neg _ _ _ _ hd,
          Score.level_zero, Score.level_zero]
        split
        · exact Subobject.pull_top _
        · rw [Subobject.pull_bot, Subobject.kernel_eq_bot_iff]
          infer_instance
    · rw [trim_lift_jet,Term.eval,Term.eval,mark_jet,mark_jet,Score.level_shift,sub_neg_eq_add]
      exact (JetsCompat.level_trim A h.compat (p,a) i x t).symm

lemma trim_portrait (ha : a ≤ A) :
    Portrait u a (r * (factor a / factor A)) ((JetsCompat.trim A h.compat).jets a) := by
  have k := h.lengths_trim hA ha
  refine ⟨k, Panel.ShiftsJets.compat (JetsCompat.shifts_trim A h.compat) a, ?_⟩
  intro p e t
  rcases (factor_nonneg a).eq_or_lt with hz|hp
  · rw [← hz,zero_div,mul_zero,zero_mul]
    apply le_antisymm _ (size_nonneg _)
    apply (size_mono le_top).trans
    rw [size_top,k,← hz,zero_div,mul_zero,zero_mul]
  have ht := (h.valid hA ha p).tendsto_size e t
  rw [mul_assoc]
  exact tendsto_nhds_unique (ht.congr fun n => h.displays p _ _)
    ((tendsto_reference_trim_mask u P (factor_pos.mp hp) ha _ _ _).const_mul r)

omit h in
lemma trim_factor (hp : Portrait u A (factor A) J) (ha : a ≤ A) :
    Portrait u a (factor a) ((JetsCompat.trim A hp.compat).jets a) := by
  simpa only [mul_div_cancel₀ _ (factor_pos.mpr hA).ne'] using hp.trim_portrait hA ha

end Wire.Portrait

namespace Panel
open Rectangle

/-- Recognize the meet law by size, given portraits at all signed widths. -/
lemma prints_of_portrait {T : Panel P C} (hs : T.ShiftsJets)
    (h : ∀ a, Wire.Portrait u a (factor a) (T.jets a)) : T.Prints u where
  displays a _ := (h a).displays
  pull_jet := hs
  len X := (h X.2).len X.1
  narrow p {a A} e := by
    change _ = Wire.base (T.jets A) A a p
    let d : (p,a) ≤ (p,A) := ⟨le_rfl,e⟩
    have dsize : size (T.W.cut d) = factor a * p.width⁺ :=
      (T.W.size_cut d).trans ((h a).len p)
    apply eq_of_le_of_size_le
    · rcases (factor_nonneg a).eq_or_lt with ha | ha
      · exact le_trans (size_eq_zero.mp (by rw [dsize, ← ha, zero_mul])).le bot_le
      refine le_iInf₂ fun i x => Subobject.pull_eq_top_iff.mp ?_
      simpa only [zero_add] using (hs d i x 0).trans ((h a).full (factor_pos.mp ha) p i x)
    · rcases (factor_nonneg A).eq_or_lt with hA | hA
      · refine (size_mono le_top).trans ?_
        rw [size_top, (h A).len, ← hA, zero_mul]
        exact size_nonneg _
      · rw [(h A).size_base (factor_pos.mp hA) e, mul_div_cancel₀ _ hA.ne', dsize]

end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
