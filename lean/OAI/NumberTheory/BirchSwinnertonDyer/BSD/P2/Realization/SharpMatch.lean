module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Link
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Capacity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.UpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Reading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Specialize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Decompose
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mul
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory

namespace BSD.P2.Realization
open SharedCat PairSheet

attribute [local instance 2000] Preorder.smallCategory

namespace Freeze

variable {C : Type*} [Category* C] [Abelian C]
  [MonoidalCategory C] [SymmetricCategory C] [TensorExact C]
variable {ι : Type} [Finite ι]

abbrev Two := Unit ⊕ Unit
abbrev Lyt (ι : Type) := Two ⊕ ι
abbrev l : Lyt ι := .inl (.inl ())
abbrev r : Lyt ι := .inl (.inr ())

def twoIso (X : Two → C) :
    tensorPi X ≅ X (.inl ()) ⊗ X (.inr ()) :=
  tensorPi.sum X ≪≫ tensorIso (tensorPi.singleton () _) (tensorPi.singleton () _)

open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding map_bot map_top

theorem push_twoIso {X : Two → C} (A : ∀ i, Subobject (X i)) :
    push (twoIso X).hom (tensorAll A) = (A (.inl ())).tensor (A (.inr ())) := by
  rw [twoIso, Iso.trans_hom, push_comp, push_tensorAll_sum, tensorIso_hom, push_tensor,
    push_tensorAll_singleton, push_tensorAll_singleton]

variable (X : Lyt ι → C)

def factor :
    tensorPi X ≅ (X l ⊗ X r) ⊗ tensorPi (fun i : ι => X (.inr i)) :=
  tensorPi.sum X ≪≫ tensorIso (twoIso _) (Iso.refl _)

theorem push_factor (A : ∀ i, Subobject (X i)) :
    push (factor X).hom (tensorAll A) =
      ((A l).tensor (A r)).tensor (tensorAll fun i => A (.inr i)) := by
  rw [factor, Iso.trans_hom, push_comp, push_tensorAll_sum, tensorIso_hom, push_tensor,
    Iso.refl_hom, push_id, push_twoIso]

def cyl (s : Subobject (X l ⊗ X r)) : Subobject (tensorPi X) :=
  pushOrderIso (factor X).inv (s.tensor ⊤)

theorem cyl_inf (s t) : cyl X (s ⊓ t) = cyl X s ⊓ cyl X t := by
  rw [cyl, inf_tensor, map_inf]
  rfl

theorem cyl_sup (s t) : cyl X (s ⊔ t) = cyl X s ⊔ cyl X t := by
  unfold cyl
  rw [sup_tensor, map_sup]

theorem cyl_bot : cyl X ⊥ = ⊥ := by rw [cyl, bot_tensor, map_bot]

omit [TensorExact C] in
theorem cyl_top : cyl X ⊤ = ⊤ := by rw [cyl, tensor_top_top, map_top]

theorem cyl_eq (A : ∀ i, Subobject (X i)) (h : ∀ i : ι, A (.inr i) = ⊤) :
    cyl X ((A l).tensor (A r)) = tensorAll A := by
  apply push_injective (factor X).hom
  rw [cyl, pushOrderIso_apply, ← push_comp, Iso.inv_hom_id, push_id, push_factor,
    funext h, tensorAll_top]

variable [Length C] [Length.Multiplicative C]

theorem size_cyl (s) :
    size (cyl X s) = len (tensorPi (fun i => X (.inr i))) * size s := by
  rw [cyl, pushOrderIso_apply, size_push_of_mono, size_tensor, size_top, mul_comm]

theorem continuous_cyl : Continuous (cyl X) := by
  let K : NNReal := ⟨len (tensorPi (fun i => X (.inr i))), len_nonneg _⟩
  apply LipschitzWith.continuous (K := K)
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  rw [LengthLattice.dist_eq, LengthLattice.dist_eq, ← cyl_sup, ← cyl_inf, size_cyl,
    size_cyl, ← mul_sub]
  exact le_rfl

variable [Length.Complete C]

theorem isMap_cyl : Score.IsMap (cyl X) :=
  .of_continuous (Monotone.of_map_inf (cyl_inf X)) (continuous_cyl X) (cyl_bot X) (cyl_top X)

variable (W : Wire C) (jets : ∀ p, JetIndex → Score (Subobject (W.obj p)))

theorem readable_direction [Nonempty ι] (hw : W.Standard)
    (p d : ι → Pole) (hd : ∀ i, 0 ≤ d i)
    (s : Score (Subobject (tensorPi (fun i => W.obj (p i)))))
    (lo : ∀ t : ℝ, t ≤ 1 →
      s.level t = tensorAll fun i => W.cut (Wire.depth_index_le (p i) (hd i) t))
    (hi : ∀ t : ℝ, 1 < t → s.level t = ⊥) :
    Readable (W.onRect jets p) s := by
  have aux (i : ι) : ∃ f, Readable (W.readout (p i) (jets _)) f ∧
      ∀ t : ℝ, t ≤ 1 → f.level t = W.cut (Wire.depth_index_le (p i) (hd i) t) := by
    rcases (hd i).eq_or_lt with hz|hp
    · refine ⟨.const 1,.const _ _,fun t ht => ?_⟩
      rw [Score.level_const, _root_.ite_eq_left ht, W.cut_congr _ (le_refl _) (by rw [← hz, smul_zero, sub_zero]),
        W.cut_refl]
    · exact ⟨_, (hw.below _).readable_depth _ _, fun t _ => (hw.below _).depth_level hp t⟩
  choose f rf lf using aux
  let := Fintype.ofFinite ι
  let Y (i : ι) := W.obj (p i)
  let u := Finset.univ.inf' Finset.univ_nonempty fun i => (f i).cylinder Y i
  have ru : Readable (W.onRect jets p) u :=
    .finset_inf' _ fun i _ => Readable.cylinder Y _ i (rf i)
  suffices s = u ⊓ Score.const 1 from this.symm ▸ ru.inf (.const _ _)
  apply Score.ext; intro t
  rw [Score.level_inf, Score.level_const]
  rcases le_or_gt t 1 with ht|ht
  · rw [lo t ht, tensorAll_eq_iInf, _root_.ite_eq_left ht, inf_top_eq]
    unfold u
    rw [Score.level_inf', Finset.inf'_univ_eq_ciInf]
    simp only [Score.level_cylinder, lf _ _ ht, Y]
  · rw [hi t ht, _root_.ite_eq_right ht.not_ge, inf_bot_eq]

/-- Vary the two active axes; spectator poles given by `p`. -/
def lay (p : ι → Pole) (D : Pole × Pole) : Lyt ι → Pole :=
  Sum.elim (Sum.elim (fun _ => D.1) (fun _ => D.2)) p

omit [Finite ι] in
theorem lay_mono (p : ι → Pole) : Monotone (lay p) :=
  fun _ _ h => Sum.rec (Sum.rec (fun _ => h.1) (fun _ => h.2)) (fun _ => le_refl _)

variable (p : ι → Pole) (D : Pole × Pole)

abbrev tops : Lyt ι → C := fun i => W.obj (lay p D i)

omit [Length C] [Length.Multiplicative C] [Length.Complete C] in
theorem cyl_cut {E} (h : E ≤ D) :
    cyl (tops W p D) (W.square.cut h) =
      tensorAll (fun i => W.cut (lay_mono p h i)) := by
  rw [Wire.square_cut]
  exact cyl_eq _ (fun i => W.cut (lay_mono p h i)) (fun _ => W.cut_refl _)

omit [SymmetricCategory C] [Length.Complete C] in
theorem lengths (hw : W.Standard) : W.square.HasLengths 1 := by
  intro E
  rw [Wire.square_obj, len_tensor_obj, hw, hw, one_mul]

theorem readable_cyl_ramp (hw : W.Standard) (g : Generator) :
    Readable (W.onRect jets (lay p D))
      ((W.square.ramp D g).map _ (isMap_cyl (tops W p D))) := by
  have hd : ∀ i, 0 ≤ lay (ι := ι) 0 g.drop i :=
    Sum.rec (Sum.rec (fun _ => g.nonneg.1) (fun _ => g.nonneg.2)) (fun _ => le_refl _)
  apply readable_direction W jets hw _ _ hd
  · intro t ht
    have nn : 0 ≤ t⁺ • g.drop :=
      ⟨smul_nonneg (posPart_nonneg _) g.nonneg.1, smul_nonneg (posPart_nonneg _) g.nonneg.2⟩
    rw [Score.level_map, W.square.ramp_level_eq D ((lengths W hw).below _),
      rampFamily, _root_.ite_eq_left ht, W.square.lower_eq_cut _ _ nn, cyl_cut]
    apply congrArg tensorAll
    funext i
    apply W.cut_congr
    rcases i with (_|_)|i
    · rfl
    · rfl
    · change p i = p i - t⁺ • (0 : Pole)
      rw [smul_zero, sub_zero]
  · intro t ht
    rw [Score.level_map, W.square.ramp_level_above D g ht]
    exact cyl_bot _

theorem sensor_cyl (hw : W.Standard) {s} (hs : IsSensor (W.square.ramp D) s) :
    IsSensor (W.onRect jets (lay p D)) (cyl (tops W p D) s) :=
  hs.map (isMap_cyl _) (continuous_cyl _) (cyl_inf (tops W p D)) (cyl_sup (tops W p D))
    (readable_cyl_ramp W jets p D hw)

variable {R : Realization}

theorem exists_layout (D₀ : R.Rect) {i j : ℝ} (hne : i ≠ j) :
    ∃ (ι : Type) (_ : Finite ι) (k : Lyt ι ↪ ℝ) (p : ι → Pole),
      ∀ D, Box.window R.ref k (lay p D) = (D₀.update i D.1).update j D.2 := by
  let S := {x | x ∈ D₀.live ∧ x ≠ i ∧ x ≠ j}
  let ι := ↥S
  have hfin : Finite ι := (D₀.finite_live.subset (t := S) fun _ h => h.1).to_subtype
  let k : Lyt ι ↪ ℝ :=
    ⟨Sum.elim (Sum.elim (fun _ => i) (fun _ => j)) Subtype.val, by
      rintro ((⟨⟩|⟨⟩)|x) ((⟨⟩|⟨⟩)|y) h
      · rfl
      · exact (hne h).elim
      · exact (y.property.2.1 h.symm).elim
      · exact (hne h.symm).elim
      · rfl
      · exact (y.property.2.2 h.symm).elim
      · exact (x.property.2.1 h).elim
      · exact (x.property.2.2 h).elim
      · exact congrArg _ (Subtype.ext h)⟩
  let p (x : ι) := D₀ x
  refine ⟨ι,hfin,k,p,fun D => ?_⟩
  apply Box.ext
  intro x
  by_cases hx : x ∈ Set.range k
  · obtain ⟨a,rfl⟩ := hx
    rw [Box.window_hit]
    rcases a with (_|_)|y
    · change _ = (Box.update _ _ _) i
      rw [Box.update_of_ne _ hne, Box.update_self]; rfl
    · change _ = (Box.update _ _ _) j
      rw [Box.update_self]; rfl
    · change _ = (Box.update _ _ _) y.val
      rw [Box.update_of_ne _ y.property.2.2, Box.update_of_ne _ y.property.2.1]
      rfl
  have hi : x ≠ i := fun h => hx ⟨l,h.symm⟩
  have hj : x ≠ j := fun h => hx ⟨r,h.symm⟩
  rw [Box.window_miss _ _ hx, Box.update_of_ne _ hj, Box.update_of_ne _ hi]
  exact (not_ne_iff.mp fun h => hx ⟨.inr ⟨x,h,hi,hj⟩,rfl⟩).symm

variable {W jets}

theorem exists_calibration (L : R.Link W jets) (D₀ : R.Rect) {i j : ℝ} (hne : i ≠ j) :
    ∃ c, ∀ D, ∃ F, Calibrated (W.square.ramp D) R.q F c ∧
      ∀ E (h : E ≤ D), F (W.square.cut h) = R.rect ((D₀.update i E.1).update j E.2) := by
  obtain ⟨ι, _, k, p, hw⟩ := exists_layout D₀ hne
  refine ⟨(R.b ^ Nat.card (Lyt ι))⁻¹ * len (tensorPi fun z => W.obj (p z)), fun D => ?_⟩
  have H := (L.calibrated k (lay p D)).precomp (w := W.square.ramp D)
    (cyl (tops W p D)) (cyl_inf (tops W p D)) (sensor_cyl W jets p D L.standard)
    (len_nonneg _) (size_cyl (tops W p D))
  refine ⟨_,H,fun E h => ?_⟩
  rw [cyl_cut, Link.tensorAll_cut, hw]

end Freeze

variable {C₀ : Type*} {C : Type*}
  [Category* C₀] [Abelian C₀] [Length C₀] [Length.Complete C₀]
  [Category* C] [Abelian C] [Length C] [Length.Complete C]

private theorem match_of_scale {V : PairSheet C₀} {W : PairSheet C}
    {r k : ℝ} (hlen₀ : V.HasLengths 1) (hlen : W.HasLengths r)
    (h : ∀ D, ∃ φ : Subobject (V.obj D) → Subobject (W.obj D),
      SensorScale (V.ramp D) φ k ∧
      ∀ E (le : E ≤ D), φ (V.cut le) = W.cut le) :
    V.Matches W r := by
  have rk : r = k := by
    obtain ⟨φ,hφ,_⟩ := h (Pole.H,Pole.H)
    have hs := hφ.size_eq (IsSensor.top _)
    rw [hφ.top, size_top, size_top, hlen₀, hlen] at hs
    simpa using hs
  subst k
  intro D e _
  obtain ⟨φ,hφ,hcut⟩ := h D
  have hb i : (V.ramp D i).Bounded := ⟨0,1,V.ramp_nonneg D i,V.ramp_le D i⟩
  refine hφ.size_level_eval hb (g := W.ramp D) (Readable.atom (V.ramp D)) ?_ e.term 1
  intro a t
  rw [V.ramp_level_eq D (hlen₀.below D), W.ramp_level_eq D (hlen.below D), rampFamily, rampFamily]
  split
  · have nn : 0 ≤ t⁺ • a.drop :=
      ⟨smul_nonneg (posPart_nonneg _) a.nonneg.1, smul_nonneg (posPart_nonneg _) a.nonneg.2⟩
    rw [V.lower_eq_cut D _ nn, W.lower_eq_cut D _ nn, hcut]
  · exact hφ.bot

variable [MonoidalCategory C₀] [SymmetricCategory C₀] [TensorExact C₀]
  [Length.Multiplicative C₀]
variable {R : Realization} {V : Wire C₀}
  {jets : ∀ p, JetIndex → Score (Subobject (V.obj p))}

/-- All required readings match, with the coefficient/spectator factor. -/
public theorem Link.matches_pairs (L : R.Link V jets)
    (D₀ : R.Rect) {i j : ℝ} (hne : i ≠ j)
    (M : Type) [AddCommGroup M] [Finite M]
    (W : PairSheet C) {r s : ℝ} (hlen : W.HasLengths r) (hs : 0 < s)
    (chart : ∀ D, ∃ f : Subobject (W.obj D) → Subobject (R.q.up.W M),
      (∀ x y, f x ≤ f y ↔ x ≤ y) ∧
      (∀ y, y ≤ f ⊤ → y ∈ Set.range f) ∧
      (∀ x, esize (f x) = ENNReal.ofReal (s * size x)) ∧
      ∀ E (h : E ≤ D), f (W.cut h) =
        (R.rect ((D₀.update i E.1).update j E.2)).up.group R.q.up M) :
    V.square.Matches W r := by
  obtain ⟨c,hc⟩ := Freeze.exists_calibration L D₀ hne
  apply match_of_scale (k := Real.log (Nat.card M) * c / s) (Freeze.lengths V L.standard) hlen
  intro D
  obtain ⟨F,hF,hcut⟩ := hc D
  obtain ⟨f,hle,hrange,hsize,hlabel⟩ := chart D
  have ht : f ⊤ = (F ⊤).up.group R.q.up M := by
    rw [← W.cut_refl D, ← V.square.cut_refl D, hlabel, hcut]
  obtain ⟨φ,scale,hφ⟩ := hF.up.reflect hs f hle hsize ht
    (fun x => hrange _ (ht.ge.trans' (Probe.Stone.Privacy.group_mono (hF.up.mono le_top))))
  refine ⟨φ,scale,fun E le => ?_⟩
  rw [le_antisymm_iff, ← hle, ← hle, hlabel, hφ, hcut]
  exact ⟨le_rfl,le_rfl⟩

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
