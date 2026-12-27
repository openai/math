module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along.Tube
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-!
# Comparison of quotients via seam restrictions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits SharedCat
attribute [local instance 2000] Preorder.smallCategory

local notation "Rect" => Pole × Pole

def rise : Bool → Pole → Rect
  | false, x => (x,0)
  | true, x => (0,x)

variable {C H : Type*} [Category* C] [Abelian C] [Category* H] [Abelian H]
  [Length C] [Length.Complete C]

/-- Inclusion at some higher stage. -/
def Inc (S : (Pole × Pole) ⥤ H) (A B : Pole × Pole) : Prop :=
  ∃ D, ∃ (ha : A ≤ D) (hb : B ≤ D), imageSubobject (S.map (homOfLE ha)) ≤
    imageSubobject (S.map (homOfLE hb))

/-- Comparing section quotients to the (full) sections on the seam.
`F` will be a fully faithful exact embedding. -/
structure Comparison (F : C ⥤ H) (W : PairSheet C) (T : TubeSeq) (r : ℝ) (n : ℕ) where
  S : (Pole × Pole) ⥤ H
  φ D : F.obj (W.obj D) ⟶ S.obj D
  nat {A D : Pole × Pole} (h : A ≤ D) :
    F.map (W.incl h) ≫ φ D = φ A ≫ S.map (homOfLE h)
  mono {A B : Pole × Pole} (h : A ≤ B) : Mono (S.map (homOfLE h))
  ker D : kernelSubobject (φ D) = (W.vanish D (T.edge n)).fmap F
  move D i X Y : 0 ≤ X → 0 ≤ Y →
    ((T.edge n).Side X Y ∨ (X.IsPin ∧ Guards (.ofSeam (T.edge n)) (.ofX X) Y)) →
    Inc S (D + rise i X) (D + rise (!i) Y)
  sections (D : Pole × Pole) (h : T.z n ≤ D.1.width) (k : T.z n ≤ D.2.width) :
    ∃ Z : C, Nonempty (F.obj Z ≅ S.obj D) ∧
      len Z = r * (T.z n * (D.1.width + D.2.width - T.z n) + (T.edge n).energy)

namespace Comparison

variable {S : (Pole × Pole) ⥤ H} {A B D E : Pole × Pole}

private lemma shift {U} (ha : A ≤ D) (hb : B ≤ D)
    (h : imageSubobject (S.map (homOfLE ha)) ≤ imageSubobject (S.map (homOfLE hb))) (k : D ≤ U) :
    imageSubobject (S.map (homOfLE (ha.trans k))) ≤ imageSubobject (S.map (homOfLE (hb.trans k))) := by
  rw [← homOfLE_comp ha k, ← homOfLE_comp hb k, Functor.map_comp, Functor.map_comp,
    Subobject.image_comp, Subobject.image_comp]
  exact Subobject.push_mono _ h

private lemma step (h : A ≤ B) : Inc S A B := by
  refine ⟨B,h,le_rfl,?_⟩
  simp [imageSubobject_mono]
  exact le_top

private lemma trans (h : Inc S A B) (k : Inc S B D) : Inc S A D := by
  obtain ⟨U,ha,hb,i⟩ := h
  obtain ⟨V,hb',hd,j⟩ := k
  exact ⟨U ⊔ V, ha.trans le_sup_left, hd.trans le_sup_right,
    (shift ha hb i le_sup_left).trans (shift hb' hd j le_sup_right)⟩

variable {F : C ⥤ H} {W : PairSheet C} {T : TubeSeq} {n : ℕ} {r : ℝ}

private lemma rise_add (i : Bool) (X Y) : rise i (X+Y) = rise i X + rise i Y := by
  cases i <;> simp [rise]

private lemma across (c : Comparison F W T r n) (i : Bool) (A : Pole × Pole) {X Y}
    (h : Across (T.edge n) X Y) : Inc c.S (A + rise i X) (A + rise (!i) Y) := by
  induction h generalizing A with
  | basic hx hy h => exact c.move A i _ _ hx hy h
  | add _ _ h k =>
    rw [rise_add, rise_add, ← add_assoc, ← add_assoc, add_right_comm A]
    refine trans (h _) ?_
    rw [add_right_comm A]; exact k _

private def cap (T : TubeSeq) (n : ℕ) (r : ℝ) (E : Pole × Pole) :=
  r * (T.z n * (E.1.width + E.2.width - T.z n) + (T.edge n).energy)

/-- Map (W(A)) into a large seam section space. -/
private def map (c : Comparison F W T r n) [F.Full] {R : Pole × Pole} {Z}
    (e : F.obj Z ≅ c.S.obj R) (h : A ≤ R) : W.obj A ⟶ Z :=
  F.preimage (c.φ A ≫ c.S.map (homOfLE h) ≫ e.inv)

variable [F.Faithful] [F.Full]
  (c : Comparison F W T r n) {R : Pole × Pole} {Z : C}

private lemma map_naturality (e : F.obj Z ≅ c.S.obj R) (h : A ≤ D) (k : D ≤ R) :
    W.incl h ≫ c.map e k = c.map e (h.trans k) := by
  apply F.map_injective
  rw [Functor.map_comp, map, map, Functor.map_preimage, Functor.map_preimage]
  rw [← Category.assoc, c.nat, Category.assoc, ← Category.assoc (c.S.map _), ← Functor.map_comp]
  rfl

variable [PreservesFiniteLimits F]

private lemma ker_map (e : F.obj Z ≅ c.S.obj R) (h : A ≤ R) :
    kernelSubobject (c.map e h) = W.vanish A (T.edge n) := by
  apply Subobject.fmap_injective F
  have := c.mono h
  rw [Subobject.fmap_kernel, map]
  simp only [Functor.map_preimage]
  rw [kernelSubobject_comp_mono]
  exact c.ker A

private lemma rank (e : F.obj Z ≅ c.S.obj R) (h : A ≤ R) :
    size (imageSubobject (c.map e h)) = T.klen W n A := by
  rw [TubeSeq.klen, ← c.ker_map e h]
  exact eq_sub_of_add_eq' (size_kernel_add_rk _)

private lemma push (e : F.obj Z ≅ c.S.obj R) (h : A ≤ D) (k : D ≤ R) :
    (W.cut h ⊔ W.vanish D (T.edge n)).push (c.map e k) =
      imageSubobject (c.map e (h.trans k)) := by
  have zero : (W.vanish D (T.edge n)).push (c.map e k) = ⊥ :=
    Subobject.push_eq_bot_iff.mpr (c.ker_map e k).ge
  rw [Subobject.push_sup, zero, sup_bot_eq, W.cut_eq_image, ← Subobject.image_comp, map_naturality]

variable [PreservesFiniteColimits F]

private lemma below (e : F.obj Z ≅ c.S.obj R) (h : A ≤ R) (k : E ≤ R)
    (hk : imageSubobject (c.S.map (homOfLE h)) ≤ imageSubobject (c.S.map (homOfLE k)))
    {Z'} (e' : F.obj Z' ≅ c.S.obj E) :
    imageSubobject (c.map e h) ≤ imageSubobject (F.preimage (e'.hom ≫ c.S.map (homOfLE k) ≫ e.inv)) := by
  apply (Subobject.fmap_le_fmap_iff F ..).mp
  simp only [Subobject.fmap_image, map, Functor.map_preimage]
  rw [imageSubobject_iso_comp e'.hom]
  apply le_trans (imageSubobject_comp_le ..)
  rw [Subobject.image_comp, Subobject.image_comp]
  exact Subobject.push_mono _ hk

private lemma bound (ha : A ≤ D) (hb : B ≤ D) (he : B ≤ E)
    (h₁ : T.z n ≤ E.1.width) (h₂ : T.z n ≤ E.2.width)
    (inc : Inc c.S A E) :
    T.gap W n ha hb ≤ cap T n r E - T.klen W n B := by
  obtain ⟨U,h,k,g⟩ := inc
  let R := D ⊔ U
  have hr : E ≤ R := k.trans le_sup_right
  obtain ⟨Z,⟨e⟩,_⟩ := c.sections R
    (h₁.trans (Pole.width_le_width hr.1)) (h₂.trans (Pole.width_le_width hr.2))
  obtain ⟨Z',⟨e'⟩,len⟩ := c.sections E h₁ h₂
  have d : D ≤ R := le_sup_left
  rw [TubeSeq.gap, ← dirDist_push_of_le (c.map e d) _ ((c.ker_map e d).le.trans le_sup_right),
    push, push, dirDist_eq_size_sup_sub, rank]
  have left := c.below e (ha.trans d) hr (shift h k g le_sup_right) e'
  have right := c.below e (hb.trans d) hr (by
    change imageSubobject (c.S.map (homOfLE (he.trans hr))) ≤ _
    rw [← homOfLE_comp he hr, Functor.map_comp]
    apply imageSubobject_comp_le) e'
  exact sub_le_sub ((size_mono (sup_le left right)).trans ((rk_le_len_source _).trans_eq len)) le_rfl

omit [F.Full] [F.Faithful] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
private lemma path (A B : Pole × Pole) (h : A.1 + A.2 ≤ B.1 + B.2) {x y u v}
    (e : x - y = A.1 - B.1)
    (hx : Across (T.edge n) x u) (hy : Across (T.edge n) y v) :
    Inc c.S A (B + (v-y,u-x)) := by
  have go (D i a b) (h : Across (T.edge n) a b) :
      Inc c.S D (D - rise i a + rise (!i) b) := by
    simpa using c.across i (D - rise i a) h
  refine trans (go A false _ _ hx) (trans (go _ true _ _ hy) (step ⟨?_,?_⟩))
  all_goals
    simp [rise]
    intro z
    have ee := congrArg (fun p : Pole => p z) e
    have hh := h z
    simp only [Pole.add_apply, Pole.sub_apply] at ee hh ⊢
    linarith

private lemma thin (t : Efficient T) (w : W.HasLengths r) (n : ℕ) (A : Pole × Pole) :
    size (W.vanish A (T.edge n)) ≤
      r * ((A.1.width - T.z n)⁺ * (A.2.width - T.z n)⁺) := by
  have a := w.vanish_upper A (T.edge_nonneg n) (T.edge n).smooth
  rwa [← Profile.mu_transpose, ← Seam.toProfile_transpose, t.self, t.mu] at a

private lemma lower (t : Efficient T) (w : W.HasLengths r)
    (h₁ : T.z n ≤ B.1.width) (h₂ : T.z n ≤ B.2.width) :
    r * (T.z n * (B.1.width + B.2.width - T.z n)) ≤ T.klen W n B := by
  have a := thin t w n B
  rw [posPart_eq_self.mpr (sub_nonneg.mpr h₁), posPart_eq_self.mpr (sub_nonneg.mpr h₂)] at a
  rw [TubeSeq.klen, w, posPart_eq_self.mpr ((T.z_pos n).le.trans h₁),
    posPart_eq_self.mpr ((T.z_pos n).le.trans h₂)]
  linarith

include c in
private lemma estimate (t : Efficient T) (w : W.HasLengths r) (hr : 0 ≤ r)
    (ha : A ≤ D) (hb : B ≤ D) (h₁ : T.z n ≤ B.1.width) (h₂ : T.z n ≤ B.2.width)
    (h : A.1 + A.2 ≤ B.1 + B.2)
    {x y u v} (e : x - y = A.1 - B.1)
    (hx : Across (T.edge n) x u) (hy : Across (T.edge n) y v) (xu : x ≤ u) (yv : y ≤ v)
    {ε : ℝ} (ux : u.width ≤ x.width + ε) (vy : v.width ≤ y.width + ε) :
    T.gap W n ha hb / T.z n ≤ r * (2*ε + (T.edge n).energy / T.z n) := by
  have he : B ≤ B + (v-y,u-x) :=
    le_add_of_nonneg_right ⟨sub_nonneg.mpr yv, sub_nonneg.mpr xu⟩
  rw [div_le_iff₀ (T.z_pos n)]
  refine (c.bound ha hb he (h₁.trans (Pole.width_le_width he.1))
    (h₂.trans (Pole.width_le_width he.2)) (c.path _ _ h e hx hy)).trans ?_
  refine (sub_le_sub_left (lower t w h₁ h₂) _).trans ?_
  simp only [cap, Prod.fst_add, Prod.snd_add, Pole.width_add, Pole.width_sub]
  rw [← mul_sub, mul_assoc, add_mul, div_mul_cancel₀ _ (T.z_pos n).ne']
  apply mul_le_mul_of_nonneg_left _ hr
  have de : v.width - y.width + (u.width - x.width) ≤ 2*ε := by linarith
  linarith only [mul_le_mul_of_nonneg_left de (T.z_pos n).le]

private lemma z_le (T : TubeSeq) (n : ℕ) {p q : Pole} (hp : 0 ≤ p.width) (hq : 0 ≤ q.width) :
    T.z n ≤ (T.pad n p q).1.width ∧ T.z n ≤ (T.pad n p q).2.width := by
  simp [TubeSeq.pad,hp,hq]

include c in
private lemma padded_bounds (t : Efficient T) (w : W.HasLengths r)
    {p q : Pole} (hp : 0 ≤ p.width) (hq : 0 ≤ q.width) :
    T.klen W n (T.pad n p q) / T.z n ∈ Set.Icc (r * ((p+q).width + T.z n))
      (r * ((p+q).width + T.z n + (T.edge n).energy / T.z n)) := by
  obtain ⟨h,k⟩ := z_le T n hp hq
  have up := c.bound le_rfl le_rfl le_rfl h k (step le_rfl)
  rw [TubeSeq.gap, dirDist_self, sub_nonneg] at up
  rw [Set.mem_Icc, le_div_iff₀ (T.z_pos n), div_le_iff₀ (T.z_pos n)]
  refine ⟨le_trans ?_ (lower t w h k), up.trans ?_⟩
  · simp [TubeSeq.pad]; exact le_of_eq (by ring)
  · rw [mul_assoc r (_ + _), add_mul, div_mul_cancel₀ _ (T.z_pos n).ne']
    simp [cap, TubeSeq.pad]; exact le_of_eq (by ring)

theorem glued (t : Efficient T) (w : W.HasLengths r) (hr : 0 < r)
    (cmp : ∀ i, Comparison F W T r i) : T.Glued W r where
  small {i D} h := by
    refine size_eq_zero.mp (le_antisymm ((thin t w i D).trans ?_) (size_nonneg _))
    rcases h with h|h
    · rw [posPart_eq_zero.mpr (sub_nonpos.mpr h), zero_mul, mul_zero]
    · rw [posPart_eq_zero.mpr (sub_nonpos.mpr h), mul_zero, mul_zero]
  length {p q} hp hq := by
    have l := T.z_tendsto.const_add (p+q).width
    have hi := (l.add t.energy).const_mul r
    rw [add_zero, add_zero] at hi
    rw [add_zero] at l
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (l.const_mul r) hi
      (fun i => ((cmp i).padded_bounds t w hp hq).1)
      (fun i => ((cmp i).padded_bounds t w hp hq).2)
  compare {p q p' q'} _ _ hp hq h {D} ha hb := by
    rw [tendsto_order]
    refine ⟨fun _ hx => Eventually.of_forall (fun i => hx.trans_le
      (div_nonneg (dirDist_nonneg ..) (T.z_pos i).le)), ?_⟩
    intro b hpos
    obtain ⟨ε,hε,small⟩ : ∃ ε > 0, r * (2 * ε + 0) < b := by
      refine ⟨b / r / 3, by positivity, ?_⟩
      field_simp
      linarith
    filter_upwards [t.move _ (posPart_nonneg (p-p')) ε hε, t.move _ (negPart_nonneg (p-p')) ε hε,
      ((t.energy.const_add _).const_mul _).eventually (gt_mem_nhds small)] with i
    rintro ⟨u,xu,ux,hx⟩ ⟨v,yv,vy,hy⟩ bound
    obtain ⟨h₁,h₂⟩ := z_le T i hp hq
    refine lt_of_le_of_lt ((cmp i).estimate t w hr.le (ha i) (hb i) h₁ h₂ ?_ ?_
      hx hy xu yv ux vy) bound
    · simp [TubeSeq.pad, add_add_add_comm p _ q, add_add_add_comm p' _ q', h]
    · simp [TubeSeq.pad, posPart_sub_negPart]

end Comparison

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Along
