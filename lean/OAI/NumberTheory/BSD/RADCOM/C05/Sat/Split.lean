module
public import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Lift
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors
import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Map

/-!
# Saturation and padding

Compatibility of thin modification with splitting. Freeze at a
point on one side; as grids on the remaining side the splitting
is an isomorphism. Thin modifications still give thin modifications
after freezing and tensoring. Thus we lift the isomorphism, retaining
the original maps on point pairs. Do this both ways and splice (with
point pairs the only overlap on the valid domain).
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Sat

open OAI.NumberTheory.HeckeWeil.AR Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds}

variable {d : Dial k} {s t : Finset ℕ} {v : QRow ℕ} {n : ℕ}
    {F G : Face} {A : HMat ℕ} {W V : Grid T C}

private theorem point_union (dis : Disjoint s t)
    (hf : (k.coord s).Point F) (hg : (k.coord t).Point G) :
    (k.coord (s ∪ t)).Point (F ∪ G) := by
  rw [k.coord_union dis]
  exact (k.apart_coord dis).point hf hg

theorem Here.union (hg : Here d t v G) (dis : Disjoint s t)
    (hf : (k.coord s).Point F) : Here d (s ∪ t) v (F ∪ G) := by
  rcases hg with hp | ⟨hc, rfl⟩
  · exact .inl (point_union dis hf hp)
  · right
    constructor
    · rw [k.coord_union dis]
      exact (k.apart_coord dis).curve_right hf hc
    · rw [Finset.union_comm s, Finset.union_comm F, d.union dis.symm hc hf]

private theorem dom_freeze (dis : Disjoint s t)
    (hf : (k.coord s).Point F) (ha : (k.coord s).Valid true A) :
    (dom k t).Freeze F A (dom k (s ∪ t)) := by
  unfold dom
  rw [k.coord_union dis]
  exact (k.apart_coord dis).dom_freeze hf (ha.mono (Shape.fits_add_left ..))

private theorem chart_freeze (dis : Disjoint s t)
    (hf : (k.coord s).Point F) (ha : (k.coord s).Valid true A) :
    (chart d t v).Freeze F A (chart d (s ∪ t) v) :=
  let h := dom_freeze dis hf ha
  ⟨fun hg => Here.union hg dis hf, h.valid, h.step, h.allows⟩

private theorem ray_union (s : Finset ℕ) (r : (k.coord t).Ray v) :
    (k.coord (s ∪ t)).Ray v :=
  r.mono (k.fits_coord Finset.subset_union_right)

private theorem first_freeze :
    first (W.freeze F A) v n = (first W v n).freeze F A := by
  simpa using W.freeze_comm F A ∅ (fee v n)

def Thin.freeze (m : Thin d (s ∪ t) n W V) (dis : Disjoint s t)
    (hf : (k.coord s).Point F) (ha : (k.coord s).Valid true A) :
    Thin d t n (W.freeze F A) (V.freeze F A) where
  typedW := m.typedW.freeze (dom_freeze dis hf ha)
  typedV := m.typedV.freeze (dom_freeze dis hf ha)
  point_X hg := m.point_X (point_union dis hf hg)
  point_arrow hg := by
    rw [Grid.freeze_arrow, Grid.freeze_arrow]
    apply m.point_arrow
    rw [Grid.Edge.freeze_srcF]
    exact point_union dis hf hg
  f v G B := m.f v (F ∪ G) (A + B)
  g v G B := m.g v (F ∪ G) (A + B)
  point_f hg := m.point_f (point_union dis hf hg)
  point_g hg := m.point_g (point_union dis hf hg)
  hom_f r := by
    rw [first_freeze]
    exact (m.hom_f (ray_union s r)).freeze (chart_freeze dis hf ha)
  hom_g r := by
    rw [first_freeze]
    exact (m.hom_g (ray_union s r)).freeze (chart_freeze dis hf ha)
  sq r hg hb := by
    rw [u, z, Grid.freeze_d, Grid.freeze_d, add_left_comm A]
    exact m.sq (ray_union s r) (hg.union dis hf) ((dom_freeze dis hf ha).valid hb)

variable [C.Tensor] [C.Biexact]

def Thin.tensorLeft (m : Thin d s n W V) (X : C.Ob) :
    Thin d s n (W.tensorLeft X) (V.tensorLeft X) where
  typedW := m.typedW.tensorLeft X
  typedV := m.typedV.tensorLeft X
  point_X hf := by rw [Grid.tensorLeft_X, Grid.tensorLeft_X, m.point_X hf]
  point_arrow hf := by rw [Grid.tensorLeft_arrow, Grid.tensorLeft_arrow, m.point_arrow hf]
  f v F A := X.id * m.f v F A
  point_f hf := by rw [Grid.tensorLeft_d, m.point_f hf]
  hom_f r := (m.hom_f r).tensorLeft chart_closed (m.typedV.restrict chart_le)
    ((m.typedW.shift (fee_valid r n).dom_shift).restrict chart_le) (show X.id :ₒ X ⟶ X from ⟨rfl, rfl⟩)
  g v F A := X.id * m.g v F A
  point_g hf := by rw [Grid.tensorLeft_d, m.point_g hf]
  hom_g r := (m.hom_g r).tensorLeft chart_closed (m.typedV.restrict chart_le)
    ((m.typedW.shift (fee_valid r n).dom_shift).restrict chart_le) (show X.id :ₒ X ⟶ X from ⟨rfl, rfl⟩)
  sq r hf ha := (m.sq r hf ha).map X.tensorLeft

def Thin.tensorRight (m : Thin d s n W V) (X : C.Ob) :
    Thin d s n (W.tensorRight X) (V.tensorRight X) where
  typedW := m.typedW.tensorRight X
  typedV := m.typedV.tensorRight X
  point_X hf := by rw [Grid.tensorRight_X, Grid.tensorRight_X, m.point_X hf]
  point_arrow hf := by rw [Grid.tensorRight_arrow, Grid.tensorRight_arrow, m.point_arrow hf]
  f v F A := m.f v F A * X.id
  point_f hf := by rw [Grid.tensorRight_d, m.point_f hf]
  hom_f r := (m.hom_f r).tensorRight chart_closed (m.typedV.restrict chart_le)
    ((m.typedW.shift (fee_valid r n).dom_shift).restrict chart_le) (show X.id :ₒ X ⟶ X from ⟨rfl, rfl⟩)
  g v F A := m.g v F A * X.id
  point_g hf := by rw [Grid.tensorRight_d, m.point_g hf]
  hom_g r := (m.hom_g r).tensorRight chart_closed (m.typedV.restrict chart_le)
    ((m.typedW.shift (fee_valid r n).dom_shift).restrict chart_le) (show X.id :ₒ X ⟶ X from ⟨rfl, rfl⟩)
  sq r hf ha := (m.sq r hf ha).map X.tensorRight

/-! ## Lifting the split isomorphisms -/

private theorem extend {α : Sort*} (x : α) {p : Prop} {q r : α → Prop}
    (hr : r x) (h : p → ∃ y, r y ∧ q y) :
    ∃ y, r y ∧ (p → q y) := by
  by_cases hp : p
  · obtain ⟨y, yr, yq⟩ := h hp
    exact ⟨y, yr, fun _ => yq⟩
  · exact ⟨x, hr, fun a => (hp a).elim⟩

variable [C.Linear KB] [C.Length] {W Y : PadGrid T C} {V : Finset ℕ → Grid T C}
    {p : Finset ℕ}
    (dis : Disjoint s p)
    (m : ∀ a ⊆ p, Nonempty (Thin d (s ∪ a) n (W.grid a) (V a)))
    (tail : Y.Tail k true p)
    (split : W.Split (k.coord s) true p Y)

include dis m tail split in
private theorem left (a b : Finset ℕ) (F : Face) (A : HMat ℕ) :
    ∃ f, (∀ ⦃G B⦄, (k.coord b).Point G → f G B = W.mul a b F G A B) ∧
      ((a ⊆ p ∧ b ⊆ p ∧ Disjoint a b ∧
         (k.coord s + k.coord a).Point F ∧ (k.coord s + k.coord a).Valid true A) →
        ((Y.grid b).tensorLeft ((V a).X F A)).Iso (dom k b)
          ((V (a ∪ b)).freeze F A) f) := by
  apply extend (fun G B => W.mul a b F G A B) (fun _ _ _ => rfl)
  rintro ⟨ha, hb, dab, hf, hA⟩
  have ds : Disjoint (s ∪ a) b :=
    Finset.disjoint_union_left.mpr ⟨dis.mono_right hb, dab⟩
  have i := split.left ha hb dab hf hA
  rw [← k.coord_union (dis.mono_right ha)] at hf hA
  obtain ⟨ma⟩ := m a ha
  obtain ⟨mab⟩ := m _ (Finset.union_subset ha hb)
  rw [← Finset.union_assoc] at mab
  rw [ma.point_X hf]
  obtain ⟨f, j, e⟩ := ((Thin.regular (tail.isGrid hb).toRegular d n).tensorLeft _).exists_iso
    (mab.freeze ds hf hA) i
  exact ⟨f, e, j⟩

omit [C.Linear KB] [C.Length] in
include dis m split in
private theorem right (a b : Finset ℕ) (G : Face) (B : HMat ℕ) :
    ∃ g, (∀ ⦃F A⦄, (k.coord s + k.coord a).Point F → g F A = W.mul a b F G A B) ∧
      ((a ⊆ p ∧ b ⊆ p ∧ Disjoint a b ∧
         (k.coord b).Point G ∧ (k.coord b).Valid true B) →
        ((V a).tensorRight ((Y.grid b).X G B)).Iso ((k.coord s + k.coord a).dom true)
          ((V (a ∪ b)).freeze G B) g) := by
  apply extend (fun F A => W.mul a b F G A B) (fun _ _ _ => rfl)
  rintro ⟨ha, hb, dab, hg, hB⟩
  have ds : Disjoint (s ∪ a) b :=
    Finset.disjoint_union_left.mpr ⟨dis.mono_right hb, dab⟩
  have i := split.right ha hb dab hg hB
  rw [← k.coord_union (dis.mono_right ha)] at i ⊢
  obtain ⟨ma⟩ := m a ha
  obtain ⟨mab⟩ := m _ (Finset.union_subset ha hb)
  rw [← Finset.union_assoc, Finset.union_comm (s ∪ a)] at mab
  obtain ⟨g, j, e⟩ := (ma.tensorRight _).exists_iso (mab.freeze ds.symm hg hB) i
  exact ⟨g, e, j⟩

include dis m tail split in
/-- Modify all levels of the padded grid, retaining a splitting to
the same tail. -/
theorem exists_split :
    ∃ Z : PadGrid T C, Z.Split (k.coord s) true p Y ∧ Z.grid = V := by
  choose f ef lf using left dis m tail split
  choose g eg rg using right dis m split
  let Z : PadGrid T C := {
    grid := V
    mul := fun a b F G A B =>
      if (k.coord s + k.coord a).Point F then f a b F A G B else g a b G B F A
  }
  have em {a b F G A B} (hf : (k.coord s + k.coord a).Point F)
      (hg : (k.coord b).Point G) : Z.mul a b F G A B = W.mul a b F G A B := by
    dsimp only [Z]
    rw [ite_eq_left hf, ef a b F A hg]
  refine ⟨Z, ?_, rfl⟩
  constructor
  · intro a b F A ha hb dab hf hA
    dsimp only [Z]
    simp only [ite_eq_left hf]
    exact lf _ _ _ _ ⟨ha, hb, dab, hf, hA⟩
  · intro a b G B ha hb dab hg hB
    have e : (fun F A => Z.mul a b F G A B) = g a b G B := by
      funext F A
      by_cases hf : (k.coord s + k.coord a).Point F
      · rw [em hf hg, eg a b G B hf]
      · exact ite_eq_right hf
    rw [e]
    exact rg _ _ _ _ ⟨ha, hb, dab, hg, hB⟩
  · intro a b c F G H A B D ha hb hc dab dac dbc hf hg hh hA hB hD
    obtain ⟨ma⟩ := m a ha
    have hfg : (k.coord s + k.coord (a ∪ b)).Point (F ∪ G) := by
      rw [k.coord_union dab, ← add_assoc]
      exact ((k.apart_coord dis).padding ha hb dab).point hf hg
    have e : (Z.grid a).X F A = (W.grid a).X F A :=
      ma.point_X (by rw [k.coord_union (dis.mono_right ha)]; exact hf)
    rw [em hfg hh, em hf hg, em hf (point_union dbc hg hh), e]
    exact split.assoc ha hb hc dab dac dbc hf hg hh hA hB hD

end OAI.NumberTheory.BSD.RADCOM.C05.Sat
