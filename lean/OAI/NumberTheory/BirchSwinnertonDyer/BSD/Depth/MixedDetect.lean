module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MixedBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Pair

/-!
# Density test for mixed propagators

Application of `Read.Detects.ext`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

namespace BSD.Depth

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C] [CostCat C]
variable {X Y : DSeq C} {l : Label} {F : Mat X Y}

theorem Label.phi_decay (l : Label) (x y : ℝ) : l.phi x y = Read.decay (l.s y) l.K x := by
  rw [Label.phi, Read.decay, neg_div]

private theorem row_decay
    (hw : Weight (fun e => |Entry.param (fun _ => 0) e| + |(e.dx : ℝ)⁻|)
      (fun e : MEntry (fun _ : Unit => X) (fun _ => Y) => 0 + l.phi e.dx e.dy)
      (fun e => F e.y e.x))
    (i : Y.ι) : Read.Decays (weightSys.{0} C) (F i) := by
  refine ⟨l.s (Y.d i),l.K,l.pos, ?_⟩
  unfold Read.RowWt
  let I := Σ _ : Unit, X.ι
  apply WSys.Good.glue (fun j : I => 0 ≤ X.d j.2)
  · apply of_weight
    let t (j : {j : I // 0 ≤ X.d j.2}) :
        MEntry (fun _ : Unit => X) (fun _ => Y) := ⟨(),j.val.2,i⟩
    have hz (j : {j : I // 0 ≤ X.d j.2}) : (X.d j.val.2 : ℝ)⁻ = 0 :=
      negPart_eq_zero.mpr (Int.cast_nonneg j.property)
    have h := hw.reindex t
    simp only [t, Entry.param, Entry.dx, Entry.dy, abs_zero, zero_add, hz, add_zero, Label.phi_decay] at h
    simp only [Read.positive, abs_zero, zero_add]
    exact (h.mono (((Poly.refl _).add (Poly.const _ _)).abs)).congr fun j => (_root_.ite_eq_left j.property).symm
  · apply of_weight
    simp only [Read.positive]
    exact ScaledWeight.zero.congr fun j => (_root_.ite_eq_right j.property).symm

theorem MixedBound.decays (hf : MixedBound l F) (i : Y.ι) :
    Read.Decays (weightSys.{0} C) (F i) :=
  row_decay hf.entries.weight i

theorem DBound.pdecays (hf : PBound l F) (i : Y.ι) :
    Read.Decays (weightSys.{0} C) (F i) :=
  row_decay (hf.entries.weight.mono ((Poly.refl _).of_le' fun _ =>
    le_add_of_nonneg_right (abs_nonneg _))) i

namespace Read.Detects
variable {B : Book X}

theorem mat_ext (hd : Detects (weightSys.{0} C) B) {F G : Mat X Y}
    (hf : ∀ i, Decays (weightSys.{0} C) (F i))
    (hg : ∀ i, Decays (weightSys.{0} C) (G i))
    (h : ∀ s i, ∃ v, Pairing (B.col s) (F i) v ∧ Pairing (B.col s) (G i) v) :
    F = G := by
  ext i j
  choose v hv₁ hv₂ using h
  have e : F i = G i :=
    hd.ext (hf i) (hg i) (F := fun s => v s i) (fun s => hv₁ s i) (fun s => hv₂ s i)
  exact congrFun e j

theorem prop_ext (hd : Detects (weightSys.{0} C) B) {f g : X.prop ⟶ Y.prop}
    (h : ∀ s, ∃ (n : ℤ) (c : (DSeq.single n (B.dom s)).prop ⟶ X.prop),
      (∀ i, c i () = B.col s i) ∧ c ≫ f = c ≫ g) : f = g := by
  obtain ⟨_,hf⟩ := f.pbound
  obtain ⟨_,hg⟩ := g.pbound
  refine MatSystem.hom_ext (hd.mat_ext hf.pdecays hg.pdecays fun s i => ?_)
  obtain ⟨_,c,hc,e⟩ := h s
  rw [← funext hc]
  exact ⟨_,c.hasSum f i (),by rw [e]; exact c.hasSum g i ()⟩


theorem mixed_ext [Linear ℝ C] [CostLinear ℝ C]
    (hd : Detects (weightSys.{0} C) B) {f g : X.mixed ⟶ Y.mixed}
    (h : ∀ s, ∃ (n : ℤ) (c : (DSeq.single n (B.dom s)).mixed ⟶ X.mixed),
      (∀ i, c i () = B.col s i) ∧ c ≫ f = c ≫ g) : f = g := by
  obtain ⟨_,hf⟩ := f.mixedBound
  obtain ⟨_,hg⟩ := g.mixedBound
  refine MatSystem.hom_ext (hd.mat_ext hf.decays hg.decays fun s i => ?_)
  obtain ⟨_,c,hc,e⟩ := h s
  rw [← funext hc]
  exact ⟨_,c.hasSum f i (),by rw [e]; exact c.hasSum g i ()⟩

end Read.Detects

section Rows

variable {I : Type} {X Y : I → DSeq C} {u : I → ℝ} {k : I → Label} {F : ∀ i, Mat (X i) (Y i)}

/-- Assemble a matrix from row estimates. -/
theorem pwt_rows (hx : Format u (fun i => (X i).toShape))
    (hy : Format u (fun i => (Y i).toShape)) (hk : Regular u k)
    (hr : Read.RowWt (weightSys C)
      (fun p : Σ i, (Y i).ι => |u p.1| + ell ((Y p.1).d p.2))
      (fun p => (k p.1).s ((Y p.1).d p.2)) (fun p => (k p.1).K) (fun p => F p.1 p.2)) :
    PWt u k (fun _ => 0) F := by
  refine ⟨hx,hy,hk,?_⟩
  simp only [zero_add, Label.phi_decay]
  unfold Read.RowWt at hr
  exact (hr.reindex (fun e : MEntry X Y => ⟨⟨e.i,e.y⟩,e.x⟩)).mono
    (((Entry.poly u).abs.add (Entry.moderate_y u).ell).abs.add (Entry.moderate_x u).ell)

theorem pwt_row {Z : I → C} {d : I → ℤ} {r : ∀ i, Read.Row (X i) (Z i)}
    (hx : Format u (fun i => (X i).toShape)) (hk : Regular u k)
    (hr : Read.RowWt (weightSys C) u (fun i => (k i).s (d i)) (fun i => (k i).K) r) :
    PWt (Y := fun i => DSeq.single (d i) (Z i)) u k (fun _ => 0)
      (fun i => Mat.of fun _ => r i) := by
  refine ⟨hx,.single ..,hk,?_⟩
  simp only [zero_add, Label.phi_decay]
  unfold Read.RowWt at hr
  let Y := fun i => DSeq.single (d i) (Z i)
  exact (hr.reindex (fun e : MEntry X Y => ⟨e.i,e.x⟩)).mono
    ((Entry.poly u).abs.add (Entry.moderate_x u).ell)

end Rows
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
