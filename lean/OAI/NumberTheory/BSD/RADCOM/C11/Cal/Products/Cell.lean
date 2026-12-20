module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Guard
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Layer
import OAI.NumberTheory.BSD.RADCOM.C11.World.Letter
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeEmbed
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box

-- Primary slope on cells of an adaptive appendix.

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
namespace ProdStep
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Complete] {W : C.Ob}
variable {J I : Type} [Fintype J] [Fintype I]
variable (a : FChain (W.word J).Lat) (b : a.ι → FChain W.Lat)
variable (e : J ⊕ Unit ≃ I)

lemma mass_append [C.PureRects] [C.ProductLength] (i j) :
    (a.wordAppend b e).mass ⟨i,j⟩ = a.mass i * (b i).mass j :=
  a.mass_append b _ (W.wordSplit_iso e).inv ⟨i,j⟩

omit [C.Length] [C.Complete] in
lemma sum_append {M : Type*} [AddCommMonoid M] (f : (a.wordAppend b e).ι → M) :
    ∑ k, f k = ∑ i, ∑ j, f ⟨i,j⟩ :=
  a.append_sum b _ _ f

variable [C.PureRects] [C.ProductLength]

lemma strict_append (h : a.Strict) (k : ∀ i, (b i).Strict) :
    (a.wordAppend b e).Strict := by
  rintro ⟨i,j⟩
  apply lt_of_le_of_ne ((a.wordAppend b e).le _)
  have m : 0 < (a.wordAppend b e).mass ⟨i,j⟩ := by
    rw [mass_append]
    exact mul_pos (h.mass_pos i) ((k i).mass_pos j)
  intro E
  rw [FChain.mass, E, sub_self] at m
  exact lt_irrefl _ m

lemma means_append (c : Deg (W.word J).Lat ℝ) (d : Deg W.Lat ℝ) (f : Deg (W.word I).Lat ℝ)
    (st : (a.wordAppend b e).Strict) (i j) (deg :
      f.deg ((a.wordAppend b e).hi ⟨i,j⟩) - f.deg ((a.wordAppend b e).lo ⟨i,j⟩) =
        (b i).mass j * (c.deg (a.hi i) - c.deg (a.lo i)) +
          a.mass i * (d.deg ((b i).hi j) - d.deg ((b i).lo j))) :
    f.means (a.wordAppend b e) ⟨i,j⟩ = c.means a i + d.means (b i) j := by
  apply mul_left_cancel₀ (st.mass_pos ⟨i,j⟩).ne'
  rw [← smul_eq_mul, Deg.mass_smul_means, deg, mass_append, ← c.mass_smul_means,
    ← d.mass_smul_means, smul_eq_mul, smul_eq_mul]
  ring

-- Boxed cell formula as also in #97 Power.PowerFacts (there for slices).
omit [C.Complete] [C.PureRects] [C.ProductLength] in
private lemma lex {X Y Z : C.Ob} {c : Chart X.columnShell ℝ}
    {d : Chart Y.columnShell ℝ} {f : Chart Z.columnShell ℝ}
    {w : C.Arr} {on : w :ₒ Z ⟶ X * Y} {iso : w.Iso}
    (h : c.Boxed d f (columnBox on iso)) (dd : d.Law) (hf : f.Law) (cols : f.Columns)
    {x₀ x₁ y₀ y₁ : C.Cut} (a₀ : c.Reg X.oneCol x₀) (a₁ : c.Reg X.oneCol x₁)
    (al : x₀ ≤ x₁) (b₀ : d.Reg Y.oneCol y₀) (b₁ : d.Reg Y.oneCol y₁)
    {z₀ z₁ : C.Cut} (lo : z₀ = w.inv.map (x₀ * Y.full ⊔ x₁ * y₀))
    (hi : z₁ = w.inv.map (x₀ * Y.full ⊔ x₁ * y₁)) :
    f.Reg Z.oneCol z₀ ∧ f.Reg Z.oneCol z₁ ∧
    f.deg Z.oneCol z₁ - f.deg Z.oneCol z₀ =
      (len y₁ - len y₀) * (c.deg X.oneCol x₁ - c.deg X.oneCol x₀) +
      (len x₁ - len x₀) * (d.deg Y.oneCol y₁ - d.deg Y.oneCol y₀) := by
  have g := (cols.isom_columnBox hf on iso).inv hf
  have t : d.Reg Y.oneCol Y.full := dd.full trivial
  have r := h.reg_mul a₀ t
  have l := hf.sup r (h.reg_mul a₁ b₀)
  have u := hf.sup r (h.reg_mul a₁ b₁)
  rw [lo, hi, g.deg_map hf l, g.deg_map hf u]
  refine ⟨g.map hf l, g.map hf u, ?_⟩
  linear_combination
    h.cell a₀ a₁ al b₀ t (dd.le b₀) - h.cell a₀ a₁ al b₁ t (dd.le b₁)

lemma primary_append [DecidableEq I] [Nonempty I] [DecidableEq J] [Nonempty J]
    {U : Type} {w : Words W U} (hw : w.Law) (p : J → U) (q : U)
    (st : (a.wordAppend b e).Strict)
    (ha : (w.chart p).single.ChainReg a)
    (hb : ∀ i, (w.letter q).single.ChainReg (b i)) :
    let d := (w.chart (appendFn p q e)).single
    d.ChainReg (a.wordAppend b e) ∧
      ∀ i j, d.means (a.wordAppend b e) ⟨i,j⟩ =
        (w.chart p).single.means a i + (w.letter q).single.means (b i) j := by
  have hbxd := hw.boxed_append e (appendFn p q e)
  rw [show appendFn p q e ∘ e ∘ Sum.inl = p from funext (appendFn_inl p q e),
    appendFn_inr] at hbxd
  have cell i j := lex hbxd (hw.law_letter q) (hw.law _) (hw.columns _)
    (ha.lo i) (ha.hi i) (a.le i) ((hb i).lo j) ((hb i).hi j)
    (z₀ := ((a.wordAppend b e).lo ⟨i,j⟩).val) (z₁ := ((a.wordAppend b e).hi ⟨i,j⟩).val)
    rfl rfl
  exact ⟨⟨fun k => (cell k.1 k.2).1, fun k => (cell k.1 k.2).2.1⟩,
    fun i j => means_append a b e _ _ _ st i j (cell i j).2.2⟩

end ProdStep
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
