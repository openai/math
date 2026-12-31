module

public import OAI.NumberTheory.Langlands.AF.Columns
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Ray.Radiant.Color
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Copies
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Glow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Pattern
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Remove
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Tensor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pattern.LensMix
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pigment
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.SbSize
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ColumnKernel
import OAI.NumberTheory.Langlands.AF.ColumnsProd
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Unary pigment and paired pattern
-/

@[expose] public section

noncomputable section

open OAI.CategoryTheory.Langlands

/-!
## DoubleColumn: Joint lifting from two columns
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open scoped Ac
open bipro
variable {C : Ac} [Abel C] {X Y A B : C} {I J : Type} [Fintype I] [Fintype J]

lemma col_clip {D : Ac} [Abel D] {F : AF C D} (he : F.Exact)
    (p : Sb (copies I X)) (U : Sb X) :
    F.columns (p ⊓ rep I U) = F.columns p ⊓ rep I (F.sub U) := by
  unfold AF.columns
  rw [he.subVia_inf]
  congr 1
  change F.columns _ = _
  rw [← F.colVia_refl,AF.colVia,rep,F.subVia_prodPi]
  simp only [AF.subVia_refl,rep]

variable [Tensor C] [TensorExact C] {f : I → Mor A X} {g : J → Mor B Y}

lemma col_descent (hf : (lift f).Monic) {p : Sb (copies J Y)} (y : J → El (A ⊗ₒ Y))
    (h : ∀ i, tuple (fun j => (f i ▷ₐ Y) (y j)) ∈ (tLeft X).columns p) :
    tuple y ∈ (tLeft A).columns p := by
  obtain ⟨Z,g,rfl⟩ := p.exists_ker_desc
  simp only [AF.columns_ker_desc _ (tLeft_exact _), Mor.mem_ker, desc_tuple] at h ⊢
  have d : Detects f ⊥ ⊥ := by
    intro x hx
    simp at hx ⊢
    exact hf.eq_zero.mp (by simp [hx])
  have d' := d.map (tRight_exact Z).leftExact
  rw [AF.sub_bot,AF.sub_bot] at d'
  apply d'
  intro i
  change (f i ▷ₐ Z) _ = 0
  simpa [tLeft,Mor.map_sum, ← Mor.seq_apply,tMap_seq_tMap] using h i

lemma col_lift (hf : (lift f).Monic) (y : I → J → El (X ⊗ₒ Y))
    (hY : ∀ j, tuple (fun i => y i j) ∈ (tRight Y).columns (lift f).range)
    (hX : ∀ i, tuple (y i) ∈ (tLeft X).columns (lift g).range) :
    ∃ x, ∀ i j, (f i ⊗ₐ g j) x = y i j := by
  simp_rw [AF.columns_range_lift _ (tRight_exact _), Mor.mem_range, lift_apply] at hY
  choose z hz using hY
  have he (i) : (fun j => (f i ▷ₐ Y) (z j)) = y i :=
    funext fun j => congrFun (tuple_injective (hz j)) i
  have h := col_descent hf (p := (lift g).range) z (fun i => (he i).symm ▸ hX i)
  rw [AF.columns_range_lift _ (tLeft_exact _), Mor.mem_range] at h
  obtain ⟨x,hx⟩ := h
  rw [lift_apply] at hx
  have hx : (fun j => (A ◁ₐ g j) x) = z := tuple_injective hx
  refine ⟨x,fun i j => ?_⟩
  rw [← he i,← hx]
  simp [← Mor.seq_apply,tMap_seq_tMap]

variable {P : Sb (copies I X)} {Q : Sb (copies J Y)}
  {U : Sb X} {V : Sb Y} {S : Sb A} {T : Sb B}

omit [Tensor C] [TensorExact C] in
private lemma cut_piece {D : Ac} [Abel D] {F : AF C D} (he : F.Exact)
    (h : P ⊓ rep I U ≤ (lift f).push S) :
    F.columns P ⊓ rep I (F.sub U) ≤ F.columns (lift (fun i => S.incl ≫ₐ f i)).range := by
  rw [← col_clip he]
  apply F.subVia_mono
  rwa [← seq_lift,Mor.range_seq,Sb.range_incl]

lemma col_cut (hf : (lift f).Monic) (hP : P ⊓ rep I U ≤ (lift f).push S)
    (hQ : Q ⊓ rep J V ≤ (lift g).push T)
    (y : I → J → El (X ⊗ₒ Y))
    (hY : ∀ j, tuple (fun i => y i j) ∈ (tRight Y).columns P ⊓ rep I (U.tensor V))
    (hX : ∀ i, tuple (y i) ∈ (tLeft X).columns Q ⊓ rep J (U.tensor V)) :
    ∃ x ∈ S.tensor T, ∀ i j, (f i ⊗ₐ g j) x = y i j := by
  have e : (lift fun i => S.incl ≫ₐ f i).Monic := by
    rw [← seq_lift]
    exact S.incl_monic.seq hf
  rw [Sb.tensor_eq_inf] at hY hX
  obtain ⟨x,hx⟩ := col_lift (g := fun j => T.incl ≫ₐ g j) e y
    (fun j => cut_piece (tRight_exact _) hP ⟨(hY j).1,rep_mono inf_le_left (hY j).2⟩)
    (fun i => cut_piece (tLeft_exact _) hQ ⟨(hX i).1,rep_mono inf_le_right (hX i).2⟩)
  refine ⟨(S.incl ⊗ₐ T.incl) x, ⟨x,rfl⟩,fun i j => ?_⟩
  rw [← Mor.seq_apply,tMap_seq_tMap,hx]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## PatternBound: A matrix sufficient condition for the mixed PP bound
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open scoped Ac
open bipro
variable {C : Ac.{0}} [Abel C] [Measured C] {X Y A B : C}

lemma sbSize_le {I : Type} [Finite I] {s : Set (I → El X)} {V : Sb (copies I X)}
    (h : ∀ x ∈ s, tuple x ∈ V) : Spike.sbSize s ≤ rk V := by
  unfold Spike.sbSize
  split
  · rename_i he
    apply rk_mono
    intro x hx
    let y := fun i => proj (fun _ : I => X) i x
    rw [show x = tuple y by simp [y]] at hx ⊢
    exact h y ((he.choose_spec _).mpr hx)
  · rw [← Sb.rk_bot (copies I X)]; exact rk_mono bot_le

variable {V : Type} {l r : Lens V} {m : Pattern l r}

lemma bound_spans {L : (l.Index → El X) → Prop} {R : (r.Index → El X) → Prop}
    {W : Sb (copies Bool X)} {Z : Sb X} {u : ℝ}
    (h : ∀ z, m.spans L R z → tuple z ∈ W) (hw : gap W (rep Bool Z) ≤ u) :
    m.Within Spike.sbSize {x | x ∈ Z} L R u := by
  unfold Pattern.Within
  rw [Spike.sbSize_eq (s := {z | ∀ i, z i ∈ {x | x ∈ Z}})
    (rep Bool Z) (fun _ => tuple_mem_rep.symm)]
  calc
    _ ≤ rk (W ⊔ rep Bool Z) := sbSize_le (by
      rintro x ⟨z,hz,hx⟩
      apply Sb.mem_sup.mpr
      refine ⟨tuple z, h _ hz, tuple (x-z),tuple_mem_rep.mpr hx,?_⟩
      exact el_ext fun i => by simp)
    _ ≤ _ := by
      rwa [← sub_le_iff_le_add', ← gap_eq]

variable [Tensor C] [TensorExact C]
  {f : l.Index → Mor A X} {g : r.Index → Mor B Y}
  {P : Sb (copies l.Index X)} {Q : Sb (copies r.Index Y)}
  {U : Sb X} {W : Sb Y} {S : Sb A} {T : Sb B}

lemma bound_col (hf : (lift f).Monic) (hP : P ⊓ rep l.Index U ≤ (lift f).push S)
    (hQ : Q ⊓ rep r.Index W ≤ (lift g).push T) {Z : Sb (X ⊗ₒ Y)} {u : ℝ}
    (hr : rate (fun i j => ∑ k, f (m.left j k) ⊗ₐ g (m.right i k)) (S.tensor T) Z ≤ u) :
    m.Within Spike.sbSize {x | x ∈ Z}
      (fun x => tuple x ∈ (tRight Y).columns P ⊓ rep _ (U.tensor W))
      (fun x => tuple x ∈ (tLeft X).columns Q ⊓ rep _ (U.tensor W)) u := by
  refine bound_spans ?_ hr
  rintro _ ⟨a,ha,hb,rfl⟩
  choose x hx e using fun j => col_cut hf hP hQ (a j) (ha j) (hb j)
  refine ⟨tuple x, tuple_mem_rep.mpr hx,?_⟩
  apply el_ext; intro i
  simp [matrix_apply,Mor.sum_apply,Pattern.apply,e]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## GlowHue: Pigment at the master
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}

namespace Glow
variable (g : Glow q χ w)

attribute [local instance] scriptScalar tensorScalar
variable [TorsionData] [TorsionLaws] [PencilExtension.{0}]

open ED.Code
open scoped ArithmeticGeometry.Langlands.Script.Scalar
variable [Phases]

def hue (c : Vect d) : Pigment (Vect d) g.master.space :=
  g.radiant.color g.root c

variable [PhaseLaws] [UnaryLaws] [InfiniteLaws]
  (c : Vect d) {l : Lens (Vect d)}

lemma detect (hl : l.Valid) : (g.hue c).Detect l :=
  fun _ => g.radiant.sees hl

section

variable [Division.Laws] {ι : Type} [Fintype ι] [DecidableEq ι]
  {ls : ι → Lens (Vect d)}

lemma vanish (hl : ∀ i, (ls i).Valid) : VanishLaw (g.hue c).col ls :=
  g.radiant.vanish (by intros; rw [g.scalar]; rfl) c hl

lemma hit (h : ∀ i, (ls i).Valid) (hl : l.Valid) : HitLaw (g.hue c).col ls l :=
  g.radiant.hit (by intros; rw [g.scalar]; rfl) c h hl

end

/-- A prior on tape, seen at every effective twist width. -/
structure Wire (A : ∀ i : g.Step, Sb (g.deck i).space) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  filtering : g.ray.Filtering A
  rk (i) : rk (A i) = max ((g.deck i).w - δ) 0

namespace Wire
variable {g} {δ} {A : ∀ i : g.Step, Sb (g.deck i).space}

lemma cost (h : g.Wire A δ) (hl : l.Valid) (hw : l.cost χ.weight < w) :
    (g.hue c).cost l (A g.root) = max ((w - δ) - l.cost χ.weight) 0 := by
  obtain ⟨i,hi⟩ := g.behind g.root (X := band l) (by rwa [g.shift_band,g.width])
  refine (g.radiant.rank hl c hi h.filtering).trans ?_
  have he := g.deck_change hi
  rw [g.width,g.shift_band] at he
  rw [h.rk]
  congr 1
  linarith

lemma trace (h : g.Wire A δ) (hl : l.Valid) (hw : 2 * l.cost χ.weight < w - δ) :
    (g.hue c).Trace l (A g.root) := by
  have := g.cost_nonneg l
  have := h.nonneg
  obtain ⟨j,hj⟩ := g.behind g.root (X := band l) (by rw [g.shift_band,g.width]; linarith)
  have ej := g.deck_change hj
  rw [g.width,g.shift_band] at ej
  obtain ⟨i,hi⟩ := g.behind j (X := band l) (by rw [g.shift_band]; linarith)
  have ei := g.deck_change hi
  rw [g.shift_band] at ei
  apply g.radiant.shadow hl c hi hj h.filtering
  rw [h.rk,h.rk,h.rk,g.width]
  rw [max_eq_left, max_eq_left, max_eq_left] <;> linarith

end Wire

end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## GlowPattern: Pattern image via paired action
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve
open scoped Ac
variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}

namespace Glow
variable (g : Glow q χ w)

variable [TorsionData] [TorsionLaws] [Division.Laws] [PencilExtension.{0}]

open ED.Code ED.Torsion
variable [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws]
  {l r : Lens (Vect d)} {A C : ∀ i : g.Step, Sb (g.deck i).space} {neg : Bool}

lemma pattern {m : Pattern l r} (hm : m.Expands neg) (hl : l.Valid) (hr : r.Valid)
    (ha : g.ray.Filtering A) (hc : g.ray.Filtering C)
    (i j : g.Step)
    (hi : g.root.val - i.val = quad l.v)
    (hj : g.root.val - j.val = quad r.v)
    (c c' : Vect d)
    {Z : Sb (g.square (g.root,g.root))} {u : ℝ}
    (hu : ∀ p t : Bool → P → K0, (∀ k, p k ∈ unary 2) → (∀ k, t k ∈ unary 2) →
      rate (g.pair.mix l.v (if neg then -r.v else r.v) p t (i,j) (g.root,g.root))
        ((A i).tensor (C j)) Z ≤ u) :
    let W := (A g.root).tensor (C g.root)
    m.Within Spike.sbSize {x | x ∈ Z}
      (fun x => bipro.tuple x ∈ (tRight _).columns (g.hue c l) ⊓ rep _ W)
      (fun x => bipro.tuple x ∈ (tLeft _).columns (g.hue c' r) ⊓ rep _ W) u := by
  have hi' : g.root.val - i.val = band l := by
    simp [hi,quad,band,Lens.width,hm.left]
  have hj' : g.root.val - j.val = band r := by
    simp [hj,quad,band,Lens.width,hm.right]
  refine bound_col (g.radiant.monic hl c hi')
    (g.radiant.line hl c hi' ha).le (g.radiant.line hr c' hj' hc).le ?_
  obtain ⟨p,t,hp,ht,e⟩ := expand_chip hm c c'
  refine le_trans (le_of_eq ?_) (hu p t hp ht)
  congr 1
  funext b b'
  rw [Ray.mix,e,map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  exact (g.paired (i,j) (g.root,g.root)
    (by simp only [hi']; exact chip_mem hl _ _) (by simp only [hj']; exact chip_mem hr _ _)).symm

end Glow
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
