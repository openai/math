module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.PEC.Surface
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PECDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.RankDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Place
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Rank
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Extend
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Check
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Hull

/-!
# Diagonal criterion for PEC

Cuts on positive diagonal widths, stable and with axis-column
detection; separate affinity where legal. Thus the lexical closure
is flat on the legal upward hull. Even mere stable extension then
agrees on that hull: compare with the flat extension using
cofinality and coinitiality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.VMark.Paint
open Sheet Pen HMat

variable {T : Tower} {C : Sheet} [C.Linear KB]

structure Pattern (s : Finset ℕ) (F : Pen T C) (ℓ : C.LocLen)
    (p : HMat ℕ → Prop) (X : HMat ℕ → C.Cut) : Prop where
  pd : F.PD s
  loc : F.IsLocal ℓ
  valid : PDOpen s p
  legal : (dpSet s p).Nonempty
  le {A : HMat ℕ} : A.DP s → X A ≤ (F.obj A).full
  axis {A : HMat ℕ} {i} {q : ℚ} {a} : A.DP s → i ∈ s → 0 < q →
    a ∈ T.H (q • diagId {i}) →
    (F.map A (A + q • diagId {i}) a).map (X A) ≤ X (A + q • diagId {i})
  detect {A : HMat ℕ} {i a b} : A.DP s → i ∈ s →
    T.Pencil (diagId {i}) a b →
    F.Detect X A (A + diagId {i}) a b
  separate : Separate s p (fun A => ℓ.obj (F.obj A) - ℓ (X A))

variable {s : Finset ℕ} {F : Pen T C} {ℓ : C.LocLen} {p : HMat ℕ → Prop}
  {X Y : HMat ℕ → C.Cut}

/-- Stable extension of a diagonal cut. -/
structure Extending (s : Finset ℕ) (F : Pen T C)
    (X Y : HMat ℕ → C.Cut) : Prop where
  stable : F.Stable Y
  dp {A : HMat ℕ} : A.DP s → Y A = X A

theorem diag_sub (h : F.PD s) : dpDom s ⊆ F.dom :=
  h.dom.symm ▸ dpDom_subset_pdDom

theorem diag_cofinal (h : F.PD s) : Cofinal F.supp (dpDom s) := by
  rw [h.supp]; exact dp_cofinal s

theorem tail_sub (h : F.PD s) : dpHull s p ⊆ F.dom :=
  h.dom.symm ▸ dpHull_subset

theorem tail_fine (h : F.PD s) (v : PDOpen s p) (ne : (dpSet s p).Nonempty) :
    (F.over (dpHull s p)).Fine :=
  ⟨h.ex.over (tail_sub h) (by rw [h.supp]; exact v.domain),
    h.linear.over (tail_sub h), ne.mono dpSet_subset⟩

namespace Pattern

variable (h : Pattern s F ℓ p X)
include h

theorem fine : (F.over (dpHull s p)).Fine :=
  tail_fine h.pd h.valid h.legal

variable [T.Laws]

private theorem raw : (F.over (dpDom s)).RawLexCut X where
  toStable := (dp_grid s).stable (fun _ h => (mem_dpDom.mp h).diag)
    h.pd.act h.pd.linear (diag_sub h.pd) (fun _ => h.le) (fun _ _ _ _ => h.axis)
  axes {i} hi := by
    obtain ⟨a,b,hp⟩ := T.exists_pencil (.axis i)
    refine ⟨1,a,b,one_pos,?_⟩
    rw [one_smul]
    exact ⟨hp,fun _ ha => h.detect ha (h.pd.supp ▸ hi) hp⟩

theorem dp {A : HMat ℕ} (ha : A.DP s) :
    F.closeCut (dpDom s) X A = X A :=
  h.raw.toStable.closeCut_apply h.pd.act (diag_sub h.pd) ha

variable [Laws] [C.Reg]

theorem lex : F.LexCut (F.closeCut (dpDom s) X) :=
  h.raw.closeCut h.pd.lex (diag_sub h.pd) (by rw [h.pd.supp]; exact dp_grid s)

theorem extending : Extending s F X (F.closeCut (dpDom s) X) :=
  ⟨h.lex.toStable,h.dp⟩

variable [ℓ.Strict]

theorem flat :
    (F.over (dpHull s p)).FlatCut (F.closeCut (dpDom s) X) := by
  let k := h.lex
  have sub : dpSet s p ⊆ F.dom := fun _ hA => diag_sub h.pd hA.1
  have hull_eq : dpHull s p = hull F.supp (dpSet s p) := by rw [h.pd.supp]; rfl
  rw [hull_eq]
  apply k.flatCut_hull h.pd.lex sub (by rw [h.pd.supp]; exact h.valid.grid)
  refine ⟨k.toStable.over sub, ?_⟩
  intro i hi
  have on := (on_diagId _).mono (Finset.singleton_subset_iff.mpr hi)
  have his : i ∈ s := h.pd.supp ▸ hi
  obtain ⟨a,b,hp⟩ := T.exists_pencil (.axis i)
  refine ⟨1,a,b,one_pos,?_⟩
  rw [one_smul]
  refine ⟨hp,?_⟩
  intro A hA
  have Bdp : (A + diagId {i}).DP s := by simpa using hA.1.step his zero_le_one
  have Cdp : (A + diagId {i} + diagId {i}).DP s := by simpa using Bdp.step his zero_le_one
  have ha := sub hA
  have hb := diag_sub h.pd Bdp
  have hc := diag_sub h.pd Cdp
  refine ⟨k.detect ha hb (.axis i) hp, (k.toStable.sub_epi_iff hb hc hp).mp ?_⟩
  have left := (k.sub h.pd.lex).lexAt ha on (.axis i) hp
  refine (left.ex_of_rank (h.loc.sub _ hb) (h.loc.sub _ hc) ?_).epi
  rw [h.loc.rank_sub k.toStable ha, h.loc.rank_sub k.toStable hc,
    h.loc.rank_sub k.toStable hb, h.dp hA.1, h.dp Cdp, h.dp Bdp]
  linarith only [h.separate hA his, h.pd.ex.rank_affine h.loc ha on (.axis i)]

theorem agree (hy : Extending s F X Y) :
    Set.EqOn (F.closeCut (dpDom s) X) Y (dpHull s p) := by
  intro A hA
  have le := hy.stable.le_cofinal h.lex h.pd.domain (diag_sub h.pd) (diag_cofinal h.pd)
    (fun _ ha => ((hy.dp ha).trans (h.dp ha).symm).le) A (tail_sub h.pd hA)
  refine le_antisymm ?_ le
  obtain ⟨B,hB,l⟩ := hA.2
  exact h.flat.le_up (hy.stable.over (tail_sub h.pd)) h.fine.toDomain
    (dpSet_subset hB) hA l ((h.dp hB.1).trans (hy.dp hB.1).symm).le

theorem flat_of_extending (hy : Extending s F X Y) :
    (F.over (dpHull s p)).FlatCut Y :=
  h.flat.congr (h.agree hy)

end Pattern

private theorem fine_quot [T.BasicLaws] [C.Coker] (h : F.Fine) (k : F.FlatCut X) :
    (F.quot X).Fine :=
  ⟨k.quot h.toEx, h.toLinear.quot k.toStable, h.nonempty⟩

variable {W : Coh} [W.Coords] {G : Pen T W.C} {x : HMat ℕ → W.G.Cut}

theorem gen_pd (hg : G.PD s) : G.gen.PD s :=
  ⟨hg.ex.gen, hg.linear.gen, hg.supp, hg.dom⟩

theorem red_pd (hg : G.PD s) (hb : G.Bun) (v d) : (G.red v d).PD s :=
  ⟨hg.ex.red v d hb, hg.linear.red v d, hg.supp, hg.dom⟩

theorem spec_extending {v : W.Place} {d} {y : HMat ℕ → W.C.Cut}
    (hx : G.gen.Stable x) (hb : G.Bun) (he : v.Extended) (hd : 0 ≤ d)
    (dp : ∀ ⦃A : HMat ℕ⦄, A.DP s → G.spec v d x A = y A) :
    Extending s (G.red v d) y (G.spec v d x) :=
  ⟨hx.spec (hx.domCut hb he) hd, fun h => dp h⟩

section
variable [Laws] [T.Laws]

theorem Pattern.pec {L : W.G.LocLen} [L.Strict]
    (h : Pattern s G.gen L p x) (hg : G.PD s) (hb : G.Bun) :
    G.PEC (dpHull s p) (G.gen.closeCut (dpDom s) x) where
  subset := tail_sub hg
  sound := ⟨tail_fine hg h.valid h.legal, fun _ ha => hb (tail_sub hg ha)⟩
  fine := h.fine
  lex := h.lex
  flat := h.flat
  quotient := fine_quot h.fine h.flat

theorem Pattern.spec_pec {v : W.Place} {d} {y : HMat ℕ → W.C.Cut} {L : W.C.LocLen} [L.Strict]
    (h : Pattern s (G.red v d) L p y) (hx : Extending s (G.red v d) y (G.spec v d x)) :
    G.SpecPEC (dpHull s p) x v d where
  fine := h.fine
  flat := h.flat_of_extending hx
  quotient := fine_quot h.fine (h.flat_of_extending hx)

end

/-- Transfer PEC to a pen equal on-domain, re-closing from diagonal data. -/
theorem reclosing [Steps] [T.Laws] {H : Pen T W.C} {D} {y : HMat ℕ → W.G.Cut}
    (h : G.PEC D x)
    (gpd : G.PD s) (pd : H.PD s) (bun : H.Bun) (he : G.EqOn H H.dom)
    (hy : (dpDom s).EqOn x y) :
    let z := H.gen.closeCut (dpDom s) y
    H.PEC D z ∧ (dpDom s).EqOn z y ∧
      ∀ v d, G.SpecPEC D x v d → H.SpecPEC D z v d := by
  intro z
  have dom : G.dom = H.dom := gpd.dom.trans pd.dom.symm
  have sub : D ⊆ H.dom := dom ▸ h.subset
  have hlex : H.gen.LexCut x := h.lex.change dom.ge he.gen
  have p := gen_pd pd
  have eq : H.dom.EqOn z x :=
    hlex.closeCut_eq p.domain p.act (diag_sub p) (diag_cofinal p) hy.symm
  have he' : (G.over D).EqOn (H.over D) D :=
    ((G.eqOn_over _).trans (he.mono sub)).trans (H.eqOn_over _).symm
  have sound : (H.over D).Sound W.Bundle := by
    have dm : Domain H.supp D := by rw [pd.supp, ← gpd.supp]; exact h.sound.toDomain
    exact ⟨⟨pd.ex.over sub dm, pd.linear.over sub, h.sound.nonempty⟩, fun _ ha => bun (sub ha)⟩
  refine ⟨?_, (eq.mono (diag_sub pd)).trans hy, fun v d k => ?_⟩
  · have flat := (h.flat.change (by exact fun _ => id) he'.gen).congr (eq.symm.mono sub)
    have fine : (H.over D).gen.Fine :=
      ⟨sound.toEx.gen, sound.toLinear.gen, sound.nonempty⟩
    exact ⟨sub,sound,fine,hlex.congr eq.symm,flat,fine_quot fine flat⟩
  · have sp : D.EqOn (G.spec v d x) (H.spec v d z) := by
      intro a ha
      unfold spec
      rw [he.obj (sub ha), eq (sub ha)]
    have flat := (k.flat.change (by exact fun _ => id) (he'.red ..)).congr sp
    have fine : ((H.over D).red v d).Fine :=
      ⟨sound.toEx.red _ _ sound.all, sound.toLinear.red .., sound.nonempty⟩
    exact ⟨fine,flat,fine_quot fine flat⟩

end OAI.NumberTheory.BSD.RADCOM.VMark.Paint
