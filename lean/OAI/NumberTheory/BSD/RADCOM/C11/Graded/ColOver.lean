module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Ultra
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Endpoint
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCols
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnBox
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnSide

/-!
# Ultraproduct column links

Operations compatible with column frames. See also `OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCols`
for canonical stacks.
-/

public section
open Filter
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

variable {ι : Type*} {U : Ultrafilter ι} [Small.{1} ι] [UPTheory]
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}
variable {F : (UP U C).Map D} {l m n k : F.UPLink}
variable {x y : ∀ i, (C i).Ob} {X Y : D.Ob}

namespace Endpoints

theorem id (h : l.Endpoints x X) : l.Arr l (fun i => (x i).id) X.id := by
  rw [← h.tgt]
  exact .id_of _ h.src

theorem plus (h : l.Endpoints x X) (g : m.Endpoints y Y) :
    (l.plus m).Endpoints (fun i => x i ⊞ y i) (X ⊞ Y) where
  src := by
    filter_upwards [h.src, g.src] with i h₁ h₂
    rw [← h₁, ← h₂]
    rfl
  tgt := by rw [← h.tgt, ← g.tgt]; rfl

theorem inl (h : l.Endpoints x X) (g : m.Endpoints y Y) :
    l.Arr (l.plus m) (fun i => (x i).inl (y i)) (X.inl Y) := by
  rw [← h.tgt, ← g.tgt]
  apply (Arr.inl l m).congr
  filter_upwards [h.src, g.src] with i h₁ h₂
  rw [← h₁, ← h₂]

theorem inr (h : l.Endpoints x X) (g : m.Endpoints y Y) :
    m.Arr (l.plus m) (fun i => (x i).inr (y i)) (X.inr Y) := by
  rw [← h.tgt, ← g.tgt]
  apply (Arr.inr l m).congr
  filter_upwards [h.src, g.src] with i h₁ h₂
  rw [← h₁, ← h₂]

theorem fst (h : l.Endpoints x X) (g : m.Endpoints y Y) :
    (l.plus m).Arr l (fun i => (x i).fst (y i)) (X.fst Y) := by
  rw [← h.tgt, ← g.tgt]
  apply (Arr.fst l m).congr
  filter_upwards [h.src, g.src] with i h₁ h₂
  rw [← h₁, ← h₂]

theorem snd (h : l.Endpoints x X) (g : m.Endpoints y Y) :
    (l.plus m).Arr m (fun i => (x i).snd (y i)) (X.snd Y) := by
  rw [← h.tgt, ← g.tgt]
  apply (Arr.snd l m).congr
  filter_upwards [h.src, g.src] with i h₁ h₂
  rw [← h₁, ← h₂]

end Endpoints

variable {a : ∀ i, (x i).Col} {A : X.Col} {e : ∀ i, A.I ≃ (a i).I}


namespace ColOver

variable (h : l.ColOver m a A e)
include h

theorem base : l.Endpoints x X :=
  ⟨h.baseSrc, h.baseTgt⟩

theorem ends : m.Endpoints (fun i => (a i).total) A.total :=
  ⟨h.src, h.tgt⟩

set_option linter.unusedSectionVars false in
theorem card (i) : Nat.card (a i).I = Nat.card A.I :=
  Nat.card_congr (e i).symm

end ColOver

namespace Col

variable (h : l.Col m a A)
include h

theorem base : l.Endpoints x X :=
  h.choose_spec.base

theorem ends : m.Endpoints (fun i => (a i).total) A.total :=
  h.choose_spec.ends

theorem card (i) : Nat.card (a i).I = Nat.card A.I :=
  h.choose_spec.card i

end Col

theorem ColOver.col (h : l.ColOver m a A e) : l.Col m a A := ⟨_, h⟩

theorem ColOver.stacked (h : l.ColOver m a A e) :
    Stacked (fun _ => l) (fun i => (a i).stack.reindex (e i)) A.stack m where
  part_src j := h.base.src.mono fun i hi => hi.trans ((a i).part (e i j)).symm
  part_tgt j := h.base.tgt.trans (A.part j).symm
  src := h.src
  tgt := h.tgt
  inc := h.inc

namespace Endpoints

theorem exists_colOver (h : l.Endpoints x X) (a : ∀ i, (x i).Col) (A : X.Col)
    (e : ∀ i, A.I ≃ (a i).I) : ∃ m, l.ColOver m a A e := by
  obtain ⟨m,-,-,hm⟩ := exists_stack (fun _ => l)
    (fun i => (a i).stack.reindex (e i)) A.stack
    (fun j => h.src.mono fun i hi => hi.trans ((a i).part (e i j)).symm)
    (fun j => h.tgt.trans (A.part j).symm)
  exact ⟨m,h.src,h.tgt,hm.src,hm.tgt,hm.inc,hm.pr⟩

theorem exists_col (h : l.Endpoints x X) (A : X.Col) :
    ∃ m, l.Col m (fun i => (x i).colsCol A.I) A := by
  obtain ⟨m, hm⟩ := h.exists_colOver (fun i => (x i).colsCol A.I) A (fun _ => .refl _)
  exact ⟨_, hm.col⟩

theorem colOver_one (h : l.Endpoints x X) :
    l.ColOver l (fun i => (x i).oneCol) X.oneCol (fun _ => .refl _) :=
  ⟨h.src,h.tgt,h.src,h.tgt,fun _ => h.id,fun _ => h.id⟩

theorem col_one (h : l.Endpoints x X) :
    l.Col l (fun i => (x i).oneCol) X.oneCol :=
  h.colOver_one.col

theorem colOver_cols (h : l.Endpoints x X) (I : Type) [Finite I] :
    l.ColOver (l.cols I) (fun i => (x i).colsCol I) (X.colsCol I) (fun _ => .refl _) where
  baseSrc := h.src
  baseTgt := h.tgt
  src := h.src.mono fun i hi => by rw [← hi]; rfl
  tgt := by rw [← h.tgt]; rfl
  inc j := by
    -- indices do not depend on base object
    change l.Arr _ (fun i => ((x i).colsStack I).inc j) ((X.colsStack I).inc j)
    rw [← h.tgt]
    exact ((stacked_cols I l).inc j).congr (h.src.mono fun _ hi => by rw [← hi])
  pr j := by
    change (l.cols I).Arr l (fun i => ((x i).colsStack I).pr j) ((X.colsStack I).pr j)
    rw [← h.tgt]
    exact ((stacked_cols I l).pr j).congr (h.src.mono fun _ hi => by rw [← hi])

theorem col_cols (h : l.Endpoints x X) (I : Type) [Finite I] :
    l.Col (l.cols I) (fun i => (x i).colsCol I) (X.colsCol I) :=
  (h.colOver_cols I).col

end Endpoints

theorem ColOver.same (h : l.ColOver m a A e) (hl : l.Same k) (hm : m.Same n) :
    k.ColOver n a A e where
  baseSrc := (hl.src.and h.base.src).mono fun _ hi => hi.1.symm.trans hi.2
  baseTgt := hl.tgt.symm.trans h.base.tgt
  src := (hm.src.and h.src).mono fun _ hi => hi.1.symm.trans hi.2
  tgt := hm.tgt.symm.trans h.tgt
  inc j := (h.inc j).same hl hm
  pr j := (h.pr j).same hm hl

theorem Col.same (h : l.Col m a A) (hl : l.Same k) (hm : m.Same n) :
    k.Col n a A :=
  (h.choose_spec.same hl hm).col

section Plus

variable {b : ∀ i, (x i).Col} {B : X.Col} {d : ∀ i, B.I ≃ (b i).I}

theorem ColOver.plus (h : l.ColOver m a A e) (g : l.ColOver n b B d) :
    l.ColOver (m.plus n) (fun i => (a i).plus (b i)) (A.plus B)
      (fun i => Equiv.sumCongr (e i) (d i)) where
  baseSrc := h.base.src
  baseTgt := h.base.tgt
  src := (h.ends.plus g.ends).src
  tgt := (h.ends.plus g.ends).tgt
  inc
    | .inl j => (h.ends.inl g.ends).comp (h.inc j)
    | .inr j => (h.ends.inr g.ends).comp (g.inc j)
  pr
    | .inl j => (h.pr j).comp (h.ends.fst g.ends)
    | .inr j => (g.pr j).comp (h.ends.snd g.ends)

theorem Col.plus (h : l.Col m a A) (g : l.Col n b B) :
    l.Col (m.plus n) (fun i => (a i).plus (b i)) (A.plus B) :=
  (h.choose_spec.plus g.choose_spec).col

theorem ColOver.compare (h : l.ColOver m a A e) {d : ∀ i, A.I ≃ (b i).I}
    (g : l.ColOver n b A d) :
    m.Arr n (fun i => ((a i).stack.reindex (e i)).compare ((b i).stack.reindex (d i)))
      A.total.id := by
  change m.Arr _ _ A.stack.total.id
  rw [← Stack.compare_self]
  simp only [Stack.compare_eq_desc]
  exact h.stacked.desc_of g.src g.tgt g.inc

end Plus

section Repart

variable {f : ∀ i, (C i).Arr} {g : D.Arr}
  (hf : ∀ i, f i :ₒ y i ⟶ x i) (hi : ∀ i, (f i).Iso)
  (hg : g :ₒ Y ⟶ X) (hj : g.Iso)

theorem ColOver.repart (h : l.ColOver m a A e) (hfg : k.Arr l f g) :
    k.ColOver m (fun i => (a i).repart (hf i) (hi i)) (A.repart hg hj) e where
  baseSrc := hfg.host.mono fun i hi => hi.src.symm.trans (hf i).src
  baseTgt := hfg.src.symm.trans hg.src
  src := h.src
  tgt := h.tgt
  inc j := (h.inc j).comp hfg
  pr j := (hfg.inv (.of_forall hi)).comp (h.pr j)

theorem Col.repart (h : l.Col m a A) (hfg : k.Arr l f g) :
    k.Col m (fun i => (a i).repart (hf i) (hi i)) (A.repart hg hj) :=
  (h.choose_spec.repart hf hi hg hj hfg).col

end Repart

section Tensor

variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
  [∀ i, (C i).Reg] [D.Tensor] [F.Sym]

theorem Endpoints.tensor (h : l.Endpoints x X) (g : k.Endpoints y Y) :
    (l*k).Endpoints (fun i => x i * y i) (X * Y) where
  src := by
    filter_upwards [h.src, g.src] with i h₁ h₂
    rw [← h₁, ← h₂]
    rfl
  tgt := by rw [← h.tgt, ← g.tgt]; rfl

theorem ColOver.tensorLeft (h : l.ColOver m a A e) (g : k.Endpoints y Y) :
    (k*l).ColOver (k*m) (fun i => (a i).tensorLeft (y i)) (A.tensorLeft Y) e where
  baseSrc := (g.tensor h.base).src
  baseTgt := (g.tensor h.base).tgt
  src := (g.tensor h.ends).src
  tgt := (g.tensor h.ends).tgt
  inc j := g.id.mul (h.inc j)
  pr j := g.id.mul (h.pr j)

theorem Col.tensorLeft (h : l.Col m a A) (g : k.Endpoints y Y) :
    (k*l).Col (k*m) (fun i => (a i).tensorLeft (y i)) (A.tensorLeft Y) :=
  (h.choose_spec.tensorLeft g).col

theorem ColOver.tensorRight (h : l.ColOver m a A e) (g : k.Endpoints y Y) :
    (l*k).ColOver (m*k) (fun i => (a i).tensorRight (y i)) (A.tensorRight Y) e where
  baseSrc := (h.base.tensor g).src
  baseTgt := (h.base.tensor g).tgt
  src := (h.ends.tensor g).src
  tgt := (h.ends.tensor g).tgt
  inc j := (h.inc j).mul g.id
  pr j := (h.pr j).mul g.id

theorem Col.tensorRight (h : l.Col m a A) (g : k.Endpoints y Y) :
    (l*k).Col (m*k) (fun i => (a i).tensorRight (y i)) (A.tensorRight Y) :=
  (h.choose_spec.tensorRight g).col

variable {b : ∀ i, (y i).Col} {B : Y.Col} {d : ∀ i, B.I ≃ (b i).I}

theorem ColOver.tensor (h : l.ColOver m a A e) (g : k.ColOver n b B d) :
    (l*k).ColOver (m*n) (fun i => (a i).tensor (b i)) (A.tensor B)
      (fun i => Equiv.prodCongr (e i) (d i)) where
  baseSrc := (h.base.tensor g.base).src
  baseTgt := (h.base.tensor g.base).tgt
  src := (h.ends.tensor g.ends).src
  tgt := (h.ends.tensor g.ends).tgt
  inc j := (h.inc j.1).mul (g.inc j.2)
  pr j := (h.pr j.1).mul (g.pr j.2)

theorem Col.tensor (h : l.Col m a A) (g : k.Col n b B) :
    (l*k).Col (m*n) (fun i => (a i).tensor (b i)) (A.tensor B) :=
  (h.choose_spec.tensor g.choose_spec).col

variable {o : F.UPLink} {z : ∀ i, (C i).Ob} {Z : D.Ob}
  {f : ∀ i, (C i).Arr} {p : D.Arr}
  (hf : ∀ i, f i :ₒ z i ⟶ x i * y i) (hi : ∀ i, (f i).Iso)
  (hp : p :ₒ Z ⟶ X * Y) (hj : p.Iso)

theorem Col.box (h : l.Col m a A) (g : k.Col n b B) (hfp : o.Arr (l*k) f p) :
    o.Col (m*n)
      (fun i => (columnBox (hf i) (hi i)).box (a i) (b i)) ((columnBox hp hj).box A B) :=
  (h.tensor g).repart hf hi hp hj hfp

end Tensor

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
