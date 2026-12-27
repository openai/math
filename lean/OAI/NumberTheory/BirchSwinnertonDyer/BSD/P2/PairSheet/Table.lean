module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LatTerm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.SheetBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory SharedCat
attribute [local instance 2000] Preorder.smallCategory

variable {C C' : Type*} [Category* C] [Abelian C] [Length C]
  [Category* C'] [Abelian C'] [Length C']
variable (W : PairSheet C) (V : PairSheet C')

@[expose] public def table (D : Pole × Pole) (t : LatTerm (Pole × Pole)) : ℝ :=
  size (t.eval (W.lower D))

-- We compare W(D-σ) with V(D).
structure Compares (σ : Pole × Pole) (c : ℝ) : Prop where
  x0 : σ.1.width = 0
  y0 : σ.2.width = 0
  pos : 0 < c
  tables D t : c * W.table (D-σ) t = V.table D t

variable {W V} {σ D E : Pole × Pole} {c : ℝ}

namespace Compares

variable (h : W.Compares V σ c)

def R (_ : W.Compares V σ c) (D : Pole × Pole)
    (A : Subobject (W.obj (D-σ))) (B : Subobject (V.obj D)) :=
  (A,B) ∈ closure (Set.range fun t : LatTerm (Pole × Pole) =>
    (t.eval (W.lower (D-σ)), t.eval (V.lower D)))


lemma low (D M) : h.R D (W.lower (D-σ) M) (V.lower D M) :=
  subset_closure ⟨.atom M,rfl⟩

lemma top (D) : h.R D ⊤ ⊤ := by simpa using h.low D 0

section
variable {h} {A A' : Subobject (W.obj (D-σ))} {B B' : Subobject (V.obj D)}

lemma R.inf (a : h.R D A B) (b : h.R D A' B') : h.R D (A ⊓ A') (B ⊓ B') := by
  refine map_mem_closure₂ (f := (· ⊓ ·)) (x := (A,B)) (y := (A',B'))
    ((continuous_fst.fst.inf continuous_snd.fst).prodMk
      (continuous_fst.snd.inf continuous_snd.snd)) a b ?_
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
  exact ⟨s ⊓ t, rfl⟩

lemma R.sup (a : h.R D A B) (b : h.R D A' B') : h.R D (A ⊔ A') (B ⊔ B') := by
  refine map_mem_closure₂ (f := (· ⊔ ·)) (x := (A,B)) (y := (A',B'))
    ((continuous_fst.fst.sup continuous_snd.fst).prodMk
      (continuous_fst.snd.sup continuous_snd.snd)) a b ?_
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
  exact ⟨s ⊔ t, rfl⟩

lemma R.size_eq (a : h.R D A B) : c * size A = size B := by
  change (A,B) ∈ {p | c * size p.1 = size p.2}
  refine (isClosed_eq (continuous_const.mul (continuous_size.comp continuous_fst))
    (continuous_size.comp continuous_snd)).closure_subset ?_
  rw [R] at a
  refine closure_mono ?_ a
  rintro _ ⟨t,rfl⟩
  exact h.tables D t


lemma R.gap (a : h.R D A B) (b : h.R D A' B') : c * dist A A' = dist B B' := by
  simp only [LengthLattice.dist_eq, mul_sub, (a.sup b).size_eq, (a.inf b).size_eq]

lemma R.eq (a : h.R D A B) (b : h.R D A' B') : A = A' ↔ B = B' := by
  symm
  rw [← dist_eq_zero, ← a.gap b, mul_eq_zero, or_iff_right h.pos.ne', dist_eq_zero]

lemma R.le (a : h.R D A B) (b : h.R D A' B') : A ≤ A' ↔ B ≤ B' := by
  rw [← inf_eq_left, ← inf_eq_left]
  exact (a.inf b).eq a

omit [Length C] in
lemma push_eval (W : PairSheet C) (g : D ≤ E) (t : LatTerm (Pole × Pole)) :
    (t.eval (W.lower D)).push (W.incl g) =
      (t.map (fun p => E-D + (p ⊔ 0))).eval (W.lower E) := by
  rw [LatTerm.map_eval _ (Subobject.push_inf _) (Subobject.push_sup _), LatTerm.eval_map]
  congr 1
  funext p
  change (W.cut (inf_le_right : (D - p) ⊓ D ≤ D)).push _ =
    W.cut (inf_le_right : (E - (E-D + (p ⊔ 0))) ⊓ E ≤ E)
  rw [W.push_cut]
  apply W.cut_congr
  rw [← sub_sub, sub_sub_cancel, sub_sup, sub_zero]
  exact (inf_eq_left.mpr (inf_le_right.trans g)).symm

lemma move {X Y X' Y' T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {x : X} {y : Y}
    {s : T → X × Y} {s' : T → X' × Y'}
    {f : X → X'} {g : Y → Y'}
    (a : (x,y) ∈ closure (Set.range s))
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, (f (s t).1, g (s t).2) ∈ Set.range s') :
    (f x, g y) ∈ closure (Set.range s') := by
  refine map_mem_closure (x := (x,y)) ((hf.comp continuous_fst).prodMk (hg.comp continuous_snd)) a ?_
  rintro _ ⟨t,rfl⟩
  exact h t

lemma R.push (a : h.R D A B) (g : D ≤ E) :
    h.R E (A.push (W.incl (sub_le_sub_right g σ))) (B.push (V.incl g)) := by
  unfold R at a ⊢
  refine move a (continuous_push _) (continuous_push _) ?_
  intro t
  dsimp
  rw [push_eval, push_eval, sub_sub_sub_cancel_right]
  exact ⟨_,rfl⟩
end

variable [Length.Complete C] [Length.Complete C']

lemma infs {ι : Sort*} {f : ι → Subobject (W.obj (D-σ))} {g : ι → Subobject (V.obj D)}
    (a : ∀ i, h.R D (f i) (g i)) : h.R D (⨅ i, f i) (⨅ i, g i) := by
  classical
  let f' (i : PLift ι) := f i.down
  let g' (i : PLift ι) := g i.down
  rw [← (Equiv.plift.iInf_comp (g := f)), ← (Equiv.plift.iInf_comp (g := g))]
  refine isClosed_closure.mem_of_tendsto
    ((tendsto_finset_inf f').prodMk_nhds (tendsto_finset_inf g')) (.of_forall ?_)
  intro s
  change h.R D (s.inf f') (s.inf g')
  induction s using Finset.induction_on with
  | empty => simpa using h.top D
  | insert i s _ b =>
    rw [Finset.inf_insert, Finset.inf_insert]
    exact (a i.down).inf b


lemma van (D p) : h.R D (W.vanish (D-σ) p) (V.vanish D p) := by
  rw [vanish_eq, vanish_eq]
  exact h.infs fun _ => h.infs fun _ => h.infs fun _ =>
    (h.low D _).sup (h.low D _)

lemma ker (D P) : h.R D (W.kernel (D-σ) P) (V.kernel D P) :=
  (h.van D _).inf (h.low D _)


include h in
lemma guard (g : W.HasGuard) : V.HasGuard := by
  intro P Q Y split
  filter_upwards [(tendsto_sub_wideRects σ).eventually (g split)] with D hg
  exact ((h.low D _).le ((h.ker D P).sup (h.ker D Q))).mp hg

omit [Length.Complete C] [Length.Complete C'] in
lemma swaps (h : W.Compares V σ c) : W.swap.Compares V.swap σ.swap c where
  x0 := h.y0
  y0 := h.x0
  pos := h.pos
  tables D t := by
    have a := h.tables D.swap (t.map Prod.swap)
    rw [table, table, LatTerm.eval_map, LatTerm.eval_map] at a
    exact a

lemma sharp (h : W.Compares V σ c) {r} (g : W.IsSharp r) : V.IsSharp (c*r) where
  lengths D := by
    rw [← size_top, ← (h.top D).size_eq, size_top, g.lengths]
    simp [h.x0, h.y0, mul_assoc]
  nullLength b sm n D := by
    rw [← (h.van D _).size_eq, g.nullLength b sm n]
    simp [h.x0, h.y0, mul_assoc]
  pullback := by
    intro p b sm D E le
    apply Subobject.push_injective (V.incl le)
    rw [Subobject.push_pull, ← Subobject.push_top]
    refine (((h.top E).push le).inf (h.van D p) |>.eq ((h.van E p).push le)).mp ?_
    rw [Subobject.push_top, ← Subobject.push_pull, g.pullback b sm]
  eventualLength b sm co := by
    filter_upwards [(tendsto_sub_wideRects σ).eventually (g.eventualLength b sm co)] with D hd
    rw [← (h.van D _).size_eq, hd]
    simp [Rx.B, h.x0, h.y0, mul_assoc]
  guardRule := h.guard g.guardRule
  guardSwap := h.swaps.guard g.guardSwap


end Compares


public lemma IsSharp.from_tables_mul [Length.Complete C] [Length.Complete C'] {r}
    (g : W.IsSharp r) (pos : 0 < c) (h : ∀ D t, V.table D t = c * W.table D t) :
    V.IsSharp (c*r) :=
  (show W.Compares V 0 c from ⟨by simp, by simp, pos, fun D t => by rw [sub_zero, h]⟩).sharp g

public lemma IsSharp.from_tables [Length.Complete C] [Length.Complete C'] {r}
    (g : W.IsSharp r) (h : ∀ D, W.table D = V.table D) : V.IsSharp r :=
  by simpa using g.from_tables_mul (V:=V) one_pos (fun _ _ => by rw [h,one_mul])


@[expose] public def translate (W : PairSheet C) (σ : Pole × Pole) : PairSheet C :=
  W.reindex (· - σ) (fun _ _ => inf_sub ..)

public lemma table_translate (W : PairSheet C) (σ D) :
    (W.translate σ).table D = W.table (D-σ) := by
  have eq : (W.translate σ).lower D = W.lower (D-σ) := by
    funext p
    unfold translate
    change ((W.reindex (· - σ) (fun _ _ => inf_sub ..)).cut (inf_le_right : (D-p) ⊓ D ≤ D))
      = W.cut (inf_le_right : (D-σ-p) ⊓ (D-σ) ≤ D-σ)
    rw [Sheet.reindex_cut]
    apply W.cut_congr
    rw [inf_sub, sub_right_comm]
  funext t
  exact congrArg (fun f => size (t.eval f)) eq

public lemma IsSharp.translate [Length.Complete C] {r}
    (g : W.IsSharp r) (x : σ.1.width = 0) (y : σ.2.width = 0) : (W.translate σ).IsSharp r :=
  by simpa using (show W.Compares (W.translate σ) σ 1 from
    ⟨x,y,one_pos,by simp [table_translate]⟩).sharp g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet
