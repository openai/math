module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Stack.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Grid
import OAI.NumberTheory.BSD.RADCOM.Pencil.Koszul

/-!
# Direct sums of pencil modules

Transformation and exactness calculus. No regularity assumptions.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet

variable {T : Tower} {C : Sheet}
variable {ι : Type*} [Finite ι]
variable {D : Set (HMat ℕ)}

theorem stacked_plus (F G : Pen T C) :
    (F.plus G).Stacked (fun i => cond i G F)
      (fun u => Stack.pair (F.obj u) (G.obj u)) where
  total _ := rfl
  part u i := by cases i <;> rfl
  map u v s := by
    rw [Stack.pair_diag]
    · rfl
    intro i
    cases i
    · exact F.map_on ..
    · exact G.map_on ..

namespace Stacked

variable {F : ι → Pen T C} {G H : Pen T C} {d : HMat ℕ → C.Stack ι}

theorem map_on_part (h : G.Stacked F d) (u v s i) :
    (F i).map u v s :ₒ (d u).part i ⟶ (d v).part i := by
  rw [h.part, h.part]
  exact (F i).map_on ..

theorem pr_map (h : G.Stacked F d) (u v s i) :
    (d v).pr i ⊚ G.map u v s = (F i).map u v s ⊚ (d u).pr i := by
  rw [h.map]
  exact (d u).pr_diag (d v) (h.map_on_part u v s) _

theorem homOn_pr (h : G.Stacked F d) (D) (i : ι) :
    G.HomOn (F i) (fun u => (d u).pr i) D where
  on _ := by
    rw [← h.part, ← h.total]
    exact Stack.pr_on ..
  natural _ _ _ := (h.pr_map ..).symm

theorem map_inc (h : G.Stacked F d) (u v s i) :
    G.map u v s ⊚ (d u).inc i = (d v).inc i ⊚ (F i).map u v s := by
  rw [h.map]
  exact (d u).diag_inc (d v) (h.map_on_part u v s) _

theorem homOn_inc (h : G.Stacked F d) (D) (i : ι) :
    (F i).HomOn G (fun u => (d u).inc i) D where
  on _ := by
    rw [← h.part, ← h.total]
    exact Stack.inc_on ..
  natural _ _ _ := h.map_inc ..

theorem homOn_lift (h : G.Stacked F d) {a : ι → HMat ℕ → C.Arr}
    (ha : ∀ i, H.HomOn (F i) (a i) D) :
    H.HomOn G (fun u => (d u).lift (H.obj u) (fun i => a i u)) D where
  on _ := by
    rw [← h.total]
    exact Stack.lift_on ..
  natural {u v s} hu hv hs := by
    rw [h.map, Stack.diag_lift _ _ (h.map_on_part u v s),
      Stack.lift_comp _ (H.map_on ..)]
    exact congrArg _ (funext fun i => (ha i).natural hu hv hs)

theorem homOn_desc (h : G.Stacked F d) {a : ι → HMat ℕ → C.Arr}
    (ha : ∀ i, (F i).HomOn H (a i) D) :
    G.HomOn H (fun u => (d u).desc (H.obj u) (fun i => a i u)) D where
  on _ := by
    rw [← h.total]
    exact Stack.desc_on ..
  natural {u v s} hu hv hs := by
    rw [h.map, Stack.desc_diag _ _ _ _ (h.map_on_part u v s),
      Stack.comp_desc _ (H.map_on ..)]
    exact congrArg _ (funext fun i => (ha i).natural hu hv hs)

theorem homOn_diag {F' : ι → Pen T C} {G' : Pen T C} {d'}
    (h : G.Stacked F d) (h' : G'.Stacked F' d')
    {a : ι → HMat ℕ → C.Arr} (ha : ∀ i, (F i).HomOn (F' i) (a i) D) :
    G.HomOn G' (fun u => (d u).diag (d' u) (fun i => a i u)) D where
  on _ := by
    rw [← h.total, ← h'.total]
    exact Stack.diag_on ..
  natural {u v s} hu hv hs := by
    have on (i) : a i u :ₒ (d u).part i ⟶ (d' u).part i := by
      rw [h.part, h'.part]
      exact (ha i).on hu
    rw [h'.map, h.map, Stack.diag_comp_diag _ _ _ on,
      Stack.diag_comp_diag _ _ _ (h.map_on_part u v s)]
    exact congrArg _ (funext fun i => (ha i).natural hu hv hs)

theorem map_on_total (h : G.Stacked F d) (u v s) :
    G.map u v s :ₒ (d u).total ⟶ (d v).total := by
  rw [h.total, h.total]
  exact G.map_on ..

theorem act (h : G.Stacked F d) (hF : ∀ i, (F i).Act)
    (hD : Widths G.supp G.dom) (hi : ∀ i, G.dom ⊆ (F i).dom) : G.Act where
  toWidths := hD
  map_one {u} hu := by
    rw [h.map, ← h.total, ← (d u).diag_id]
    exact congrArg _ (funext fun i => by rw [h.part, (hF i).map_one (hi i hu)])
  map_add {u v s t} hu hv hs ht := by
    refine (d v).pr_ext (h.map_on_total ..) ?_ ?_
    · exact ⟨(h.map_on_total u v s).src, (h.map_on_total u v s).tgt⟩
    · intro i
      rw [Arr.comp_add _ ((G.map_on u v s).par (G.map_on u v t)),
        h.pr_map, h.pr_map, h.pr_map,
        (hF i).map_add (hi i hu) (hi i hv) hs ht]
      exact Arr.add_comp (((F i).map_on ..).par ((F i).map_on ..)) _
  map_comp {u v w s t} hu hv hw hs ht := by
    rw [h.map, h.map, h.map, Stack.diag_comp_diag _ _ _ (h.map_on_part u v s)]
    exact congrArg _ (funext fun i => (hF i).map_comp (hi i hu) (hi i hv) (hi i hw) hs ht)

theorem linear [C.Linear KB] (h : G.Stacked F d) (hF : ∀ i, (F i).Linear)
    (hi : ∀ i, G.dom ⊆ (F i).dom) : G.Linear where
  map_sca {u} hu a := by
    rw [← h.total]
    refine (d u).pr_ext (h.map_on_total ..) ((Sheet.Linear.scalar a).on _) ?_
    intro i
    rw [h.pr_map, (hF i).map_sca (hi i hu), ← h.part]
    simpa only [Ob.sca, Stack.src_pr, Stack.tgt_pr] using ((Sheet.Linear.scalar a).natural ((d u).pr i)).symm

/-! ## Exactness -/

section
variable (u v : HMat ℕ) (s t : T.A)

private theorem col_on_part (h : G.Stacked F d) (i) :
    (F i).col u v s t :ₒ (d u).part i ⟶
      ((d (u+v)).pointPlus (d (u+v))).part i := by
  have := h.part
  wt

private theorem row_on_part (h : G.Stacked F d) (i) :
    (F i).row u v s t :ₒ ((d (u+v)).pointPlus (d (u+v))).part i ⟶
      (d (u+v+v)).part i := by
  have := h.part
  wt

private theorem col_diag (h : G.Stacked F d) :
    G.col u v s t = (d u).diag ((d (u+v)).pointPlus (d (u+v)))
      (fun i => (F i).col u v s t) := by
  have ht := h.total
  have hp := h.part
  refine (d u).inc_ext ?_ (Stack.diag_on ..) ?_
  · wt
  · intro i
    rwₒ [Stack.diag_inc _ _ (h.col_on_part u v s t), Stack.pointPlus_inc,
      col, Arr.pair_comp, col, Arr.plus_pair, h.map_inc, h.map_inc]

private theorem row_diag (h : G.Stacked F d) :
    G.row u v s t = ((d (u+v)).pointPlus (d (u+v))).diag (d (u+v+v))
      (fun i => (F i).row u v s t) := by
  have ht := h.total
  have hp := h.part
  refine Stack.inc_ext _ ?_ (Stack.diag_on ..) ?_
  · wt
  · intro i
    rwₒ [Stack.diag_inc _ _ (h.row_on_part u v s t), Stack.pointPlus_inc,
      row, Arr.copair_plus, row, Arr.comp_copair, Arr.neg_comp, Arr.comp_neg,
      h.map_inc, h.map_inc]

theorem lexAt_iff (h : G.Stacked F d) :
    G.LexAt u v s t ↔ ∀ i, (F i).LexAt u v s t := by
  have aux (H : Pen T C) :
      H.LexAt u v s t ↔ (H.col u v s t).Mono ∧
        Exact (H.col u v s t) (H.row u v s t) :=
    ⟨fun e => ⟨e.mono, e.exact⟩, fun e => ⟨e.1, e.2⟩⟩
  simp only [aux, forall_and]
  rw [h.col_diag, h.row_diag, Stack.mono_diag_iff _ _ (h.col_on_part u v s t),
    Stack.exact_diag_iff _ _ _ (h.col_on_part u v s t) (h.row_on_part u v s t)]

theorem row_epi_iff (h : G.Stacked F d) :
    (G.row u v s t).Epi ↔ ∀ i, ((F i).row u v s t).Epi := by
  rw [h.row_diag, Stack.epi_diag_iff _ _ (h.row_on_part u v s t)]

theorem exAt_iff (h : G.Stacked F d) :
    G.ExAt u v s t ↔ ∀ i, (F i).ExAt u v s t := by
  simp only [Pen.exAt_iff, forall_and, h.lexAt_iff, h.row_epi_iff]

end

theorem lex (h : G.Stacked F d) (hF : ∀ i, (F i).Lex)
    (hD : Domain G.supp G.dom)
    (hs : ∀ i, G.supp = (F i).supp) (hi : ∀ i, G.dom ⊆ (F i).dom) : G.Lex where
  __ := hD
  __ := h.act (fun i => (hF i).toAct) hD.toWidths hi
  lexAt hu hd he p := (h.lexAt_iff ..).mpr fun i =>
    (hF i).lexAt (hi i hu) (hs i ▸ hd) he p

theorem ex (h : G.Stacked F d) (hF : ∀ i, (F i).Ex)
    (hD : Domain G.supp G.dom)
    (hs : ∀ i, G.supp = (F i).supp) (hi : ∀ i, G.dom ⊆ (F i).dom) : G.Ex where
  toLex := h.lex (fun i => (hF i).toLex) hD hs hi
  epi hu hd he p := (h.row_epi_iff ..).mpr fun i =>
    (hF i).epi (hi i hu) (hs i ▸ hd) he p

end Stacked

/-! ## Binary interface -/

section
variable (F G : Pen T C)

theorem homOn_fst (D) :
    (F.plus G).HomOn F (fun u => (F.obj u).fst (G.obj u)) D :=
  (stacked_plus F G).homOn_pr D false

theorem homOn_snd (D) :
    (F.plus G).HomOn G (fun u => (F.obj u).snd (G.obj u)) D :=
  (stacked_plus F G).homOn_pr D true

theorem homOn_inl (D) :
    F.HomOn (F.plus G) (fun u => (F.obj u).inl (G.obj u)) D :=
  (stacked_plus F G).homOn_inc D false

theorem homOn_inr (D) :
    G.HomOn (F.plus G) (fun u => (F.obj u).inr (G.obj u)) D :=
  (stacked_plus F G).homOn_inc D true

variable {F G} {F' G' H : Pen T C} {a b : HMat ℕ → C.Arr}

theorem HomOn.pair (ha : H.HomOn F a D) (hb : H.HomOn G b D) :
    H.HomOn (F.plus G) (fun u => (a u).pair (b u)) D where
  on hu := (ha.on hu).pair (hb.on hu)
  natural hu hv hs := by
    have := ha.on hu; have := ha.on hv
    have := hb.on hu; have := hb.on hv
    rwₒ [plus_map, Arr.plus_pair, Arr.pair_comp,
      ha.natural hu hv hs, hb.natural hu hv hs]

theorem HomOn.copair (ha : F.HomOn H a D) (hb : G.HomOn H b D) :
    (F.plus G).HomOn H (fun u => (a u).copair (b u)) D where
  on hu := (ha.on hu).copair (hb.on hu)
  natural hu hv hs := by
    have := ha.on hu; have := ha.on hv
    have := hb.on hu; have := hb.on hv
    rwₒ [plus_map, Arr.comp_copair, Arr.copair_plus,
      ha.natural hu hv hs, hb.natural hu hv hs]

theorem HomOn.plus (ha : F.HomOn F' a D) (hb : G.HomOn G' b D) :
    (F.plus G).HomOn (F'.plus G') (fun u => a u ⊞ b u) D where
  on hu := (ha.on hu).plus (hb.on hu)
  natural hu hv hs := by
    have := ha.on hu; have := ha.on hv
    have := hb.on hu; have := hb.on hv
    rwₒ [plus_map, plus_map, Arr.plus_comp_plus, Arr.plus_comp_plus,
      ha.natural hu hv hs, hb.natural hu hv hs]

theorem lexAt_plus_iff (u v s t) :
    (F.plus G).LexAt u v s t ↔ F.LexAt u v s t ∧ G.LexAt u v s t := by
  rw [(stacked_plus F G).lexAt_iff, Bool.forall_bool]; rfl

theorem exAt_plus_iff (u v s t) :
    (F.plus G).ExAt u v s t ↔ F.ExAt u v s t ∧ G.ExAt u v s t := by
  rw [(stacked_plus F G).exAt_iff, Bool.forall_bool]; rfl

private theorem plus_sub (F G : Pen T C) (i : Bool) :
    (F.plus G).dom ⊆ (cond i G F).dom :=
  match i with
  | false => Set.inter_subset_left
  | true => Set.inter_subset_right

theorem Act.plus (hF : F.Act) (hG : G.Act) : (F.plus G).Act :=
  (stacked_plus F G).act (Bool.forall_bool.mpr ⟨hF, hG⟩)
    ⟨fun hu => hF.width hu.1⟩ (plus_sub F G)

theorem Linear.plus [C.Linear KB] (hF : F.Linear) (hG : G.Linear) :
    (F.plus G).Linear :=
  (stacked_plus F G).linear (Bool.forall_bool.mpr ⟨hF, hG⟩) (plus_sub F G)

-- Explicit domain premise to minimize build dependencies.
theorem Lex.plus (hF : F.Lex) (hG : G.Lex) (hs : F.supp = G.supp)
    (hD : Domain F.supp (F.dom ∩ G.dom)) :
    (F.plus G).Lex :=
  (stacked_plus F G).lex (Bool.forall_bool.mpr ⟨hF, hG⟩) hD
    (Bool.forall_bool.mpr ⟨rfl, hs⟩) (plus_sub F G)

theorem Ex.plus (hF : F.Ex) (hG : G.Ex) (hs : F.supp = G.supp)
    (hD : Domain F.supp (F.dom ∩ G.dom)) :
    (F.plus G).Ex :=
  (stacked_plus F G).ex (Bool.forall_bool.mpr ⟨hF, hG⟩) hD
    (Bool.forall_bool.mpr ⟨rfl, hs⟩) (plus_sub F G)

end

end OAI.NumberTheory.BSD.RADCOM.Pen
