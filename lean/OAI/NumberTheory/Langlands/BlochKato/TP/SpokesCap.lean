module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Spokes.SpokesMore
public import OAI.NumberTheory.Langlands.BlochKato.TP.CapOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.WarpCap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.WarpPow
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.OpDelta

/-!
# Coordinates on caps

Projections via biproduct spokes for slots extend to projections for caps;
jointly bijective, including on cycles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R : Type} [Ring R]

open Function DC

theorem DC.cols_cycles_bij {X : DC R} {ι : Type} {Y : ι → DC R}
    (f : ∀ i, X ⟶d Y i)
    (h : Bijective (LinearMap.pi fun i => (f i).f)) (n : ℤ) :
    Bijective (LinearMap.pi fun i => (f i).cycles n) := by
  constructor
  · intro x y e
    exact Subtype.ext (h.1 (funext fun i => congrArg Subtype.val (congrFun e i)))
  · intro y
    obtain ⟨x,hx⟩ := h.2 fun i => (y i).1
    have hh (i) : (f i).f x = (y i).1 := congrFun hx i
    refine ⟨⟨x, mem_cycles.mpr ⟨h.1 ?_, h.1 ?_⟩⟩, funext fun i => Subtype.ext (hh i)⟩
    · funext i
      rw [LinearMap.pi_apply, LinearMap.pi_apply, ← Hom.p_f, hh]
      exact (y i).property.1
    · funext i
      rw [LinearMap.pi_apply, LinearMap.pi_apply, ← Hom.d_f, hh, map_zero]
      exact (y i).property.2

namespace Studio.Fabric.Spokes

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H B : Fabric R D} {K L : Set D} {d e r : D} {ι κ : Type} [Fintype ι] [Fintype κ]
  (s : F.Spokes G ι) (t : H.Spokes B κ)

theorem slot_cycles_bij (K d n) :
    Bijective (LinearMap.pi fun i => ((s.pr K i).diag d).cycles n) :=
  cols_cycles_bij _ (s.slot_bij K d) n

open Local

theorem pr_to (h : d ≤ e) (j : F.To K d L e) (i z) :
    ((s.pr L i).diag e).f ((s.go h j).map.f z) =
      j.map.f (((s.pr K i).diag d).f z) :=
  (s.proj i).every_to h _ j z

variable {S T : List (ℝ →+o D)}

include s in
theorem capTo (h : F.CapTo S K d T L e) :
    G.CapTo S K d T L e :=
  ⟨h.le, fun t ht => (h.step t ht).imp fun _ ⟨hs,j⟩ => ⟨hs,s.go h.le j⟩⟩

def capPr (S K d) (i : ι) : G.cap S K d ⟶d F.cap S K d :=
  (s.pr K i).capDiag S d

def capInl (S K d) (i : ι) : F.cap S K d ⟶d G.cap S K d :=
  (s.inl K i).capDiag S d

theorem capPr_eval (S K d i t) (ht : 0 ≤ t) (z) :
    (F.capEval S K d t ht).f ((s.capPr S K d i).f z) =
      ((s.pr _ i).diag d).f ((G.capEval S K d t ht).f z) := by
  rw [capPr, Op.capEval_diag, Op.cut, restrict_pr]

theorem capInl_eval (S K d i t) (ht : 0 ≤ t) (z) :
    (G.capEval S K d t ht).f ((s.capInl S K d i).f z) =
      ((s.inl _ i).diag d).f ((F.capEval S K d t ht).f z) := by
  rw [capInl, Op.capEval_diag, Op.cut, restrict_inl]

theorem capPr_to (h : F.CapTo S K d T L e) (i z) :
    (s.capPr T L e i).f ((s.capTo h).map.f z) =
      h.map.f ((s.capPr S K d i).f z) := by
  ext u hu
  obtain ⟨r,hr,j⟩ := h.step u hu
  rw [capPr_eval,(s.capTo h).eval_map hr hu (s.go h.le j),
    h.eval_map hr hu j,capPr_eval,s.pr_to h.le j]

theorem capPr_up (S K) (h : d ≤ e) (i z) :
    (s.capPr S K e i).f ((G.capUp S K h).f z) =
      (F.capUp S K h).f ((s.capPr S K d i).f z) :=
  s.capPr_to (F.capUpTo S K h) i z

theorem capPr_res (S) (h : K ⊆ L) (d i z) :
    (s.capPr S L d i).f ((G.capRes S h d).f z) =
      (F.capRes S h d).f ((s.capPr S K d i).f z) :=
  s.capPr_to (F.capResTo S h d) i z

theorem capPr_slot (S K d i z) :
    (s.capPr S K d i).f ((G.slotCap S K d).f z) =
      (F.slotCap S K d).f (((s.pr K i).diag d).f z) :=
  (s.pr K i).capMap_slot ..

theorem cap_ext {z w : G.cap S K d}
    (h : ∀ i, (s.capPr S K d i).f z = (s.capPr S K d i).f w) : z = w := by
  ext u hu
  apply s.slot_ext
  intro i
  rw [← capPr_eval, ← capPr_eval, h]

theorem capPr_inl (S K d i j) [Decidable (i = j)] (z) :
    (s.capPr S K d i).f ((s.capInl S K d j).f z) =
      if i = j then z else 0 := by
  ext u hu
  rw [capPr_eval, capInl_eval, ← LinearMap.comp_apply, ← Hom.comp_f, pr_inl_diag]
  split
  · rfl
  · rw [map_zero]; rfl

theorem cap_bij (S K d) :
    Bijective (LinearMap.pi fun i => (s.capPr S K d i).f) := by
  classical
  refine ⟨fun _ _ h => s.cap_ext (congrFun h), fun z => ?_⟩
  exact ⟨∑ i, (s.capInl S K d i).f (z i), funext fun i => by
    simp [LinearMap.pi_apply, capPr_inl]⟩

theorem cap_cycles_bij (S K d n) :
    Bijective (LinearMap.pi fun i => (s.capPr S K d i).cycles n) :=
  cols_cycles_bij _ (s.cap_bij S K d) n

theorem capPr_map (S) (f : B.Op G K r) (k : d+r ≤ e) (i z) :
    (s.capPr S K e i).f ((f.capMap S k).f z) =
      ∑ j, ((s.entry t f i j).capMap S k).f ((t.capPr S K d j).f z) := by
  ext u hu
  rw [capPr_eval, Op.capEval_map, map_sum]
  simp only [Op.capEval_map, capPr_eval, ← entry_cut]
  exact s.slot_map t ..

theorem capPr_block (S) (M : Matrix ι κ (H.Op F K r)) (k : d+r ≤ e) (i z) :
    (s.capPr S K e i).f (((s.block t M).capMap S k).f z) =
      ∑ j, ((M i j).capMap S k).f ((t.capPr S K d j).f z) := by
  rw [s.capPr_map t, s.entry_block]

theorem capPr_repeat (w : H.Spokes B ι) (S) (f : H.Op F K r) (k : d+r ≤ e) (i z) :
    (s.capPr S K e i).f (((s.repeatOp w f).capMap S k).f z) =
      (f.capMap S k).f ((w.capPr S K d i).f z) := by
  ext u hu
  rw [capPr_eval, Op.capEval_map, Op.capEval_map, capPr_eval, ← repeatOp_cut]
  exact s.repeatOp_slot w ..

theorem capPr_gauge (w : F.Spokes H ι) (S K d i z) :
    (s.capPr S K d i).f (((s.gauge w K).capDiag S d).f z) =
      (w.capPr S K d i).f z := by
  ext u hu
  rw [capPr_eval, Op.capEval_diag, gauge_cut, ← LinearMap.comp_apply, ← Hom.comp_f,
    ← Op.putL_diag, pr_gauge, capPr_eval]

end Studio.Fabric.Spokes

namespace Studio.Warp.Spokes

open scoped LiftChain

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {X Y : Warp R D} {ι : Type} [Fintype ι]
  (s : X.Spokes Y ι) {m n : ℕ}

theorem pr_down (K d) (h : m ≤ n) (i z) :
    (((s.sp m).pr K i).diag d).f (((Y.slot K d).down h).f z) =
      ((X.slot K d).down h).f ((((s.sp n).pr K i).diag d).f z) :=
  (((s.proj K i).map (add_zero d).le).down_f h z).symm

theorem capPr_down (S K d) (h : m ≤ n) (i z) :
    ((s.sp m).capPr S K d i).f (((Y.cap S K d).down h).f z) =
      ((X.cap S K d).down h).f (((s.sp n).capPr S K d i).f z) := by
  apply (X.F m).cap_ext
  intro t ht
  rw [(s.sp m).capPr_eval, capEval_down, capEval_down, (s.sp n).capPr_eval]
  exact s.pr_down _ d h i _

def capPr (S K d) (i : ι) : Y.cap S K d ⟶l X.cap S K d where
  f m := (s.sp m).capPr S K d i
  down_f h z := (s.capPr_down S K d h i z).symm

theorem capPr_f (S K d i n) :
    (s.capPr S K d i).f n = (s.sp n).capPr S K d i := rfl

end Studio.Warp.Spokes
end OAI.NumberTheory.Langlands.BlochKato.TP
