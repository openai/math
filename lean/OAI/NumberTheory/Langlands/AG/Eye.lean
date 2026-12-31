module

public import OAI.NumberTheory.Langlands.AG.Cup.Stage
public import OAI.NumberTheory.Langlands.AG.Cup.Slim
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-! Stable beds: a lower bound on orbit dimensions, functorial for
cartesian groupoid maps. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set Cup TopologicalSpace

variable {k : Type} [Field k] {X Y : Space k}

namespace GD

/-- Geometry and dimension floor. -/
structure Bed (G : GD X) (d : ℤ) : Prop where
  charted : Charted X
  fresh : G.Fresh
  floor {s} : IsClosed s → G.Stable s → s.Nonempty → ¬ Slim s (d-1)

/-- A bottom rim. -/
structure Eye (G : GD X) (d : ℤ) (s : Set X.Pt) : Prop where
  closed : IsClosed s
  stable : G.Stable s
  dim : DimLE (X.red s).space d
  irred : IsIrreducible s

end GD

variable {G : GD X} {H : GD Y} {f : X ⟶ Y} {s t : Set X.Pt} {d : ℤ}

lemma GD.Fresh.hull_irred (h : G.Fresh) (hx : Charted X)
    (hi : IsIrreducible s) : IsIrreducible (G.hull s) := by
  obtain ⟨m,hsm,hm⟩ := zorn_subset_nonempty {u | u ⊆ G.hull s ∧ IsIrreducible u}
    (fun c hc hdir ne => by
      refine ⟨⋃₀ c, ⟨sUnion_subset (fun _ a => (hc a).1), ?_⟩, fun _ => subset_sUnion_of_mem⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨_,a⟩ := ne
        exact (hc a).2.nonempty.mono (subset_sUnion_of_mem a)
      · rintro U V hU hV ⟨x,⟨a,ha,hxa⟩,hx⟩ ⟨y,⟨b,hb,hyb⟩,hy⟩
        obtain ⟨_,d,da,db⟩ := hdir.directedOn a ha b hb
        obtain ⟨z,hz,g⟩ := (hc d).2.2 U V hU hV ⟨x,da hxa,hx⟩ ⟨y,db hyb,hy⟩
        exact ⟨z,⟨_,d,hz⟩,g⟩) s ⟨G.subset_hull,hi⟩
  have hclosed : IsClosed m := isClosed_of_closure_subset
    (hm.2 ⟨closure_minimal hm.1.1 (G.isClosed_hull _),hm.1.2.closure⟩ subset_closure)
  have hstable : G.Stable m := stable_of_imp
    (h.stable_maximal hx (fun _ => (G.stable_hull _ _).mp) hm)
  rw [(GD.hull_min hsm hclosed hstable).antisymm hm.1.1]
  exact hm.1.2

lemma GD.Stable.close (hs : G.Stable s) (hx : Charted X) (h : G.Airy) :
    G.Stable (closure s) := by
  apply stable_of_imp
  intro a ha
  have a' := (h.arr hx).2.preimage_closure_subset_closure_preimage (a := a) ha
  exact closure_minimal (t := ptMap G.tgt ⁻¹' closure s) (s := ptMap G.src ⁻¹' s)
    (fun x h => subset_closure ((hs x).mp h))
    (isClosed_closure.preimage (continuous_ptMap G.tgt)) a'

variable [ChartDimAPI k]

lemma Cup.Slim.of_dim_red (hx : Charted X) (hc : IsClosed s)
    (hd : DimLE (X.red s).space d) : Slim s d := by
  simpa only [range_red] using Slim.range (hx.red hc.isLocallyClosed) hx hd (X.red s).ι

lemma Cup.Slim.closure_range_image (hx : Charted X) (hy : Charted Y)
    (f : X ⟶ Y) (hd : DimLE X d) : Slim (closure (Set.range (ptMap f))) d := by
  let t := closure (Set.range (ptMap f))
  have hc : IsClosed t := isClosed_closure
  obtain ⟨g,rfl'⟩ := hx.reduced.exists_red_lift f (show Set.range (ptMap f) ⊆ t from subset_closure)
  have h : DenseRange (ptMap g) := by
    have a := (hy.red_closed hc).pt
    intro y
    have : ptMap (Y.red t).ι y ∈ t := (range_red t).le (mem_range_self _)
    have sub : Set.range (ptMap f) ⊆ ptMap (Y.red t).ι '' closure (Set.range (ptMap g)) := by
      rintro _ ⟨z,rfl⟩
      exact ⟨_, subset_closure (mem_range_self _), (ptMap_comp _ _ _).symm.trans
        (congrArg (fun u => ptMap u z) rfl')⟩
    obtain ⟨x,hx,h⟩ := closure_minimal sub (a.isClosedMap _ isClosed_closure) this
    exact (a.injective h) ▸ hx
  exact .of_dim_red hy hc (hx.dimLE_dense (hy.red hc.isLocallyClosed) h hd)

namespace GD

lemma Bed.lift (h : H.Bed d) (hx : Charted X) {F : G.Map H f}
    (hf : Cart F) : G.Bed d where
  charted := hx
  fresh := hf.fresh h.fresh
  floor {s} hc hs ne hd := by
    have c := cart_red hx (hf.airy h.fresh.toAiry) hc hs
    have hx' := hx.red hc.isLocallyClosed
    apply h.floor isClosed_closure
      ((c.trans hf).stable.close h.charted h.fresh.toAiry) ?_
      (Slim.closure_range_image hx' h.charted _ (hd.dim_red hx hc))
    rw [← range_red s] at ne
    obtain ⟨_,x,-⟩ := ne
    exact ⟨_,subset_closure (mem_range_self x)⟩

lemma Eye.slim (e : G.Eye d s) (hx : Charted X) : Slim s d :=
  .of_dim_red hx e.closed e.dim

namespace Bed

variable (h : G.Bed d)
include h

lemma minimal (e : G.Eye d s) (hc : IsClosed t) (hs : G.Stable t)
    (ht : t ⊆ s) (hne : t.Nonempty) : t = s := by
  have := h.charted.quasiSober
  let y := e.irred.genericPoint
  have a : closure ({y} : Set X.Pt) = s :=
    (e.irred.isGenericPoint_genericPoint e.closed).def
  by_cases hm : y ∈ t
  · exact ht.antisymm (a ▸ closure_minimal (singleton_subset_iff.mpr hm) hc)
  exfalso
  apply h.floor hc hs hne
  refine dimSet_le_iff.mpr fun x hx => (lt_step ..).mpr ?_
  rw [sub_add_cancel]
  have g : y < x := by
    refine lt_of_le_not_ge (pt_le_iff.mpr (a.symm ▸ ht hx)) ?_
    intro k
    exact hm (closure_minimal (singleton_subset_iff.mpr hx) hc (pt_le_iff.mp k))
  have i := dimSet_le_iff.mp (e.slim h.charted) y (a ▸ subset_closure (mem_singleton y))
  have : ((dimCl x + 1 : ℕ∞) : WithBot ℕ∞) ≤ dimBound d :=
    le_trans (WithBot.coe_le_coe.mpr (dimCl_add_one_le g)) i
  cases d with
  | negSucc n => simp [dimBound] at this
  | ofNat n =>
    have b : dimCl x + 1 ≤ n := WithBot.coe_le_coe.mp this
    suffices dimCl x < n from WithBot.coe_lt_coe.mpr this
    cases z : dimCl x with
    | top => simp [z] at b
    | coe m => rw [z] at b; exact_mod_cast b

lemma hit_eq (e : G.Eye d s) (f : G.Eye d t) (hne : (s ∩ t).Nonempty) : s = t :=
  (h.minimal e (e.closed.inter f.closed) (e.stable.inter f.stable) inter_subset_left hne).symm.trans
    (h.minimal f (e.closed.inter f.closed) (e.stable.inter f.stable) inter_subset_right hne)

lemma split (hc : IsClosed s) (hs : G.Stable s) (hd : DimLE (X.red s).space d) :
    ∃ (n : ℕ) (t : Fin n → Set X.Pt), s = (⋃ i, t i) ∧ (∀ i, G.Eye d (t i)) ∧
      Pairwise (fun i j => Disjoint (t i) (t j)) := by
  classical
  have := h.charted.noetherian
  obtain ⟨C,fin,-,irr,g⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  let D := G.hull '' C
  have good {r} (a : r ∈ D) : r ⊆ s ∧ G.Eye d r := by
    obtain ⟨r,a,rfl⟩ := a
    have b := hull_min (g.symm ▸ subset_sUnion_of_mem a) hc hs
    refine ⟨b, G.isClosed_hull _, G.stable_hull _, ?_, h.fresh.hull_irred h.charted (irr _ a)⟩
    exact ((Slim.of_dim_red h.charted hc hd).subset b).dim_red h.charted (G.isClosed_hull _)
  have : Fintype D := (fin.image G.hull).fintype
  let e := (Fintype.equivFin D).symm
  refine ⟨_, fun i => (e i).1, ?_, fun i => (good (e i).2).2, ?_⟩
  · refine Set.Subset.antisymm ?_ (iUnion_subset fun i => (good (e i).2).1)
    intro x hx
    rw [g] at hx
    obtain ⟨r,a,b⟩ := hx
    obtain ⟨i,hi⟩ := e.surjective ⟨_,mem_image_of_mem _ a⟩
    apply mem_iUnion.mpr
    exact ⟨i, by rw [hi]; exact G.subset_hull b⟩
  · intro i j hij
    exact disjoint_left.mpr fun _ a b => hij (e.injective (Subtype.ext
      (h.hit_eq (good (e i).2).2 (good (e j).2).2 ⟨_,a,b⟩)))

end Bed
end GD
end OAI.NumberTheory.Langlands.AG
