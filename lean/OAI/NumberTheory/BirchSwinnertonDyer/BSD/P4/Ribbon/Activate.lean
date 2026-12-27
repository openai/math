module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shrink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeOps

/-!
# Restriction maps on scalar bands

Reduction to the parallel projection lemma. Critical coordinates
make peak/adjust operations formally cost-free, so the only parallel
bound required here is for a certain endomorphism (`flush`) of the
pane rectangle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Ribbon

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P5

variable {C : Context}

/-- Pane increase (leaves only or including spectators). -/
structure PaneInc (X Y : Ribbon) : Prop where
  src : X.pane = X
  tgt : Y.pane = Y
  root : X.star.root = Y.star.root
  fixed : X.base X.star.root = Y.base X.star.root
  coeff : X.coeff = Y.coeff
  base : X.base ≤ Y.base

variable {X Y : Ribbon}

lemma PaneInc.restrict (h : PaneInc X Y) : Restrict X Y := by
  refine ⟨?_, h.root,h.coeff,h.base⟩
  rw [← h.src,← h.tgt]
  apply P3.Stars.Aster.le_root
  · simp [h.root]
  · exact h.root
  · exact fun i hi => (X.no_leaf_pane i hi).elim

/-- All leaves at or above critical width. -/
def Plump (X : Ribbon) : Prop := X.target ≤ X.width


lemma mirror_root_base (X : Ribbon) (v : Place ℚ) :
    (X.mirror v).base X.star.root = X.base X.star.root := by
  rw [base_mirror]; simp

lemma Plump.inc (h : Plump X) (v) : PaneInc (X.mirror v) X.pane := by
  refine ⟨rfl,rfl,rfl,X.mirror_root_base v,rfl,fun j => ?_⟩
  rw [base_mirror,base_pane]
  exact add_le_of_nonpos_right <| smul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h j)) (Pole.atBase_nonneg _)

def flush (hx : X.Valid C) (z : Zone) : End (X.pane.bandObj C z) :=
  bandRes C X.pane X z ≫ eqToHom ((hx.mirror_coincide z.v).obj z).symm ≫
    bandRes C (X.mirror z.v) X.pane z

@[reassoc]
lemma Plump.inc_push (h : Plump X) (hx : X.Valid C) (nn : X.Passive) (z : Zone) :
    bandRes C (X.mirror z.v) X.pane z ≫ bandRes C X.pane X z =
      eqToHom ((hx.mirror_coincide z.v).obj z) :=
  ((h.inc z.v).restrict.tight (hx.mirror z.v) (hx.pane nn) z.v |>.comp z
    ((Restrict.pane X).tight (hx.pane nn) hx z.v)).trans
    ((hx.mirror_coincide z.v).eq z)


@[reassoc]
lemma Plump.inc_flush (h : Plump X) (hx : X.Valid C) (nn : X.Passive) (z : Zone) :
    bandRes C (X.mirror z.v) X.pane z ≫ flush hx z =
      bandRes C (X.mirror z.v) X.pane z := by
  rw [flush,h.inc_push_assoc hx nn z]
  simp

/-- Enlarge to plump at the spare place. -/
abbrev peak (X : Ribbon) (v : Place ℚ) :=
  X.reset v.spare (X.width ⊔ X.target)

lemma plump_peak (X : Ribbon) (v) : Plump (X.peak v) := by
  intro j
  by_cases h : j ∈ (X.peak v).leaves
  · rw [target_leaf _ h,peak,width_reset,star_reset]
    exact le_trans (X.target_leaf h).ge (le_sup_right)
  · rw [target_off _ h]

lemma Reset.peak (X : Ribbon) (v) : Reset X (X.peak v) v.spare :=
  Reset.reset _ _ _ fun i h => by simp [X.target_off h]

lemma PaneInc.peak (X : Ribbon) (v) : PaneInc X.pane (X.peak v).pane :=
  ⟨rfl,rfl,rfl,(X.reset_of_eq _ _ (by simp)).symm,rfl,X.le_reset _ le_sup_left⟩


/-- For a restriction X→Y (same base), align widths in Y to the
mirror widths of X. -/
abbrev alignTo (Y X : Ribbon) (v : Place ℚ) :=
  Y.reset v.spare X.target

namespace Restrict

lemma target_off_tgt (h : Restrict X Y) (b : X.base = Y.base)
    (j) (e : j ∉ Y.leaves) :
    X.target j = Y.width j := by
  rw [X.target_off (fun i => e (h.leaves i)),width,width,b]

lemma align_reset (h : Restrict X Y) (b : X.base = Y.base) (v) :
    Reset Y (Y.alignTo X v) v.spare :=
  Reset.reset _ _ _ (h.target_off_tgt b)

lemma mirror_eq_pane (h : Restrict X Y) (b : X.base = Y.base) (v) :
    X.mirror v = (Y.alignTo X v).pane := by
  refine (pane_iff ..).mpr ⟨h.root, funext fun j => ?_, h.coeff⟩
  simp only [alignTo,adjust,base_reset,width,b]

end Restrict

lemma Shrink.target_le (h : X.Shrink Y) {d s}
    (hx : X.Good d s) (hy : Y.Good d s) :
    Y.target ≤ X.target := by
  intro j
  by_cases p : j ∈ X.leaves
  · have q : j ∈ Y.leaves := h.leaves ▸ p
    rw [target_leaf _ p, target_leaf _ q]
    exact Spoke.mass_mono (hy.spoke q) (hx.spoke p) (h.spoke _ p)
  · rw [target_off _ p,target_off _ (h.leaves ▸ p), h.width]


lemma Shrink.inc (h : X.Shrink Y) {d s}
    (hx : X.Good d s) (hy : Y.Good d s) (v) :
    PaneInc (Y.mirror v) (X.mirror v) := by
  refine ⟨rfl,rfl,h.root.symm,?_,h.coeff.symm,fun j => ?_⟩
  · rw [root_mirror,mirror_root_base,← h.root,mirror_root_base,h.base]
  · rw [base_mirror,base_mirror,h.width,h.base]
    exact add_le_add le_rfl (smul_le_smul_of_nonneg_right
      (sub_le_sub_right (h.target_le hx hy j) _) (Pole.atBase_nonneg _))

/-- Canonical splitting of a shrink (in critical coordinates,
just a pane increase). -/
def bandLift (hx : X.Valid C) (hy : Y.Valid C) (z : Zone) :
    Y.bandObj C z ⟶ X.bandObj C z :=
  eqToHom ((hy.mirror_coincide z.v).obj z).symm ≫
    bandRes C (Y.mirror z.v) (X.mirror z.v) z ≫
    eqToHom ((hx.mirror_coincide z.v).obj z)


@[reassoc]
lemma Shrink.bandLift_res (h : X.Shrink Y)
    (hx : X.Valid C) (hy : Y.Valid C) (z : Zone) :
    bandLift hx hy z ≫ bandRes C X Y z = 𝟙 _ := by
  have r : X.Restrict Y := ⟨h.le,h.root,h.coeff,h.base.le⟩
  have i := ((h.inc hx hy z.v).restrict.tight (hy.mirror _) (hx.mirror _) z.v)
  simp only [bandLift, Category.assoc, ← (hx.mirror_coincide z.v).eq z,
    ((hx.mirror_coincide z.v).tight.comp z (r.tight hx hy z.v)),
    i.comp z ((hx.mirror_coincide z.v).tight.trans (r.tight hx hy z.v)),
    (hy.mirror_coincide z.v).eq z]
  simp

/-! ## Sharp estimates -/

variable {I : Type} {u : I → ℝ} {x y : I → Ribbon} {z : I → Zone}

lemma Skinny.peak (h : Skinny C u x) (v : I → Place ℚ) :
    Skinny C u (fun i => (x i).peak (v i)) := by
  refine h.reset (size_spare u v) (fun i j => (h.nonneg i j).trans le_sup_left) ?_
    (fun i j n => by simp [(x i).target_outside j n])
  obtain ⟨M,w⟩ := h.width_bound
  obtain ⟨N,t⟩ := h.target_bound
  exact ⟨M ⊔ N,fun i j => sup_le_sup (w i j) (t i j)⟩


/-- Inputs: sharp rates on pure rectangle increases (with a splitting),
and on the plump flush projector. -/
structure ActTests (C : Context) (u : I → ℝ) (z : I → Zone) : Prop where
  pane {x y : I → Ribbon} (hx : Skinny C u x) (hy : Skinny C u y)
      (e : ∀ i, (x i).PaneInc (y i)) :
    SubQ u (fun i => bandRes C (x i) (y i) (z i))
  split {x y : I → Ribbon} (hx : Skinny C u x) (hy : Skinny C u y)
      (e : ∀ i, (x i).PaneInc (y i)) :
    ∃ f, SubQ u f ∧ ∀ i, bandRes C (x i) (y i) (z i) ≫ f i = 𝟙 _
  projection {x : I → Ribbon} (hx : Skinny C u x) (h : ∀ i, (x i).Plump) :
    SubQ u (fun i => flush (hx.valid i) (z i))

namespace ActTests

lemma plump (a : ActTests C u z) (hx : Skinny C u x)
    (h : ∀ i, (x i).Plump) :
    SubQ u (fun i => bandRes C (x i).pane (x i) (z i)) := by
  obtain ⟨f,sf,pr⟩ := a.split (hx.mirror _) hx.pane fun i => (h i).inc (z i).v
  refine ((a.projection hx h).comp (sf.comp
    (.along_eq (fun i => ((hx.valid i).mirror_coincide _).obj (z i))))).congr fun i => ?_
  simp only [flush,Category.assoc,reassoc_of% pr]
  simp


lemma activate (a : ActTests C u z) (hx : Skinny C u x) :
    SubQ u (fun i => bandRes C (x i).pane (x i) (z i)) := by
  let y := fun i => (x i).peak (z i).v
  have hy : Skinny C u y := hx.peak _
  have c i := (Reset.peak (x i) (z i).v).symm.coincide (hy.valid i) (hx.valid i)
  refine ((a.pane hx.pane hy.pane (fun i => PaneInc.peak ..)).comp <|
    (a.plump hy (fun _ => plump_peak _ _)).comp (.coincide c)).congr fun i => ?_
  have r := (PaneInc.peak (x i) (z i).v).restrict.tight
    (hx.pane.valid i) (hy.pane.valid i) (z i).v
  have s := (Restrict.pane (y i)).tight (hy.pane.valid i) (hy.valid i) (z i).v
  rw [s.comp _ (c i).tight, r.comp _ (s.trans (c i).tight)]

lemma lift (a : ActTests C u z) (hx : Skinny C u x) (hy : Skinny C u y)
    (e : ∀ i, (x i).Shrink (y i)) :
    SubQ u (fun i => bandLift (hx.valid i) (hy.valid i) (z i)) :=
  .comp (.along_eq (fun i => ((hy.valid i).mirror_coincide _).obj (z i) |>.symm)) <|
    (a.pane (hy.mirror _) (hx.mirror _) (fun i => (e i).inc (hx.valid i) (hy.valid i) _)).comp
      (.along_eq _)


lemma restrict (a : ActTests C u z) (hx : Skinny C u x) (hy : Skinny C u y)
    (e : ∀ i, (x i).Restrict (y i))
    (b : ∀ i, (x i).base = (y i).base) :
    SubQ u (fun i => bandRes C (x i) (y i) (z i)) := by
  let s i := (y i).alignTo (x i) (z i).v
  have hs : Skinny C u s :=
    hy.reset (Skinny.size_spare _ _) hx.target_nonneg hx.target_bound
      fun i j n => (e i).target_off_tgt (b i) j fun p => n (((y i).mem_leaves.mp p).1)
  refine (a.activate hs).shift_res ?_ ?_
    (fun i => (Restrict.pane _).tight (hs.pane.valid i) (hs.valid i) _)
    (fun i => (e i).tight (hx.valid i) (hy.valid i) _)
  · intro i
    rw [show (s i).pane = _ from ((e i).mirror_eq_pane (b i) (z i).v).symm]
    exact (hx.valid i).mirror_coincide _
  exact fun i => ((e i).align_reset (b i) _).symm.coincide (hs.valid i) (hy.valid i)

end ActTests

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
