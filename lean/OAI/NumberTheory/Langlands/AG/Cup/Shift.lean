module

import OAI.NumberTheory.Langlands.AG.UniversallyClosed
public import OAI.NumberTheory.Langlands.AG.Cup.Tally
import OAI.NumberTheory.Langlands.AG.Cup.TallyBuild
import OAI.NumberTheory.Langlands.AG.Cup.Use
import OAI.NumberTheory.Langlands.AG.Cup.Factor
import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.Tether

/-!
# Intersection values under change of base
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space GD

variable {k : Type} [Field k]

namespace Cup

open Langlands

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
variable {O O' X X' Y Y' : Space k} {G : GD O} {G' : GD O'}
variable {H : GD X} {H' : GD X'} {I : GD Y} {I' : GD Y'}
variable {f : X ⟶ O} {f' : X' ⟶ O'} {p : O' ⟶ O} {u : X' ⟶ X}
variable {d d' m n n' : ℤ} {μ : Degree G d} {ν : Degree G' d'}
variable {c : ℝ}

/-- Criterion to transport intersections between two given stages. Require
geometric hypotheses below plus a map of groupoids above map `u`. -/
structure LocalShift (μ : Degree G d) (ν : Degree G' d')
    (H : GD X) (f : X ⟶ O) (H' : GD X') (f' : X' ⟶ O') (α : Tether u) (c : ℝ) : Prop where
  valid : α.Valid (d - d')
  dim {Y Y' : Space k} {I : GD Y} {I' : GD Y'}
    {j : Y ⟶ X} {j' : Y' ⟶ X'} {v : Y' ⟶ Y} {n n' : ℤ}
    (s : IsPullback j' v u j) (hj : ClosedImm j)
    (hy : Stage H I j) (hy' : Stage H' I' j')
    (hyd : DimLE Y n) (hn : n - n' = d - d') : DimLE Y' n'
  weigh {Y Y' : Space k} {I : GD Y} {I' : GD Y'}
    {j : Y ⟶ X} {j' : Y' ⟶ X'} {v : Y' ⟶ Y}
    (s : IsPullback j' v u j) (hj : ClosedImm j)
    (hy : Stage H I j) (hy' : Stage H' I' j')
    (hyd : DimLE Y d) (hyd' : DimLE Y' d') (w : Whole Y d) (z : ECy Y d) :
    ν.cup.app I' (j' ≫ f') [] (α.app s d' z) =
      c * μ.cup.app I (j ≫ f) [] z

variable [ChartDimAPI k]

namespace LocalShift

variable {α : Tether u}

lemma here (h : LocalShift μ ν H f H' f' α c)
    (hx : Charted X) (hx' : Charted X') (hd : DimLE X n) (hn : n - n' = d - d') :
    DimLE X' n' :=
  h.dim (.id_horiz u) (.of_isIso _) (.refl _ hx) (.refl _ hx') hd hn

lemma base (h : LocalShift μ ν H f H' f' α c) {j : Y ⟶ X} {j' : Y' ⟶ X'} {v : Y' ⟶ Y}
    (s : IsPullback j' v u j) (hj : ClosedImm j)
    (hy : Stage H I j) (hy' : Stage H' I' j') :
    LocalShift μ ν I (j ≫ f) I' (j' ≫ f') (α.base s) c where
  valid := h.valid.base s
  dim t hi hz hz' := h.dim (t.paste_horiz s) (hi.comp hj) (hz.comp hy) (hz'.comp hy')
  weigh t hi hz hz' hd hd' w z := by
    simpa only [Category.assoc, Tether.base] using h.weigh (t.paste_horiz s) (hi.comp hj)
      (hz.comp hy) (hz'.comp hy') hd hd' w z

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k] in
private lemma through (hx : Charted X) (hx' : Charted X') (ha : H'.Airy) (hy : Charted Y)
    {j : Y ⟶ X} (hj : ClosedImm j) (F : Map I H j) (hF : Cart F)
    (U : Map H' H u) :
    ∃ (Y' : Space k) (I' : GD Y') (j' : Y' ⟶ X') (v : Y' ⟶ Y)
      (F' : Map I' H' j') (V : Map I' I v),
      Stage H I j ∧ Stage H' I' j' ∧ IsPullback j' v u j ∧ ClosedImm j' ∧ Cart F' ∧
      ∀ ls : List H.lineR,
        (ls.map (linePull U)).map (linePull F') = (ls.map (linePull F)).map (linePull V) := by
  have s := pb.isPullback u j
  have hy' := hx'.pullback hy hx s
  have hj' := hj.base s.flip
  let F' := H'.restrictMap (pb.fst u j)
  have hF' : Cart F' := cart_restrict hy' ha hj' (by
    rw [s.range_ptMap]
    exact hF.stable.preimage U)
  have := hj.mono
  obtain ⟨V,e⟩ := Map.Cart.factor hF (F'.trans U) _ s.w.symm
  refine ⟨_,_,_,_,F',V,⟨hy,.of_closedImm hy hx hj,F,hF⟩,
    ⟨hy',.of_closedImm hy' hx' hj',F',hF'⟩,s,hj',hF',?_⟩
  intro ls
  have eq : Agree (F'.trans U) (V.trans F) := ⟨s.w,e.symm⟩
  simp only [List.map_map, Function.comp_def, ← linePull_trans, eq.line]

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k] [ChartDimAPI k] in
private lemma ls_port (U : Map H' H u) {ls : List H.lineR} (hl : ∀ x ∈ ls, x ∈ port H) :
    ∀ x ∈ ls.map (linePull U), x ∈ port H' := by
  intro _ hx; obtain ⟨x,hx₀,rfl⟩ := List.mem_map.mp hx
  exact port_pull (hl x hx₀) U

variable [API k] [ECyAPI k] [CycleAPI k] [FlatAPI k] [EulerAPI k] [CarrierAPI k]

omit [ECyAPI k] in
private lemma tally (hν : ν.Valid) (h : LocalShift μ ν H f H' f' α c)
    {ls : List H.lineR} {r : ℝ} {z : ECy X n}
    (t : Tally μ H f ls z r)
    (hx' : Stage G' H' f') (U : Map H' H u) (hn : n - n' = d - d') :
    ν.cup.app H' f' (ls.map (linePull U)) (α.cap n' z) = c * r := by
  induction t generalizing X' n' with
  | base tx w z =>
    have hd : n' = d' := by omega
    subst n'
    simpa only [Tether.cap, Category.id_comp, List.map_nil] using
      h.weigh (.id_horiz _) (.of_isIso _) (.refl _ tx.charted) (.refl _ hx'.charted)
        tx.dim (h.here tx.charted hx'.charted tx.dim hn) w z
  | zero => rw [map_zero,map_zero,mul_zero]
  | add _ _ ih ih' => rw [map_add,map_add, ih h hx' U hn, ih' h hx' U hn, mul_add]
  | firstZero => rw [List.map_cons,map_zero,Values.zero,mul_zero]
  | first _ _ _ _ ih ih' =>
    specialize ih h hx' U hn; specialize ih' h hx' U hn
    rw [List.map_cons] at ih ih' ⊢
    rw [map_add, map_smul, Values.add, Values.smul, ih, ih', smul_eq_mul]
    ring
  | push tx _ hj F hF t ih =>
    have ty := t.ticket
    obtain ⟨_,_,_,_,F',V,hy,hy',s,_,hF',e⟩ := through tx.charted hx'.charted
      (hx'.fresh hν.fresh).toAiry ty.charted hj F hF U
    have hxd := h.here tx.charted hx'.charted tx.dim hn
    have hyd := h.dim s hj hy hy' ty.dim hn
    rw [(h.valid.at_cap s tx.charted hx'.charted hy.charted hy'.charted).push
        tx.dim hxd ty.dim hyd hn hy.proper,
      hν.laws.push hx' hxd hy'.charted hyd hy'.proper F' hF' (ls_port U tx.port), e]
    rw [← Tether.cap_base]
    exact ih (h.base s hj hy hy') (hy'.comp hx') V hn
  | @cut X Y m n H I f j ls D tx _ hm hj hD F hF z r t ih =>
    let q := n' - 1
    have hnq : n - q = d - d' := by unfold q; omega
    have ty := t.ticket
    obtain ⟨Y',I',j',v,F',V,hy,hy',s,hj',hF',e⟩ := through tx.charted hx'.charted
      (hx'.fresh hν.fresh).toAiry ty.charted hj F hF U
    have hxd := h.here tx.charted hx'.charted tx.dim hn
    have hyd := h.dim s hj hy hy' ty.dim hnq
    have hp := port_pull (tx.port _ List.mem_cons_self) U
    rw [← D.cl_pull] at hp
    have hl : ∀ x ∈ ls, x ∈ port H := fun _ hx => tx.port _ (List.mem_cons_of_mem _ hx)
    have he : (eulerAt D.s j).base s.flip = eulerAt (D.pull U).s j' :=
      eulerAt_base D.L.isLine _ hj.carries hD.ge s.flip
    rw [List.map_cons, ← D.cl_pull, hν.laws.cut hx' hxd hy'.charted hyd
        (by unfold q; omega) hj' F' hF' (D.pull U)
        (by rw [D.zeros_pull,s.range_ptMap,hD]) hp (ls_port U hl),
      e, ← he, (h.valid.at_cap s tx.charted hx'.charted hy.charted hy'.charted).comm
        tx.dim hxd ty.dim hyd hn hnq hy.proper.rep
        (by rw [show m - n = (↑(1 : ℕ) : ℤ) by omega]
            exact eulerAt_degree D.L.isLine _ hj.carries hD.ge)]
    rw [← Tether.cap_base]
    exact ih (h.base s hj hy hy') (hy'.comp hx') V hnq

/-- Change of stage. -/
lemma cup (h : LocalShift μ ν H f H' f' α c) (hμ : μ.Valid) (hν : ν.Valid)
    {ls : List H.lineR} (t : Ticket G d n H f ls)
    (hx' : Stage G' H' f') (U : Map H' H u) (hn : n - n' = d - d') (z : ECy X n) :
    ν.cup.app H' f' (ls.map (linePull U)) (α.cap n' z) =
      c * μ.cup.app H f ls z :=
  tally hν h (hμ.tally t z) hx' U hn

end LocalShift

/-- Change of base, by a transform with given scaling of masses. -/
structure Shift (μ : Degree G d) (ν : Degree G' d')
    (α : Tether p) (c : ℝ) : Prop where
  valid : α.Valid (d - d')
  dim {X X' : Space k} {f : X ⟶ O} {f' : X' ⟶ O'} {u : X' ⟶ X} {n n' : ℤ}
    (s : IsPullback f' u p f) (hx : Charted X)
    (hd : DimLE X n) (hn : n - n' = d - d') : DimLE X' n'
  stable {X : Space k} {f : X ⟶ O} (hx : Thin G d f) :
    G'.Stable (ptMap p ⁻¹' Set.range (ptMap f))
  weigh {X X' : Space k} {f : X ⟶ O} {f' : X' ⟶ O'} {u : X' ⟶ X}
    (s : IsPullback f' u p f) (hx : Thin G d f) (hx' : Thin G' d' f') (z : ECy X d) :
    ν.mass f' (α.app s d' z) = c * μ.mass f z

namespace Shift

variable {α : Tether p}

lemma thin (h : Shift μ ν α c) (hμ : μ.Valid) (hν : ν.Valid)
    (s : IsPullback f' u p f) (hx : Thin G d f) : Thin G' d' f' :=
  ⟨hν.charted.pullback hx.charted hμ.charted s,
   h.dim s hx.charted hx.dim rfl, hx.closed.base s.flip,
   by rw [s.range_ptMap]; exact h.stable hx⟩

variable [API k]

lemma nil (h : Shift μ ν α c) (hμ : μ.Valid) (hν : ν.Valid)
    (s : IsPullback f' u p f) (hx : Stage G H f) (hx' : Stage G' H' f')
    (hd : DimLE X d) (z : ECy X d) :
    ν.cup.app H' f' [] (α.app s d' z) =
      c * μ.cup.app H f [] z := by
  obtain ⟨Y,i,hi,_,a,rfl⟩ := hx.thin_image hμ.charted hd
  have t := pb.isPullback p i
  obtain ⟨b,e,r⟩ : ∃ b, b ≫ pb.fst p i = f' ∧ IsPullback b u (pb.snd p i) a := by
    refine ⟨t.lift f' (u ≫ a) (by rw [Category.assoc,s.w]), t.lift_fst ..,
      IsPullback.of_right ?_ (t.lift_snd ..) t⟩
    simpa only [t.lift_fst]
  subst f'
  have hd' := h.dim s hx.charted hd (n' := d') rfl
  have hi' := h.thin hμ hν t hi
  rw [hν.laws.nil hν hx' hd' hi' _ rfl, hμ.laws.nil hμ hx hd hi _ rfl,
    ← h.weigh t hi hi', (h.valid.rule t r hi.charted hi'.charted hx.charted hx'.charted).push
      hi.dim hi'.dim hd hd' rfl (proper_of_factor hx.proper hi.closed.mono rfl)]

lemma localShift (h : Shift μ ν α c) (hμ : μ.Valid) (hν : ν.Valid)
    (s : IsPullback f' u p f) (hx : Stage G H f) (hx' : Stage G' H' f') :
    LocalShift μ ν H f H' f' (α.base s) c where
  valid := h.valid.base s
  dim t _ hy _ := h.dim (t.paste_horiz s) hy.charted
  weigh t _ hy hy' hd _ _ z := by
    exact h.nil hμ hν (t.paste_horiz s) (hy.comp hx) (hy'.comp hx') hd z

/-- Change of base for intersection. -/
lemma cup [ECyAPI k] [CycleAPI k] [FlatAPI k] [EulerAPI k] [CarrierAPI k]
    (h : Shift μ ν α c) (hμ : μ.Valid) (hν : ν.Valid)
    (s : IsPullback f' u p f) {ls : List H.lineR} (t : Ticket G d n H f ls)
    (hx' : Stage G' H' f') (U : Map H' H u) (hn : n - n' = d - d') (z : ECy X n) :
    ν.cup.app H' f' (ls.map (linePull U)) (α.app s n' z) =
      c * μ.cup.app H f ls z := by
  rw [← Tether.cap_base]
  exact (h.localShift hμ hν s t.toStage hx').cup hμ hν t hx' U hn z

end Shift

end Cup
end OAI.NumberTheory.Langlands.AG
