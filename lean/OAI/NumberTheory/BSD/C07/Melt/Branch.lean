module

public import OAI.NumberTheory.BSD.C07.Melt.Event
import OAI.NumberTheory.BSD.C07.Melt.Lift
import OAI.NumberTheory.BSD.C07.Melt.Cell
import OAI.NumberTheory.BSD.Central.Point.LabelSpec
import OAI.NumberTheory.BSD.Prob.Label.Embed
import OAI.NumberTheory.BSD.C14.Box.Point
import OAI.NumberTheory.BSD.Central.Point.TensorMaps

/-!
# The branches of a trial live on separate summands
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

set_option autoImplicit false

namespace OAI.NumberTheory.BSD

private theorem exists_dual_cell {A : AC} [A.Tensor] {X : A.Bundle} (P : A.Point)
    (e : X ⟶ᵦ X) (he : e ∘ᵦ e = e) :
    ∃ (p : Cell X.DCut) (p' : Cell (P.obj X).DCut),
      P.dspec X p.yes = p'.yes ∧ P.dspec X p.no = p'.no ∧
      p.undual.proj = e.fiber := by
  let p := Cell.ofProj e.fiber
  have proj : p.proj = e.fiber := Cell.proj_ofProj (by
    rw [show e.fiber * e.fiber = (e ∘ᵦ e).fiber from rfl, he])
  have adapt := (P.regular_proj_iff _ p).mp (proj.symm ▸ P.regular_fiber e)
  refine ⟨p.dual, (p.push (P.spec X)).dual, ?_, ?_, proj⟩
  · exact congrArg OrderDual.toDual adapt.no.symm
  · exact congrArg OrderDual.toDual adapt.yes.symm


namespace AC.Point

variable {A : AC} [A.Tensor] {X Y : A.Bundle} (P : A.Point)

private theorem aisle_yes {p : Cell (P.obj X).DCut} {e : X ⟶ᵦ X}
    (h : p.undual.proj = P.map e) {f : X ⟶ᵦ Y} (hf : f ∘ᵦ e = f) :
    (P.map f).drange ≤ p.yes := by
  have : (P.map e).drange = p.yes := h ▸ p.undual.drange_proj
  rw [← this, ← hf, map_comp, ← Hom.dmap_top, Hom.comp_dmap]
  exact Hom.dmap_le_drange ..

private theorem aisle_no {p : Cell (P.obj X).DCut} {e : X ⟶ᵦ X}
    (h : p.undual.proj = P.map e) {f : X ⟶ᵦ Y} (hf : f ∘ᵦ e = 0) :
    (P.map f).drange ≤ p.no := by
  have : (P.map e).dker = p.no := h ▸ p.undual.dker_proj
  rw [← this, ← Hom.dmap_eq_bot, ← Hom.dmap_top, ← Hom.comp_dmap, ← map_comp, hf]
  apply OrderDual.ofDual.injective
  simp

private theorem aisle_preserves {p : Cell (P.obj (X ⊗ᵦ Y)).DCut} {e : Y ⟶ᵦ Y}
    (h : p.undual.proj = P.map (X.id ⊗ₕᵦ e)) (x) :
    p.Preserves (P.dbox _ _ x ⊤) := by
  rw [Cell.preserves_iff_dmap, h, map_tens, map_id]
  exact (P.dmap_tensHom_dbox_le ..).trans (P.dbox_mono _ _ le_rfl le_top)

end AC.Point

namespace C07.Trial
open AC
open RankCircuits.EC (Geo)

variable {E : Geo} {S : ArithSys} {d : Dial} (R : Recipe S E d)

namespace Recipe

private def shade (k : Sig) : R.aux ⟶ᵦ R.aux :=
  Bundle.Hom.pi fun i => if i.1 = k then Bundle.eval _ i else 0

private theorem eval_shade (k : Sig) (i : Sig × Colr) :
    Bundle.eval _ i ∘ᵦ R.shade k =
    if i.1 = k then Bundle.eval _ i else 0 :=
  Bundle.eval_pi ..

private theorem shade_sq (k : Sig) :
    R.shade k ∘ᵦ R.shade k = R.shade k := by
  apply Bundle.pi_ext; intro i
  rw [← Bundle.Hom.comp_assoc, eval_shade]
  split
  · rw [eval_shade, ite_eq_left ‹_›]
  · rw [Bundle.Hom.zero_comp]

private def aisle (k : Sig) : R.fuel ⟶ᵦ R.fuel :=
  (d.water S).id ⊗ₕᵦ R.shade k

private theorem aisle_sq (k : Sig) :
    R.aisle k ∘ᵦ R.aisle k = R.aisle k := by simp [aisle, shade_sq]

private theorem proj_aisle (k k' : Sig) (β : Colr) :
    R.proj k' β ∘ᵦ R.aisle k = if k' = k then R.proj k' β else 0 := by
  by_cases h : k' = k <;> simp [proj, aisle, eval_shade, h]

variable [RFClosed] {ι : Type} [Finite ι]
    (T : Thermos S E ι) (i : ι) (τ : Dyad) (a : ι → ℚ)
    (B : Box) (w : ℝ) (P : S.A.Point)

private theorem burst_aisle (k k' : Sig) (α : Colr) :
    R.burst T i a B w k' α ∘ᵦ (T.Y a B w).id ⊗ₕᵦ R.aisle k =
      if k' = k then R.burst T i a B w k' α else 0 := by
  rw [burst_expand, Bundle.Hom.sum_comp]
  by_cases h : k' = k <;> simp [h, Bundle.Hom.comp_assoc, proj_aisle]

public theorem hitAt_le_sparkAt (e k) :
    R.hitAt T i τ a B w P e k ≤ R.sparkAt T i a B w P k := by
  cases e
  · exact le_rfl
  · exact inf_le_left

public theorem branch (k : Sig) :
    ∃ (p : Cell (R.X T a B w).DCut) (p' : Cell (P.obj (R.X T a B w)).DCut),
      P.dspec _ p.yes = p'.yes ∧ P.dspec _ p.no = p'.no ∧
      (∀ e, R.hit T i τ a B w e k ≤ p.yes) ∧
      (∀ k' ≠ k, ∀ e, R.hit T i τ a B w e k' ≤ p.no) ∧
      ∀ x, p.Preserves (S.A.genPoint.dbox _ _ x ⊤) := by
  obtain ⟨p,p',y,n,h⟩ := exists_dual_cell P ((T.Y a B w).id ⊗ₕᵦ R.aisle k)
    (by simp [aisle_sq])
  change p.undual.proj = S.A.genPoint.map ((T.Y a B w).id ⊗ₕᵦ R.aisle k) at h
  refine ⟨p,p',y,n,?_,?_,S.A.genPoint.aisle_preserves h⟩
  · intro e
    refine (R.hitAt_le_sparkAt ..).trans (iSup_le fun α =>
      S.A.genPoint.aisle_yes h ?_)
    rw [burst_aisle, ite_eq_left rfl]
  · intro k' hn e
    refine (R.hitAt_le_sparkAt ..).trans (iSup_le fun α =>
      S.A.genPoint.aisle_no h ?_)
    rw [burst_aisle, ite_eq_right hn]

end Recipe

variable {R} [RFClosed] {ι : Type} [Finite ι]
    {T : Thermos S E ι} {X : RDiag S.A (goodPrimes E)}

public theorem Nook.branch (n : Nook T R X) (B : Box) (w : ℝ)
    (P : S.A.Point) (k : Sig) :
    ∃ (p : Cell (X.slot B w).DCut) (p' : Cell (P.obj (X.slot B w)).DCut),
      P.dspec _ p.yes = p'.yes ∧ P.dspec _ p.no = p'.no ∧
      (∀ e, n.wing B w e k ≤ p.yes) ∧
      (∀ k' ≠ k, ∀ e, n.wing B w e k' ≤ p.no) ∧
      ∀ x, p.Preserves (n.push B w x) := by
  obtain ⟨p,p',yes,no,hy,hn,st⟩ := R.branch T n.i n.τ n.a B w P k
  have m := S.A.genPoint.tug_embed (n.slot B w)
  have h := m.isCutHom
  have h' := (P.tug_embed (n.slot B w)).isCutHom
  refine ⟨p.push (S.A.genPoint.tug (n.slot B w)), p'.push (P.tug (n.slot B w)),
    ?_, ?_, ?_, ?_, fun x => h.push_preserves (st x)⟩
  · rw [h.yes_push, h'.yes_push, P.dspec_tug, yes]
  · rw [h.no_push, h'.no_push, P.dspec_tug, no]
  · intro e; rw [h.yes_push]; exact m.mono (hy _)
  · intro k' hne e; rw [h.no_push]; exact m.mono (hn _ hne _)

end C07.Trial

end OAI.NumberTheory.BSD
