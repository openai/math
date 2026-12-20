module

import OAI.NumberTheory.BSD.Cat.AddEquivalence
public import OAI.NumberTheory.BSD.C06.Match.IntegralProj
public import OAI.NumberTheory.BSD.C06.Split.LabelAction
public import OAI.NumberTheory.BSD.Cat.Neutral.Basic
public import OAI.NumberTheory.BSD.C03.Strong.Map
import OAI.NumberTheory.BSD.C03.Strong.Sat
import OAI.NumberTheory.BSD.C03.Strong.Amp
public import OAI.NumberTheory.BSD.C03.Slope.Conv
import OAI.NumberTheory.BSD.C03.Slope.BundleTilt
import OAI.NumberTheory.BSD.Prob.Label.Joint
public import OAI.NumberTheory.BSD.C03.TensorMaps

/-!
# Integral cells and labels: functoriality and neutral objects

Also: testing integrality after tensoring with a nonzero spectator.
-/

public section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage AC

variable {A A' : AC} {B D : A.Bundle} {B' : A'.Bundle}
variable {p : Cell B.Cut} {p' : Cell B'.Cut}

namespace Cell

theorem integral_iso (p : Cell B.Cut) (e : B ≅ᵦ D) :
    (p.iso e.fiber).Integral D ↔ p.Integral B := by
  have t := e.deg_map ⊤
  rw [Obj.Hom.map_top, Obj.Hom.range_eq_top.mpr e.fiber.surjective] at t
  rw [Integral, yes_iso, no_iso, e.deg_map, e.deg_map, t]
  rfl

theorem Integral.iso (hp : p.Integral B) (e : B ≅ᵦ D) : (p.iso e.fiber).Integral D :=
  (integral_iso p e).mpr hp

theorem Integral.left [A.Tensor] (hp : p.Integral B) (D : A.Bundle) :
    (p.left D.fiber).Integral (B ⊗ᵦ D) := by
  rw [integral_iff_proj, proj_left]
  exact hp.proj.tens D.id.integral

theorem Integral.right [A.Tensor] (hp : p.Integral B) (D : A.Bundle) :
    (p.right D.fiber).Integral (D ⊗ᵦ B) := by
  rw [integral_iff_proj, proj_right]
  exact D.id.integral.tens hp.proj

theorem Integral.link {F : A.Map A'} (hp : p.Integral B) (l : F.Link B B')
    (h : l.fiber.relCell p p') : p'.Integral B' :=
  integral_iff_proj.mpr (l.integral l h.proj hp.proj)

theorem Integral.clear_yes (hp : p.Integral B) (h : B.Neutral) : B.Clear p.yes := by
  refine h.clear_iff_nonneg.mpr ?_
  rw [← h.clear_top.deg_zero, ← hp]
  exact add_le_of_nonpos_right (h.deg_nonpos _)

theorem Integral.clear_no (hp : p.Integral B) (h : B.Neutral) : B.Clear p.no :=
  hp.compl.clear_yes h

theorem integral_iff_clear (h : B.Neutral) :
    p.Integral B ↔ B.Clear p.yes ∧ B.Clear p.no := by
  refine ⟨fun hp => ⟨hp.clear_yes h, hp.clear_no h⟩, fun hp => ?_⟩
  rw [Integral, hp.1.deg_zero, hp.2.deg_zero, h.clear_top.deg_zero, add_zero]

theorem relCell_integral_iff_of_deg {F : AddFun A.G A'.G}
    (l : F.Link B.fiber B'.fiber) (hd : ∀ U, B'.deg (l.cut U) = B.deg U)
    (h : l.relCell p p') : p'.Integral B' ↔ p.Integral B := by
  rw [Integral, ← h.yes.eq, ← h.no.eq, ← l.rel_top.eq, hd, hd, hd]
  rfl

theorem integral_nG {X : A.N.Obj} (p : Cell X.Cut) :
    (A.nG.cell p).Integral (A.nb X) := by
  rw [integral_iff_proj, AddFun.proj_cell]
  exact A.integral_nG_map _

theorem integral_iff_mem_nG (X : A.N.Obj) (p : Cell (A.nb X).Cut) :
    p.Integral (A.nb X) ↔ ∃ q : Cell X.Cut, A.nG.cell q = p := by
  refine ⟨fun hp => ?_, by rintro ⟨q,rfl⟩; exact integral_nG q⟩
  let t := A.ofNbMap X X hp.proj.lift
  have ht : (A.nG.root X).relHom (A.nG.root X) t p.proj := by
    rw [AddFun.Link.relHom, A.nG.root_map]
    exact (A.nG_map_ofNbMap hp.proj.lift).trans hp.proj.lift_fiber
  obtain ⟨q,hq⟩ := AddFun.Link.exists_relCell ht
  exact ⟨q,hq.root_eq⟩

end Cell

variable {α : Type*} [MeasurableSpace α] {x : Label B.Cut α}

theorem Label.Integral.clear (hx : x.Integral B) (h : B.Neutral) (s : Set α) :
    B.Clear (x.ev s) :=
  (hx.cell s).clear_yes h

theorem Label.integral_iff_clear (h : B.Neutral) :
    x.Integral B ↔ ∀ s, B.Clear (x.ev s) := by
  refine ⟨fun hx => hx.clear h, fun hx => Label.integral_of_meas fun s hs => ?_⟩
  rw [Cell.integral_iff_clear h, x.no_cell hs]
  exact ⟨hx s, hx sᶜ⟩

namespace Label

theorem integral_iso (x : Label B.Cut α) (e : B ≅ᵦ D) :
    (x.iso e.fiber).Integral D ↔ x.Integral B :=
  forall_congr' fun s => by rw [cell_iso, Cell.integral_iso]

theorem Integral.iso (hx : x.Integral B) (e : B ≅ᵦ D) :
    (x.iso e.fiber).Integral D :=
  (integral_iso x e).mpr hx

theorem Integral.left [A.Tensor] (hx : x.Integral B) (D : A.Bundle) :
    (x.left D.fiber).Integral (B ⊗ᵦ D) :=
  fun s => by rw [cell_left]; exact (hx.cell s).left D

theorem Integral.right [A.Tensor] (hx : x.Integral B) (D : A.Bundle) :
    (x.right D.fiber).Integral (D ⊗ᵦ B) :=
  fun s => by rw [cell_right]; exact (hx.cell s).right D

variable {x' : Label B'.Cut α}

theorem Integral.link {F : A.Map A'} [F.G.Scaling] (hx : x.Integral B)
    (l : F.Link B B') (h : l.fiber.relLabel x x') : x'.Integral B' :=
  fun s => (hx.cell s).link l (h.cell s)

theorem relLabel_integral_iff_of_deg {F : AddFun A.G A'.G} [F.RExact] [F.Scaling]
    (l : F.Link B.fiber B'.fiber) (hd : ∀ U, B'.deg (l.cut U) = B.deg U)
    (h : l.relLabel x x') : x'.Integral B' ↔ x.Integral B :=
  forall_congr' fun s => Cell.relCell_integral_iff_of_deg l hd (h.cell s)

theorem integral_nG {X : A.N.Obj} (x : Label X.Cut α) :
    (A.nG.label x).Integral (A.nb X) :=
  fun s => by rw [AddFun.cell_label]; exact Cell.integral_nG _

theorem integral_iff_mem_nG (X : A.N.Obj) (x : Label (A.nb X).Cut α) :
    x.Integral (A.nb X) ↔ ∃ y : Label X.Cut α, A.nG.label y = x := by
  refine ⟨fun hx => ?_, by rintro ⟨y,rfl⟩; exact integral_nG y⟩
  have h : ∃ y, (A.nG.root X).relLabel y x := by
    refine AddFun.Link.exists_relLabel fun s _ => ?_
    obtain ⟨q,hq⟩ := (Cell.integral_iff_mem_nG X (x.cell s)).mp (hx.cell s)
    have r : (A.nG.root X).relCell q (x.cell s) := by
      rw [← hq]; exact A.nG.root_rel_cell q
    exact ⟨q.yes,r.yes⟩
  obtain ⟨y,hy⟩ := h
  exact ⟨y,hy.root_eq⟩

theorem Integral.pair {β : Type*} [MeasurableSpace β]
    [StandardBorelSpace α] [StandardBorelSpace β] {y : Label B.Cut β}
    (hx : x.Integral B) (hy : y.Integral B) (h : x.Comm y) : (x.pair y).Integral B :=
  h.all_pair (Cell.closed_integral B) hx hy

end Label

/-! ## Lifting -/

section
variable {F : A.Map A'} [F.C.Full] [F.G.Vol]

theorem Cell.Integral.exists_related (hp : p'.Integral B') (l : F.Link B B') :
    ∃ q : Cell B.Cut, q.Integral B ∧ l.fiber.relCell q p' := by
  let := F.G.faithful_of_vol
  obtain ⟨f,hf⟩ := l.obj.surjective_map l.obj hp.proj.lift.obj
  have h : l.relHom l (B.ofObj B f) hp.proj.lift := hf
  have hh := h.fiber
  rw [Bundle.Integral.lift_fiber] at hh
  obtain ⟨q,hq⟩ := AddFun.Link.exists_relCell hh
  refine ⟨q, Cell.integral_iff_proj.mpr ?_, hq⟩
  rw [l.fiber.injective_map l.fiber (hq.proj.eq.trans hh.eq.symm)]
  exact Bundle.Hom.integral _

theorem Label.Integral.exists_related {x' : Label B'.Cut α}
    (hx : x'.Integral B') (l : F.Link B B') :
    ∃ y : Label B.Cut α, y.Integral B ∧ l.fiber.relLabel y x' := by
  let := F.G.faithful_of_vol
  have t : ∃ y, l.fiber.relLabel y x' := by
    refine AddFun.Link.exists_relLabel fun s _ => ?_
    obtain ⟨_,_,r⟩ := (hx.cell s).exists_related l
    exact ⟨_,r.yes⟩
  obtain ⟨y,r⟩ := t
  refine ⟨y, fun s => ?_, r⟩
  obtain ⟨q,hq,rq⟩ := (hx.cell s).exists_related l
  rw [l.fiber.injective_cell ((r.cell s).eq.trans rq.eq.symm)]
  exact hq

end

/-! ## Reflection from cylinders -/

namespace Cell
open HeckeWeil.AR

private theorem integral_of_link {F : A.Map A'} (l : F.Link B B')
    {c t} (d : F.Degree c t) (hc : c ≠ 0)
    (r : ∀ U, B'.Good (l.fiber.cut U) → B.Good U)
    (h : l.fiber.relCell p p') (hp : p'.Integral B') :
    p.Integral B := by
  have hy := hp.good_yes
  have hn := hp.good_no
  rw [← h.yes.eq] at hy
  rw [← h.no.eq] at hn
  have e := hp.price_add
  have m : len p.yes + len p.no = B.rank := by
    rw [← len_val, p.inf_eq_bot, p.sup_eq_top, Obj.Cut.len_bot, zero_add]
    rfl
  rw [← h.yes.eq, ← h.no.eq, l.price_degree d (r _ hy), l.price_degree d (r _ hn),
    l.mass_degree d, add_add_add_comm, ← mul_add, ← mul_add, m] at e
  have price := mul_left_cancel₀ hc (add_right_cancel e)
  rw [Integral, (r _ hy).deg_eq, (r _ hn).deg_eq, ← WithBot.coe_add, price, B.deg_top]

end Cell

variable [A.Tensor] [A.Tilted]

theorem Cell.integral_left_iff (h : 0 < D.rank) :
    (p.left D.fiber).Integral (B ⊗ᵦ D) ↔ p.Integral B := by
  refine ⟨Cell.integral_of_link (D.tensRightLink B) D.tensRight_degree h.ne'
    (fun U => ?_) (p.rel_left D.fiber), fun hp => hp.left D⟩
  change (B ⊗ᵦ D).Good ((D.fiber.tensRight.root B.fiber).cut U) → _
  rw [AddFun.root_cut, Obj.tensRight_cut, B.good_tens_top_iff D h]
  exact id

theorem Cell.integral_right_iff (h : 0 < D.rank) :
    (p.right D.fiber).Integral (D ⊗ᵦ B) ↔ p.Integral B := by
  refine ⟨Cell.integral_of_link (D.tensLeftLink B) D.tensLeft_degree h.ne'
    (fun U => ?_) (p.rel_right D.fiber), fun hp => hp.right D⟩
  change (D ⊗ᵦ B).Good ((D.fiber.tensLeft.root B.fiber).cut U) → _
  rw [AddFun.root_cut, Obj.tensLeft_cut, D.good_top_tens_iff B h]
  exact id

theorem Label.integral_left_iff (h : 0 < D.rank) :
    (x.left D.fiber).Integral (B ⊗ᵦ D) ↔ x.Integral B :=
  forall_congr' fun s => by rw [cell_left, Cell.integral_left_iff h]

theorem Label.integral_right_iff (h : 0 < D.rank) :
    (x.right D.fiber).Integral (D ⊗ᵦ B) ↔ x.Integral B :=
  forall_congr' fun s => by rw [cell_right, Cell.integral_right_iff h]

end OAI.NumberTheory.BSD
