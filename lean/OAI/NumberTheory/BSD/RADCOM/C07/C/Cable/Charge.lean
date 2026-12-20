module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Engine
import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Tensor
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Check
import OAI.NumberTheory.BSD.RADCOM.Pencil.Anchor
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed

/-!
# Cable charge calculus

Representation independence, scaling by a spectator cable.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open Sheet

variable {T : Tower} [T.Laws] {S U : Finset ℕ} {b : ℚ}

namespace Cable.Rep

variable {C : Sheet} [C.Linear KB] {X : Cable T C} {F G : Pen T C}
    (hf : X.Rep S b F) (hg : X.Rep S b G)
include hf hg

theorem eqOn : F.EqOn G (grid S b) :=
  (grid_grid ..).eqOn (fun _ => grid_diag)
    hf.act hf.linear hf.grid_subset hg.act hg.linear hg.grid_subset
    (by rintro _ ⟨_,hc,rfl⟩; rw [hf.obj hc, hg.obj hc])
    (by
      rintro _ _ _ _ ⟨_,hc,rfl⟩ hi hq hs
      rw [hf.map hc hq hs hi, hg.map hc hq hs hi])

theorem iso [Pen.Laws] : ∃ f, F.Iso G f :=
  ⟨_, ((hf.eqOn hg).isoOn.extend hf.lex hg.lex (Set.subset_inter hf.grid_subset hg.grid_subset)
    (by rw [hg.supp]; exact grid_cofinal _ _)).1⟩

end Cable.Rep

namespace Engine

variable [EvalTheory] [Pen.Laws] {W : Coh} [W.Strict] [W.C.Linear KB]
  {v : W.Place} {d : ℝ} {ω : v.Ev} {Y : Tests T W.C} (e : Engine d ω Y)
  {X Z : Cable T W.C} {F G H : Pen T W.C} {c : Widths}
include e

theorem charge_eq (h : X.Sound (v.Flat d) S b) (hf : X.Rep S b F)
    (hc : Above b c) (r) :
    X.charge ω.len Y S b c r = (F.gram Y ω.len.obj (diag S c)).quad r.adj := by
  rw [Cable.charge, e.iso (h.killed_sound e.pos.le h.rep_pen) (h.killed_sound e.pos.le hf)
    (h.rep_pen.supp.trans hf.supp.symm) (h.rep_pen.iso hf) (h.rep_pen.mem hc) (hf.mem hc)]

theorem charge_tail (h : X.Sound (v.Flat d) S b) {b'} (le : b ≤ b')
    (hc : Above b' c) (r) :
    X.charge ω.len Y S b' c r = X.charge ω.len Y S b c r :=
  e.charge_eq (h.mono le) (h.rep_pen.mono le) hc r

variable [EvalFlatTheory] [W.C.Compatible KB]

private theorem charge_joint
    (hx : X.Sound (v.Flat d) S b) (hz : Z.Sound (v.Flat d) U b)
    (hd : Disjoint S U) (hf : X.Rep S b F) (hg : Z.Rep U b G)
    (hh : H.Fine) (j : H.Joint (F.over (grid S b)) (G.over (grid U b)))
    (hc : Above b c) {r : QRow ℕ} (hr : r.Cols S) :
    (X*Z).charge ω.len Y (S∪U) b c r =
      X.charge ω.len Y S b c r * (ω.len.obj (Z.obj c) / d) := by
  have hrep := Cable.joint_rep hf hg hh j hd
  have hm := hx.mul hz e.pos.le hd
  have k := hm.killed_sound e.pos.le hrep
  have fk := hx.killed_sound e.pos.le hf
  have s : S ⊆ H.supp := hrep.supp.symm ▸ Finset.subset_union_left
  have u : U ⊆ H.supp := hrep.supp.symm ▸ Finset.subset_union_right
  have sub : grid S b ⊆ (H.slice S (diag U c)).dom :=
    fun _ ha => ⟨(grid_grid ..).width ha, j.mem ha (hc.mem_grid U)⟩
  have slice : (H.slice S (diag U c)).Sound (v.Killed d) := {
    toEx := k.ex.slice s _
    toLinear := k.linear.slice _ _
    all := fun _ ha => k.all ha.2
    nonempty := (grid_nonempty ..).mono sub
  }
  have tens : (F.tensR (Z.obj c)).Sound (v.Killed d) := {
    toEx := Cable.tensR_ex fk.ex fk.all (hz.all hc)
    toLinear := fk.linear.tensR _
    all := fun _ ha => (fk.all ha).mul_right _
    nonempty := fk.nonempty
  }
  have eq : (H.slice S (diag U c)).EqOn (F.tensR (Z.obj c)) (grid S b) := by
    rw [← hg.obj hc]
    have tmp := j.slice_left (hg.act.over hg.grid_subset) (hc.mem_grid U)
    rw [show (F.over (grid S b)).supp = S from hf.supp] at tmp
    exact ⟨tmp.obj, tmp.map⟩
  have iso := (eq.isoOn.extend slice.lex tens.lex (Set.subset_inter sub hf.grid_subset)
    (by rw [Pen.tensR_supp, hf.supp]; exact grid_cofinal _ _)).1
  rw [e.charge_eq hm hrep hc, e.charge_eq hx hf hc, diag_union hd,
    e.slice k s ((width_diag ..).mono u) (sub (hc.mem_grid S)) hr,
    e.iso slice tens hf.supp.symm ⟨_,iso⟩ (sub (hc.mem_grid S)) (hf.mem hc),
    e.tensR fk (hz.all hc) (hf.mem hc)]

theorem charge_mul
    (hx : X.Sound (v.Flat d) S b) (hz : Z.Sound (v.Flat d) U b)
    (hd : Disjoint S U) (hc : Above b c) {r : QRow ℕ} (hr : r.Cols S) :
    (X*Z).charge ω.len Y (S∪U) b c r =
      X.charge ω.len Y S b c r * (ω.len.obj (Z.obj c) / d) := by
  obtain ⟨_,j,hh⟩ := Cable.raw_product hx hz e.pos.le hx.rep_pen hz.rep_pen hd
  exact e.charge_joint hx hz hd hx.rep_pen hz.rep_pen hh j hc hr

end Engine
end OAI.NumberTheory.BSD.RADCOM.Braid
