module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.SiteMap.Realization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.System
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Fold

/-!
# Stage as H geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

namespace Stage

open CategoryTheory MonoidalCategory H2 _root_.Filter Filter Topology

variable {I R J K : Type} [Nonempty I] [CommRing R] [CharZero R] [NormedField K]
  {s : SiteMap I R J K} {m : Menu I} (p : Stage s m) {X Y : m.rig R}

instance : p.geo.Geo where
  complete := p.complete
  cat _ := cat0

instance : p.geo.AllTight where
  tight := p.tight

instance : p.geo.Factor where
  eq _ _ _ _ := by rw [cross,p.dist_ten_sq]; ring

section

include p

theorem aligned_origin (X : m.rig R) :
    s.Aligned (Scroll.origin (X.shape.pull s.σ)) := (p.pair_origin X).aligned

theorem aligned_act (e : X ≅ Y) {x : s.RowType X} (hx : s.Aligned x) :
    s.Aligned (x.act (s.map (Reg.mat e.hom))) := by
  obtain ⟨_,h⟩ := hx
  exact (p.pair_act e h).aligned

variable (X Y)

theorem aligned_shift {x : s.RowType X} (hx : s.Aligned x) (c : ℝ) :
    s.Aligned (x.shift (fun j => s.L j * c)) := by
  obtain ⟨_,h⟩ := hx
  exact (p.pair_shift X h c).aligned

theorem aligned_tensor {x : s.RowType X} {y : s.RowType Y}
    (hx : s.Aligned x) (hy : s.Aligned y) :
    s.Aligned (x.tensor y) := by
  obtain ⟨_,h⟩ := hx
  obtain ⟨_,k⟩ := hy
  exact (p.pair_tensor X Y h k).aligned

end


theorem act_perm_apply (e : Reg.Renum X Y) (x : s.RowType X) (j) :
    x.act (s.map (Reg.mat (Menu.perm e).hom)) j =
      Factor.pull (e.reix (s.σ j)).symm (x j) := by
  rw [Reg.mat_perm_hom, s.map_perm, x.act_reindex_apply]
  rfl

include p in
theorem pair_perm (e : Reg.Renum X Y) {y x : s.RowType X}
    {y' x' : s.RowType Y} (h : s.Pair y x)
    (hy : ∀ᶠ j in s.u, y' j = Factor.pull (e.reix (s.σ j)).symm (y j))
    (hx : ∀ᶠ j in s.u, x' j = Factor.pull (e.reix (s.σ j)).symm (x j)) :
    s.Pair y' x' := by
  apply (p.pair_act (Menu.perm e) h).congr
  · have em : (Reg.mat (Menu.perm e).inv).tr = Reg.mat (Menu.perm e).hom :=
      e.reix.symm.tr_mat
    filter_upwards [hy] with j hj
    rw [em, hj, act_perm_apply]
  · filter_upwards [hx] with j hj
    rw [hj, act_perm_apply]

theorem eval_perm (e : Reg.Renum X Y) {x : s.RowType X} (hx : s.Aligned x)
    {y : s.RowType Y} (hy : ∀ᶠ j in s.u, y j = Factor.pull (e.reix (s.σ j)).symm (x j)) :
    p.eval Y y = Menu.perm e ◃ p.eval X x := by
  rw [← p.eval_act (Menu.perm e) hx]
  symm
  refine p.eval_congr Y (p.aligned_act (Menu.perm e) hx) ?_
  filter_upwards [hy] with j hj
  rw [hj, act_perm_apply]

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
