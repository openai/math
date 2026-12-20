module
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.ArrCont

/-!
# Closedness and Lipschitz specialization

For a fixed place, duration and pair of bundles, specializable
arrows form a closed set. The specialization operation on it is
Lipschitz for the local rank distance on maps (expressed as the
charge rank of the difference).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Strict] {v : W.Place} {h : ℝ} {A B : W.C.Ob}
  {f g : W.G.Arr} {f' g' : W.C.Arr}

theorem Extended.gap_spec_graph_le (e : v.Extended) (p : 0 ≤ h)
    (a : W.Bundle A) (b : W.Bundle B) (hf : f :ₒ W.η.ob A ⟶ W.η.ob B)
    (hg : g :ₒ W.η.ob A ⟶ W.η.ob B) :
    W.charge.gap (v.spec h (A ⊞ B) f.graph) (v.spec h (A ⊞ B) g.graph)
      ≤ v.weight * h * dist f g := by
  rwₒ [Arr.dist_eq, ← gap_graph]
  exact (e.dom_graph a b hf).gap_spec_le p (e.dom_graph a b hg)

theorem Specializes.arr_sub_le (s : v.Specializes h A B f f')
    (t : v.Specializes h A B g g') (e : v.Extended) :
    W.charge.arr (f' - g') ≤ v.weight * h * dist f g := by
  rwₒ [← W.charge.gap_graph, ← s.graph, ← t.graph]
  exact e.gap_spec_graph_le s.nonneg s.left s.right s.on t.on

private theorem deficit_le (e : v.Extended) (s : v.Specializable h A B g)
    (hf : f :ₒ W.η.ob A ⟶ W.η.ob B) :
    W.charge.gap (v.red h A).full
      (((v.red h A).fst (v.red h B)).map (v.spec h (A ⊞ B) f.graph))
      ≤ v.weight * h * dist g f := by
  have a := (e.dom_graph s.left s.right s.on).spec_le s.nonneg
  have b := (e.dom_graph s.left s.right hf).spec_le s.nonneg
  have st := (v.tor_red s.nonneg (A ⊞ B)).strict
  rwₒ [red_plus] at a b st
  rwₒ [← s.total, W.charge.gap_map]
  refine le_trans ?_ (e.gap_spec_graph_le s.nonneg s.left s.right s.on hf)
  rw [Charge.gap, Charge.gap, sub_le_sub_iff_left]
  refine st.mono_le (inf_le_left.trans a) (inf_le_inf le_rfl ?_)
  rwₒ [← Arr.map_le_iff_le_comap]

theorem Extended.isClosed_specializable (e : v.Extended) (h A B) :
    IsClosed {f | v.Specializable h A B f} := by
  rw [isClosed_iff_frequently]
  intro f hf
  change ∃ᶠ g in 𝓝 f, v.Specializable h A B g at hf
  obtain ⟨_, s⟩ := hf.exists
  have hon : f :ₒ W.η.ob A ⟶ W.η.ob B :=
    isClosed_iff_frequently.mp (isClosed_on ..) f (hf.mono fun _ t => t.on)
  have t : Tendsto (fun g => v.weight * h * dist g f) (𝓝 f) (𝓝 0) := by
    have z : Tendsto (fun x => x) (𝓝 f) (𝓝 f) := tendsto_id
    simpa only [dist_self, mul_zero] using
      (z.dist (tendsto_const_nhds (x := f))).const_mul (v.weight * h)
  have le := le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds t
    (hf.mono fun _ u => deficit_le e u hon)
  rwₒ [Charge.gap, inf_of_le_right, sub_nonpos] at le
  apply e.specializable_of_total s.nonneg s.left s.right hon
  exact v.eq_of_charge_red s.nonneg le_rfl (by wt) le

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
