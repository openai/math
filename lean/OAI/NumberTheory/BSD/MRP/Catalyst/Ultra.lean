module
public import OAI.NumberTheory.BSD.MRP.Catalyst.Defs
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal
public import OAI.NumberTheory.BSD.C04.RLim.Basic
import OAI.NumberTheory.BSD.MRP.Catalyst.Approx
import OAI.NumberTheory.BSD.Cat.Arrow.Ultra
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Obtaining the catalyst property in a rank ultraproduct

We use unweighted tensor rank ultraproducts along countably incomplete
ultrafilters. The target should have an object of volume in (0,1) (so in
particular such an object exists in almost all factors).

We don't assume arrows lift. First prove the bridge statement
for arrows obtained as limits. Then apply this to inclusion and quotient
arrows of cuts, which always lift.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.MRP.Catalyst

open ShaFiniteness Stage Obj HeckeWeil.AR Filter Transport
open scoped Topology

variable {ι : Type*} {u : Ultrafilter ι} {C : ι → Stage} {D : Stage}
variable {P : Transport C D} [P.Exact]

private theorem eps [UFree u] :
    ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε u (𝓝 0) := by
  obtain ⟨n, hn⟩ := UFree.exists_tendsto (U := u)
  exact ⟨fun i => 1 / ((n i : ℝ) + 1), fun i => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hn⟩

private def Tiny (C : Stage) : Prop :=
  ∃ X : C.Obj, 0 < X.vol ∧ X.vol < 1

private theorem eventually_tiny (h : P.Ultra u) (hs : Tiny D) :
    ∀ᶠ i in (u : Filter ι), Tiny (C i) := by
  obtain ⟨x, hp, hlt⟩ := hs
  obtain ⟨X, ⟨l⟩⟩ := h.lift x
  have hx := h.tendsto_vol l
  simp only [Pi.one_apply, one_mul] at hx
  exact (hx.eventually (Ioo_mem_nhds hp hlt)).mono fun i hi => ⟨X i, hi⟩

private theorem unit_link (h : P.Ultra u) {B : ∀ i, (C i).Obj}
    (ht : Tendsto (fun i => (B i).vol) u (𝓝 1)) :
    ∃ b, b.vol = 1 ∧ Nonempty (P.Link B b) := by
  have ha : P.adm B := by
    apply h.adm
    simp only [Pi.one_apply, one_mul]
    exact ⟨2, ht.eventually (ge_mem_nhds one_lt_two)⟩
  obtain ⟨b, ⟨l⟩⟩ := P.has ha
  have hb := h.tendsto_vol l
  simp only [Pi.one_apply, one_mul] at hb
  exact ⟨b, tendsto_nhds_unique hb ht, ⟨l⟩⟩

variable [UFree u]
variable [∀ i, (C i).Tensor] [∀ i, (C i).TensorVol] [∀ i, (C i).TensorFlat]
variable [D.Tensor] [D.TensorVol] [P.Monoidal]

private theorem bridge_limit (h : P.Ultra u) (hs : Tiny D)
    {W X Z : ∀ i, (C i).Obj} {w x z : D.Obj}
    {l : P.Link W w} {m : P.Link X x} {n : P.Link Z z}
    {F : ∀ i, W i ⟶ₒ X i} {G : ∀ i, X i ⟶ₒ Z i}
    {f : w ⟶ₒ x} {g : x ⟶ₒ z}
    (hf : l.relHom m F f) (hg : m.relHom n G g) :
    ∃ b : D.Obj, b.vol = 1 ∧ Attains (f ⊗ₕ b.id) (g ⊗ₕ b.id) (min f.rk g.rk) := by
  obtain ⟨ε, hp, he⟩ := eps (u := u)
  have ha (i : ι) : ∃ B : (C i).Obj, ∃ T : X i ⊗ₒ B ⟶ₒ X i ⊗ₒ B,
      1 ≤ B.vol ∧ B.vol ≤ 1 + ε i ∧ (Tiny (C i) →
        (min (F i).rk (G i).rk - ε i) * B.vol ≤
          (G i ⊗ₕ B.id ∘ₒ T ∘ₒ F i ⊗ₕ B.id).rk) := by
    by_cases ht : Tiny (C i)
    · obtain ⟨B, h₁, h₂, T, hT⟩ := approx ht (F i) (G i) (hp i)
      exact ⟨B, T, h₁, h₂, fun _ => hT⟩
    · refine ⟨(C i).unit, 0, TensorVol.vol_unit.ge, ?_, fun h' => (ht h').elim⟩
      rw [TensorVol.vol_unit]
      exact le_add_of_nonneg_right (hp i).le
  choose B T h₁ h₂ hT using ha
  have hu : Tendsto (fun i => 1 + ε i) u (𝓝 1) := by simpa using he.const_add 1
  have hB : Tendsto (fun i => (B i).vol) u (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu h₁ h₂
  obtain ⟨b, hb, ⟨k⟩⟩ := unit_link h hB
  refine ⟨b, hb, (m.tens k).map (m.tens k) T, le_antisymm ?_ ?_⟩
  · rw [← mul_one f.rk, ← mul_one g.rk, ← hb, ← Hom.rk_tens_id, ← Hom.rk_tens_id]
    exact Attains.le ⟨_,rfl⟩
  · have hlo := (((h.tendsto_rk_unscaled hf).min (h.tendsto_rk_unscaled hg)).sub he).mul hB
    rw [sub_zero, mul_one] at hlo
    have hhi := h.tendsto_rk_unscaled <| (hg.tens k.rel_id).comp
      (((m.tens k).rel_map _ T).comp (hf.tens k.rel_id))
    exact le_of_tendsto_of_tendsto hlo hhi ((eventually_tiny h hs).mono (fun i hi => hT i hi))

variable [D.TensorFlat]

/-- The catalyst property in a rank ultraproduct with a small object. -/
theorem of_ultra (h : P.Ultra u) (hs : ∃ x : D.Obj, 0 < x.vol ∧ x.vol < 1) :
    Catalyst D where
  bridge {w x z} f g := by
    obtain ⟨X, ⟨l⟩⟩ := h.lift x
    obtain ⟨U, hU⟩ := h.cut_surj l f.range
    obtain ⟨V, hV⟩ := h.cut_surj l g.ker
    obtain ⟨b, hb, ha⟩ := bridge_limit h hs (l.rel_incl hU) (l.rel_proj hV)
    rw [Cut.rk_incl, ← Hom.rk_eq, Cut.rk_proj, ← Hom.rk_eq_sub] at ha
    refine ⟨b, hb, ?_⟩
    change Attains (f ⊗ₕ b.id) (g ⊗ₕ b.id) (min f.rk g.rk)
    refine ha.congr ?_ ?_
    · change (b.tensRight.map _).range = (b.tensRight.map f).range
      rw [← b.tensRight.cut_range, ← b.tensRight.cut_range, Cut.range_incl]
    · change (b.tensRight.map _).ker = (b.tensRight.map g).ker
      rw [← b.tensRight.cut_ker, ← b.tensRight.cut_ker, Cut.ker_proj]

end OAI.NumberTheory.BSD.MRP.Catalyst
