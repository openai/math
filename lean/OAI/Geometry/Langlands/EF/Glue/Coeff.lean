module

public import OAI.Geometry.Langlands.EF.Glue.Shapes
import OAI.Geometry.Langlands.EF.DSLOps
import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
# Extracting a coefficient via the assembly settings map
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Glue

variable {s : Scale}

private abbrev In (s : Scale) := s.Cost × s.Cost × Page.Desc s
private abbrev Out (s : Scale) := Query s × Dial s × s.Cost

private def send (sim : Page.Desc s → Dial s) (i : In s) : Out s :=
  (regular i.1, sim i.2.2, i.2.1)

private def compile (base : Out s) (sim : Page.Desc s → Dial s)
    (o : Shrink.Output s) : Coeff s :=
  fun x => iv (x = base) + ∑ᶠ i, o.coeff i * iv (x = send sim i)

-- bound using public types
def compileVol (s : Scale) : ℕ :=
  let size := width (Query s × Dial s × s.Cost)
  272 * (size + (s.tiny 12 + (size + s.tiny 8) + width (s.Cost × s.Cost × Page.Desc s))) + 1

private theorem compile_tv (base : Out s) {sim : Page.Desc s → Dial s}
    {o : Shrink.Output s} (hs : TC (s.tiny 8) sim) (ht : TV (s.tiny 12) o.coeff) :
    TV (compileVol s) (compile base sim o) := by
  unfold compile compileVol
  refine TV.add ?_ ?_
  · tvolume
    simp only [Nat.add_zero, le_refl]
  · unfold send regular
    tvolume [hs, ht]
    simp only [Nat.add_zero, Nat.zero_add, finsum_zero, le_refl]

private theorem compile_support (base : Out s) (sim : Page.Desc s → Dial s)
    (o : Shrink.Output s) (x : Out s) (h : compile base sim o x ≠ 0) :
    x = base ∨ ∃ i, x = send sim i ∧ o.coeff i ≠ 0 := by
  refine or_iff_not_imp_left.mpr fun h' => ?_
  unfold compile at h
  rw [show iv (x = base) = 0 from ite_eq_right h', zero_add] at h
  obtain ⟨i, hi⟩ := FS.exists_ne_of_sum_ne h
  obtain ⟨hi, he⟩ := mul_ne_zero_iff.mp hi
  exact ⟨i, by_contra fun h => he (ite_eq_right h), hi⟩

private theorem compile_sum (base : Out s) (sim : Page.Desc s → Dial s)
    (o : Shrink.Output s) (t : Out s → ℚ) :
    (∑ᶠ x, (compile base sim o x : ℚ) * t x) =
      t base + ∑ᶠ i, (o.coeff i : ℚ) * t (send sim i) := by
  simp only [compile, Int.cast_add, FS.intCast_sum, Int.cast_mul, add_mul, FS.sum_add, FS.sum_mul]
  congr 1
  · rw [finsum_eq_single _ base]
    · simp
    · intro x hx
      simp [hx]
  · rw [FS.sum_comm]
    refine finsum_congr fun i => ?_
    rw [finsum_eq_single _ (send sim i)]
    · simp
    · intro x hx
      simp [hx]

set_option backward.isDefEq.respectTransparency.types false in
theorem assemble {k m cap : ℕ} {β : Type} [Bits β]
    {l : Layout s k} {w : Shell s k β} {o : Shrink.Output s}
    (hw : w.Good l m) (ho : o.Good l.count (s.e / 2^(m+8)) cap)
    (hvol : compileVol s ≤ s.tiny 7)
    (z : s.Cost) (hz : s.exp z = 0) :
    ∃ f, Assembled l w o m cap f := by
  obtain ⟨aId, ha, hId⟩ := hw.identity
  obtain ⟨sim, ht, hsim⟩ := hw.simulation o.dict
  let base : Out s := (queryId, aId, z)
  refine ⟨compile base sim o, (compile_tv base ht ho.tv).mono hvol, ?_, ?_⟩
  · intro q a j h
    rcases compile_support _ _ _ _ h with he | ⟨⟨i₀,i,g⟩, he, hn⟩
    · unfold base at he
      cases he
      exact ⟨ha, by simp [hz]⟩
    · cases he
      have hp := ho.support _ _ _ hn
      exact ⟨(hsim g hp.1).1, hp.2⟩
  intro r d p κ
  let t (x : Out s) := H w r d x.2.1 p * (wt x.2.2 * κ x.1)
  calc
    _ = ∑ᶠ x, (compile base sim o x : ℚ) * t x := by
      rw [FS.sum_prod_type]
      refine finsum_congr fun q => ?_
      rw [FS.sum_prod_type]
      refine finsum_congr fun a => ?_
      rw [C, FS.sum_mul, FS.mul_sum]
      refine finsum_congr fun j => ?_
      dsimp only [t]
      ac_rfl
    _ = _ := by
      rw [compile_sum]
      congr 1
      · dsimp only [t, base]
        rw [wt, hz, zpow_zero, one_mul, H, hId]
        dsimp only [frameTarget, port, iv]
        split_ifs <;> rfl
      rw [FS.sum_prod_type]
      refine finsum_congr fun j₀ => ?_
      rw [FS.sum_prod_type, G, Shrink.Output.eval, FS.sum_mul]
      refine finsum_congr fun j => ?_
      rw [FS.sum_mul]
      refine finsum_congr fun g => ?_
      by_cases hn : o.coeff (j₀, j, g) = 0
      · rw [hn, Int.cast_zero, zero_mul, mul_zero, zero_mul, zero_mul]
      dsimp only [t, send]
      have hp := ho.support j₀ j g hn
      rw [H, (hsim g hp.1).2, Page.Layout.eval, wt]
      ac_rfl

end OAI.Geometry.Langlands.EF.Glue
