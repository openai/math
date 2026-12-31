module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Tuned
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay

/-!
# Recovering singleton tests after batching
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function Scale DC

variable {R : Type} [Ring R]


section
variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G : Fabric R D} {K L : Set D} {d e : D}

namespace CRT

variable {a A : D}

theorem compress (h : F.CRT a (A-a)) (K) :
    F.Covers (insert A K) (insert a K) := by
  have n : a ≤ A := sub_nonneg.mp h.right
  intro d
  rw [F.den_insert (h.left.trans n), F.den_insert h.left]
  exact sup_le_sup (F.mono (sub_le_sub_left n d)) le_rfl

theorem spread (h : F.CRT a (A-a)) (K d) :
    F.To (insert a K) (d-(A-a)) (insert A K) d := by
  refine ⟨F.mono (sub_le_self d h.right), ?_⟩
  rw [F.den_insert h.left, F.den_insert (h.left.trans (sub_nonneg.mp h.right)),
    sub_sub, sub_add_cancel]
  exact sup_le_sup le_rfl (F.den_mono K (sub_le_self d h.right))

theorem notchBij (h : F.CRT a (A-a)) (K d) :
    Bijective (F.up (insert a K) (sub_le_self d h.right)).f :=
  (h.symm.waive.cut (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))).bij d

def expand (h : F.CRT a (A-a)) (K d) :
    F.slot (insert a K) d ⟶d F.slot (insert A K) d :=
  (h.spread K d).map.comp (Hom.inv _ (h.notchBij K d))

theorem expand_up (h : F.CRT a (A-a)) (K d) :
    (h.expand K d).comp (F.up (insert a K) (sub_le_self d h.right)) = (h.spread K d).map := by
  ext x
  simp [expand]

theorem expand_rf (h : F.CRT a (A-a)) (K d) (x : (F.w d).space)
    {y : F.A} (hy : y - (x:F.A) ∈ (F.w (d-a)).space) (hz : y ∈ (F.w (d-(A-a))).space) :
    (h.expand K d).f ((F.rf (insert a K) d).f x) =
      (F.rf (insert A K) d).f ⟨y,F.mono (sub_le_self d h.right) hz⟩ := by
  have e : (F.up (insert a K) (sub_le_self d h.right)).f ((F.rf (insert a K) _).f ⟨y,hz⟩) =
      (F.rf (insert a K) d).f x := by
    rw [F.up_rf, ← sub_eq_zero, ← map_sub, F.rf_zero]
    exact F.le_den (Set.mem_insert _ _) h.left d hy
  rw [← e, expand, Hom.comp_f, LinearMap.comp_apply, Hom.inv_f_f]
  rfl

end CRT
end

variable {I : Batch}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {F G : Fabric R (HD I K)}
variable {s t : Set (HD I K)} {d e a r : HD I K} {i j : ℤ}
variable {p : F.Spin} {b : I.Blocks} {A q : HP I K} {x : ℕ}

namespace Spin.Tuned

theorem hydrate_eq (h : p.Tuned) (c : Chop b A q)
    (k : F.CRT (mark x q) (mark x A - mark x q))
    (hs : Spread b.ν s) (hd : Laid b.ν d) :
    let f := p.act b.ν (insert (mark x A) s) d
    f.comp ((k.expand s d).comp (((k.compress s).map d).comp f)) = f := by
  dsimp
  have ht : Spread b.ν (insert (mark x A) s) := .insert (c.laid.mark _) hs
  ext z
  obtain ⟨z,rfl⟩ := F.rf_surj _ _ z
  obtain ⟨y,hy,hz⟩ := k.slice (p.stay hd _ z.2)
  simp only [Hom.comp_f, LinearMap.comp_apply]
  rw [p.act_rf ht hd, Covers.map_rf, k.expand_rf _ _ _ hy hz, p.act_rf ht hd,
    ← sub_eq_zero, ← map_sub, F.rf_zero]
  exact F.le_den (Set.mem_insert _ _) (k.left.trans (sub_nonneg.mp k.right)) d
    (h _ _ _ _ c d hd _ _ z.2 hy hz)

/-- The piece determines `νz`. -/
theorem hydrate (h : p.Tuned) (c : Chop b A q)
    (k : F.CRT (mark x q) (mark x A - mark x q))
    (hs : Spread b.ν s) (hd : Laid b.ν d) (z : (F.slot (insert (mark x A) s) d).H i) :
    let f := (p.act b.ν (insert (mark x A) s) d).H i
    f ((k.expand s d).H i (((k.compress s).map d).H i (f z))) = f z :=
  LinearMap.congr_fun (by
    have := congrArg (fun f => Hom.H f i) (h.hydrate_eq c k hs hd)
    simpa only [Hom.comp_H] using this) z

theorem from_piece (h : p.Tuned) (c : Chop b A q)
    (k : F.CRT (mark x q) (mark x A - mark x q))
    (hs : Spread b.ν s) (hd : Laid b.ν d) (z : (F.slot (insert (mark x A) s) d).H i)
    (y : (F.slot (insert (mark x q) s) (d-(mark x A - mark x q))).H i)
    (hy : (F.up _ (sub_le_self d k.right)).H i y =
      ((k.compress s).map d).H i ((p.act b.ν _ d).H i z)) :
    (p.act b.ν _ d).H i ((k.spread s d).map.H i y) = (p.act b.ν _ d).H i z := by
  rw [← k.expand_up, Hom.comp_H, LinearMap.comp_apply, hy]
  exact h.hydrate c k hs hd z

theorem lift_piece (h : p.Tuned) (c : Chop b A q)
    (k : F.CRT (mark x q) (mark x A - mark x q))
    (hs : Spread b.ν s) (hd : Laid b.ν d) (z : (F.slot (insert (mark x A) s) d).H i) :
    ∃ y, (p.act b.ν _ d).H i ((k.spread s d).map.H i y) = (p.act b.ν _ d).H i z := by
  obtain ⟨y, hy⟩ := (Hom.quasi_of_bijective _ (k.notchBij s d) i).2
    (((k.compress s).map d).H i ((p.act b.ν _ d).H i z))
  exact ⟨y, h.from_piece c k hs hd z y hy⟩

end Spin.Tuned

namespace Spin

variable (p)

theorem τ_factor (b : I.Blocks) (hs : Spread I.all s) (hd : Laid I.all d)
    (z : (F.slot s d).H i) :
    (p.act (I.τ * b.μ) s d).H i ((p.act b.ν s d).H i z) = (p.act I.τ s d).H i z := by
  rw [← LinearMap.comp_apply, ← Hom.comp_H,
    ← p.act_mul (hs.of_all _) (hd.of_all _) (hs.of_all _) (hd.of_all _), b.τ_factor]

theorem e_factor (b : I.Blocks) (hs : Spread b.ν s) (hd : Laid b.ν d)
    (z : (F.slot s d).H i) :
    (p.act I.e s d).H i ((p.act b.ν s d).H i ((p.act I.e s d).H i z)) =
      (p.act I.e s d).H i z := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Hom.comp_H, ← Hom.comp_H,
    ← p.act_mul .e .e hs hd, ← p.act_mul (.mul .e hs) (.mul .e hd) .e .e, b.e_ν_e]

end Spin
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
