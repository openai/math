module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Shuttle.ShuttleGlass
import OAI.NumberTheory.Langlands.AFExact

/-!
# Echo proof
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
namespace Shuttle

open ED
open scoped Ac

theorem echoes [Division] [PencilExtension.{0}] : EchoAPI where
  fixed := by
    intro T s hs d _ C D _ _ _ _ j _ inj g tight X A hA i hi f u hu h0
    have E := effective hs g
    have p : IsPencil (lifted g s) Set.univ (X.post j) := by
      apply (carries hs tight hA).iso E
      refine .mk (fun W _ => (i W).i) ?_
      intro W V _ _ a
      rw [Diagram.post_map X, ← hi a]
      exact ((i W).commute (i V) _).symm
    let v W := (i W).send (i W) (T.gen.map (u W))
    have hv : (X.post j).Natural (X.post j) Set.univ v := by
      intro W V _ _ a
      unfold v
      rw [Diagram.post_map, ← hi a, ← Lens.send_seq, ← Lens.send_seq, ← T.gen.map_seq,
        ← T.gen.map_seq, hu trivial trivial]
    have q : Runs X j := by
      intro W x
      have h := p.pencil_sq E (Set.mem_univ W) x trivial trivial
      change ShortExactA _ _ at h
      apply h.of_iso (.refl _) (j.bipIso _ _).symm (.refl _)
      · rw [Diagram.post_map, Diagram.post_map, ← j.bipIso_lift]; simp
      · simp only [Diagram.post_map]
        simp [j.bipIso_desc]
    have q' : Runs X (AF.id C) := fun W x => inj.of_map_shortExact (q W x)
    obtain ⟨w, hw, e, -⟩ := descend (k := AF.id C) inj (fun _ _ _ _ h => h)
      (fun _ _ g => ⟨g, rfl⟩) q q q' q' hv h0.symm
    have ex : ∃ x, X.Natural X Set.univ x ∧ x 0 = f := ⟨w, hw, e⟩
    rw [echo, dite_eq_left ex]
    intro W
    refine congrFun (p.natural_ext p E hv (ex.choose_spec.1.post j) (W := 0) ?_) W
    simpa only [ex.choose_spec.2] using h0

end Shuttle
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
