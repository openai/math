module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub.Sound
public import OAI.NumberTheory.Langlands.Cyc.Pt.Fog
public import OAI.NumberTheory.Langlands.Cyc.Vertex

/-!
# A chosen sample near a lag

Choose an angular distribution probing nominal contact `Q`
with a lag point. Used when `Q` tends to infinity after the lag.
On the successful branch use a fog frame. Otherwise still
pick an arbitrary point residually.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj
open Cyc Filter

variable {p : ℕ} [Fact p.Prime]

private theorem mist_exists (p : ℕ) [Fact p.Prime] (k : ℤ) (Q : ℝ) :
    ∃ U : UFrame (Pt p), U.f ≤ residual (Pt p) ∧
      (v (base p k) < Q → ∃ V : Vertex (base p k) Q, U = Pt.fog (base p k) V.r) := by
  obtain ⟨q, hv, hq⟩ : ∃ q, v (base p k) < q ∧ (v (base p k) < Q → q=Q) := by
    by_cases hd : v (base p k) < Q
    · exact ⟨_,hd, fun _ => rfl⟩
    · obtain ⟨t,ht⟩ := exists_gt (v (base p k))
      exact ⟨t,ht,fun h => (hd h).elim⟩
  obtain ⟨V⟩ := vertex (good_base p k) hv
  refine ⟨_, Pt.fog_residual V.mem, fun h => ?_⟩
  obtain rfl := hq h
  exact ⟨V,rfl⟩

public def mist (p : ℕ) [Fact p.Prime] (k : ℤ) (Q : ℝ) : UFrame (Pt p) :=
  (mist_exists p k Q).choose


public lemma mist_residual (p : ℕ) [Fact p.Prime] (k : ℤ) (Q : ℝ) :
    (mist p k Q).f ≤ residual (Pt p) :=
  (mist_exists p k Q).choose_spec.1

public lemma mist_eq_fog {k : ℤ} {Q : ℝ} (h : v (base p k) < Q) :
    ∃ V : Vertex (base p k) Q, mist p k Q = Pt.fog (base p k) V.r :=
  (mist_exists p k Q).choose_spec.2 h

public lemma mist_contact {k : ℤ} {Q : ℝ} (h : v (base p k) < Q) :
    ∀ᶠ z in (mist p k Q).f, Contact Q z.val (base p k) := by
  obtain ⟨V,hV⟩ := mist_eq_fog h
  rw [hV]
  exact (Pt.fog_tendsto V.mem).eventually (V.fog_contact.mono (fun _ h => h.2))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj

