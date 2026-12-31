module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Paint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Binding.Meridian
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.End

/-!
# Globe rays through Lens on painted fabric
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Lens DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

namespace Packets

variable {N : Type} [AddCommGroup N] [Module R N]

lemma carries_lens (P : Packets K) (b : ℕ → ℝ) {X : Paint K → Submodule R M}
    {Y : Paint K → Submodule R N}
    (sat : ∀ d, P.Null d → (P.bar b).sat X d = X d)
    (f : M →ₗ[R] N) (k : Paint K) (hk : P.Null k)
    (h : ∀ d, P.Null d → X d ≤ (Y (d+k)).comap f) :
    (P.paint b X).Carries (P.paint b Y) (Lens.map f) k := by
  let t := P.bar b
  intro d
  apply (baseScore K).maps_lift (p := fun u => t.sat X (d+u)) (q := fun u => t.sat Y (d+k+u))
  intro u _ x hx
  refine Bar.mem_sat.mpr fun e he le => ?_
  have he' : P.Null (e-k) := Packets.Null.sub he.1 hk
  have lower : t.sat X (d+u) ≤ t.sat X (e-k) := Bar.sat_mono (by
    rw [le_sub_iff_add_le, add_right_comm]
    exact le)
  have eq := h _ he'
  rw [sub_add_cancel, ← sat _ he'] at eq
  exact eq (lower hx)

end Packets

namespace Cadre.Binding.Meridian

def lensRun : Module.End R M →+* (T R M).End :=
  { Lens.mapAdd with
    map_mul' := fun s t => Lens.map_comp s t
    map_one' := Lens.map_id }

variable {D : Cadre K} {P : Packets K} {L : D.Binding P}
  {G : ℕ → Local.Globe} {g : D.Gnomon G} (m : L.Meridian g)

def ray (i : ℕ) (U : Coef) : (G i).S →+* (T D.E.R (L.M U)).End :=
  lensRun.comp (m.run i U)

lemma ray_carries (i) (U) (sat : ∀ d, P.Null d → (P.bar D.b).sat (L.X U) d = L.X U d)
    (s p) (hp : (G i).pays s p) :
    (P.paint D.b (L.X U)).Carries (P.paint D.b (L.X U)) (m.ray i U s) (mark i (Pole.pin K p)) :=
  P.carries_lens D.b sat _ _ (P.null_mark _ _) fun _ => m.pays _ _ _ _ hp

lemma ray_natural (i) (s : (G i).S) {U V : Coef} (f : U →+ V) :
    (Lens.map (L.map f)).comp (m.ray i U s) = (m.ray i V s).comp (Lens.map (L.map f)) := by
  simpa only [Lens.map_comp] using! congrArg Lens.map (m.natural i s f)

lemma ray_comm (i j) (ne : i ≠ j) (U s t) :
    Commute (m.ray i U s) (m.ray j U t) :=
  (m.comm _ _ ne _ _ _).map lensRun

end Cadre.Binding.Meridian

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
