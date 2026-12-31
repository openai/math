module

public import OAI.NumberTheory.Langlands.LocalWD.Comparison.Aligned
public import OAI.NumberTheory.Langlands.LocalWD.Away.Parameter
public import OAI.NumberTheory.Langlands.LocalWD.Away.Comparison
public import OAI.NumberTheory.Langlands.GaloisMap

/-!
# Restriction of a Kummer cocycle and alignment
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace KummerSystem

variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [Field L]
    (s : KummerSystem K p) (f : ClosureHom K L)

omit [Fact p.Prime] in
def map : KummerSystem L p where
  x := f.base s.x
  ne_zero := (map_ne_zero _).mpr s.ne_zero
  u n := f.bar (s.u n)
  val := by rw [s.val, f.commutes]
  compat n := by rw [← map_pow, s.compat]
  z n := f.bar (s.z n)
  primitive n := (s.primitive n).map_of_injective f.bar.injective
  compat_z n := by rw [← map_pow, s.compat_z]

theorem c_map (g : AbsGal L) : (s.map f).c g = s.c (f.galMap g) := by
  refine (s.map f).unique _ _ fun n => ?_
  rw [ζ]
  change g (f.bar (s.u _)) = f.bar (s.z _) ^ _ * f.bar _
  rw [← f.bar_galMap, s.spec, ζ, map_mul, map_pow]

end KummerSystem

namespace LocalWD.Away

open Comparison LocalWeil WeilDegree

variable {K L : Type}
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  {p : ℕ} [Fact p.Prime]
  (s : KummerSystem K p) (f : ClosureHom K L)
  (j : LocalWeil L →* LocalWeil K) (hj : Compatible j) (ho : IsOpenMap j)
  (hf : ∀ w, toGalois K (j w) = f.galMap (toGalois L w))

include hf

omit [IsUltrametricDist K] [IsUltrametricDist L] in
theorem parameter_map (w : LocalWeil L) :
    parameter (s.map f) w = parameter s (j w) := by
  rw [parameter, parameter, KummerSystem.c_map, hf]

include hj

theorem action_eq (w : LocalWeil L) :
    action (parameter s) (j w) = action (parameter (s.map f)) w := by
  rw [action, action, normChar_apply, normChar_apply, hj.q_zpow_deg, parameter_map s f j hf]

include ho

def aligned (hc : IsParameter (parameter s)) (hc' : IsParameter (parameter (s.map f))) :
    (comparison hc (toGalois K).toMonoidHom).Aligned
      (comparison hc' (toGalois L).toMonoidHom) f.galMap.toMonoidHom j where
  π := hf
  s := action_eq s f j hj hf
  d := rfl
  u := j
  small := by
    change Filter.map j (nhds 1) = nhds 1
    simpa using ho.map_nhds_eq (hj.continuous.continuousAt (x := 1))
  τ := hf
  t := action_eq s f j hj hf

end LocalWD.Away
end OAI.NumberTheory.Langlands
