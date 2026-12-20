module

public import OAI.NumberTheory.BSD.C11.C.Inputs.API
import OAI.NumberTheory.BSD.C11.C.GrLim.API
import OAI.NumberTheory.BSD.Cat.Mat.Matrix

/-!
# The constant direction

In this direction the curve code is just the scalar section code acting
on the base by a matrix.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11

open AG AuxGeom ShaFiniteness Stage HeckeWeil.AR Function Finset
open scoped AuxFast

variable {ι : Type} [Fintype ι]

lemma fiber_testLine_const (t : ι → Tors) (H : Line M.sp) (y : (pow ι).K) :
    fiber (testLine t 0 H) y = H := by
  rw [fiber_testLine, track_const, pair_const, zero_add]

namespace Gauge

variable {C : Stage} {W : C.Obj} {G : Gauge W ι}
  {k : C.Scalars Kalg}
  [GaugeAPI] {H : Line M.sp} {d : ℤ}

lemma pool_const (hl : G.F.IsLinear k) (h : Deg' H d) (hd : 0 < d)
    (t : ι → Tors) {s} (hs : s ∈ Γ H) (x : W) :
    (fun r => k.map W (s r) x) ∈ G.pool t 0 H := by
  obtain ⟨v,rfl⟩ := (G.gauge t).bijective.2 x
  let f (r : Tors) := s r • lineCast (taut t) (taut (walk t 0 r))
  have read (r : Tors) :
      (G.gauge _).hom (G.F.hom (f r) v) = k.map W (s r) ((G.gauge t).hom v) := by
    dsimp only [f, LexMod.hom]
    rw [walk_const, lineCast_refl, hl.map_smul, LexMod.map_id,
      Scalars.act_apply, k.comm_apply]
    rfl
  rw [← funext read]
  refine G.pool_of_sections h hd f (fun y u => ?_) v
  rw [fiber_testLine_const]
  have eq : (fun r => fib (f r) y u ()) = u () • s := by
    funext r
    dsimp only [f]
    rw [walk_const, lineCast_refl, fib_smul, fib_id]
    exact mul_comm (s r) (u ())
  rw [eq]
  exact (Γ H).smul_mem _ hs

variable (t : ι → Tors) (H) (A : Finset Tors)

/-- k-fiber section matrix at y=0. -/
def constantEval : Fib (testVB t 0 H) →ₗ[Kalg] A → Kalg where
  toFun v r := secRow (testLine t 0 H) 0 v r
  map_add' v w := funext fun r => congrFun (map_add (secRow (testLine t 0 H) 0) v w) r
  map_smul' a v := funext fun r => congrFun (map_smul (secRow (testLine t 0 H) 0) a v) r

def constantMatrix : Matrix A (testVB t 0 H).ι Kalg :=
  LinearMap.toMatrix' (constantEval H t A)

variable {H A}

lemma constantEval_injective (h : Deg' H d) (hd : 0 < d) (hA : d < #A) :
    Injective (constantEval H t A) := by
  intro v w he
  apply GaugeAPI.readVB_joint h hd hA (t := t) (w := 0) (p := (pow ι).point 0)
  intro r hr
  funext i
  change fib (readVB t 0 H r) 0 v i = fib (readVB t 0 H r) 0 w i
  rw [fib_readVB _ _ _ h.rigid, fib_readVB _ _ _ h.rigid]
  exact congrFun he ⟨r,hr⟩

lemma constantMatrix_injective (k : C.Scalars Kalg) (W : C.Obj)
    (h : Deg' H d) (hd : 0 < d) (hA : d < #A) :
    Injective (W.matrix (k.map W) (constantMatrix H t A)) := by
  classical
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr (constantEval_injective t h hd hA))
  apply LeftInverse.injective (g := W.matrix (k.map W) (LinearMap.toMatrix' g))
  intro x
  rw [← Obj.Hom.comp_apply, ← Obj.matrix_mul, constantMatrix, ← LinearMap.toMatrix'_comp,
    hg, LinearMap.toMatrix'_id, Obj.matrix_one]
  rfl

lemma code_const [C.Strict] (hg : G.Good k)
    (h : Deg' H d) (hd : 0 < d) (hA : d < #A) :
    G.code t 0 H A = (W.matrix (k.map W) (constantMatrix H t A)).range := by
  symm
  apply eq_of_len_eq
  · intro x hx
    obtain ⟨y,rfl⟩ := Obj.Hom.mem_range.mp hx
    let f (j : (testVB t 0 H).ι) := secRow (testLine t 0 H) 0 (Pi.single j 1)
    have hf (j) : f j ∈ Γ H := by
      simpa only [fiber_testLine_const] using
        (GaugeAPI.isSec_testLine h hd t 0).mem 0 (Pi.single j 1)
    let z j (r : Tors) := k.map W (f j r) (y j)
    apply mem_code_pool.mpr
    refine ⟨∑ j, z j, (G.pool ..).sum_mem
      (fun j _ => pool_const hg.linear h hd t (hf j) (y j)), fun r => ?_⟩
    rw [Finset.sum_apply, Obj.matrix_apply, constantMatrix]
    simp_rw [LinearMap.toMatrix'_apply]
    rfl
  · rw [len_code hg.exact h hd hA, Obj.Hom.range, Obj.Hom.len_map_of_injective
        (constantMatrix_injective t k W h hd hA),
      ← GaugeAPI.rank_testVB h hd t 0, Int.cast_natCast]
    change (C.pi _).vol = _
    simp [Obj.vol_pi, VB.rank, mul_comm]

lemma constant
    {C₀ : ℕ → Stage} [∀ n, (C₀ n).Strict] {W₀ : ∀ n, (C₀ n).Obj} [C.Strict]
    {G₀ : ∀ n, Gauge (W₀ n) ι}
    {k₀ : ∀ n, (C₀ n).Scalars Kalg} {u : Ultrafilter ℕ}
    {g : GrLim W₀ W}
    (hi : ∀ n, (G₀ n).Good (k₀ n)) (hg : g.Good u k₀ k) (h : G.Good k)
    (hH : Deg' H d) (hd : 0 < d) (hA : d < #A) :
    g.code G₀ t 0 H A = G.code t 0 H A := by
  rw [code_const t h hH hd hA, GrLim.code, funext fun n => code_const t (hi n) hH hd hA]
  exact hg.range_eq _ (constantMatrix_injective t k W hH hd hA)

end Gauge
end OAI.NumberTheory.BSD.C11
