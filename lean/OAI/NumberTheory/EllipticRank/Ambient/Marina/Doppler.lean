module
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Baffle
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Scan

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting

open OAI.NumberTheory.RankCircuits

open WPrism Wind Spectrum DeskTheory
open Flow (Ctx Test)
open NumberField

namespace Earshot
variable {ι : Type} [Fintype ι] {S : Scene} {p : Nat.Primes}
variable {F : Type} [Field F] [NumberField F] {G : Setup F S} {C : Ctx G.flow} {v : FinEmb F p}

-- Variants of Ray.pay_{row,step}, Ray.tune and Scanner.tune.
open Pane
variable {K : Type} [Field K] [NumberField K]
  {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}
variable {I : Type} [Fintype I]

variable {a : Chart S ι} {k : Sector ι}
variable (R : Ray P S) {h : ℝ} {x : C.Ω → I → ℤ}
variable [Flow.Laws G.flow] [Probing G]

lemma pay_row (focused : R.E = frame a) (hv : Baffled C v a k x)
    {t w} (att : Attest C v t w) (r)
    (pHit : (p.val : P.R) • r ∈ R.hears h w x)
    (uHit : P.u • r ∈ R.hears h w x) :
    Pays C v t (.probe h R.label (P.tone x r)) (k.mass * (R.c.mu * P.μ)) := by
  rw [R.heard, tone_smul, map_natCast, hit_p] at pHit
  rw [R.heard, tone_smul, hit_teich P.teich P.teich_norm, zero_sub] at uHit
  rcases R with ⟨D,E,b⟩
  change E = _ at focused
  subst E
  exact pay_probe hv att P.μ_pos.le (g := P.tone id r) (m := D.k) (b := b) (h := h)
    pHit uHit

lemma ray_step (focused : R.E = frame a) (hv : Baffled C v a k x)
    (fit : R.Fits h) {X r} (s : Step X r) :
    Pays C v (R.radio h x X) (R.radio h x (annex X r)) (k.mass * (R.c.mu * P.μ)) := by
  have old := R.checks (v := v) fit x X
  obtain ⟨w,att⟩ := attest C v (R.radio h x X)
  have hX := old.forces_self att
  rw [← add_zero (k.mass * (R.c.mu * P.μ))]
  refine (pay_row R focused hv att r (hX s.p) (hX s.u)).step ?_
  exact (old.add Checks.probe).implies (R.checks fit x _)
    (fun _ ww => annex_le.mpr ww)

lemma ray_tune (focused : R.E = frame a) (hv : Baffled C v a k x)
    (fit : R.Fits h) {X Y} (hx : R.D.floor I ≤ X) (xy : X ≤ Y) :
    Pays C v (R.radio h x X) (R.radio h x Y) (k.mass * (R.c.mu * P.len X Y)) := by
  refine R.D.induct (fun A B => Pays C v (R.radio h x A) (R.radio h x B)
    (k.mass * (R.c.mu * P.len A B))) ?_ ?_ hx xy
  · intro A _
    rw [P.len_zero le_rfl, mul_zero,mul_zero]
    exact Pays.free le_rfl
  · intro A r B m s b ih
    have i : A ≤ annex A r := le_sup_left
    rw [← P.len_add (R.D.finite m B) i b, s.len_annex, mul_add,mul_add]
    exact (ray_step R focused hv fit s).chain ih

/-- Scanner upgrade at price scaled by aperture mass. -/
lemma tune {g : Mesh p} (M : Scanner g P S)
    (focused : M.E = frame a) (hv : Baffled C v a k x)
    (fit : M.Fits h) {X Y} (hx : M.floor I ≤ X) (hy : X ≤ Y) :
    Pays C v (M.scan h x Y) (M.scan h x X)
      (k.mass * (∑ i, (g.cell i).mu * P.len (X i) (Y i))) := by
  rw [Finset.mul_sum]
  refine Pays.sum (fun i => ?_) _
  rw [← (M.pane i).len_dual (hx i) (hy i)]
  exact (ray_tune (M.ray i) focused hv (fit i) ((M.pane i).floor_dual _)
      ((M.pane i).dual_anti (hy i))).enlarge
    (Test.le_total (fun j => (M.ray j).radio h x ((M.pane j).dual (Y j))) i)

end Earshot

end OAI.NumberTheory.EllipticRank.Casting
