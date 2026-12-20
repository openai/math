module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Arc
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Faint
/-!
# Interpolating a point by a small arc

For x reducing to zero mod p, we connect 0 with [p]x by an arc
that itself reduces to zero. The parameter runs from 0 to p.
The two powers of p in [p]x allow the interpolation.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.NumberTheory.Transcendence.AGp

open OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

variable {p : ℕ} {K R S : Type} [CommRing K] [CommRing R] [CommRing S]
  {G : AGp (Sp K)} {ι : Type} (b : G.TanBasis ι) {s : K →+* R}

/-- Smooth lifting on weakly complete rings, modulo subideals of (p). -/
def ArcLiftable (p : ℕ) (G : AGp (Sp K)) : Prop :=
  ∀ ⦃T P : Type⦄ [CommRing T] [CommRing P] (_ : WC p T)
    (q : T →+* P) (_ : Surjective q) (_ : ∀ x, q x = 0 → (p : T) ∣ x)
    {s : K →+* T} {u : K →+* P} (e : q.comp s = u),
    Surjective (G.mapPt q e)

open RingHom

namespace TanBasis

variable (a : Arc p R S)

lemma left_base (s : K →+* R) : a.left.comp (a.i.comp s) = s := by
  rw [← RingHom.comp_assoc, a.left_i, RingHom.id_comp]

lemma right_base (s : K →+* R) : a.right.comp (a.i.comp s) = s := by
  rw [← RingHom.comp_assoc, a.right_i, RingHom.id_comp]

lemma fixed_base (s : K →+* R) : a.δ.Fixed (Sp.pt (a.i.comp s)) :=
  (Derivation.fixed_sp _).mpr fun _ => a.fixed _

open Ideal.Quotient

include b

lemma interpolate (sm : ArcLiftable p G) {x : G.atPt s} (hx : Faint (p : R) x) :
    ∃ y : G.atPt (a.i.comp s), Faint (p : S) y ∧
      G.mapPt _ (left_base a s) y = 0 ∧ G.mapPt _ (right_base a s) y = p • x := by
  let d := (p : S) * a.t
  let π := Ideal.Quotient.mk (Ideal.span {d})
  have πker (z : S) (h : π z = 0) : d ∣ z :=
    Ideal.mem_span_singleton.mp (eq_zero_iff_mem.mp h)
  have rs : Surjective a.right := fun z => ⟨a.i z, DFunLike.congr_fun a.right_i z⟩
  obtain ⟨P,_,q,f,g,hq,ef,eg,hf,hg,hfg⟩ :=
    exists_joint_quotient (f := π) mk_surjective rs
  have xe : Faint (p * p : R) (p • x) := b.faint_nsmul p dvd_rfl hx
  have e₁ : f.comp (q.comp (a.i.comp s)) = π.comp (a.i.comp s) := by
    rw [← RingHom.comp_assoc, ef]
  have e₂ : g.comp (q.comp (a.i.comp s)) = s := by
    rw [← RingHom.comp_assoc, eg, right_base]
  obtain ⟨z,zf,zg⟩ := glue_closed hf hg hfg e₁ e₂ 0 (p • x) (by
    intro C _ c i j e _ _
    rw [xe, map_zero]
    have ee := DFunLike.congr_fun e (q d)
    rw [RingHom.comp_apply, RingHom.comp_apply, ← f.comp_apply, ← g.comp_apply,
      ef, eg, eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)] at ee
    simpa [d,a.right_t] using ee.symm)
  have pd : (p : S) ∣ d := dvd_mul_right ..
  obtain ⟨y,hy⟩ := sm a.good.wc q hq (fun r hr => pd.trans (πker r (by
    rw [← ef, RingHom.comp_apply,hr,map_zero]))) (s := a.i.comp s) rfl z
  rw [← hy, mapPt_mapPt] at zf zg
  have faint := faint_of_quot π (s := a.i.comp s) rfl mk_surjective πker
    ((DFunLike.congr_fun (G.mapPt_congr ef.symm) y).trans zf)
  exact ⟨y,faint.of_dvd pd, faint _ _ (by simp [d,a.left_t]),
    (DFunLike.congr_fun (G.mapPt_congr eg.symm) y).trans zg⟩

end TanBasis
end OAI.NumberTheory.Transcendence.AGp
