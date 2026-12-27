module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.RCLike
public import Mathlib.Analysis.Complex.Basic

/-!
# Nonzero meromorphic functions on ℂ

The multiplicative group of nonzero meromorphic functions is convenient here because
we work with formal quotients (including quotients where both functions vanish).
We always choose normalized representatives, analytic except for poles (value zero).
Multiplication in the group need not be pointwise multiplication, since zeros and
poles can cancel; of course the two agree at regular non-vanishing points.

This file introduces the type, order, and some basic API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Filter Set Topology

/-- Nonzero meromorphic function on ℂ, normalized at removable singularities and poles. -/
structure MFunc where
  toFun : ℂ → ℂ
  nf (z : ℂ) : MeromorphicNFAt toFun z
  finite (z : ℂ) : meromorphicOrderAt toFun z ≠ ⊤

namespace MFunc

instance : CoeFun MFunc fun _ => ℂ → ℂ := ⟨toFun⟩

/-- Signed order, positive at zeros and negative at poles. -/
def ord (f : MFunc) (z : ℂ) : ℤ :=
  (meromorphicOrderAt f z).untop (f.finite z)

variable {f g : MFunc} {z : ℂ}

theorem meromorphic (f : MFunc) : Meromorphic f :=
  fun z => (f.nf z).meromorphicAt

@[ext] theorem ext (h : ∀ z, f z = g z) : f = g := by
  have e : f.toFun = g.toFun := funext h
  cases f; cases g; congr

theorem order_eq (f : MFunc) (z : ℂ) :
    meromorphicOrderAt f z = f.ord z := by
  simp [ord]

theorem ord_zero : f.ord z = 0 ↔ f z ≠ 0 := by
  simpa [order_eq] using (f.nf z).meromorphicOrderAt_eq_zero_iff

theorem ord_nonneg : 0 ≤ f.ord z ↔ AnalyticAt ℂ f z := by
  simpa [order_eq] using (f.nf z).meromorphicOrderAt_nonneg_iff_analyticAt

theorem analyticAt (h : f.ord z = 0) : AnalyticAt ℂ f z :=
  ord_nonneg.mp h.ge

theorem eventually_ne (f : MFunc) (z : ℂ) :
    ∀ᶠ s in 𝓝[≠] z, f s ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (f.meromorphic z)).mp (f.finite z)

/-- Identity principle in the group of meromorphic functions. -/
theorem ext_germ (z : ℂ) (h : (f : ℂ → ℂ) =ᶠ[𝓝[≠] z] g) : f = g := by
  let d : ℂ → ℂ := f.toFun - g.toFun
  have hd : Meromorphic d := f.meromorphic.sub g.meromorphic
  have hz : meromorphicOrderAt d z = ⊤ := meromorphicOrderAt_eq_top_iff.mpr <|
    h.mono fun _ hs => sub_eq_zero.mpr hs
  ext w
  have hw : meromorphicOrderAt d w = ⊤ := by
    by_contra e
    exact hd.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨w, e⟩ z hz
  have he : (f : ℂ → ℂ) =ᶠ[𝓝[≠] w] g :=
    (meromorphicOrderAt_eq_top_iff.mp hw).mono fun _ hs => sub_eq_zero.mp hs
  exact (((f.nf w).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (g.nf w)).mp he).eq_of_nhds

/-- Nonzero entire functions as meromorphic functions. -/
def ofEntire (F : ℂ → ℂ) (h : ∀ z, AnalyticAt ℂ F z) (h0 : ∃ z, F z ≠ 0) : MFunc where
  toFun := F
  nf z := (h z).meromorphicNFAt
  finite := by
    have hm : Meromorphic F := fun z => (h z).meromorphicAt
    apply hm.exists_meromorphicOrderAt_ne_top_iff_forall.mp
    obtain ⟨z, hz⟩ := h0
    refine ⟨z, ?_⟩
    rw [(h z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hz]
    simp

instance : One MFunc :=
  ⟨ofEntire 1 (fun _ => analyticAt_const) ⟨0, one_ne_zero⟩⟩

@[simp] theorem one_apply (z : ℂ) : (1 : MFunc) z = 1 := rfl

instance : Inhabited MFunc := ⟨1⟩

end MFunc
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
