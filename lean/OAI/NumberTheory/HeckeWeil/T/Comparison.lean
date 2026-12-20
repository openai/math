module
public import OAI.NumberTheory.HeckeWeil.T.GetsAPI
public import OAI.NumberTheory.HeckeWeil.T.Gets.Dense
public import OAI.NumberTheory.HeckeWeil.T.Gets.Sum

/-!
# Comparison API
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

variable {K R : Type} [Field K] [Finite R]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g h : Gen K R} {c : ℝ}

namespace Ctx

omit [Field K] [Finite R] in
lemma inside_g (hg : g.In s) : inside g.view.layout s := by
  intro a ha
  exact Finset.mem_insert.mpr (hg (by simpa using! ha))

variable {w : g.view.Space → ℝ}

/-- Dense expansion of generator. -/
def packed (hw : g.Extends w) := kit g.view.layout w hw.1 g.dense

lemma pack_pair (hg : g.In s) (hw : g.Extends w) :
    Gets C r s 0 g (packed hw) ∧ Gets C r s 0 (packed hw) g := by
  have p : (packed hw).In s := kitIn (inside_g hg) hw.1 _
  have rel (a x y) : g.view.rel a x y ↔
      (packed hw).view.rel a (g.view.encode x) (g.view.encode y) := by
    simp [packed, kit]
  have cov (j i) (h : (packed hw).T j i ≠ 0) : ∃ x, g.view.encode x = i := by
    by_contra n
    exact h (g.view.expand_of_notMem (g.T j) n)
  exact ⟨Gets.k_fwd hg p _ rel (fun x => (congrFun hw.2 x).symm)
    (fun j x => (g.sep.expand_encode ..).symm) cov,
    Gets.k_rev p hg _ (fun _ _ _ => (rel ..).symm) (fun x => congrFun hw.2 x)
      (fun j x => g.sep.expand_encode ..) cov⟩

end Ctx

open Ctx

namespace Gets

lemma k_step (hg : g.In s) (hh : h.In s) {k : ℕ} (p : Step C k c g h) :
    Gets C r s (c + C.unit r s * Real.log k) g h := by
  obtain ⟨v, u, hv, hu, A, ha, e⟩ := p
  let T (i : Fin k) : Matrix R g.view.Space K := Matrix.of fun j => mv (A i) (h.dense j)
  have z (i) : Gets C r s c ((packed hv).set (T i)) (packed hu) :=
    k_dense (inside_g hh) (inside_g hg) hu.1 hv.1 (ha i).1 (ha i).2 (fun _ => rfl)
  have gv := (pack_pair (C := C) (r := r) hg hv).1
  have uh := (pack_pair (C := C) (r := r) hh hu).2
  refine gv.k_then (k_through ?_ uh)
  have eq : g.dense = ∑ i, T i := by
    let := Fintype.ofFinite h.view.Space
    ext j y
    simp only [Matrix.of_apply, e, T, Matrix.sum_apply, mv_apply, Finset.sum_mul]
    exact Finset.sum_comm
  simpa using k_sum gv.inIn uh.outIn T eq z

end Gets

end Gen

open Gen

instance : GetsAPI where
  getsRules := {
    refl := Gets.k_refl
    mono := Gets.k_mono
    weaken p _ h := Gets.k_weaken p h
    trans := Gets.k_trans
    shift := Gets.k_shift
    prod p _ _ _ _ _ q := Gets.k_prod p q
    rows p _ _ f := Gets.k_rows p f
    left p _ _ _ A := Gets.k_left p A
    piece hg hh _ x y a _ e c g h b := Gets.k_piece hg hh x y a e c g h b
    iso hg _ he := Gets.k_iso hg he
    restrict hg _ _ f hf := Gets.k_restrict hg f hf
    scale hg a _ hc := Gets.k_scale hg a hc
    zero := Gets.k_zero
    rescore hg _ hw _ hc := Gets.k_rescore hg hw hc
    face hg _ hw hn _ ht := Gets.k_face hg hw hn ht
    of_step hg hh _ _ p := Gets.k_step hg hh p
    concat := Gets.k_concat
    fork hh _ p _ ht := Gets.k_double _ (Gets.k_fork hh p ht)
    of_branch p i _ ht := Gets.k_of_branch p i ht
    of_sum hg hh _ _ T e _ p := Gets.k_double _ (Gets.k_sum hg hh T e p)
    hub := Gets.k_hub
    full := Gets.k_full }

end OAI.NumberTheory.HeckeWeil.T
