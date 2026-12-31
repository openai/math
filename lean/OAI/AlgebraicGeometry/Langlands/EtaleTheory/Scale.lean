module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.ETBundles
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.ResidueCompare

/-!
# Scale on line classes is determined on P¹

Over a connected X take a lens for a line l. The comparison rule for
the tautological quotient follows from the test on a fiber and on the
section killing the class. Restrict to the other section. Then pass to
general X by components.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg

variable {R B : Type} [Field R] [Field B] [Algebra R B]
variable {A C D : GAlg R} {f : A.Hom C} {t : C 2}
variable (h : PowerBasis f 2 t) (ha : A.Connected) (s : C.Hom A)
variable (hs : ∀ i x, s i (f i x) = x) (ht : s 2 t = 0)
include h ha hs ht

lemma PowerBasis.reduce_two (x : C.baseChange B 2) :
    x - f.baseChange B 2 (s.baseChange B 2 x) ∈ B ∙ C.inc B t := by
  induction x using baseChange_induction with
  | add _ _ hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hx hy
  | smul _ _ hx =>
    rw [map_smul, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ hx
  | inc x =>
    have hy : x - f 2 (s 2 x) ∈ R ∙ t := by
      apply h.reduce s hs ht
      intro i e y
      obtain rfl : i = 0 := by omega
      obtain ⟨_, rfl⟩ := ha.2 y
      simp
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
    rw [Hom.baseChange_inc, Hom.baseChange_inc, ← map_sub, ← hc, inc_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

lemma PowerBasis.test_two (g : C.Hom D) (hg : g 2 t ≠ 0)
    {x y : C.baseChange B 2} (es : s.baseChange B 2 x = s.baseChange B 2 y)
    (eg : g.baseChange B 2 x = g.baseChange B 2 y) : x = y := by
  have h0 := h.reduce_two ha s hs ht (x-y)
  rw [map_sub, es, sub_self, map_zero, sub_zero] at h0
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp h0
  replace eg := sub_eq_zero.mpr eg
  rw [← map_sub, ← hb, map_smul, Hom.baseChange_inc, smul_eq_zero, ← map_zero (D.inc B),
    (inc_injective B).eq_iff] at eg
  rw [eg.resolve_right hg, zero_smul] at hb
  exact sub_eq_zero.mp hb.symm

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space
open scoped TensorProduct

variable {K R : Type} [Field K] [Field R]
variable {D : HTheory K K} {E : HTheory K R}
variable {B : Type} [Field B] [Algebra K B] [Algebra R B]
variable {F : D.Filtration} {U : ℤ → AddSubgroup B} {cmp : PeriodMap D E B}
variable {X Y : Over (spec K)} {d i n : ℕ} {S : Square X d}


namespace PeriodLaws

variable (hp : PeriodLaws D E F U cmp)

/-- Failure to scale by `τ`. -/
def defect (τ : B) (hx : SP X) (l : Pic X.left) :=
  hp.hom hx 2 ((D.H _).inc B (D.c X l)) - τ • (E.H _).inc B (E.c X l)

lemma defect_zero (τ : B) (hx : SP X) : hp.defect τ hx 0 = 0 := by simp [defect]

variable (hd : D.Basic) (he : E.EtaleLaws)
include hd he

lemma defect_pull (τ : B) (hx : SP X) (hy : SP Y) (f : X ⟶ Y) (l : Pic Y.left) :
    E.pullB B f _ (hp.defect τ hy l) = hp.defect τ hx (Pic.pull f.left l) := by
  unfold defect
  rw [map_sub, ← hp.hom_pull hx hy, map_smul, GAlg.Hom.baseChange_inc, GAlg.Hom.baseChange_inc,
    hd.pull_c hx hy, he.basic.pull_c hx hy]

variable (g : Forms K) (c : Cones K)
include g c

lemma defect_csp (τ : B)
    (hτ : hp.defect τ (g.projCSP 2 (by decide)).toSP (projO K 2) = 0)
    (hx : CSP X) (l : Pic X.left) :
    hp.defect τ hx.toSP l = 0 := by
  obtain ⟨L⟩ := c.lens hx.toSP l
  rw [← L.pull_t, ← hp.defect_pull hd he τ hx.toSP L.sp]
  suffices hp.defect τ L.sp L.m = 0 by rw [this, map_zero]
  obtain ⟨x⟩ := g.point hx
  obtain ⟨k, _, ek⟩ := L.fibers x
  have b := he.lens_basis g hx.toSP L
  have hpj := (g.projCSP 2 (by decide)).toSP
  refine b.test_two (he.basic.connected hx.toSP hx.conn) (E.pull L.s) ?_ ?_ (E.pull k) ?_ ?_ ?_
  · intro i x; rw [← pull_comp_apply, L.full, pull_id_apply]
  · rw [he.basic.pull_c hx.toSP L.sp, L.pull_s, map_zero]
  · rw [he.basic.pull_c hpj L.sp, ek]
    simpa using he.tower_two.nonzero (show 1 < 2 by decide)
  · rw [hp.defect_pull hd he τ hx.toSP L.sp, L.pull_s, defect_zero, map_zero]
  · rw [hp.defect_pull hd he τ hpj L.sp, ek, hτ, map_zero]

lemma exists_scales : ∃ τ, hp.Scales τ := by
  have hx := (g.projCSP 2 (by decide)).toSP
  obtain ⟨τ, hn, _, hi, e⟩ := hp.normalize hx
  have e0 : hp.defect τ hx (projO K 2) = 0 := by
    apply sub_eq_zero.mpr
    rw [hp.hom_inc, GAlg.smul_inc]
    exact e
  refine ⟨τ, hn, hi, fun {X} hy l => sub_eq_zero.mp (show hp.defect τ hy l = 0 from ?_)⟩
  obtain ⟨C⟩ := g.components hy
  apply he.basic.components_extB B C
  intro a
  rw [hp.defect_pull hd he τ (C.sp a) hy, hp.defect_csp hd he g c τ e0 (C.csp a), map_zero]

end PeriodLaws
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
