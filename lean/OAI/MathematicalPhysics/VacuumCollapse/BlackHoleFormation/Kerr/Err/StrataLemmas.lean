module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.Strata
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Caps

/-!
# Working with compact-region budgets
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err

set_option autoImplicit false
public section
noncomputable section

open scoped Extensions.Matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix
open SmoothBranching.CEFE

open SmoothBranching.Ultra Filter

variable {d : Drum} {e : Err d} {z : ∀ [UIdx], d.zone.Loc}
variable {k n N : ℕ} {l : Level} {b : Bool} {ε ε' : Hy ℝ} {t t' : d.Time}

lemma PCap.mono (h : e.PCap z n b ε) (hle : k ≤ n) : e.PCap z k b ε :=
  ⟨h.a.mono hle, h.w.mono hle⟩

lemma PCap.trans (h : e.PCap z n b ε) (hle : ε ≲ ε') : e.PCap z n b ε' :=
  ⟨h.a.trans hle, h.w.trans hle⟩

lemma PCap.bound (h : e.PCap z n b ε) : e.PCap z n false ε :=
  ⟨h.a.bound, h.w.bound⟩

lemma PCap.of_little (h : e.PCap z n true ε) : e.PCap z n b ε :=
  ⟨h.a.of_little, h.w.of_little⟩

lemma PCap.zero : (0 : Err d).PCap z n b ε :=
  ⟨Jet.Cap.zero, Jet.Cap.zero⟩

lemma Seed.zero : (0 : Err d).Seed N ε :=
  fun _ _ _ => .zero

lemma PCap.tier (h : e.PCap z n b ε) : e.Tier z n b ε :=
  ⟨h.mono (Nat.sub_le ..), fun _ => h⟩

lemma Tier.trans (h : e.Tier z n b ε) (hle : ε ≲ ε') : e.Tier z n b ε' :=
  ⟨h.all.trans hle, fun hx => (h.full hx).trans hle⟩

variable {R : (∀ [UIdx], d.zone.Loc) → Prop}

lemma Strata.restrict (h : e.Strata R N ε b t l) (hle : t' ≤ t) : e.Strata R N ε b t' l :=
  ⟨h.bulk.filter_mono (Drum.Time.bulk_mono hle), fun r hr => h.slice r (hr.trans hle)⟩

lemma Strata.localize (h : e.Strata R N ε b t l)
    {R' : (∀ [UIdx], d.zone.Loc) → Prop} (hs : ∀ z, R' z → R z) :
    e.Strata R' N ε b t l :=
  ⟨h.bulk.mono fun _ hp h' => hp (hs _ h'),
   fun r hr => (h.slice r hr).mono fun _ hp h' => hp (hs _ h')⟩

private lemma resize (h : ε ≲ ε') {A w : Hy ℝ} : ε*A/w ≲ ε'*A/w := by
  simp only [div_eq_mul_inv]
  exact (h.mul .rfl).mul .rfl

lemma Strata.weaken (h : e.Strata R N ε b t l) (hle : ε ≲ ε') :
    e.Strata R N ε' b t l :=
  ⟨h.bulk.mono fun _ hp hR => (hp hR).trans (resize hle),
   fun r hr => (h.slice r hr).mono fun _ hp hR => (hp hR).trans (resize hle)⟩

lemma Strata.zero : (0 : Err d).Strata R N ε b t l :=
  ⟨.of_forall fun _ _ => PCap.zero.tier, fun _ _ => .of_forall fun _ _ => PCap.zero.tier⟩

lemma Compact.collar (h : e.Compact N ε b t l) : e.Collar N ε b t l := by
  refine h.localize fun z hz => Bound.of_at 8 ?_
  exact hz.mono fun hz => by
    rw [abs_one]
    linarith only [hz.trans (le_abs_self _)]

lemma Collar.compact (h : e.Collar N ε b t l) (a : e.Apron N ε b t l) :
    e.Compact N ε b t l := by
  have aux (z : ∀ [UIdx], d.zone.Loc) {P : Prop} (hc : Ev (1/8 ≤ x z.val) → P)
      (ha : (1 ≲ x z.val ∧ Ev (x z.val ≤ 1/8)) → P) (hz : 1 ≲ x z.val) : P :=
    (ev_or.mp (.of_forall (le_total _ _))).elim hc (fun hx => ha ⟨hz,hx⟩)
  exact ⟨(h.bulk.and a.bulk).mono fun _ hh => aux _ hh.1 hh.2,
         fun r hr => ((h.slice r hr).and (a.slice r hr)).mono fun _ hh => aux _ hh.1 hh.2⟩

lemma Param.restrict (h : e.Param ε b t) (hle : t' ≤ t) :
    e.Param ε b t' := by
  rw [Drum.Time.le_iff] at hle
  exact ⟨fun z hz => h.val z ((hz.and hle).mono fun p => p.1.trans p.2),
    h.slabs.mono fun _ _ hs z hz => hs z ((hz.and hle).mono fun p => slab_mono p.2 p.1)⟩

lemma Param.weaken (h : e.Param ε b t) (hle : ε ≲ ε') :
    e.Param ε' b t :=
  ⟨fun z hz => (h.val z hz).trans hle,
   h.slabs.mono fun _ _ hs z hz n i => (hs z hz n i).trans (resize hle)⟩

lemma Param.zero : (0 : Err d).Param ε b t :=
  ⟨fun _ _ => Rel.norm_zero, Major.of_forall fun _ _ _ _ _ i => Jet.Cap.zero.D i⟩

lemma Param.der (h : e.Param ε b t) (z : ∀ [UIdx], d.zone.Loc)
    (hz : Ev (z.val 0 ≤ t.val)) (n : ℕ) (i : Fin 4) :
    Jet.PCap z n b (e.p.P i) (ε / (3 : Level).weight (z.val 0)) := by
  have hzs := hz.mono fun hz => mem_slab_current ⟨z.property.1.1, hz⟩
  simpa only [mul_one] using often_one h.slabs _ z hzs n i

lemma Param.cap (h : e.Param ε b t) (z : ∀ [UIdx], d.zone.Loc)
    (hz : Ev (z.val 0 ≤ t.val)) (n : ℕ) : Jet.PCap z n b e.p ε := by
  cases n with
  | zero => exact Jet.cap_zero_iff.mpr (h.val z hz)
  | succ n =>
    refine Jet.Cap.step (h.val z hz) fun i => (h.der z hz n i).trans (.of_abs_le ?_)
    apply Ev.of_forall
    intro
    rw [abs_div]
    exact div_le_self (abs_nonneg _) ((Level.one_le_weight _ z.property.1.1).trans (le_abs_self _))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err
