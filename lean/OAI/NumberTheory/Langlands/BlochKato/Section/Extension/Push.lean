module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Extension
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Stamp
public import OAI.NumberTheory.Langlands.BlochKato.Section.Symmetry

/-!
# Model push

An extension transports models by taking boundary closure of raw images.
Closure commutes up to bd, push preserves lattice, charges and finite
χ. When the principal embedding extends to divisors, push commutes
with twists; probes by specialization to actual prefixes are also
probes after pushing.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Extension

open Fam Transverse
open scoped ENNReal

variable {D E : DivSys} {F : Fam D} {G : Fam E} {j : D.pr →+ E.pr}
  (i : Extension j F G)

lemma scalar_pr (p : D.pr) : i.hom (F.scalar p) = G.scalar (j p) := by
  simpa using i.cut p (F.scalar 0)

lemma small {x} (h : F.Small x) : G.Small (i.hom x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_,(i.le_iff.mpr hp).trans_eq (i.scalar_pr p)⟩

lemma large {x} (h : F.Large x) : G.Large (i.hom x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_,(i.scalar_pr p).symm.trans_le (i.le_iff.mpr hp)⟩

/-- Push model. -/
@[expose] def push (M : F.Model) : G.Model :=
  .of _ (i.small M.small) (i.large M.large)

lemma push_val (M) : (i.push M).val = G.bd (i.hom M.val) := rfl

lemma push_mono : Monotone i.push :=
  fun _ _ h => (Model.le_def ..).mpr (G.bd.monotone (i.le_iff.mpr h))

lemma push_inf (M N) : i.push (M ⊓ N) = i.push M ⊓ i.push N := by
  ext; simp [push_val, G.bd_inf]

lemma push_free : i.push F.free = G.free := by
  ext; simp [push_val]

lemma push_aut (σ : F.Aut) (τ : G.Aut) (h : ∀ x, i.hom (σ x) = τ (i.hom x)) (M) :
    i.push (σ.model M) = τ.model (i.push M) := by
  ext; simp [push_val, h]

variable [F.Sound] [G.Sound] [BasicAPI]

lemma rk_gen {x} (hx : F.Small x) : rk (G.gen (i.hom x)) = rk (F.gen x) := by
  have h := tendsto_nhds_unique (G.basic.tendsto_gen_width (i.small hx) (i.hom ⊥))
    ((F.basic.tendsto_gen_width hx ⊥).congr (fun _ => by rw [i.ell]))
  simpa [gap] using h

lemma band_toReal (k a) {x} (hx : F.Small x) (y) :
    (G.band k a (i.hom x) (i.hom y)).toReal = (F.band k a x y).toReal :=
  tendsto_nhds_unique (G.basic.tendsto_band k a (i.small hx) (i.hom y))
    ((F.basic.tendsto_band k a hx y).congr (fun _ => by rw [i.ell]))

lemma beta (k) {x y} (hx : F.Small x) (hy : F.Large y) :
    G.beta k (i.hom x) (i.hom y) = F.beta k x y := by
  rw [← ENNReal.ofReal_toReal (G.basic.beta_finite k (i.small hx) (i.large hy)).ne,
    ← ENNReal.ofReal_toReal (F.basic.beta_finite k hx hy).ne]
  congr 1
  exact tendsto_nhds_unique (G.basic.tendsto_beta k (i.small hx) (i.large hy))
    ((F.basic.tendsto_beta k hx hy).congr (fun _ => (i.band_toReal k _ hx y).symm))

lemma bd_bd {x} (hx : F.Small x) (hl : F.Large x) :
    G.bd (i.hom (F.bd x)) = G.bd (i.hom x) := by
  refine le_antisymm (?_ : _ ≤ (Model.of _ (i.small hx) (i.large hl)).val)
    (G.bd.monotone (i.le_iff.mpr (F.le_bd x)))
  refine Model.bd_le_iff.mpr (G.basic.le_bd_iff.mpr ⟨?_,fun k => ?_⟩)
  · obtain ⟨p,hp⟩ := i.large hl
    exact le_top.trans ((G.basic.gen_scalar p).symm.trans_le (G.gen_mono hp))
  · rw [i.beta k (F.small_bd hx) hl, F.beta_bd]

lemma push_sup (M N) : i.push (M ⊔ N) = i.push M ⊔ i.push N := by
  ext
  simp only [push_val, Model.val_sup,
    i.bd_bd (M.small.sup N.small) (M.large.mono le_sup_left), map_sup,
    G.bd.closure_sup_closure_left, G.bd.closure_sup_closure_right]

lemma beta_push (k) (M N) :
    G.beta k (i.push M).val (i.push N).val = F.beta k M.val N.val := by
  rw [push_val, push_val, (G.beta k).congr_left (G.beta_bd ..) ((G.beta k).zero (G.le_bd _)),
    (G.beta k).congr_right (G.beta_bd ..) ((G.beta k).zero (G.le_bd _)),
    i.beta k M.small N.large]

lemma twist_pr (p : D.pr) (M) :
    i.push (twist p.val M) = twist (j p).val (i.push M) := by
  ext
  rw [push_val, F.basic.twist_pr, i.cut, map_neg,
    G.basic.twist_pr, push_val, G.basic.cut_bd]

variable [AxisAPI]

lemma charges_push (M) : (i.push M).charges = M.charges := by
  funext k
  have h {M N} (le : M ≤ N) :
      (i.push N).charges k - (i.push M).charges k = N.charges k - M.charges k := by
    rw [G.ax.charges_sub (i.push_mono le), F.ax.charges_sub le, i.beta_push]
  have h₀ := h (show M ≤ M ⊔ F.free from le_sup_left)
  have h₁ := h (show F.free ≤ M ⊔ F.free from le_sup_right)
  rw [i.push_free, G.ax.charges_free, F.ax.charges_free] at h₁
  linarith only [h₀,h₁]

lemma stamp_raw {M : F.Model} (hm : M.FiniteChi) :
    Stamp (i.hom M.val) ⊥ 1 (i.push M).charges M.chi.toReal := by
  rw [← map_bot i.hom, charges_push]
  exact (stamp_all hm).transfer (fun _ => (i.ell ..).symm)

lemma finite_push {M : F.Model} (hm : M.FiniteChi) : (i.push M).FiniteChi := by
  have h := (i.stamp_raw hm).le_chi (fun w => (G.ell w).mono_left (G.le_bd _))
  exact ((EReal.bot_lt_coe _).trans_le h).ne'

lemma stamp_push {M : F.Model} (hm : M.FiniteChi) :
    Stamp (i.push M).val (i.hom M.val) 0 0
      ((i.push M).chi.toReal - M.chi.toReal) := by
  simpa only [sub_self] using (stamp_all (i.finite_push hm)).drop (i.stamp_raw hm)
    (G.le_bd _) bot_le

omit [G.Sound] in
lemma eq_of_charges {M N : F.Model} (h : M ≤ N) (he : N.charges ≤ M.charges) :
    M = N := by
  apply le_antisymm h
  rw [Model.le_def, ← M.closed, F.basic.le_bd_iff, F.basic.gen_model]
  refine ⟨?_,fun k => ?_⟩
  · rw [F.basic.gen_model]
  · have hn := F.ax.charges_sub h k
    rw [← ENNReal.ofReal_toReal (F.basic.beta_finite k N.small M.large).ne, ← hn,
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (he k))]

lemma twist_push (k : D → E) (mono : Monotone k) (pr : ∀ p : D.pr, k p.val = (j p).val)
    (deg : ∀ d, E.deg (k d) = D.deg d) (d M) :
    i.push (twist d M) = twist (k d) (i.push M) := by
  let R := i.push (twist d M) ⊔ twist (k d) (i.push M)
  have hc : R.charges ≤ M.charges + D.deg d := by
    intro t
    refine le_of_forall_pos_le_add (fun ε he => ?_)
    obtain ⟨p,hp,hc⟩ := D.majorize t d he
    have h : R ≤ i.push (twist p.val M) := by
      refine sup_le (i.push_mono (twist_mono hp M)) ?_
      rw [i.twist_pr, ← pr]
      exact twist_mono (mono hp) _
    have h' : R.charges ≤ _ := G.ax.charges_mono h
    refine (h' t).trans ?_
    simp only [i.charges_push, F.ax.charges_twist, Pi.add_apply, add_assoc]
    exact add_le_add le_rfl hc.le
  trans R
  · exact eq_of_charges le_sup_left (by rwa [i.charges_push, F.ax.charges_twist])
  · exact (eq_of_charges le_sup_right (by rwa [G.ax.charges_twist, i.charges_push, deg])).symm

/-- The pushed scalar probe is a probe at some actual prefix of the same rank. -/
lemma probe_push [OrdinaryAPI] {x} (hx : F.Actual x) (M : F.Model)
    {d} (hd : 0 ≤ d) {e} (he : 0 ≤ e) (h : i.push (twist d M) = twist e (i.push M))
    (hdg : E.deg e = D.deg d) :
    ∃ y, G.Actual y ∧ rk y = rk x ∧
      i.push (M.spec (twist d M) x) = (i.push M).spec (twist e (i.push M)) y := by
  let t := (twist d M).val ⊓ F.rep x
  let y := G.gen (i.hom t)
  have ts : F.Small t := (twist d M).small.mono inf_le_left
  have hy : G.Actual y := G.actual_gen _
  have rk' : rk y = rk x := by
    unfold y
    rw [i.rk_gen ts]
    unfold t
    rw [F.gen_inf, F.basic.gen_model, hx.eq, top_inf_eq]
  refine ⟨y,hy,rk',eq_of_charges ?_ ?_⟩
  · rw [Model.le_def, push_val, Model.val_spec, Model.val_spec,
      i.bd_bd (M.small.sup ts) (M.large.mono le_sup_left), map_sup]
    refine G.bd.monotone (sup_le_sup (G.le_bd _) (le_inf ?_ (G.le_rep_gen _)))
    rw [← h, push_val]
    exact (i.le_iff.mpr inf_le_left).trans (G.le_bd _)
  · intro k
    rw [G.ord.spec_charges hy _ he, i.charges_push, i.charges_push,
      F.ord.spec_charges hx M hd, hdg, rk']

end OAI.NumberTheory.Langlands.BlochKato.Section.Extension
