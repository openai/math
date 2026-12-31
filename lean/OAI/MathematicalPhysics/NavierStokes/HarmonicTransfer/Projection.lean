module

public import OAI.Analysis.AsymptoticField.ChangeOfScale.OrdinaryScaleCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DiskBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.TransferOfMeridianPolynomials
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Avg.MomentsForOscillatoryStrain

/-!
# Projection of the meridian-plane construction data

Working across a Zoom to a lesser scale. The averaging **targets** at
ordinary scales project. We show that this can even preserve the
nominal realization in a moving disk. This includes quantitative
bounds, jets, and exact equalities (dynamics and seam). The geometry
is suited to this because the error and mark conditions are expressed
on domains that still have the lifting property
down to their boundary.
-/

open OAI.Analysis.AsymptoticField ChangeOfScale
open StandardScale OAI.Analysis.NormEstimates
open scoped Zoom

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Plane operations -/

namespace HarmonicTransfer.Asymptotic.Zoom

open Meridian
open scoped FastNormed FastCol FastAv

variable [Zoom] {x y : ↑z[Plane]} {x' y' : ↓z[Plane]} {a : ↑z[𝓡]} {a' : ↓z[𝓡]}

namespace Rel

theorem rsq (hx : x ↡ x') : rsq x ↡ rsq x' :=
  (hx.fst.pow 2).add (hx.snd.pow 2)

theorem rad (hx : x ↡ x') : rad x ↡ rad x' := (Rel.rsq hx).csqrt

theorem wedge (hx : x ↡ x') (hy : y ↡ y') : wedge x y ↡ wedge x' y' :=
  (hx.fst.mul hy.snd).sub (hx.snd.mul hy.fst)

theorem perp (hx : x ↡ x') : perp x ↡ perp x' := hx.snd.neg.prod hx.fst

theorem mirror (hx : x ↡ x') : mirror x ↡ mirror x' := hx.fst.prod hx.snd.neg

theorem circ (ha : a ↡ a') : circ a ↡ circ a' :=
  let h := ((Zoom.Rel.ofNat 2).mul .cpi).mul ha
  h.ccos.prod h.csin

theorem cmul (hx : x ↡ x') (hy : y ↡ y') : cmul x y ↡ cmul x' y' :=
  ((hx.fst.mul hy.fst).sub (hx.snd.mul hy.snd)).prod
    ((hx.fst.mul hy.snd).add (hx.snd.mul hy.fst))

theorem rot (ha : a ↡ a') (hx : x ↡ x') : rot a x ↡ rot a' x' :=
  Rel.cmul (Rel.circ ha) hx

end Rel

variable {f : ↑z[Plane → Plane]} {g : ↓z[Plane → Plane]}

theorem Match.jac (h : Zoom.Match f g x x') : jac f x ↡ jac g x' :=
  Rel.wedge (h.fderiv (.prod .one .zero)) (h.fderiv (.prod .zero .one))

end HarmonicTransfer.Asymptotic.Zoom

namespace HarmonicTransfer.Meridian

open Analysis.AsymptoticField Set Filter Asymptotic.Zoom
open scoped FastNormed FastCol FastAv

/-! ## Periodic polynomial targets -/

namespace Avg

variable {b : ℕ}

section

variable [Scale] {σ : 𝓡} {M : 𝓡 → PolyB b 𝓡}

private lemma Target.av_every (h : Target M σ) : ∀ t, AvRegAt M t :=
  all_av h.reg h.avr h.period

lemma Target.bound (h : Target M σ) : ∃ A : ℝ, ∀ t, cmag (M t) ≤ fixed A := by
  obtain ⟨A, _, ha⟩ := (aCompact_Icc limited_zero limited_one).bound h.avr
  refine ⟨A, fun t => ?_⟩
  obtain ⟨y, a, e⟩ := exists_Ico_period h.reg.ni h.period zero_lt_one 0 t
  simp only [zero_add] at a
  rw [e]
  exact (ha _ (Ico_subset_Icc_self a)).le

end

variable [Zoom]

abbrev Sends (M : ↑z[𝓡 → PolyB b 𝓡]) (M' : ↓z[𝓡 → PolyB b 𝓡]) :=
  ∀ ⦃t t'⦄, t ↡ t' → M t ↡ M' t'

variable {M : ↑z[𝓡 → PolyB b 𝓡]} {M' : ↓z[𝓡 → PolyB b 𝓡]}

lemma sends {σ} (h : ↑z[Target M σ]) : ∃ M', Sends M M' :=
  ⟨Zoom.shadow _ _ M, fun _ _ hr => (hr.shadow_av ↑z[h.av_every _]).2.value⟩

lemma descend_target {σ σ'} (h : ↑z[Target M σ]) (hm : Sends M M') (hs : σ ↡ σ') :
    ↓z[Target M' σ'] := by
  have hov : Zoom.Over univ M M' := fun _ _ _ hr => hm hr
  refine (@Target.mk Zoom.wee _ _ _) ↑z[h.pos] ?_
    (fun t _ => ?_) (fun t => ?_) (fun t => ?_) (fun t => ?_)
  · exact hov.reg ⟨isOpen_univ, ↑z[h.reg.mono (subset_univ _)],
      fun x _ => Zoom.bounds_av ↑z[(h.av_every x).vjet]⟩
  · exact ((Zoom.rel_raise _ t).av ↑z[h.av_every _] univ_mem hov).1
  · apply (hm ((Zoom.rel_raise _ t).add .one)).eq
    rw [↑z[h.period]]
    exact hm (Zoom.rel_raise _ t)
  · apply ((Copied.row (hm (Zoom.rel_raise _ t)) 0).apply 0).eq
    rw [↑z[h.constant]]
    exact .zero
  · apply ((Copied.row (hm (Zoom.rel_raise _ t)) _).apply 0).eq
    rw [↑z[h.linear]]
    exact hs

end Avg

/-! ## Disk data -/

namespace Disk

variable [Zoom]

lemma descend_fat {a a'} (hr : a ↡ a') (h : ↑z[Fat a]) : ↓z[Fat a'] := by
  have hu := Zoom.Rel.one.arch hr h.2.2
  exact ⟨(hr.nonneg h.1.le).lt_of_ne' ↓z[ne_zero_arch_unit hu], hr.arch .one h.2.1, hu⟩

lemma twin_q : q ↡ₜ q := ⟨↑z[av_q], fun _ _ hx => (Rel.rsq hx.rel).sub .one⟩

private lemma ham_rel {f g x y}
    (h : ∀ {v w}, v ↡ w → ↑z[fderiv 𝓡 f x v] ↡ ↓z[fderiv 𝓡 g y w]) :
    ham (R := 𝓡) f x ↡ ham (R := 𝓡) g y :=
  (h (.prod .zero .one)).neg.prod (h (.prod .one .zero))

abbrev TwinPath (F : ↑z[𝓡 → Plane → Plane]) (G : ↓z[𝓡 → Plane → Plane]) :=
  Function.uncurry F ↡ₜ Function.uncurry G

lemma lower_path {F : ↑z[𝓡 → Plane → Plane]} (hf : ↑z[Av2 F]) : ∃ G, TwinPath F G :=
  ⟨Function.curry (Zoom.shadow _ _ (Function.uncurry F)), .shadow hf⟩

lemma cubic {K K'} (h : K ↡ₜ K') :
    (fun x => q x ^ 3 * K x) ↡ₜ (fun x => q x ^ 3 * K' x) :=
  ⟨↑z[(av_q.pow 3).mul h.av], fun _ _ hx => ((twin_q.eqn hx).pow 3).mul (h.eqn hx)⟩

lemma marked_rel {D marks} (h : ↑z[Sample D marks]) {x} (hx : x ∈ marks) :
    x ↡ₐ Zoom.lower Plane x := by
  let := Zoom.big
  exact Zoom.both_lower _ (disk_lim (h.disk_mark hx))

/-! ## Projection of the nominal disk realization -/

section
variable {b : ℕ}
variable {P : ↑z[PolyB b 𝓡]} {P' : ↓z[PolyB b 𝓡]}

lemma copy_stream (h : P ↡ P') : Copied ↑z[P.stream] ↓z[P'.stream] :=
  .mul .fst (.poly h)

end

variable {x' : ↓z[Plane]}

private lemma times {t' : ↓z[𝓡]} (ht : t' ∈ Icc 0 1) :
    ∃ t : ↑z[𝓡], t ∈ Icc 0 1 ∧ t ↡ₐ t' := by
  obtain ⟨t, h, r⟩ := Zoom.Rel.zero.lift_uIcc .one (Icc_subset_uIcc ht)
  exact ⟨t, by simpa using h, r, ↑z[limited_zero.uIcc limited_one h]⟩

private lemma edge {a a'} (ha : a ↡ a') (pa : 0 ≤ a) (hx : ↓z[rsq x' = a']) :
    ∃ x, ↑z[rsq x = a] ∧ x ↡ x' := by
  obtain ⟨t, _, e⟩ := ↓z[polar x']
  simp only [rad, hx] at e
  rw [← e]
  let := Zoom.big
  exact ⟨_, by rw [rsq_smul, rsq_circ, mul_one, sq_csqrt pa],
    ha.csqrt.smul (Rel.circ (Zoom.rel_raise 𝓡 t))⟩

private lemma outer (hl : ↓z[Limited x']) (hx : ↓z[4 ≤ rsq x']) :
    ∃ x, ↑z[4 ≤ rsq x] ∧ x ↡ₐ x' := by
  rcases hx.eq_or_lt with h | h
  · obtain ⟨x, hx, r⟩ := edge (.ofNat 4) (by norm_num) h.symm
    exact ⟨x, hx.ge, r, r.limited_iff.mpr hl⟩
  exact ⟨_, ((Zoom.Rel.ofNat 4).lt (Rel.rsq (Zoom.rel_raise _ _)) h).le, Zoom.both_raise _ hl⟩

variable {ε δ : ↑z[𝓡]} {ε' δ' : ↓z[𝓡]}

private lemma base (hr : ε ↡ ε') (hε : ε ∈ Icc 0 1) (hx : ↓z[q x' ≤ -ε']) :
    ∃ x, ↑z[q x ≤ -ε] ∧ x ↡ₐ x' := by
  have hl := ↓z[disk_lim (q_nonpos.mp (hx.trans (neg_nonpos.mpr (hr.nonneg hε.1))))]
  rcases hx.eq_or_lt with h | h
  · obtain ⟨x, hx, r⟩ := edge (hr.neg.add .one) (by linarith [hε.2]) (sub_eq_iff_eq_add.mp h)
    exact ⟨x, (sub_eq_iff_eq_add.mpr hx).le, r, r.limited_iff.mpr hl⟩
  have r := Zoom.both_raise ↑z[Plane] hl
  exact ⟨_, ((twin_q.eqn r).lt hr.neg h).le, r⟩

private lemma inside (hx : ↓z[x' ∈ disk]) :
    ∃ x, ↑z[x ∈ disk] ∧ x ↡ₐ x' := by
  obtain ⟨x, h, r⟩ := base .zero (left_mem_Icc.mpr zero_le_one)
    ↓z[show q x' ≤ -0 by rwa [neg_zero, q_nonpos]]
  let := Zoom.big
  rw [neg_zero, q_nonpos] at h
  exact ⟨_, h, r⟩

private lemma unit {a' : ↓z[𝓡]} (ha : |a'| ≤ 1) :
    ∃ a : ↑z[𝓡], |a| ≤ 1 ∧ a ↡ a' := by
  obtain ⟨a, h, r⟩ := Zoom.Rel.one.neg.lift_uIcc .one (Icc_subset_uIcc (abs_le.mp ha))
  rw [uIcc_of_le (by norm_num)] at h
  exact ⟨a, abs_le.mpr h, r⟩

private lemma dirs {ds' : List ↓z[Plane]} (h : ↓z[∀ d ∈ ds', cmag d ≤ 1]) :
    ∃ ds : List ↑z[Plane], ↑z[∀ d ∈ ds, cmag d ≤ 1] ∧ List.Forall₂ Zoom.Rel ds ds' := by
  induction ds' with
  | nil => exact ⟨[], by simp, .nil⟩
  | cons d ds ih =>
    simp only [List.forall_mem_cons, cmag_prod, cmag_real, max_le_iff] at *
    obtain ⟨xs, hxs, hrs⟩ := ih h.2
    obtain ⟨a, ha, ra⟩ := unit h.1.1
    obtain ⟨b, hb, rb⟩ := unit h.1.2
    exact ⟨_, List.forall_mem_cons.mpr ⟨⟨ha, hb⟩, hxs⟩, .cons (ra.prod rb) hrs⟩

private lemma invert {F G F' G'} (hf : TwinPath F F') (hg : TwinPath G G')
    (hi : ↑z[∀ t, Limited t → ∀ x, Limited x → G t (F t x) = x]) :
    ↓z[∀ t, Limited t → ∀ x, Limited x → G' t (F' t x) = x] := by
  intro t ht x hx
  have rt := Zoom.both_raise ↑z[𝓡] ht
  have rx := Zoom.both_raise ↑z[Plane] hx
  apply ((hg.sec rt).eqn ((hf.sec rt).both rx)).eq
  simpa [hi _ rt.lim _ rx.lim] using rx.rel

variable {D : ↑z[Plane → Plane]} {marks : List ↑z[Plane]} {D' : ↓z[Plane → Plane]}
variable {f : ↑z[Plate]} {g : ↓z[Plate]}

private structure TwinPlate (f : ↑z[Plate]) (g : ↓z[Plate]) : Prop where
  p : TwinPath ↑z[f.place] ↓z[g.place]
  u : TwinPath ↑z[f.unplace] ↓z[g.unplace]
  e : Function.uncurry f.E ↡ₜ Function.uncurry g.E

private lemma twin_plate (h : ↑z[f.Good D marks ε δ]) : ∃ g, TwinPlate f g := by
  obtain ⟨P, hp⟩ := lower_path ↑z[h.avr_place]
  obtain ⟨U, hu⟩ := lower_path ↑z[h.avr_unplace]
  exact ⟨@Plate.mk Zoom.wee P U (Function.curry (Zoom.shadow _ _ _)), hp, hu, .shadow ↑z[h.avr_E]⟩

private lemma good (h : ↑z[f.Good D marks ε δ]) (twin : TwinPlate f g)
    (hs : ↑z[Sample D marks]) (hd : D ↡ₜ D')
    (pe : ε ∈ Icc 0 1) (he : ε ↡ ε') (hr : δ ↡ δ') :
    ↓z[g.Good D' (marks.map (Zoom.lower Plane)) ε' δ'] := by
  obtain ⟨p, u, e⟩ := twin
  refine ↓z[⟨p.wee_av, u.wee_av, e.wee_av, invert p u ↑z[h.left_inv],
    invert u p ↑z[h.right_inv], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩]
  · intro t ht x hx
    have rt := Zoom.both_raise ↑z[𝓡] ht
    have rx := Zoom.both_raise ↑z[Plane] hx
    apply (Match.jac ((p.sec rt).jetNorm rx)).eq
    simpa [↑z[h.area _ rt.lim _ rx.lim]] using hr.pow 2
  · intro x hx
    obtain ⟨_, hx, rx⟩ := inside hx
    apply ((p.sec Zoom.Both.one).eqn rx).eq
    simpa [↑z[h.seam _ hx]] using (p.sec Zoom.Both.zero).eqn (hd.both rx)
  · intro x hx
    obtain ⟨_, hx, rx⟩ := base he pe hx
    apply ((p.sec Zoom.Both.zero).eqn rx).eq
    simpa [↑z[h.base _ hx]] using (Zoom.Rel.one.prod .one).add (hr.smul rx.rel)
  · intro x hl hx
    obtain ⟨_, hx, rx⟩ := outer hl hx
    apply ((p.sec Zoom.Both.zero).eqn rx).eq
    simpa [↑z[h.outer _ rx.lim hx]] using (Zoom.Rel.one.prod .one).add (hr.smul rx.rel)
  all_goals
    intro t ht x hx
    obtain ⟨_, hx, rx⟩ := inside hx
    obtain ⟨_, ht, rt⟩ := times ht
  · exact (((p.sec rt).eqn rx).sub (.prod .one .one)).cmag.le
      (Zoom.Rel.one.div (.ofNat 2) (by norm_num)) ↑z[h.position _ ht _ hx]
  all_goals
    intro ds l hu
    obtain ⟨ds', hu, rd⟩ := dirs hu
    rw [← rd.length_eq] at l
    have r := ((e.sec rt).jetNorm rx rd).abs
  · exact r.le he ↑z[h.small _ ht _ hx _ l hu]
  · intro m hm₀
    obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hm₀
    rw [← rd.length_eq]
    exact r.le (he.mul ((rx.rel.sub (marked_rel hs hm).rel).cmag.pow _))
      ↑z[h.vanish _ ht _ hx _ l hu _ hm]

lemma descend_enacts {b} {M : ↑z[𝓡 → PolyB b 𝓡]} {M'}
    (h : ↑z[Enacts D marks ε δ M])
    (hs : ↑z[Sample D marks]) (hd : D ↡ₜ D')
    (pe : ε ∈ Icc 0 1) (he : ε ↡ ε') (hr : δ ↡ δ') (hm : Avg.Sends M M') :
    ↓z[Enacts D' (marks.map (Zoom.lower Plane)) ε' δ' M'] := by
  obtain ⟨f, hg, hi⟩ := h
  obtain ⟨g, twin⟩ := twin_plate hg
  refine ⟨g, good hg twin hs hd pe he hr, ?_⟩
  intro t ht x hx
  obtain ⟨_, hx, rx⟩ := inside hx
  obtain ⟨_, ht, rt⟩ := times ht
  have rv := ham_rel ((cubic (twin.e.sec rt)).jetNorm rx).fderiv
  apply ((twin.p.jetNorm (rt.prod rx)).fderiv (.prod .one rv)).eq
  simp only [Function.uncurry_apply_pair, hi _ ht _ hx]
  apply ham_rel
  intro _ _ rd
  simp only [← dirDerivWithin_univ]
  exact ((copy_stream (hm rt.rel)).cd rd).value (twin.p.eqn (rt.prod rx))

end Disk

end HarmonicTransfer.Meridian

end

end OAI.MathematicalPhysics.NavierStokes
