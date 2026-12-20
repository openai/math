module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Sheet.Ob Sheet.Arr

attribute [wt] Shell.eta_plus Shell.ok_plus Shell.Box.eta_box Shell.Box.ok

variable {G : Sheet}

namespace Chart

variable {S : Shell G} {c : Chart S ℝ} {A B : S.F} {X Y : G.Cut} {f : G.Arr}

namespace Law
variable (hc : c.Law)
include hc

theorem bot (a : S.Ok A) : c.Reg A ⊥ := (hc.law a).bot

theorem deg_bot (a : S.Ok A) : c.deg A ⊥ = 0 := (hc.law a).deg_bot

theorem inf (hx : c.Reg A X) (hy : c.Reg A Y) : c.Reg A (X ⊓ Y) :=
  (hc.law (hc.ok hx)).inf hx hy

theorem sup (hx : c.Reg A X) (hy : c.Reg A Y) : c.Reg A (X ⊔ Y) :=
  (hc.law (hc.ok hx)).sup hx hy

theorem supermod (hx : c.Reg A X) (hy : c.Reg A Y) :
    c.deg A X + c.deg A Y ≤ c.deg A (X ⊓ Y) + c.deg A (X ⊔ Y) :=
  (hc.law (hc.ok hx)).supermod hx hy

theorem box (hx : c.Reg A X) (hy : c.Reg B Y) :
    c.Reg (S.plus A B) ((S.η A).box (S.η B) X Y) :=
  (hc.reg_box_iff (hc.ok hx) (hc.ok hy) (hc.le hx) (hc.le hy)).mpr ⟨hx,hy⟩

theorem d_plus (a : S.Ok A) (b : S.Ok B) : c.d (S.plus A B) = c.d A + c.d B := by
  rw [d, S.eta_plus, ← box_full_full, hc.deg_box (hc.full a) (hc.full b)]
  rfl

/-- Separate a cut into intersection with left axis and projection to right. -/
theorem separate_left (a : S.Ok A) (b : S.Ok B) (hx : c.Reg (S.plus A B) X) :
    c.Reg A (((S.η A).inl (S.η B)).comap X) ∧
    c.Reg B (((S.η A).snd (S.η B)).map X) ∧
    c.deg (S.plus A B) X ≤ c.deg A (((S.η A).inl (S.η B)).comap X) +
      c.deg B (((S.η A).snd (S.η B)).map X) := by
  let U := ((S.η A).inl (S.η B)).comap X
  let V := ((S.η A).snd (S.η B)).map X
  let I := (S.η A).box (S.η B) (S.η A).full ⊥
  have le : X ≤ (S.η A ⊞ S.η B).full := S.eta_plus A B ▸ hc.le hx
  have e : I ⊓ X = (S.η A).box (S.η B) U ⊥ := by
    rw [box_bot_right, map_comap, im_inl]
  have e' : I ⊔ X = (S.η A).box (S.η B) (S.η A).full V := by
    rw [box_full_left, comap_map, src_snd, inf_eq_left.mpr le, ker_snd]
  have h : c.Reg (S.plus A B) I := hc.box (hc.full a) (hc.bot b)
  have hu : c.Reg A U :=
    ((hc.reg_box_iff a b (comap_le_full ..) bot_le).mp (e ▸ hc.inf h hx)).1
  have hv : c.Reg B V :=
    ((hc.reg_box_iff a b le_rfl (map_le_full ..)).mp (e' ▸ hc.sup h hx)).2
  refine ⟨hu, hv, ?_⟩
  have d := hc.supermod h hx
  rw [e, e', hc.deg_box hu (hc.bot b), hc.deg_box (hc.full a) hv,
    hc.deg_box (hc.full a) (hc.bot b)] at d
  change c.deg _ _ ≤ c.deg A U + c.deg B V
  linear_combination d

/-- Separate a cut into projection to left and intersection with right axis. -/
theorem separate_right (a : S.Ok A) (b : S.Ok B) (hx : c.Reg (S.plus A B) X) :
    c.Reg A (((S.η A).fst (S.η B)).map X) ∧
    c.Reg B (((S.η A).inr (S.η B)).comap X) ∧
    c.deg (S.plus A B) X ≤ c.deg A (((S.η A).fst (S.η B)).map X) +
      c.deg B (((S.η A).inr (S.η B)).comap X) := by
  let U := ((S.η A).fst (S.η B)).map X
  let V := ((S.η A).inr (S.η B)).comap X
  let I := (S.η A).box (S.η B) ⊥ (S.η B).full
  have le : X ≤ (S.η A ⊞ S.η B).full := S.eta_plus A B ▸ hc.le hx
  have e : I ⊓ X = (S.η A).box (S.η B) ⊥ V := by
    rw [box_bot_left, map_comap, im_inr]
  have e' : I ⊔ X = (S.η A).box (S.η B) U (S.η B).full := by
    rw [box_full_right, comap_map, src_fst, inf_eq_left.mpr le, ker_fst]
  have h : c.Reg (S.plus A B) I := hc.box (hc.bot a) (hc.full b)
  have hv : c.Reg B V :=
    ((hc.reg_box_iff a b bot_le (comap_le_full ..)).mp (e ▸ hc.inf h hx)).2
  have hu : c.Reg A U :=
    ((hc.reg_box_iff a b (map_le_full ..) le_rfl).mp (e' ▸ hc.sup h hx)).1
  refine ⟨hu, hv, ?_⟩
  have d := hc.supermod h hx
  rw [e, e', hc.deg_box (hc.bot a) hv, hc.deg_box hu (hc.full b),
    hc.deg_box (hc.bot a) (hc.full b)] at d
  change c.deg _ _ ≤ c.deg A U + c.deg B V
  linear_combination d

end Law

theorem deg_graph (c : Chart S ℝ) (A B) (f : G.Arr) :
    c.deg (S.plus A B) f.graph = c.d A - c.pole A B f :=
  (sub_sub_cancel _ _).symm

theorem Integral.deg_graph (hf : c.Integral A B f) :
    c.deg (S.plus A B) f.graph = c.d A := by
  rw [c.deg_graph, hf.pole_eq, sub_zero]

theorem Rational.integral_iff (hf : c.Rational A B f) :
    c.Integral A B f ↔ c.pole A B f = 0 :=
  ⟨Integral.pole_eq, (⟨hf, ·⟩)⟩

namespace Rational

variable (hf : c.Rational A B f) (hc : c.Law)
include hf hc

theorem deg_graph_le : c.deg (S.plus A B) f.graph ≤ c.d A := by
  have h := (hc.separate_right hf.ok_src hf.ok_tgt hf.reg).2.2
  rw [hf.on.isGraph.total, hf.on.isGraph.single, hc.deg_bot hf.ok_tgt, add_zero] at h
  exact h

theorem pole_nonneg : 0 ≤ c.pole A B f := sub_nonneg.mpr (hf.deg_graph_le hc)

theorem integral_of_nonpos (h : c.pole A B f ≤ 0) : c.Integral A B f :=
  ⟨hf, h.antisymm (hf.pole_nonneg hc)⟩

theorem integral_of_le (h : c.d A ≤ c.deg (S.plus A B) f.graph) :
    c.Integral A B f :=
  hf.integral_of_nonpos hc (sub_nonpos.mpr h)

theorem map (hx : c.Reg A X) : c.Reg B (f.map X) := by
  have h := hc.inf hf.reg (hc.box hx (hc.full hf.ok_tgt))
  rw [box_full_right] at h
  rw [f.map_via_graph, hf.on.src, hf.on.tgt]
  exact (hc.separate_left hf.ok_src hf.ok_tgt h).2.1

theorem comap (hy : c.Reg B Y) : c.Reg A (f.comap Y) := by
  have h := hc.inf hf.reg (hc.box (hc.full hf.ok_src) hy)
  rw [box_full_left] at h
  rw [f.comap_via_graph, hf.on.src, hf.on.tgt]
  exact (hc.separate_right hf.ok_src hf.ok_tgt h).1

theorem im : c.Reg B f.im :=
  (map_full hf.on.src) ▸ hf.map hc (hc.full hf.ok_src)

theorem ker : c.Reg A f.ker :=
  hf.comap hc (hc.bot hf.ok_tgt)

/-- Lower bound on the graph over a regular cut. -/
theorem deg_part (hx : c.Reg A X) :
    c.deg A X - c.pole A B f ≤ c.deg (S.plus A B)
      (f.graph ⊓ ((S.η A).fst (S.η B)).comap X) := by
  have h := hc.supermod hf.reg (hc.box hx (hc.full hf.ok_tgt))
  have e := comap_sup_map ((S.η A).fst (S.η B)) X f.graph
  rw [hf.on.isGraph.total, sup_eq_right.mpr (hc.le hx), comap_full (tgt_fst ..), src_fst,
    inf_eq_left.mpr hf.on.graph_le_full, sup_comm] at e
  rw [hc.deg_box hx (hc.full hf.ok_tgt), box_full_right, ← e,
    ← box_full_full, hc.deg_box (hc.full hf.ok_src) (hc.full hf.ok_tgt)] at h
  unfold pole d
  linear_combination h

/-- Fundamental degree inequality. -/
theorem deg_le (hx : c.Reg A X) (hy : c.Reg B Y) :
    c.deg A X + c.deg B Y - c.pole A B f ≤
      c.deg A (X ⊓ f.comap Y) + c.deg B (f.map X ⊔ Y) := by
  let s := (S.η A).snd (S.η B)
  let p := (S.η A).fst (S.η B)
  let Gx := f.graph ⊓ p.comap X
  have hg : c.Reg (S.plus A B) Gx := by
    unfold Gx p
    rw [← box_full_right]
    exact hc.inf hf.reg (hc.box hx (hc.full hf.ok_tgt))
  have hy' : c.Reg (S.plus A B) (s.comap Y) := by
    unfold s
    rw [← box_full_left]
    exact hc.box (hc.full hf.ok_src) hy
  have proj : p.map (Gx ⊓ s.comap Y) = X ⊓ f.comap Y := by
    rw [inf_right_comm, map_inf_comap, f.comap_via_graph, hf.on.src, hf.on.tgt, inf_comm]
  have join : Gx ⊔ s.comap Y = s.comap (f.map X ⊔ Y) := by
    have le : Gx ≤ s.src.full := inf_le_left.trans hf.on.graph_le_full
    have e : f.map X = s.map Gx := by rw [f.map_via_graph, hf.on.src, hf.on.tgt]
    rw [sup_comm (f.map X), e, comap_sup_map, inf_eq_left.mpr le, sup_comm]
  have sec : ((S.η A).inr (S.η B)).comap (Gx ⊓ s.comap Y) = ⊥ := by
    rw [comap_inf, comap_inf, hf.on.isGraph.single, bot_inf_eq, bot_inf_eq]
  have H := hc.supermod hg hy'
  have e {Z} (hz : c.Reg B Z) :
      c.deg (S.plus A B) (s.comap Z) = c.d A + c.deg B Z := by
    unfold s
    rw [← box_full_left, hc.deg_box (hc.full hf.ok_src) hz]
    rfl
  rw [join, e hy, e (hc.sup (hf.map hc hx) hy)] at H
  have H' := (hc.separate_right hf.ok_src hf.ok_tgt (hc.inf hg hy')).2.2
  rw [sec, hc.deg_bot hf.ok_tgt, proj] at H'
  linear_combination H + H' + hf.deg_part hc hx

theorem deg_map (hx : c.Reg A X) :
    c.deg A X - c.pole A B f ≤ c.deg A (X ⊓ f.ker) + c.deg B (f.map X) := by
  have h := hf.deg_le hc hx (hc.bot hf.ok_tgt)
  rwa [hc.deg_bot hf.ok_tgt, add_zero, sup_bot_eq] at h

theorem deg_map_mono (hm : f.Mono) (hx : c.Reg A X) :
    c.deg A X - c.pole A B f ≤ c.deg B (f.map X) := by
  have h := hf.deg_map hc hx
  rwa [hm.ker, inf_bot_eq, hc.deg_bot hf.ok_src, zero_add] at h

theorem deg_comap (hy : c.Reg B Y) :
    c.d A + c.deg B Y - c.pole A B f ≤ c.deg A (f.comap Y) + c.deg B (f.im ⊔ Y) := by
  have h := hf.deg_le hc (hc.full hf.ok_src) hy
  rwa [map_full hf.on.src, inf_eq_right.mpr (hc.le (hf.comap hc hy))] at h

theorem deg_ker_im_ge :
    c.d A - c.pole A B f ≤ c.deg A f.ker + c.deg B f.im := by
  have h := hf.deg_map hc (hc.full hf.ok_src)
  rwa [map_full hf.on.src, inf_eq_right.mpr (hc.le (hf.ker hc))] at h

end Rational

namespace Integral

variable (hf : c.Integral A B f) (hc : c.Law)
include hf hc

theorem deg_le (hx : c.Reg A X) (hy : c.Reg B Y) :
    c.deg A X + c.deg B Y ≤
      c.deg A (X ⊓ f.comap Y) + c.deg B (f.map X ⊔ Y) := by
  simpa only [hf.pole_eq, sub_zero] using hf.toRational.deg_le hc hx hy

theorem deg_map (hx : c.Reg A X) :
    c.deg A X ≤ c.deg A (X ⊓ f.ker) + c.deg B (f.map X) := by
  simpa only [hf.pole_eq, sub_zero] using hf.toRational.deg_map hc hx

theorem deg_map_mono (hm : f.Mono) (hx : c.Reg A X) :
    c.deg A X ≤ c.deg B (f.map X) := by
  simpa only [hf.pole_eq, sub_zero] using hf.toRational.deg_map_mono hc hm hx

theorem deg_comap (hy : c.Reg B Y) :
    c.d A + c.deg B Y ≤ c.deg A (f.comap Y) + c.deg B (f.im ⊔ Y) := by
  simpa only [hf.pole_eq, sub_zero] using hf.toRational.deg_comap hc hy

theorem deg_ker_im_ge :
    c.d A ≤ c.deg A f.ker + c.deg B f.im := by
  simpa only [hf.pole_eq, sub_zero] using hf.toRational.deg_ker_im_ge hc

theorem deg_im_mono (hm : f.Mono) : c.d A ≤ c.deg B f.im :=
  map_full hf.on.src ▸ hf.deg_map_mono hc hm (hc.full hf.ok_src)

theorem d_le (hi : f.Iso) : c.d A ≤ c.d B := by
  have h := hf.deg_im_mono hc hi.mono
  rwa [hi.epi.im, hf.on.tgt] at h

theorem tight_of_le (h : c.deg A f.ker + c.deg B f.im ≤ c.d A) :
    c.Tight A B f :=
  ⟨hf, h.antisymm (hf.deg_ker_im_ge hc)⟩

theorem tight_mono (hm : f.Mono) (h : c.deg B f.im ≤ c.d A) :
    c.Tight A B f := by
  apply hf.tight_of_le hc
  rwa [hm.ker, hc.deg_bot hf.ok_src, zero_add]

theorem tight_epi (he : f.Epi) (h : c.deg A f.ker + c.d B ≤ c.d A) :
    c.Tight A B f := by
  apply hf.tight_of_le hc
  rwa [he.im, hf.on.tgt]

theorem isom (hi : f.Iso) (h : c.d B ≤ c.d A) :
    c.Isom A B f := by
  refine ⟨hf.tight_mono hc hi.mono ?_, hi⟩
  rwa [hi.epi.im, hf.on.tgt]

end Integral

namespace Tight

variable (hf : c.Tight A B f) (hc : c.Law)
include hf hc

theorem deg_comap (hy : c.Reg B Y) (le : Y ≤ f.im) :
    c.deg A (f.comap Y) = c.deg A f.ker + c.deg B Y := by
  refine le_antisymm ?_ ?_
  · have h := hf.toIntegral.deg_map hc (hf.comap hc hy)
    rwa [map_comap_of_le le, inf_eq_right.mpr (ker_le_comap ..)] at h
  · have h := hf.toIntegral.deg_comap hc hy
    rw [sup_eq_left.mpr le, ← hf.deg_ker_im] at h
    linear_combination h

theorem deg_comap_epi (he : f.Epi) (hy : c.Reg B Y) :
    c.deg A (f.comap Y) = c.deg A f.ker + c.deg B Y :=
  hf.deg_comap hc hy (by rw [he.im, hf.on.tgt]; exact hc.le hy)

theorem deg_map (hx : c.Reg A X) (le : f.ker ≤ X) :
    c.deg B (f.map X) = c.deg A X - c.deg A f.ker := by
  have h := hf.deg_comap hc (hf.map hc hx) (map_le_im ..)
  rw [comap_map_of_le le (hf.on.src.symm ▸ hc.le hx)] at h
  exact (sub_eq_of_eq_add' h).symm

theorem deg_map_mono (hm : f.Mono) (hx : c.Reg A X) :
    c.deg B (f.map X) = c.deg A X := by
  rw [hf.deg_map hc hx (hm.ker.symm ▸ bot_le), hm.ker, hc.deg_bot hf.ok_src, sub_zero]

theorem deg_im_mono (hm : f.Mono) : c.deg B f.im = c.d A := by
  have h := hf.deg_ker_im
  rwa [hm.ker, hc.deg_bot hf.ok_src, zero_add] at h

omit hc in
theorem deg_ker_epi (he : f.Epi) : c.deg A f.ker = c.d A - c.d B := by
  have h := hf.deg_ker_im
  rw [he.im, hf.on.tgt] at h
  exact eq_sub_of_add_eq h

end Tight

namespace Rational

variable (hf : c.Rational A B f) (hc : c.Law)
include hf hc

theorem reg_map_iff (lo : f.ker ≤ X) (hi : X ≤ (S.η A).full) :
    c.Reg B (f.map X) ↔ c.Reg A X :=
  ⟨fun h => comap_map_of_le lo (hf.on.src.symm ▸ hi) ▸ hf.comap hc h, hf.map hc⟩

theorem reg_map_mono (hm : f.Mono) (hi : X ≤ (S.η A).full) :
    c.Reg B (f.map X) ↔ c.Reg A X :=
  hf.reg_map_iff hc (hm.ker.symm ▸ bot_le) hi

theorem reg_comap_iff (hi : Y ≤ f.im) :
    c.Reg A (f.comap Y) ↔ c.Reg B Y :=
  ⟨fun h => map_comap_of_le hi ▸ hf.map hc h, hf.comap hc⟩

theorem reg_comap_epi (he : f.Epi) (hi : Y ≤ (S.η B).full) :
    c.Reg A (f.comap Y) ↔ c.Reg B Y :=
  hf.reg_comap_iff hc (by rw [he.im, hf.on.tgt]; exact hi)

end Rational

namespace Isom

variable (hf : c.Isom A B f) (hc : c.Law)
include hf hc

theorem deg_map (hx : c.Reg A X) :
    c.deg B (f.map X) = c.deg A X :=
  hf.deg_map_mono hc hf.iso.mono hx

theorem deg_comap (hy : c.Reg B Y) :
    c.deg A (f.comap Y) = c.deg B Y := by
  rw [hf.deg_comap_epi hc hf.iso.epi hy, hf.iso.mono.ker,
    hc.deg_bot hf.ok_src, zero_add]

theorem d_eq : c.d B = c.d A := by
  have h := hf.deg_im_mono hc hf.iso.mono
  rwa [hf.iso.epi.im, hf.on.tgt] at h

theorem toMatch : c.Match A B f :=
  ⟨hf.ok_src, hf.ok_tgt, hf.on, hf.iso,
    fun h => (hf.reg_map_mono hc hf.iso.mono h).symm, hf.deg_map hc⟩

end Isom

namespace Corr

variable {T R : Shell G} {e : Chart T ℝ} {e' : Chart R ℝ} {D : T.F} {E : R.F}
  (hf : c.Corr e A D f)
include hf

theorem map (hc : c.Law) (hx : c.Reg A X) :
    e.Reg D (f.map X) :=
  (hf.iff (hc.le hx)).mp hx

theorem reg_comap_iff (hy : Y ≤ (T.η D).full) :
    c.Reg A (f.comap Y) ↔ e.Reg D Y := by
  rw [hf.iff (hf.on.src ▸ comap_le_full ..),
    map_comap_of_le (by rw [hf.iso.epi.im, hf.on.tgt]; exact hy)]

theorem comap (he : e.Law) (hy : e.Reg D Y) :
    c.Reg A (f.comap Y) :=
  (hf.reg_comap_iff (he.le hy)).mpr hy

theorem deg_comap (he : e.Law) (hy : e.Reg D Y) :
    c.deg A (f.comap Y) = e.deg D Y := by
  rw [← hf.eq (hf.comap he hy),
    map_comap_of_le (by rw [hf.iso.epi.im, hf.on.tgt]; exact he.le hy)]

theorem d_eq (hc : c.Law) : e.d D = c.d A := by
  have h := hf.eq (hc.full hf.ok_src)
  rwa [map_full hf.on.src, hf.iso.epi.im, hf.on.tgt] at h

theorem inv (he : e.Law) : e.Corr c D A f.inv := by
  have := hf.on
  refine ⟨hf.ok_tgt, hf.ok_src, by wt, hf.iso.inv, ?_, ?_⟩
  · intro Y hy
    rw [hf.iso.map_inv, hf.reg_comap_iff hy]
  · intro Y hy
    rw [hf.iso.map_inv, hf.deg_comap he hy]

theorem trans (hc : c.Law) {g} (hg : e.Corr e' D E g) :
    c.Corr e' A E (g ⊚ f) := by
  have := hf.on
  have := hg.on
  refine ⟨hf.ok_src, hg.ok_tgt, by wt, hg.iso.comp hf.iso (by wt), ?_, ?_⟩
  · intro X hx
    rw [map_comp, ← hg.iff (by wt), hf.iff hx]
  · intro X hx
    rw [map_comp, hg.eq (hf.map hc hx), hf.eq hx]

end Corr

theorem Law.isom_id (hc : c.Law) (a : S.Ok A) : c.Isom A A (S.η A).id :=
  (hc.integral_id a).isom hc (iso_id _) le_rfl

theorem Law.match_id (hc : c.Law) (a : S.Ok A) : c.Match A A (S.η A).id :=
  (hc.isom_id a).toMatch hc

section Id

variable {T : Shell G} {e : Chart T ℝ} {D : T.F} {Z : G.Ob}

/-- Matching by a generic identity: equivalent to degree data being the same. -/
theorem Law.corr_id (hc : c.Law) (a : S.Ok A) (d : T.Ok D)
    (hz : S.η A = Z) (hz' : T.η D = Z)
    (hs : (c.D A).Same (e.D D)) :
    c.Corr e A D Z.id := by
  subst Z
  refine ⟨a, d, by wt, iso_id _, ?_, ?_⟩
  · intro X hx
    rw [map_id, inf_eq_left.mpr hx]
    exact hs.iff _
  · intro X hx
    rw [map_id, inf_eq_left.mpr (hc.le hx)]
    exact (hs.eq hx).symm

theorem Corr.same (h : c.Corr e A D Z.id) (hc : c.Law) (he : e.Law) :
    (c.D A).Same (e.D D) := by
  have sz : Z = S.η A := h.on.src
  have tz : Z = T.η D := h.on.tgt
  refine ⟨fun X => ⟨fun hx => ?_, fun hx => ?_⟩, fun {X} hx => ?_⟩
  · have m := h.map hc hx
    rwa [map_id, sz, inf_eq_left.mpr (hc.le hx)] at m
  · have m := h.comap he hx
    rwa [comap_id, tz, inf_eq_left.mpr (he.le hx)] at m
  · have m := (h.eq hx).symm
    rwa [map_id, sz, inf_eq_left.mpr (hc.le hx)] at m

theorem Isom.same (h : c.Isom A B Z.id) (hc : c.Law) :
    (c.D A).Same (c.D B) :=
  (h.toMatch hc).same hc hc

end Id

end Chart
end OAI.NumberTheory.BSD.RADCOM
