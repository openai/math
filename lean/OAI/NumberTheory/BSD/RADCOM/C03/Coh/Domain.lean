module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Band
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Plus
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Gap

/-!
# Domain of rational maps

`W.Rational A B p` iff p is integral after shrinking the source.
The largest such subform is `W.domain A B p`, and its graph is
the saturation lifting the generic graph. Pole degree is d(A)
minus its degree.

A rational map pulls integral tests into its domain exactly
when their composite is integral.
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {p q : W.G.Arr}
  {X Y : W.G.Cut} {f g : W.C.Arr}

/-! ## Testing the graph -/

theorem pair_im_le_graph {S : Sheet} {L M N : S.Ob} {p f g : S.Arr}
    (hp : p :ₒ M ⟶ N) (hf : f :ₒ L ⟶ M) (hg : g :ₒ L ⟶ N) :
    (f.pair g).im ≤ p.graph ↔ p ⊚ f = g := by
  constructor
  · intro h
    refine Arr.ext (by wt) (by wt) fun x => ?_
    have hx := h ((f.pair g).apply_mem_im x)
    rwa [hf.pair_apply hg, hp.zip_mem_graph (by wt)] at hx
  · rintro rfl
    rwₒ [Arr.graph, hp.src]
    have le := Arr.im_comp_le_im (M.id.pair p) f
    rwₒ [Arr.pair_comp, Arr.id_comp] at le
    exact le

namespace Below

variable (b : W.Below C A) (i : W.Integral C B p)
include b i

omit [W.Strict] in
theorem on_extension : p :ₒ W.η.ob A ⟶ W.η.ob B := by
  rw [← b.eta]; exact i.on

theorem eta_im_pair :
    W.η.cut ((W.incl C A).pair (W.lift C B p)).im = p.graph := by
  rwₒ [W.η.cut_imT, W.η.arr_pairT, b.eta_incl, i.eta_lift, Arr.graph, i.on.src]

theorem rational : W.Rational A B p :=
  ⟨b.right, i.right, b.on_extension i,
    (b.right.plus i.right).reg_of_eq (by wt) (b.eta_im_pair i)⟩

theorem im_pair_le :
    ((W.incl C A).pair (W.lift C B p)).im ≤ W.sat (A ⊞ B) p.graph :=
  (b.rational i).graph.le_sat (by wt) (b.eta_im_pair i).le

theorem pole_le : W.pole A B p ≤ W.d A - W.d C := by
  rw [pole]
  apply sub_le_sub_left
  have m := b.mono_incl.pair_left (W.lift C B p)
  rw [← W.d_im (by wt) m]
  exact W.charge_le_deg (by wt) (b.eta_im_pair i)

end Below

theorem Integral.rational (h : W.Integral A B p) : W.Rational A B p :=
  h.left.below.rational h

namespace Rational
variable (h : W.Rational A B p)
include h

theorem fullCut_fst :
    W.FullCut A ((A.fst B).map (W.sat (A ⊞ B) p.graph)) := by
  have on := h.on
  refine ⟨h.left, by wt, ?_⟩
  rwₒ [h.graph.eta_map_sat, W.η.arr_fstT, Arr.graph, on.src, ← Arr.im_comp,
    Arr.fst_comp_pair, Ob.im_id]

theorem below : W.Below (W.domain A B p) A :=
  h.fullCut_fst.below

theorem im_domain :
    (W.incl (W.domain A B p) A).im = (A.fst B).map (W.sat (A ⊞ B) p.graph) :=
  h.fullCut_fst.im_incl

/-- Characterize arrows landing in the saturation. -/
theorem pair_le (hf : f :ₒ C ⟶ A) (hg : g :ₒ C ⟶ B) :
    (f.pair g).im ≤ W.sat (A ⊞ B) p.graph ↔ p ⊚ W.η.arr f = W.η.arr g := by
  rwₒ [h.graph.le_sat_iff, W.η.cut_imT, W.η.arr_pairT,
    pair_im_le_graph h.on (W.η.arr_on hf) (W.η.arr_on hg)]

theorem im_fst_inc :
    (A.fst B ⊚ W.inc (A ⊞ B) p.graph).im = (W.incl (W.domain A B p) A).im := by
  rw [Arr.im_comp, h.graph.im_inc, h.im_domain]

theorem mono_fst_inc : (A.fst B ⊚ W.inc (A ⊞ B) p.graph).Mono := by
  apply h.graph.bundle_pre.mono (by wt)
  apply Arr.mono_of_le
  rw [← Arr.len_im, ← W.η.cut_imT, h.im_fst_inc, h.below.fullCut.eta, Ob.len_full,
    W.η.src_arr, Arr.src_comp, W.src_inc, W.rk_eta, h.graph.r_pre, Arr.len_graph, h.on.src]

theorem pole_eq : W.pole A B p = W.d A - W.d (W.domain A B p) := by
  rw [pole, ← h.graph.d_pre]
  apply congrArg (W.d A - ·)
  rw [← W.d_im (by wt) h.mono_fst_inc, h.im_fst_inc, h.below.charge_im]

/-- Pulling an integral test into the domain is equivalent to
integrality of the composite. -/
theorem integral_comp_iff (i : W.Integral C A q) :
    W.Integral C B (p ⊚ q) ↔ W.Integral C (W.domain A B p) q := by
  rw [h.below.integral_iff i]
  constructor
  · intro j
    have k := (h.pair_le (W.lift_on C A q) (W.lift_on C B (p ⊚ q))).mpr
      (by rw [i.eta_lift, j.eta_lift])
    have le := (A.fst B).map_mono k
    rwₒ [← Arr.im_comp, Arr.fst_comp_pair, ← h.im_domain] at le
    exact le
  · intro le
    rw [← h.im_fst_inc] at le
    obtain ⟨s,on,sq⟩ := (Arr.exists_comp_eq_iff h.mono_fst_inc (by wt)).mpr le
    let y := W.inc (A ⊞ B) p.graph ⊚ s
    have hy : y :ₒ C ⟶ A ⊞ B := by unfold y; wt
    have k : A.fst B ⊚ y = W.lift C A q := sq
    apply W.integral i.left h.right (i := A.snd B ⊚ y) (by wt)
    symm
    rw [← i.eta_lift, ← k]
    apply (h.pair_le (C := C) (by wt) (by wt)).mp
    rw [Arr.pair_eta hy.tgt, ← h.graph.im_inc]
    exact Arr.im_comp_le_im ..

theorem integral : W.Integral (W.domain A B p) B p := by
  have on := h.on
  have := (h.integral_comp_iff h.below.toIntegral).mpr (W.integral_id h.below.left)
  rwa [h.below.eta, Arr.comp_id on.src] at this

theorem integral_iff (b : W.Below C A) :
    W.Integral C B p ↔ W.Below C (W.domain A B p) := by
  have on := h.on
  have k := h.integral_comp_iff b.toIntegral
  rw [Arr.comp_id (on.src.trans b.eta.symm)] at k
  exact k.trans ⟨Below.mk, Below.toIntegral⟩

theorem pole_nonneg : 0 ≤ W.pole A B p := by
  rw [h.pole_eq]
  exact sub_nonneg.mpr h.below.d_le

theorem pole_le_iff : W.pole A B p ≤ 0 ↔ W.Integral A B p := by
  rw [h.pole_eq, sub_nonpos, h.integral_iff h.left.below]
  refine ⟨fun le => ?_, Below.d_le⟩
  rw [h.below.eq_of_d le]
  exact h.left.below

theorem pole_zero_iff : W.pole A B p = 0 ↔ W.Integral A B p :=
  ⟨fun e => h.pole_le_iff.mp e.le,
    fun i => le_antisymm (h.pole_le_iff.mpr i) h.pole_nonneg⟩

theorem sat_graph :
    W.sat (A ⊞ B) p.graph =
      ((W.incl (W.domain A B p) A).pair (W.lift (W.domain A B p) B p)).im := by
  apply W.sat_eq_of_le (by wt) (h.below.eta_im_pair h.integral)
  have eq := h.pole_eq
  rw [pole, sub_right_inj] at eq
  rw [eq]
  exact (W.d_im (by wt) (h.below.mono_incl.pair_left _)).ge

end Rational

theorem Integral.pole_zero (i : W.Integral A B p) : W.pole A B p = 0 :=
  i.rational.pole_zero_iff.mpr i

theorem Integral.domain_eq (i : W.Integral A B p) : W.domain A B p = A :=
  i.rational.below.antisymm ((i.rational.integral_iff i.left.below).mp i)

namespace Below
variable (b : W.Below C A) (i : W.Integral C B p)
include b i

theorem below_domain : W.Below C (W.domain A B p) :=
  ((b.rational i).integral_iff b).mp i

theorem domain_eq_iff :
    W.domain A B p = C ↔ W.d A - W.d C ≤ W.pole A B p := by
  rw [(b.rational i).pole_eq, sub_le_sub_iff_left]
  exact ⟨fun e => (congrArg _ e).le, fun l => ((b.below_domain i).eq_of_d l).symm⟩

theorem domain_eq (s : W.Saturated (A ⊞ B) ((W.incl C A).pair (W.lift C B p)).im) :
    W.domain A B p = C := by
  rw [b.domain_eq_iff i, pole, s.deg_eq (b.eta_im_pair i),
    W.d_im (show _ = C by wt) (b.mono_incl.pair_left _)]

end Below

theorem rational_iff :
    W.Rational A B p ↔ ∃ C, W.Below C A ∧ W.Integral C B p :=
  ⟨fun h => ⟨_, h.below, h.integral⟩, fun ⟨_, b, i⟩ => b.rational i⟩

/-! ## Precomposition, composition, and pole bound -/

namespace Rational
variable (h : W.Rational A B p)
include h

section
variable (i : W.Integral C A q)
include i

theorem integral_comap_iff (d : W.Below D C) :
    W.Integral D B (p ⊚ q) ↔
      (W.incl D C).im ≤ (W.lift C A q).comap (W.incl (W.domain A B p) A).im := by
  rwₒ [h.integral_comp_iff (i.shrink d), d.integral_between h.below i,
    Arr.map_le_iff_le_comap]

theorem precomp : W.Rational C B (p ⊚ q) := by
  have k := h.below.fullCut.comap i.left (W.lift_on _ _ q)
  apply k.below.rational
  rw [h.integral_comap_iff i k.below, k.im_incl]

theorem im_domain_precomp :
    (W.incl (W.domain C B (p ⊚ q)) C).im =
      (W.lift C A q).comap (W.incl (W.domain A B p) A).im := by
  have k := h.below.fullCut.comap i.left (W.lift_on _ _ q)
  have g := h.precomp i
  apply le_antisymm ((h.integral_comap_iff i g.below).mp g.integral)
  rw [← k.im_incl, ← k.below.below_iff g.below, ← g.integral_iff k.below,
    h.integral_comap_iff i k.below, k.im_incl]

theorem pole_precomp :
    W.pole C B (p ⊚ q) = W.charge.gap (W.lift C A q).im (W.incl (W.domain A B p) A).im := by
  have g := h.precomp i
  rwₒ [g.pole_eq, ← Arr.map_full (W.src_lift C A q), W.charge.gap_map,
    ← h.im_domain_precomp i, Charge.gap, inf_eq_right.mpr (Below.im_le ..),
    W.charge_full, g.below.charge_im]

theorem pole_precomp_le : W.pole C B (p ⊚ q) ≤ W.pole A B p := by
  rw [h.pole_precomp i, h.pole_eq]
  have le := W.gap_le_gap_left (le_refl A.full) h.below.fullCut.le
    (by rw [h.below.fullCut.eta, W.η.cut_fullT])
    (show (W.lift C A q).im ≤ _ by wt)
  apply le.trans
  rw [Charge.gap, inf_eq_right.mpr h.below.fullCut.le, W.charge_full, h.below.charge_im]

end

/-- Enlarge source. -/
theorem extend (b : W.Below A C) : W.Rational C B p :=
  (h.below.trans b).rational h.integral

theorem pole_extend (b : W.Below A C) :
    W.pole C B p ≤ W.pole A B p + (W.d C - W.d A) := by
  rw [h.pole_eq, add_comm, sub_add_sub_cancel]
  exact (h.below.trans b).pole_le h.integral

theorem comp (k : W.Rational C A q) : W.Rational C B (p ⊚ q) :=
  (h.precomp k.integral).extend k.below

theorem pole_comp (k : W.Rational C A q) :
    W.pole C B (p ⊚ q) ≤ W.pole A B p + W.pole C A q := by
  rw [k.pole_eq]
  exact ((h.precomp k.integral).pole_extend k.below).trans
    (add_le_add (h.pole_precomp_le k.integral) le_rfl)

theorem shrink (b : W.Below C A) : W.Rational C B p := by
  have := h.precomp b.toIntegral
  rwa [Arr.comp_id (h.on.src.trans b.eta.symm)] at this

theorem pole_shrink (b : W.Below C A) :
    W.pole C B p ≤ W.pole A B p := by
  have := h.pole_precomp_le b.toIntegral
  rwa [Arr.comp_id (h.on.src.trans b.eta.symm)] at this

/-! ## Addition -/

theorem neg : W.Rational A B (-p) :=
  h.below.rational h.integral.neg

private theorem pole_neg_le : W.pole A B (-p) ≤ W.pole A B p :=
  h.pole_eq.symm ▸ h.below.pole_le h.integral.neg

theorem pole_neg : W.pole A B (-p) = W.pole A B p := by
  have e : - -p = p := Arr.ext (by wt) (by wt) fun x => by simp
  exact le_antisymm h.pole_neg_le (by simpa only [e] using h.neg.pole_neg_le)

theorem add_integral (k : W.Integral A B q) : W.Rational A B (p + q) :=
  h.below.rational (h.integral.add (k.shrink h.below))

theorem add (k : W.Rational A B q) : W.Rational A B (p + q) :=
  ((h.shrink k.below).add_integral k.integral).extend k.below

theorem pole_add (k : W.Rational A B q) :
    W.pole A B (p + q) ≤ W.pole A B p + W.pole A B q := by
  have g := h.shrink k.below
  have step := (g.add_integral k.integral).pole_extend k.below
  rw [k.pole_eq]
  apply step.trans
  apply add_le_add _ le_rfl
  apply le_trans _ (h.pole_shrink k.below)
  rw [g.pole_eq]
  exact g.below.pole_le (g.integral.add (k.integral.shrink g.below))

theorem sub (k : W.Rational A B q) : W.Rational A B (p - q) :=
  h.add k.neg

theorem pole_sub (k : W.Rational A B q) :
    W.pole A B (p - q) ≤ W.pole A B p + W.pole A B q :=
  (h.pole_add k.neg).trans_eq (by rw [k.pole_neg])

end Rational
end OAI.NumberTheory.BSD.RADCOM.Coh
