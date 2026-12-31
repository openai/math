module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Common
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Correction.Q1Localization -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsNemy -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Local directed correction of the constraints

[V] Q1, in the form needed for Q6.

Here we prove `Q.directed`, the variant for converging data: on an
output neighborhood independent of the family member, the solution has
bounded jets up to order k, as well as higher Sobolev regularity J (not
necessarily uniform). For control of this neighborhood and jet bounds we
work at Sobolev level k+4, between the base contraction (level 4) and the
top regularity J. At level k+4:

* Jet convergence of the input implies Sobolev convergence after
  localization, by the jet calculus and a fixed compact set.
* The corrector constructed for the limit restricts continuously to
  this regularity.
* Decode with jet convergence up to k, via the evaluation map.

Only require constraints on actual inputs, not on the reference limit datum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false
open scoped Accelerate FastAdditive

-- begin internal

section
namespace Correction
open Torus Set Filter Topology Metric

variable {n m : ℕ} {K W : Set (X 3)}

/-- Jet convergence on compacta, for fields taking values in E. -/
def Near (n : ℕ) (W : Set (X 3)) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (X 3 → E)) (g : X 3 → E) : Prop :=
  ∀ ⦃x : ℋ (X 3)⦄ ⦃y⦄, y ∈ W → Cv x y → CvJet n f x g y

theorem Near.reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 3 → E)} {g : X 3 → E} (h : Near n W f g) : COn n g W :=
  fun _ hx => (h hx cv_const).reg

/-- Jet convergence on a ball covering the torus implies Sobolev convergence. -/
theorem field_cv {o : X 3} {u : ℋ (Fk n M)} {u₀ : Fk n M}
    (h : Near (n+2) (ball o 3.2) u.val u₀.val) : Cv u u₀ := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply hnorm_zone (n := n+2) (u := (u-u₀).val) (o := o) (Ev.all (u-u₀).has.per)
  intro x y hy hx
  have hu := h (zone_sub _ hy) hx
  have hj := hu.sub (CvJet.fixed hu.reg hx)
  simpa only [sub_self] using! hj

namespace Window
variable (T : Window K W)

theorem blend_cv {f : ℋ (X 3 → M)} {g : X 3 → M} (h : Near (n+2) W f g)
    {u : ℋ (Fk n M)} {u₀ : Fk n M} {b : M}
    (hu : Ev (T.Blend b f u.val)) (hu₀ : T.Blend b g u₀.val) : Cv u u₀ := by
  apply field_cv (o := T.center)
  intro x y hy hx
  have hb : CvJet (n+2:ℕ) (fun _ => b) x (fun _ => b) y := .const cv_const
  have he := hx.ev (isOpen_ball.eventually_mem hy)
  by_cases hd : y ∈ tsupport T.mask
  · have hm := CvJet.fixed (T.mask_at y (n+2)) hx
    refine (hb.add (hm.smul ((h (T.domain hd) hx).sub hb))).congr ?_ (hu₀.near hy)
    evt [hu, he]
    exact hu.near he
  · refine hb.congr ?_ (hu₀.off hy hd)
    evt [hu, he, hx.ev ((isClosed_tsupport _).isOpen_compl.eventually_mem hd)] with hu he hoff
    exact hu.off he hoff

/-- Jet convergence implies lower-tier Sobolev convergence of the input. -/
theorem input_cv {d : ℋ Data} {d₀ : Data} (hle : m ≤ n)
    (hd : Ev (RegularOn n W d)) (hd₀ : RegularOn m W d₀)
    (hh : Near (m+4) W d.1 d₀.1) (hk : Near (m+4) W d.2 d₀.2) :
    Cv (down (Nat.succ_le_succ hle) (T.input n d)) (T.input m d₀) := by
  have eh : Near (m+4) W (HK.encode d).1 (HK.encode d₀).1 := fun _ y hy hx =>
    ((hh hy hx).smooth ((HK.smooth_encH (hd₀.pos y hy).det_pos.ne').lower le_top) : _)
  have ek : Near (m+3) W (HK.encode d).2 (HK.encode d₀).2 := by
    intro x y hy hx
    have e := ((hh hy hx).prodMk (hk hy hx)).smooth
      ((HK.smooth_encK (hd₀.pos y hy).det_pos.ne' _).lower le_top)
    exact e.lower (by exact_mod_cast Nat.le_succ (m+3))

  let u : ℋ (Pair (m+1)) := down (Nat.succ_le_succ hle) (T.input n d)
  have a : Cv u.1 (T.input m d₀).1 :=
    T.blend_cv eh (hd.mono fun hd => T.input_h hd) (T.input_h hd₀)
  have b : Cv u.2 (T.input m d₀).2 :=
    T.blend_cv ek (hd.mono fun hd => T.input_k hd) (T.input_k hd₀)
  exact a.prodMk_nhds b

theorem cv_patch {x : ℋ (X 3)} (hx : Ev (x ∈ T.patch)) : ∃ y ∈ W, Cv x y :=
  (exists_cv_mem T.compact (x := x) (hx.mono fun h => T.closure_small (subset_closure h))).imp
    fun _ h => ⟨T.domain h.1, h.2⟩

theorem close {c : ℋ (X 3 → ℝ)} {c₀ : X 3 → ℝ}
    (h : Near 1 W c c₀) {ε : ℝ} (he : 0 < ε) : Ev (Close T.patch c₀ c ε) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  obtain ⟨y, hy, hx⟩ := T.cv_patch hx
  have hj := h hy hx
  have hc := hj.fderiv_cv le_rfl
  have ha := (hj.val.sub (hx.post hj.reg.continuousAt)).norm.eventually
    (ge_mem_nhds (a := ε) (by simpa))
  have hb := (hc.sub (hx.post (hj.reg.continuousAt_fderiv (by simp)))).norm.eventually
    (ge_mem_nhds (a := ε) (by simpa))
  evt [hj.uc 1 le_rfl, ha, hb] with h1 ha hb
  exact ⟨h1.differentiableAt (by simp), ha, hb⟩

end Window

theorem Safe.reg_decode {v : Pair (n+1)} (h : Safe v) (x) :
    HAt (n+4) (decode v).1 x ∧ HAt (n+3) (decode v).2 x := by
  have hh : HAt (n+4) v.1 x := v.1.has.hAt x
  have hk : HAt (n+3) v.2 x := v.2.has.hAt x
  exact ⟨hh.postcomp (by omega) ((HK.smooth_decH (h.det x)).lower le_top),
    ((hh.of_le (Nat.le_succ _)).prod hk).postcomp (by omega)
      ((HK.smooth_decK (h.det x) _).lower le_top)⟩

/-- In the other direction, recover jet convergence from Sobolev convergence,
with some room. -/
theorem field_cvJet {x : ℋ (X 3)} {y} (hx : Cv x y)
    {u : ℋ (Fk n M)} {u₀ : Fk n M} (hu : Cv u u₀) (hle : m < n) :
    CvJet m u.val x u₀.val y := by
  have he := smooth_eval (E := M) (gt_embed_add hle)
  exact ((CvJet.fixed he.contDiffAt hx).eval (.const hu) : _)

theorem decode_OB {x : ℋ (X 3)} {y} (hx : Cv x y)
    {v : ℋ (Pair (n+1))} {v₀ : Pair (n+1)} (hv : Cv v v₀) (h : Safe v₀) :
    Q.OB n (decode v).1 x 1 ∧ Q.OB n (decode v).2 x 1 := by
  have hh := field_cvJet hx (hv.post continuousAt_fst) (m := n) (by omega)
  have hk := field_cvJet hx (hv.post continuousAt_snd) (m := n) (by omega)
  have eh := hh.smooth ((HK.smooth_decH (h.det y)).lower le_top)
  have ek := (hh.prodMk hk).smooth ((HK.smooth_decK (h.det y) _).lower le_top)
  exact ⟨eh.sym, ek.sym⟩

end Correction
end

-- end internal

namespace Q

open Correction Set Metric -- internal

/-- Around a compact portion of a regular cut, correct data satisfying
the vacuum constraints already on the pre side. The output neighborhood
is uniform as the defining function c and the data vary. Control at
bounded levels yields persistence of higher regularity. -/
public theorem directed {k J : ℕ} (hJ : k + 4 ≤ J) (Λ : ℝ)
    {K W : Set (X 3)} (hK : IsCompact K) (hπ : ∀ x ∈ K, ‖x‖ < 3)
    (hW : IsOpen W) (hKW : K ⊆ W)
    {d₀ : CData (X 3)} {c₀ : X 3 → ℝ}
    {d : ℋ (CData (X 3))} {c : ℋ (X 3 → ℝ)}
    (hcv : ∀ (x : ℋ (X 3)) (y : X 3), y ∈ W → Cv x y →
      CvJet 1 c x c₀ y ∧
      CvJet (k+4) d.1 x d₀.1 y ∧ CvJet (k+4) d.2 x d₀.2 y)
    (hcut : ∀ x ∈ K, c₀ x = 0 ∧ fderiv ℝ c₀ x ≠ 0)
    (hp : ∀ x ∈ W, (d₀.1 x).PosDef)
    (hd : Ev (∀ x ∈ W, (d.1 x).PosDef ∧ (d.2 x).Symm ∧
      HAt J d.1 x ∧ HAt (J-1) d.2 x ∧ (c x ≤ 0 → ConstraintsAt Λ d.1 d.2 x))) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ W ∧
      ∃ d' : ℋ (CData (X 3)),
        Ev (∀ x ∈ U, (d'.1 x).PosDef ∧ (d'.2 x).Symm ∧
          HAt J d'.1 x ∧ HAt (J-1) d'.2 x ∧ ConstraintsAt Λ d'.1 d'.2 x ∧
          (c x ≤ 0 → d'.1 x = d.1 x ∧ d'.2 x = d.2 x)) ∧
        ∀ x : ℋ (X 3), Ev (x ∈ U) → OB k d'.1 x 1 ∧ OB k d'.2 x 1 := /-impl-/ by
  obtain ⟨n, rfl⟩ : ∃ n, J = n + 4 := ⟨J-4, by omega⟩
  have hle : k ≤ n := by omega
  obtain ⟨T⟩ := window hK hW hKW (o := 0) (fun x hx => mem_ball_zero_iff.mpr (hπ x hx))
  have hc : Near 1 W c c₀ := fun x y hy hx => (hcv x y hy hx).1
  have hh : Near (k+4) W d.1 d₀.1 := fun x y hy hx => by simpa using (hcv x y hy hx).2.1
  have hk : Near (k+4) W d.2 d₀.2 := fun x y hy hx => by simpa using (hcv x y hy hx).2.2
  have hd₀ : RegularOn k W d₀ :=
    ⟨fun x hx => (hh.reg x hx).hAt, fun x hx => (hk.reg x hx).hAt.of_le (Nat.le_succ _), hp⟩
  have hd : Ev (Slice Λ n W c d) := by
    evt [hd]
    exact ⟨⟨fun x hx => (hd x hx).2.2.1, fun x hx => (hd x hx).2.2.2.1, fun x hx => (hd x hx).1⟩,
      fun x hx => (hd x hx).2.1, fun x hx => (hd x hx).2.2.2.2⟩

  obtain ⟨C, hC, V, oV, KV, hV, ε, he, works⟩ := T.corrector Λ hK hd₀ hc.reg hcut
  let u : ℋ (Pair (n+1)) := T.input n d
  let u₀ := T.input k d₀
  let low := down (Nat.succ_le_succ hle)
  have hu : Cv (low u) u₀ := T.input_cv hle (hd.mono fun hd => hd.toRegularOn) hd₀ hh hk
  have hdom : Ev (base u ∈ C.dom) :=
    (hu.post base.continuous.continuousAt).ev (C.open_dom.eventually_mem hC)

  -- Define the solution at the level where we have uniform estimates.
  obtain ⟨w, hw⟩ := C.bootstrap k
  have hVW := (closure_mono hV).trans (T.closure_small.trans T.domain)
  refine ⟨V, oV, KV, hVW, decode (base (w (low u))), ?_, ?_⟩
  · evt [hd, hdom, T.close hc he] with hd hdom hcl
    have ew : base (w (low u)) = C.correct (base u) := (hw (low u) hdom).1
    rw [ew]
    intro x hx
    have hs := T.symm hd
    have hg := (Corrector.good hdom hs).dec x
    have solves := works hd hcl hdom hs (fun _ _ => rfl) x hx

    -- Persistence at the top regularity of each input.
    obtain ⟨top, ht⟩ := C.bootstrap n
    have eh := (ht u hdom).1
    have hs : Safe (base (top u)) := eh ▸ Corrector.safe hdom
    have hreg := Safe.reg_decode (v := top u) hs x
    rw [← eh] at hg solves ⊢
    exact ⟨hg.1, hg.2, hreg.1, hreg.2, solves⟩
  · intro x hx
    obtain ⟨y, -, hx⟩ := T.cv_patch (hx.mono fun h => hV h)
    obtain ⟨ew, hw⟩ := hw u₀ hC
    have hs : Safe (base (w u₀)) := ew ▸ Corrector.safe hC
    exact decode_OB hx (hu.post hw.continuousAt) hs

end Q

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global
