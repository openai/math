module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairVenue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairRapid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyAdmissible

/-!
# Compression for paired transport

We quantize covariance symbols, sandwiched in a common
compression (the identity in the basic torus setup; alternatively,
a projection in an atlas calculus). This file handles the
nonstandard part of the error calculation: passing a generator
through this compression.

No projection property per se is used. For subprincipal precision
on an input symbol we ask:

* The generator estimate has subprincipal precision after compression.
* The input respects the compression to principal order.

Thus e.g. a single-torus transport calculation suffices even with
a generator whose order-zero accuracy is only on a subspace.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open Micro Ultra

variable {I J K : Type}

section

/-- Reliable adjoint formula (array operators on arbitrary arrays
need not satisfy familiar adjoint identities). -/
structure Backs (A : Hy (FOp 3 I J)) (B : Hy (FOp 3 J I)) : Prop where
  ord : ∃ m, OrdOp sharp m A
  eq (s : ℝ) : Ev (∀ x, Fits (vsob s) x → adj A x = B x)

namespace Backs

variable {A A' : Hy (FOp 3 I J)} {B B' : Hy (FOp 3 J I)} {m : ℝ}

theorem exact (ha : OrdOp sharp m A) : Backs A (adj A) :=
  ⟨⟨_, ha⟩, fun _ => .of_forall (fun _ _ => rfl)⟩

theorem of_mat (ha : OrdOp sharp m A) (hb : OrdOp sharp m B)
    (e : Ev (mat (adj A) = mat B)) : Backs A B :=
  ⟨⟨_, ha⟩, ha.adj.eq_of_mat hb.byRows e⟩

theorem id : Backs (LinearMap.id : Hy (FOp 3 I I)) LinearMap.id := by
  apply of_mat .id .id
  apply Ev.of_forall
  intro; funext i j
  classical
  simp [mat_adj, mat_id, unit_apply, eq_comm]

theorem sub (h : Backs A B) (g : Backs A' B') : Backs (A - A') (B - B') := by
  obtain ⟨m, ha⟩ := h.ord
  obtain ⟨n, hb⟩ := g.ord
  refine ⟨⟨_, (ha.mono_order (le_max_left ..)).sub (hb.mono_order (le_max_right ..))⟩, ?_⟩
  intro s
  filter_upwards [h.eq s, g.eq s] with _ e f
  intro x hx
  rw [adj_sub, LinearMap.sub_apply, e x hx, f x hx, LinearMap.sub_apply]

theorem comp {C : Hy (FOp 3 K I)} {D : Hy (FOp 3 I K)}
    (h : Backs A B) (g : Backs C D) : Backs (A ∘ₗ C) (D ∘ₗ B) := by
  obtain ⟨m, ha⟩ := h.ord
  obtain ⟨n, hc⟩ := g.ord
  refine ⟨⟨_, ha.comp hc⟩, ?_⟩
  intro s
  have a := (ha.bd (-s)).maps
  have c := (hc.bd (-s+m)).maps
  filter_upwards [a, c, h.eq s, g.eq (-(-s+m))] with _ a c e f
  intro x hx
  have hx' := hx
  rw [← inv_inv (vsob s), ← vsob_neg] at hx'
  rw [vsob_neg] at f
  rw [a.adj_comp c hx', f _ (a.adj.ap hx'), e x hx, LinearMap.comp_apply]

theorem ink [Fintype I] [Fintype J] [QTAPI] {p : Paint} [p.Law] [p.Mirror]
    (h : Backs A B) (ha : InkOp p sharp m A) : InkOp p sharp m B :=
  ha.adj.of_sub (.of_std (.sub_symm (.of_smoothing fun _ => .diff_fits h.eq)))

theorem toPair {C : Hy (FOp 3 I K)} (h : Backs A B) (hc : OrdOp sharp m C)
    (hr : Ev (RealOp A)) : Ev (toPair (C ∘ₗ B) = onSnd (Port K) A (toPair C)) := by
  obtain ⟨_, ha⟩ := h.ord
  filter_upwards [ev_toPair_right hc ha hr, h.eq 0] with _ e f
  rw [← e]
  funext k
  rw [toPair_apply, toPair_apply, mat, mat, LinearMap.comp_apply,
    LinearMap.comp_apply, f _ (ball_unit _ _).fits]

end Backs
end

open CovCalc Streak
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

local notation "N" => Freq.N

/-- Clip both slots for Galerkin. -/
def clipPair (n : ℝ) : FPair I I →ₗ[ℂ] FPair I I :=
  onFst (Port I) (lpLow (n ^ 2)) ∘ₗ onSnd (Port I) (lpLow (n ^ 2))

theorem clipPair_toPair (n : ℝ) (A : FOp 3 I I) :
    clipPair n (toPair A) = toPair (lpLow (n ^ 2) ∘ₗ A ∘ₗ lpLow (n ^ 2)) := by
  rw [toPair_comp, toPair_lp]; rfl

theorem clipPair_capped {n : ℝ} (hn : 1 ≤ n) (T : FPair I I) :
    PairCapped n (clipPair n T) := by
  rw [← toPair_rev T, clipPair_toPair]
  have h : 1 ≤ n ^ 2 := one_le_pow₀ hn
  exact toPair_capped ⟨((inSupp_lpLow h).comp _).comp _, (outSupp_lpLow h).comp _⟩

variable [Fintype I] [Fintype J] {m l : ℝ} {p : Paint}

theorem target_clip (n : ℝ) (q : MSym 3 I I) : target n q = clipPair n (raw q) :=
  target_raw n q

omit [Fintype J] in
theorem PairCOne.map {n : ℝ} {D : Set ℝ} {w : PairPath I} (hn : 1 ≤ n)
    (h : PairCOne n D w) (A : FPair I I →ₗ[ℂ] FPair J J) :
    PairCOne n D (fun t => clipPair n (A (w.1 t)), fun t => clipPair n (A (w.2 t))) := by
  let E := clipPair n ∘ₗ A
  have e : EntryDerivOn D (fun _ => E) (fun _ => 0) := by
    intro j i t _
    rw [mat_zero]
    exact hasDerivWithinAt_const ..
  have hw := Step.apply ⟨h.deriv, h.cont'⟩ ((finite_cap _).prod (finite_cap _))
    h.cap h.cap' e (fun _ _ => continuousOn_const)
  simp only [LinearMap.zero_apply, zero_add] at hw
  exact ⟨hw.deriv, hw.cont', fun _ _ => clipPair_capped hn _, fun _ _ => clipPair_capped hn _⟩

section
variable [Freq] [p.Law]

theorem InkOp.cap : InkOp p sharp 0 (Micro.lpLow (N ^ 2) : Hy (FOp 3 I I)) :=
  .of_std (.lpLow sharp_cap_lb)

variable [QTAPI]

theorem RapidSym.ink {a : Hy (MSym 3 I J)} (ha : RapidSym m a) :
    RapidInk p m (qt 0 a) := by
  intro s
  refine .of_std ?_
  simpa only [LinearMap.map_smul_of_tower] using (ha s).std 0

namespace Pearl

variable {T : Hy (FPair I I)}

theorem clip_err (ht : Pearl p m T) (l : ℝ) : Pearl p l (clipPair N T - T) := by
  have e := ((ht.cut_right l).left .cap).cong_order (zero_add _)
  simp only [map_sub] at e
  exact e.sub_trans (ht.cut_left l)

theorem clip (ht : Pearl p m T) : Pearl p m (clipPair N T) :=
  ht.of_sub (ht.clip_err _)

variable [p.Mirror] {A : Hy (FOp 3 I I)}

theorem lyap (ht : Pearl p m T) (ha : InkOp p sharp l A) (hr : Ev (RealOp A)) :
    Pearl p (l+m) (lyap A T) := by
  simp only [lyap_apply]
  exact (ht.left ha).add ((ht.right ha hr).cong_order (add_comm ..))

end Pearl

end

namespace Hoist

/-- Common compression. -/
structure Prism (𝓥 : Venue) (Z : Hy (FOp 3 I I)) : Prop where
  narrow : InkOp 𝓥.narrow sharp 0 Z
  real : Ev (RealOp Z)
  mirror : Backs Z Z

/-- Packed pair, final cut deferred. -/
def facet (Z : FOp 3 I I) : FOp 3 I I →ₗ[ℂ] FPair I I :=
  toPair ∘ₗ LinearMap.compRight ℂ Z ∘ₗ LinearMap.lcomp ℂ _ Z

/-- Packed symbol quantization. -/
def foil (Z : FOp 3 I I) : MSym 3 I I →ₗ[ℂ] FPair I I :=
  facet Z ∘ₗ qt 0

/-- Packed path-friendly quantization. -/
def printPair (n : ℝ) (Z : FOp 3 I I) : MSym 3 I I →ₗ[ℂ] FPair I I :=
  clipPair n ∘ₗ crossOp Z Z ∘ₗ target n

omit [Fintype I] in
theorem facet_eq (Z A : FOp 3 I I) : facet Z A = toPair (Z ∘ₗ A ∘ₗ Z) := rfl

variable {𝓥 : Venue} {Z A B : Hy (FOp 3 I I)} {Q : Hy (MSym 3 I I)}

namespace Prism

theorem id : Prism 𝓥 (LinearMap.id : Hy (FOp 3 I I)) :=
  ⟨.id, .of_forall RealOp.id, .id⟩

theorem ink (hz : Prism 𝓥 Z) : InkOp 𝓥.wide sharp 0 Z := 𝓥.widen hz.narrow

variable [Freq] [QTAPI]

theorem faceted (hz : Prism 𝓥 Z) (ha : RapidInk 𝓥.wide m A) :
    Pearl 𝓥.wide m (facet Z A) :=
  ((ha.right hz.ink).left hz.ink).pearl.cong_order (by abel)

theorem foiled (hz : Prism 𝓥 Z) (hq : RapidSym m Q) :
    Pearl 𝓥.wide m (foil Z Q) :=
  hz.faceted hq.ink

theorem doubled {T : Hy (FPair I I)} (hz : Prism 𝓥 Z) (ht : Pearl 𝓥.wide m T) :
    Pearl 𝓥.wide m (crossOp Z Z T) := by
  simp only [crossOp_eq]
  exact ((ht.right hz.ink hz.real).left hz.ink).cong_order (by abel)

theorem cut (hz : Prism 𝓥 Z) (hq : RapidSym m Q) (l : ℝ) :
    Pearl 𝓥.wide l (printPair N Z Q - foil Z Q) := by
  have w : RapidInk 𝓥.wide m (qt 0 Q) := hq.ink
  simp only [printPair, LinearMap.comp_apply, target_clip, foil, facet_eq]
  apply ((hz.doubled w.pearl.clip).clip_err l).sub_trans
  refine (hz.doubled (w.pearl.clip_err l)).congr ?_
  filter_upwards [hz.mirror.toPair w.ink.ord hz.real] with _ e
  rw [map_sub, toPair_comp, e, crossOp_eq]
  rfl

theorem print_pearl (hz : Prism 𝓥 Z) (hq : RapidSym m Q) :
    Pearl 𝓥.wide m (printPair N Z Q) :=
  (hz.foiled hq).of_sub (hz.cut hq m)

theorem print_chime (hz : Prism 𝓥 Z) (hq : RapidSym 0 Q) : Chime 𝓥 (printPair N Z Q) := by
  simp only [printPair, crossOp_eq]
  have e := (((polished_target hq).chime _).second hz.narrow).first hz.narrow
  exact (e.second .cap).first .cap

end Prism

/-! ## Passing through a compression -/

/-- Generator action on uncompressed symbol. -/
def swing (A : FOp 3 I I) (Q : MSym 3 I I) : FOp 3 I I :=
  (A ∘ₗ qt 0 Q) + (qt 0 Q ∘ₗ adj A)

theorem swing_sub (A B : FOp 3 I I) (Q : MSym 3 I I) :
    swing (A - B) Q = swing A Q - swing B Q := by
  simp only [swing, adj_sub, LinearMap.sub_comp, LinearMap.comp_sub]
  abel

theorem swing_smul (A : FOp 3 I I) (c : ℝ) (Q : MSym 3 I I) :
    swing A (c • Q) = c • swing A Q := by
  rw [swing, swing, LinearMap.map_smul_of_tower, LinearMap.comp_smul, LinearMap.smul_comp, smul_add]

attribute [irreducible] swing

/-- Galerkin cutoff. -/
def galCut (n : ℝ) (A : FOp 3 I I) : FOp 3 I I :=
  lpLow (n^2) ∘ₗ A ∘ₗ lpLow (n^2)

variable [Freq] [QTAPI]

theorem Prism.galCut_cost (hz : Prism 𝓥 Z) (ha : InkOp 𝓥.wide sharp 1 A)
    (hr : Ev (RealOp A)) (hq : RapidSym m Q) (l : ℝ) :
    Pearl 𝓥.wide l (lyap (galCut N A) (printPair N Z Q) - lyap A (foil Z Q)) := by
  have hf := hz.print_pearl hq
  have he := ((hz.cut hq (l-1)).lyap ha hr).cong_order (show 1+(l-1) = l by abel)
  simp only [map_sub] at he
  refine Pearl.sub_trans ?_ he
  simp only [galCut, lyap_apply, onFst_comp, onSnd_comp, LinearMap.comp_apply, add_sub_add_comm]
  apply Pearl.add
  · have e := (hf.cut_left (l-1)).left ha
    simp only [map_sub] at e
    exact ((((hf.of_sub (hf.cut_left m)).left ha).cut_left l).sub_trans
      (e.cong_order (by abel)))
  · have e := (hf.cut_right (l-1)).right ha hr
    simp only [map_sub] at e
    exact ((((hf.of_sub (hf.cut_right m)).right ha hr).cut_right l).sub_trans
      (e.cong_order (by abel)))

/-- Main rule. `g = 0` gives principal comparison; `g = -1`
the subprincipal one. The error upon passing the generator
through the compression has order zero and improves inside
the compression. Likewise for the right action (`Backs`
lets us just reverse the analysis). -/
theorem Prism.pass {g : ℝ} (hz : Prism 𝓥 Z)
    (ha : InkOp 𝓥.wide sharp 1 A) (hr : Ev (RealOp A))
    (hg : g ≤ 0)
    (hc : InkOp 𝓥.wide sharp g (A ∘ₗ Z - Z ∘ₗ A))
    (hd : InkOp 𝓥.wide sharp 0 (A-B))
    (hf : InkOp 𝓥.wide sharp g (Z ∘ₗ (A-B) ∘ₗ Z))
    (hq : RapidSym m Q)
    (hqz : RapidInk 𝓥.wide (m+g) (qt 0 Q ∘ₗ Z - Z ∘ₗ qt 0 Q)) :
    Pearl 𝓥.wide (m+g) (lyap (galCut N A) (printPair N Z Q) - facet Z (swing B Q)) := by
  let D : Hy (FOp 3 I I) := A ∘ₗ Z - Z ∘ₗ B
  let E : Hy (FOp 3 I I) := Z ∘ₗ adj A - adj B ∘ₗ Z
  have d : InkOp 𝓥.wide sharp 0 D :=
    ((hc.mono_order hg).add ((hz.ink.comp hd).cong_order (zero_add _))).congr
      (.of_forall (by intro; rw [LinearMap.comp_sub, sub_add_sub_cancel]))
  have d' : InkOp 𝓥.wide sharp g (D ∘ₗ Z) :=
    (((hc.comp hz.ink).cong_order (add_zero _)).add hf).congr
      (.of_forall (by
        intro
        rw [← LinearMap.comp_assoc Z, ← LinearMap.add_comp, LinearMap.comp_sub,
          sub_add_sub_cancel]))
  have hb : InkOp 𝓥.wide sharp 1 B :=
    (ha.sub (hd.mono_order (by norm_num))).congr (.of_forall (sub_sub_cancel ..))
  have pair : Backs D E :=
    ((Backs.exact ha.ord).comp hz.mirror).sub (hz.mirror.comp (.exact hb.ord))
  have e := pair.ink d
  have e' := (pair.comp hz.mirror).ink d'
  have q : RapidInk 𝓥.wide m (qt 0 Q) := hq.ink
  have l : RapidInk 𝓥.wide (m+g) (D ∘ₗ qt 0 Q ∘ₗ Z) := by
    have a := hqz.left d
    simp only [LinearMap.comp_sub, zero_add] at a
    exact ((q.left d').cong_order (add_comm ..)).of_sub a
  have r : RapidInk 𝓥.wide (m+g) (Z ∘ₗ qt 0 Q ∘ₗ E) := by
    have a := hqz.sub_symm.right e
    simp only [LinearMap.sub_comp, LinearMap.comp_assoc, add_zero] at a
    exact (q.right e').of_sub a
  refine (hz.galCut_cost ha hr hq _).sub_trans ((l.add r).pearl.congr ?_)
  have h := (((q.right hz.ink).left hz.ink).ink)
  filter_upwards [ev_toPair_right h.ord ha.ord hr] with _ h
  simp only [lyap_apply, foil, LinearMap.comp_apply, facet_eq, ← toPair_comp,
    ← h, ← map_add, ← map_sub]
  congr 1
  simp only [D, E, swing, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_add,
    LinearMap.add_comp, LinearMap.comp_assoc]
  abel

theorem Prism.coarse (hz : Prism 𝓥 Z)
    (ha : InkOp 𝓥.wide sharp 1 A) (hr : Ev (RealOp A))
    (hc : InkOp 𝓥.wide sharp 0 (A ∘ₗ Z - Z ∘ₗ A))
    (hd : InkOp 𝓥.wide sharp 0 (A-B))
    (hq : RapidSym m Q) :
    Pearl 𝓥.wide m (lyap (galCut N A) (printPair N Z Q) - facet Z (swing B Q)) := by
  have q : RapidInk 𝓥.wide m (qt 0 Q) := hq.ink
  exact (hz.pass ha hr le_rfl hc hd
    ((hz.ink.comp (hd.comp hz.ink)).cong_order (by norm_num)) hq
    ((q.right hz.ink).sub ((q.left hz.ink).cong_order (add_comm ..)))).cong_order (add_zero _)

theorem Prism.swing {S : Hy (MSym 3 I I)} (hz : Prism 𝓥 Z)
    (h : ∀ s : ℝ, StdOp sharp (m+s)
      (swing A ((N^s : ℝ) • Q) - qt 0 ((N^s : ℝ) • S))) :
    Pearl 𝓥.wide m (facet Z (swing A Q) - foil Z S) := by
  simp only [foil, LinearMap.comp_apply, ← map_sub]
  refine hz.faceted (fun s => .of_std ?_)
  simpa only [swing_smul, LinearMap.map_smul_of_tower, smul_sub] using h s

end Hoist

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
