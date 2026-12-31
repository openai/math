module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

-- internal

/-!
# Algebra of symbols
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped EO
open Filter Topology

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {ι κ : Type}
  {k l : ℕ∞} {n : ℕ} {x : ℋ E} {f g : ℋ (E → F)}
  {P : Gauge} {c c' : ℋ (ι → ℝ)} {s t : ℋ ℝ} {m m' : Mask ι}

namespace UCAt

theorem lower (hf : UCAt k f x) (hl : l ≤ k) : UCAt l f x :=
  fun n hn => hf n (hn.trans hl)

theorem of_ev (h : Ev (CAt k f x)) : UCAt k f x :=
  fun _ hn => h.mono fun hi => hi.lower hn

theorem cAt {f : E → F} {x : E} (h : UCAt k f x) : CAt k f x :=
  CAt.of_nat fun n hn => Ev.const_iff.mp (h n hn)

theorem ev_nat (h : UCAt n f x) : Ev (CAt n f x) := h n le_rfl

theorem ev_one (h : UCAt k f x) (hk : 1 ≤ k) : Ev (CAt 1 f x) := h 1 hk

theorem diff (h : UCAt k f x) (hk : 1 ≤ k) : Ev (DifferentiableAt ℝ f x) :=
  (h.ev_one hk).mono fun hi => hi.diff1

theorem continuous (h : UCAt k f x) : Ev (ContinuousAt f x) :=
  (h 0 (by simp)).mono fun hi => hi.continuousAt

theorem const (a : ℋ F) : UCAt k (fun _ => a) x :=
  of_ev (Ev.all contDiffAt_const)

theorem congr (hf : UCAt k f x) (he : Ev (g =ᶠ[𝓝 x] f)) : UCAt k g x :=
  fun n hn => ((hf n hn).and he).mono fun h => h.1.congr h.2

theorem add (hf : UCAt k f x) (hg : UCAt k g x) : UCAt k (fun y => f y + g y) x :=
  fun n hn => ((hf n hn).and (hg n hn)).mono fun h => h.1.add h.2

theorem neg (hf : UCAt k f x) : UCAt k (fun y => -f y) x :=
  fun n hn => (hf n hn).mono fun h => h.neg

theorem comp {g : ℋ (F → G)} (hg : UCAt k g (f x)) (hf : UCAt k f x) :
    UCAt k (g ∘ f) x :=
  fun n hn => ((hg n hn).and (hf n hn)).mono fun h => h.1.chain h.2

theorem clm (hf : UCAt k f x) (L : ℋ (F →L[ℝ] G)) : UCAt k (fun y => L (f y)) x :=
  fun n hn => (hf n hn).mono fun h => h.clm L

theorem bilinear {g : ℋ (E → G)} (hf : UCAt k f x) (hg : UCAt k g x)
    (B : ℋ (F →L[ℝ] G →L[ℝ] H)) :
    UCAt k (fun y => B (f y) (g y)) x :=
  fun n hn => ((hf n hn).and (hg n hn)).mono fun h => (h.1.clm B).clm_apply h.2

theorem prod {g : ℋ (E → G)} (hf : UCAt k f x) (hg : UCAt k g x) :
    UCAt k (fun y => (f y, g y)) x :=
  fun n hn => ((hf n hn).and (hg n hn)).mono fun h => h.1.prodMk h.2

theorem pi [Fintype κ] {f : ℋ (E → κ → F)}
    (hf : ∀ j, UCAt k (fun y => f y j) x) : UCAt k f x := by
  intro n hn
  have h : Ev (∀ j, CAt n (fun y => f y j) x) :=
    eventually_all.mpr fun j => hf j n hn
  exact h.mono fun hi => contDiffAt_pi.mpr hi

theorem pds [Axes E ι] (hf : UCAt k f x) (w : List ι) (hl : l + w.length ≤ k) :
    UCAt l (pds w f) x := by
  intro n hn
  exact (hf (n + w.length) (by enat_omega)).mono fun h =>
    h.pds w (by rw [Nat.cast_add])

theorem pd [Axes E ι] (hf : UCAt k f x) (i : ι) (hl : l + 1 ≤ k) :
    UCAt l (pd i f) x := hf.pds [i] hl

end UCAt

namespace Gauge

variable [Axes E ι]

theorem Sym.val (hf : P.Sym k f x c s m) : P.Dom (f x) s := by
  simpa using hf.bound [] (by simp) m.nil

theorem Sym.drift (hf : P.Sym k f x c s m) : P.Drift k f x c s m :=
  ⟨hf.uc, fun w _ hw hm => hf.bound w hw hm⟩

theorem Drift.sym (hf : P.Drift k f x c s m) (h : P.Dom (f x) s) : P.Sym k f x c s m := by
  refine ⟨hf.uc, fun w hw hm => ?_⟩
  by_cases hne : w = []
  · subst w; simpa
  · exact hf.bound w hne hw hm

namespace Dom

theorem eval {L : ℋ (F →L[ℝ] G)} {y : ℋ F}
    (hL : P.Dom L s) (hy : P.Dom y t) : P.Dom (L y) (s * t) :=
  (hL.norm.mul_real hy.norm).mono_left <| Ev.all <|
    (L.le_opNorm y).trans (le_abs_self _)

theorem clm {y : ℋ F} (hy : P.Dom y t) (L : F →L[ℝ] G) : P.Dom (L y) t :=
  ((const L).eval hy).congr_right (Ev.all (one_mul _))

theorem bilinear {y : ℋ F} {z : ℋ G} (hy : P.Dom y s) (hz : P.Dom z t)
    (B : F →L[ℝ] G →L[ℝ] H) : P.Dom (B y z) (s * t) :=
  (hy.clm B).eval hz

omit [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem prodMk {y : ℋ F} {z : ℋ G} (hy : P.Dom y s) (hz : P.Dom z s) :
    P.Dom (y, z) s :=
  of_norm (hy.norm.max hz.norm)

omit [NormedSpace ℝ F] in
theorem list_sum (w : List ι) {y : ℋ (ι → F)}
    (h : ∀ i ∈ w, P.Dom (y i) s) : P.Dom (w.map y).sum s := by
  induction w with
  | nil => exact zero
  | cons i w ih => exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem list_prod (w : List ι)
    (h : ∀ i ∈ w, P.Dom (c i) (c' i)) : P.Dom (w.map c).prod (w.map c').prod := by
  induction w with
  | nil => exact refl
  | cons i w ih => exact (h i (by simp)).mul_real (ih fun j hj => h j (by simp [hj]))

omit [NormedSpace ℝ F] in
theorem pi [Fintype ι] {y : ℋ (ι → F)} (hy : ∀ i, P.Dom (y i) s) : P.Dom y s := by
  have h : P.Dom (∑ i, ‖y i‖) s := sum _ fun i _ => (hy i).norm
  refine h.mono_left (Ev.all ?_)
  intro
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (Finset.single_le_sum (f := fun i => ‖y i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (le_abs_self _)

theorem of_coord [Fintype ι] (hx : ∀ i : ι, P.Dom (Axes.coord i x) s) : P.Dom x s := by
  have h : P.Dom (Axes.repr E x) s := pi hx
  simpa using h.clm (Axes.repr E).symm.toContinuousLinearMap

end Dom

namespace Drift

theorem lower (hf : P.Drift k f x c s m) (h : l ≤ k) : P.Drift l f x c s m :=
  ⟨hf.uc.lower h, fun w hn hw hm => hf.bound w hn (hw.trans h) hm⟩

theorem mask (hf : P.Drift k f x c s m) (h : m' ≤ m) : P.Drift k f x c s m' :=
  ⟨hf.uc, fun w hn hw hm => hf.bound w hn hw (h hm)⟩

theorem mono (hf : P.Drift k f x c s m) (h : P.Dom s t) : P.Drift k f x c t m :=
  ⟨hf.uc, fun w hn hw hm => (hf.bound w hn hw hm).trans (h.mul_right _)⟩

theorem cost (hf : P.Drift k f x c s m) (h : ∀ i, P.Dom (c i) (c' i)) :
    P.Drift k f x c' s m :=
  ⟨hf.uc, fun w hn hw hm => (hf.bound w hn hw hm).trans
    ((Dom.list_prod _ fun i _ => h i).mul_left _)⟩

theorem of_ordinary (hf : ordinary.Drift k f x c s m) : P.Drift k f x c s m :=
  ⟨hf.uc, fun w hn hw hm => (hf.bound w hn hw hm).of_ordinary⟩

theorem congr (hf : P.Drift k f x c s m) (he : Ev (g =ᶠ[𝓝 x] f)) :
    P.Drift k g x c s m :=
  ⟨hf.uc.congr he, fun w hn hw hm =>
    (hf.bound w hn hw hm).congr (he.mono fun h => pds_congr w h.symm)⟩

theorem add (hf : P.Drift k f x c s m) (hg : P.Drift k g x c s m) :
    P.Drift k (fun y => f y + g y) x c s m :=
  ⟨hf.uc.add hg.uc, fun w hn hw hm =>
    ((hf.bound w hn hw hm).add (hg.bound w hn hw hm)).congr <|
      ((hf.uc _ hw).and (hg.uc _ hw)).mono fun h => (pds_add w h.1 h.2).symm⟩

theorem neg (hf : P.Drift k f x c s m) : P.Drift k (fun y => -f y) x c s m :=
  ⟨hf.uc.neg, fun w hn hw hm =>
    (hf.bound w hn hw hm).neg.congr (Ev.all (pds_neg ..).symm)⟩

theorem sub (hf : P.Drift k f x c s m) (hg : P.Drift k g x c s m) :
    P.Drift k (fun y => f y - g y) x c s m := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem const (a : ℋ F) : P.Drift k (fun _ => a) x c s m :=
  ⟨UCAt.const a, fun w hn _ _ =>
    Dom.zero.congr (Ev.all (pds_const_of_ne_nil w hn _).symm)⟩

theorem sum (z : Finset κ) {f : ℋ (κ → E → F)}
    (hf : ∀ j ∈ z, P.Drift k (f j) x c s m) :
    P.Drift k (fun y => ∑ j ∈ z, f j y) x c s m := /-impl-/ by
  rw [← sum_fn₂]
  exact Finset.sum_induction _ (fun g => P.Drift k g x c s m)
    (fun _ _ => add) (const 0) hf

theorem prodMk {g : ℋ (E → G)} (hf : P.Drift k f x c s m) (hg : P.Drift k g x c s m) :
    P.Drift k (fun y => (f y, g y)) x c s m :=
  ⟨hf.uc.prod hg.uc, fun w hn hw hm =>
    ((hf.bound w hn hw hm).prodMk (hg.bound w hn hw hm)).congr <|
      ((hf.uc _ hw).and (hg.uc _ hw)).mono fun h => (pds_prod w h.1 h.2).symm⟩

theorem pi [Fintype κ] {f : ℋ (E → κ → F)}
    (hf : ∀ j, P.Drift k (fun y => f y j) x c s m) :
    P.Drift k f x c s m := by
  have hu : UCAt k f x := UCAt.pi fun j => (hf j).uc
  exact ⟨hu, fun w hn hw hm => Dom.pi fun j =>
    ((hf j).bound w hn hw hm).congr ((hu _ hw).mono fun h => pds_apply w h j)⟩

theorem map {L : ℋ (F →L[ℝ] G)} (hf : P.Drift k f x c s m) (hL : P.Dom L t) :
    P.Drift k (fun y => L (f y)) x c (t * s) m := by
  refine ⟨hf.uc.clm L, fun w hn hw hm => ?_⟩
  simp_rw [mul_assoc]
  exact (hL.eval (hf.bound w hn hw hm)).congr <|
    (hf.uc _ hw).mono fun h => (pds_clm _ w h).symm

theorem clm (hf : P.Drift k f x c s m) (L : F →L[ℝ] G) :
    P.Drift k (fun y => L (f y)) x c s m := by
  simpa using hf.map (Dom.const L)

theorem fst {f : ℋ (E → F × G)} (hf : P.Drift k f x c s m) :
    P.Drift k (fun y => (f y).1) x c s m :=
  hf.clm (.fst ℝ F G)

theorem snd {f : ℋ (E → F × G)} (hf : P.Drift k f x c s m) :
    P.Drift k (fun y => (f y).2) x c s m :=
  hf.clm (.snd ℝ F G)

theorem apply [Fintype κ] {f : ℋ (E → κ → F)}
    (hf : P.Drift k f x c s m) (j : κ) :
    P.Drift k (fun y => f y j) x c s m :=
  hf.clm (.proj j)

theorem coord [Axes F κ] (hf : P.Drift k f x c s m) (j : κ) :
    P.Drift k (fun y => Axes.coord j (f y)) x c s m :=
  hf.clm (Axes.coord j)

theorem of_coord [Fintype κ] [Axes F κ]
    (hf : ∀ j : κ, P.Drift k (fun y => Axes.coord j (f y)) x c s m) :
    P.Drift k f x c s m := by
  have h : P.Drift k (fun y => Axes.repr F (f y)) x c s m := pi hf
  simpa using h.clm (Axes.repr F).symm.toContinuousLinearMap

theorem of_fin (hf : ∀ n : ℕ, n ≤ k → P.Drift n f x c s m) :
    P.Drift k f x c s m :=
  ⟨fun n hn => (hf n hn).uc.ev_nat, fun w hn hw hm => (hf _ hw).bound w hn le_rfl hm⟩

theorem pd_mask (hf : P.Drift k f x c s m) (i : ι) (hl : l + 1 ≤ k)
    (hm : ∀ w, w ∈ m' → w ++ [i] ∈ m) :
    P.Sym l (pd i f) x c (s * c i) m' := by
  refine ⟨hf.uc.pd i hl, fun w hw hw' => ?_⟩
  have hlen : ((w ++ [i]).length : ℕ∞) ≤ k := by
    rw [List.length_append, List.length_singleton]
    enat_omega
  simpa [pds_snoc, mul_assoc, mul_comm, mul_left_comm] using
    hf.bound _ (by simp) hlen (hm _ hw')

theorem pd (hf : P.Drift k f x c s) (i : ι) (hl : l + 1 ≤ k) :
    P.Sym l (pd i f) x c (s * c i) :=
  hf.pd_mask i hl fun _ _ => trivial

theorem of_linear (L : ℋ (E →L[ℝ] F))
    (h : ∀ i, P.Dom (L (axis E i)) (s * c i)) :
    P.Drift k (fun y => L y) x c s m := by
  refine ⟨UCAt.of_ev (Ev.all L.contDiff.contDiffAt), fun w hn _ _ => ?_⟩
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w i _ =>
    have hp [Cur] : StableAttractors.pd i (fun y => L y) = fun _ => L (axis E i) :=
      funext fun _ => pd_of i L.hasFDerivAt
    simp_rw [pds_snoc, hp]
    by_cases he : w = []
    · subst w; simpa using h i
    · exact Dom.zero.congr (Ev.all (pds_const_of_ne_nil w he _).symm)

theorem coord_self (j : ι) (h : P.Dom (1 : ℋ ℝ) (s * c j)) :
    P.Drift k (fun y => Axes.coord j y) x c s m := by
  classical
  refine of_linear _ fun i => ?_
  by_cases e : j = i
  · subst i; simpa
  · simpa [e] using Dom.zero

end Drift

namespace Sym

theorem lower (hf : P.Sym k f x c s m) (h : l ≤ k) : P.Sym l f x c s m :=
  (hf.drift.lower h).sym hf.val

theorem mask (hf : P.Sym k f x c s m) (h : m' ≤ m) : P.Sym k f x c s m' :=
  (hf.drift.mask h).sym hf.val

theorem mono (hf : P.Sym k f x c s m) (h : P.Dom s t) : P.Sym k f x c t m :=
  (hf.drift.mono h).sym (hf.val.trans h)

theorem cost (hf : P.Sym k f x c s m) (h : ∀ i, P.Dom (c i) (c' i)) :
    P.Sym k f x c' s m :=
  (hf.drift.cost h).sym hf.val

theorem of_ordinary (hf : ordinary.Sym k f x c s m) : P.Sym k f x c s m :=
  hf.drift.of_ordinary.sym hf.val.of_ordinary

theorem congr (hf : P.Sym k f x c s m) (he : Ev (g =ᶠ[𝓝 x] f)) :
    P.Sym k g x c s m :=
  (hf.drift.congr he).sym (hf.val.congr (he.mono fun h => h.self_of_nhds.symm))

theorem add (hf : P.Sym k f x c s m) (hg : P.Sym k g x c s m) :
    P.Sym k (fun y => f y + g y) x c s m :=
  (hf.drift.add hg.drift).sym (hf.val.add hg.val)

theorem neg (hf : P.Sym k f x c s m) : P.Sym k (fun y => -f y) x c s m :=
  hf.drift.neg.sym hf.val.neg

theorem sub (hf : P.Sym k f x c s m) (hg : P.Sym k g x c s m) :
    P.Sym k (fun y => f y - g y) x c s m :=
  (hf.drift.sub hg.drift).sym (hf.val.sub hg.val)

theorem sum (z : Finset κ) {f : ℋ (κ → E → F)}
    (hf : ∀ j ∈ z, P.Sym k (f j) x c s m) :
    P.Sym k (fun y => ∑ j ∈ z, f j y) x c s m :=
  (Drift.sum z fun j hj => (hf j hj).drift).sym (Dom.sum z fun j hj => (hf j hj).val)

theorem prodMk {g : ℋ (E → G)} (hf : P.Sym k f x c s m) (hg : P.Sym k g x c s m) :
    P.Sym k (fun y => (f y, g y)) x c s m :=
  (hf.drift.prodMk hg.drift).sym (hf.val.prodMk hg.val)

theorem pi [Fintype κ] {f : ℋ (E → κ → F)}
    (hf : ∀ j, P.Sym k (fun y => f y j) x c s m) :
    P.Sym k f x c s m :=
  (Drift.pi fun j => (hf j).drift).sym (Dom.pi fun j => (hf j).val)

theorem map {L : ℋ (F →L[ℝ] G)} (hf : P.Sym k f x c s m) (hL : P.Dom L t) :
    P.Sym k (fun y => L (f y)) x c (t * s) m :=
  (hf.drift.map hL).sym (hL.eval hf.val)

theorem clm (hf : P.Sym k f x c s m) (L : F →L[ℝ] G) :
    P.Sym k (fun y => L (f y)) x c s m :=
  (hf.drift.clm L).sym (hf.val.clm L)

theorem fst {f : ℋ (E → F × G)} (hf : P.Sym k f x c s m) :
    P.Sym k (fun y => (f y).1) x c s m :=
  hf.clm (.fst ℝ F G)

theorem snd {f : ℋ (E → F × G)} (hf : P.Sym k f x c s m) :
    P.Sym k (fun y => (f y).2) x c s m :=
  hf.clm (.snd ℝ F G)

theorem apply [Fintype κ] {f : ℋ (E → κ → F)}
    (hf : P.Sym k f x c s m) (j : κ) :
    P.Sym k (fun y => f y j) x c s m :=
  hf.clm (.proj j)

theorem coord [Axes F κ] (hf : P.Sym k f x c s m) (j : κ) :
    P.Sym k (fun y => Axes.coord j (f y)) x c s m :=
  hf.clm (Axes.coord j)

theorem of_coord [Fintype κ] [Axes F κ]
    (hf : ∀ j : κ, P.Sym k (fun y => Axes.coord j (f y)) x c s m) :
    P.Sym k f x c s m :=
  (Drift.of_coord fun j => (hf j).drift).sym (Dom.of_coord fun j => (hf j).val)

theorem of_fin (hf : ∀ n : ℕ, n ≤ k → P.Sym n f x c s m) :
    P.Sym k f x c s m :=
  (Drift.of_fin fun n hn => (hf n hn).drift).sym ((hf 0 (by simp)).val)

theorem pd_mask (hf : P.Sym k f x c s m) (i : ι) (hl : l + 1 ≤ k)
    (hm : ∀ w, w ∈ m' → w ++ [i] ∈ m) :
    P.Sym l (pd i f) x c (s * c i) m' :=
  hf.drift.pd_mask i hl hm

theorem pd (hf : P.Sym k f x c s) (i : ι) (hl : l + 1 ≤ k) :
    P.Sym l (pd i f) x c (s * c i) :=
  hf.drift.pd i hl

theorem const {a : ℋ F} (ha : P.Dom a s) : P.Sym k (fun _ => a) x c s m :=
  (Drift.const a).sym ha

theorem fixed (a : F) : P.Sym k (fun _ => a) x c 1 m :=
  const (Dom.const a)

theorem zero : P.Sym k (fun _ => (0 : F)) x c s m :=
  const Dom.zero

theorem bilinear {g : ℋ (E → G)} (hf : P.Sym k f x c s m) (hg : P.Sym k g x c t m)
    (B : F →L[ℝ] G →L[ℝ] H) : P.Sym k (fun y => B (f y) (g y)) x c (s * t) m := by
  refine ⟨hf.uc.bilinear hg.uc B, fun w hw hm => ?_⟩
  refine Dom.congr ?_ (((hf.uc _ hw).and (hg.uc _ hw)).mono fun h =>
    (pds_bilinear B w h.1 h.2).symm)
  refine Dom.list_sum _ fun p hp => ?_
  have e := splits_perm hp
  have hlen : (p.1.length : ℕ∞) + p.2.length ≤ k := by
    rw [← Nat.cast_add, ← List.length_append, e.length_eq]; exact hw
  have hm' := m.perm e.symm hm
  have h₁ := hf.bound _ (by enat_omega) (m.sub (List.sublist_append_left _ _) hm')
  have h₂ := hg.bound _ (by enat_omega) (m.sub (List.sublist_append_right _ _) hm')
  refine (h₁.bilinear h₂ B).congr_right (Ev.all ?_)
  intro
  rw [← (e.map c).prod_eq, List.map_append, List.prod_append]
  exact mul_mul_mul_comm ..

theorem eval {f : ℋ (E → F →L[ℝ] G)} (hf : P.Sym k f x c s m) (hg : P.Sym k g x c t m) :
    P.Sym k (fun y => f y (g y)) x c (s * t) m :=
  hf.bilinear hg (.id ..)

section
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f : ℋ (E → A)}

theorem smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (hf : P.Sym k f x c s m) (hg : P.Sym k g x c t m) :
    P.Sym k (fun y => f y • g y) x c (s * t) m :=
  hf.bilinear hg (.lsmul ℝ A)

theorem mul {g : ℋ (E → A)} (hf : P.Sym k f x c s m) (hg : P.Sym k g x c t m) :
    P.Sym k (fun y => f y * g y) x c (s * t) m :=
  hf.bilinear hg (.mul ℝ A)

theorem pow (hf : P.Sym k f x c s m) (n : ℕ) :
    P.Sym k (fun y => f y ^ n) x c (s ^ n) m := by
  induction n with
  | zero => simpa using fixed 1
  | succ n ih => simp_rw [pow_succ]; exact ih.mul hf

end

theorem prod {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A]
    (z : Finset κ) {f : ℋ (κ → E → A)} {s : ℋ (κ → ℝ)}
    (hf : ∀ j ∈ z, P.Sym k (f j) x c (s j) m) :
    P.Sym k (fun y => ∏ j ∈ z, f j y) x c (∏ j ∈ z, s j) m := by
  classical
  induction z using Finset.induction_on with
  | empty => simpa using fixed 1
  | insert j z hj ih =>
    simp_rw [Finset.prod_insert hj]
    exact (hf j (by simp)).mul (ih fun i hi => hf i (by simp [hi]))

theorem pds_mask (hf : P.Sym k f x c s m) (w : List ι) (hl : l + w.length ≤ k)
    (hm : ∀ u, u ∈ m' → u ++ w ∈ m) :
    P.Sym l (pds w f) x c (s * (w.map c).prod) m' := by
  refine ⟨hf.uc.pds w hl, fun u hu hu' => ?_⟩
  have hlen : ((u ++ w).length : ℕ∞) ≤ k := by rw [List.length_append]; enat_omega
  simpa [pds_append, mul_assoc, mul_comm, mul_left_comm] using hf.bound _ hlen (hm _ hu')

theorem pds (hf : P.Sym k f x c s) (w : List ι) (hl : l + w.length ≤ k) :
    P.Sym l (pds w f) x c (s * (w.map c).prod) :=
  hf.pds_mask w hl fun _ _ => trivial

end Sym
end Gauge

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
