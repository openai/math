module

public import OAI.NumberTheory.BSD.C10.Outer.ExtInd
public import OAI.NumberTheory.BSD.C10.Stage.Quadrature
public import OAI.NumberTheory.BSD.C10.Scan.Lift
public import OAI.NumberTheory.BSD.C10.Shadow.Defs
public import OAI.NumberTheory.BSD.C04.RLim.Lower
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Iterated limit helpers for scan estimates

Convergence on the outer (and joint) ultrafilter via slice estimates
yielding quadrature sums, with varying compact probe parameters.
Also lifting via through-slice lifts, and changing representatives
for pressure and shadow tests.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory

namespace OAI.NumberTheory.BSD.C10.Scan

section Lower

variable {ι : Type*} {f : ι → ℝ} {x : ℝ} {l : Filter ι}

theorem lower_min_iff :
    Tendsto (fun i => min (f i) x) l (𝓝 x) ↔ RLim.Lower l f x := by
  rw [tendsto_order]
  constructor
  · exact fun h b hb => (h.1 b hb).mono fun _ hi => (lt_min_iff.mp hi).1
  · exact fun h => ⟨fun b hb => (h b hb).mono fun _ hi => lt_min hi hb,
      fun b hb => .of_forall fun _ => (min_le_right ..).trans_lt hb⟩

theorem lower_mul {g : ι → ℝ} {y : ℝ}
    (hf : RLim.Lower l f x)
    (hg : Tendsto g l (𝓝 y))
    (hg0 : ∀ i, 0 ≤ g i) :
    RLim.Lower l (fun i => f i * g i) (x * y) :=
  (RLim.Lower.of_tendsto ((lower_min_iff.mpr hf).mul hg)).mono
    (.of_forall fun _ => mul_le_mul_of_nonneg_right (min_le_left ..) (hg0 _)) le_rfl

theorem lower_sum {β : Type*} [Fintype β] {F : ι → β → ℝ} {X : β → ℝ}
    (h : ∀ b, RLim.Lower l (fun i => F i b) (X b)) :
    RLim.Lower l (fun i => ∑ b, F i b) (∑ b, X b) :=
  (RLim.Lower.of_tendsto (tendsto_finsetSum Finset.univ fun b _ =>
      lower_min_iff.mpr (h b))).mono
    (.of_forall fun _ => Finset.sum_le_sum fun _ _ => min_le_left ..) le_rfl

theorem lower_plusJ_of_selections {u : Ultrafilter ι} {g : (Σ _ : ι, ℕ) → ℝ}
    (h : ∀ j : ι → ℕ, RLim.Lower u (fun i => g ⟨i, j i⟩) x) :
    RLim.Lower (plusJ u) g x :=
  fun b hb => eventually_plusJ_of_selections fun j => h j b hb

end Lower

abbrev JInd := Σ _ : Ind, ℕ
abbrev ju := plusJ indFilter
abbrev Joint (α : Type) := Σ _ : ExtInd α, ℕ

/-- Selections and quadrature levels. -/
abbrev Pair (α : Type) := α × ℕ

variable {α : Type}

/-- Extend a spread,wave index by the selection and quadrature pair. -/
def atI (p : Pair α) (i : Ind) : ExtInd α := (p.1,p.2,i)

def atJ (p : Pair α) (i : JInd) : Joint α := ⟨atI p i.1,i.2⟩

variable [Preorder α] [(atTop : Filter α).NeBot]

def pu (α : Type) [Preorder α] [(atTop : Filter α).NeBot] : Ultrafilter (Pair α) :=
  (ExtInd.sel α).bind fun s => free.map fun n => (s,n)

abbrev joint (α : Type) [Preorder α] [(atTop : Filter α).NeBot] :
    Ultrafilter (Joint α) := plusJ (ExtInd.ultra α)

theorem eventually_pu {P : Pair α → Prop} :
    (∀ᶠ p in pu α, P p) ↔ ∀ᶠ s in ExtInd.sel α, ∀ᶠ n in free, P (s,n) := Iff.rfl

theorem eventually_joint {P : Joint α → Prop} :
    (∀ᶠ p in joint α, P p) ↔ ∀ᶠ p in pu α, ∀ᶠ i in ju, P (atJ p i) := Iff.rfl

theorem eventually_later (s : α) :
    ∀ᶠ p in (pu α).toFilter, s ≤ p.1 :=
  eventually_pu.mpr (((eventually_ge_atTop s).filter_mono
    (ExtInd.sel_le α)).mono fun _ hs => .of_forall fun _ => hs)

theorem snd_pu : Tendsto Prod.snd (pu α).toFilter atTop :=
  tendsto_iff_forall_eventually_mem.mpr fun _ h =>
    eventually_pu.mpr (.of_forall fun _ => free_le h)

variable {T : Type*} [TopologicalSpace T] {x : Pair α → T} {a : T}

/-- Descend convergence to through-slice limits. -/
theorem slice_limits [RegularSpace T] {g : ExtInd α → T}
    (hg : Tendsto g (ExtInd.ultra α) (𝓝 a))
    (hx : ∀ p, Tendsto (fun i => g (atI p i)) indFilter (𝓝 (x p))) :
    Tendsto x (pu α) (𝓝 a) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro V hV
  obtain ⟨S,hS,hs,hSV⟩ := exists_mem_nhds_isClosed_subset hV
  have h : ∀ᶠ p in pu α, ∀ᶠ i in indFilter, g (atI p i) ∈ S := hg.eventually_mem hS
  exact h.mono fun p hp => hSV (hs.mem_of_tendsto (hx p) hp)

theorem probe_pu {G : PhaseGroup} (c : Pick G (ExtInd α)) :
    Tendsto (fun p => (c.comp (atI p)).probe indFilter)
      (pu α) (𝓝 (c.probe (ExtInd.ultra α))) :=
  slice_limits (c.tendsto _) fun _ => (c.comp _).tendsto _

theorem via_slice {f : Joint α → T}
    (hx : Tendsto x (pu α) (𝓝 a))
    (hf : ∀ᶠ p in pu α, Tendsto (fun i => f (atJ p i)) ju (𝓝 (x p))) :
    Tendsto f (joint α) (𝓝 a) := by
  rw [tendsto_nhds]
  intro s hs ha
  change ∀ᶠ i in joint α, f i ∈ s
  rw [eventually_joint]
  filter_upwards [hf, hx.eventually_mem (hs.mem_nhds ha)] with p h h'
  exact h.eventually_mem (hs.mem_nhds h')

variable {Ω : Sample} {q : ℕ → Sample.Quad Ω}
  {F : T → Ω → ℝ} {f : Joint α → ℝ}

theorem via_quad (hq : Sample.QuadLimit q)
    (hx : Tendsto x (pu α) (𝓝 a))
    (hF : Continuous (fun z : T × Ω => F z.1 z.2))
    (hf : ∀ᶠ p in pu α, Tendsto (fun i => f (atJ p i)) ju
      (𝓝 ((q p.2).mean (F (x p))))) :
    Tendsto f (joint α) (𝓝 (Ω.mean (F a))) :=
  via_slice ((hq.vary (f := F) fun _ => hF.continuousAt).comp
    (snd_pu.prodMk hx)) hf

theorem lower_via_quad (hq : Sample.QuadLimit q)
    (hx : Tendsto x (pu α) (𝓝 a))
    (hF : LowerSemicontinuous (fun z : T × Ω => F z.1 z.2))
    (hi : Integrable (F a) Ω.law)
    (hf : ∀ᶠ p in pu α, RLim.Lower ju (fun i => f (atJ p i))
      ((q p.2).mean (F (x p)))) :
    RLim.Lower (joint α) f (Ω.mean (F a)) := by
  intro c hc
  rw [eventually_joint]
  have h := hq.lower (fun _ => hF _) hi hc
  filter_upwards [hf, (snd_pu.prodMk hx).eventually h] with p hp hc
  exact hp c hc

end OAI.NumberTheory.BSD.C10.Scan

namespace OAI.NumberTheory.BSD.C10.Scan
open HeckeWeil.AR ShaFiniteness Stage

variable {G : PhaseGroup} {D : Deck G}

/-- Recovery on a selection-quadrature slice with given clear representatives. -/
structure SliceLift {X : Ind → D.A.N.Obj}
    (M : ∀ i, ℕ → Mold D (X i)) (f : Facet)
    (R : ∀ i, (X i).Cut) (d : ℝ) where
  cut (i : Ind) (j : ℕ) : (D.A.nG.obj (X i)).Cut
  code (i j) : D.Code (D.A.nb (X i)) (cut i j)
  le (i j) : cut i j ≤ (M i j).cut
  ver : f = .ver → ∀ i j, cut i j = cut i 0
  hor : f = .hor → ∀ i, Tendsto (cut i) free (𝓝 (D.A.nG.cut (R i)))
  close : Tendsto (fun p => dist (cut p.1 p.2) (D.A.nG.cut (R p.1))) ju.toFilter (𝓝 0)
  lower : RLim.Lower ju.toFilter (fun p => (M p.1 p.2).d (cut p.1 p.2)) d

def SliceLift.bot {X : Ind → D.A.N.Obj} (M : ∀ i, ℕ → Mold D (X i)) (f : Facet) :
    SliceLift M f (fun _ => ⊥) 0 where
  cut _ _ := ⊥
  code _ _ := D.code_bot (D.A.nb_neutral _)
  le _ _ := bot_le
  ver _ _ _ := rfl
  hor _ _ := by simp
  close := by simp
  lower := RLim.Lower.of_tendsto (by simp)

variable {α : Type} [Preorder α] [(atTop : Filter α).NeBot]
  {u : ExtInd α → D.A.N.Obj} {S : Stage} [S.Full]
  {U : Transport (fun _ : ExtInd α => D.A.N) S} [U.Exact]
  {y : S.Obj} {l : U.Link u y} {a : y.Cut}
  {M : ∀ i, ℕ → Mold D (u i)} {f : Facet}

variable {T : Type*} [TopologicalSpace T] {x : Pair α → T} {z : T}
  {Ω : Sample} {q : ℕ → Sample.Quad Ω} {F : T → Ω → ℝ}

theorem liftable_via_quad (hu : U.Ultra (ExtInd.ultra α)) (hq : Sample.QuadLimit q)
    (hx : Tendsto x (pu α) (𝓝 z))
    (hF : LowerSemicontinuous (fun z : T × Ω => F z.1 z.2))
    (hi : Integrable (F z) Ω.law)
    {R : ∀ i, (u i).Cut} (hR : l.relCut R a)
    (hs : ∀ᶠ p in pu α, Nonempty (SliceLift
      (fun i => M (atI p i)) f (fun i => R (atI p i)) ((q p.2).mean (F (x p))))) :
    Liftable (ExtInd.ultra α) l M f a (Ω.mean (F z)) := by
  classical
  let H (p : Pair α) := Nonempty (SliceLift
      (fun i => M (atI p i)) f (fun i => R (atI p i)) ((q p.2).mean (F (x p))))
  let r (p : Pair α) := if H p then fun i => R (atI p i) else fun _ => ⊥
  let d (p : Pair α) := if H p then (q p.2).mean (F (x p)) else 0
  have hex (p : Pair α) : Nonempty (SliceLift (fun i => M (atI p i)) f (r p) (d p)) := by
    unfold r d
    split
    · assumption
    · exact ⟨.bot ..⟩
  let L p := (hex p).some
  change ∀ᶠ p in pu α, H p at hs
  have hlow : RLim.Lower (joint α).toFilter
      (fun ij => (M ij.1 ij.2).d ((L (ij.1.1,ij.1.2.1)).cut ij.1.2.2 ij.2)) (Ω.mean (F z)) := by
    apply lower_via_quad hq hx hF hi
    filter_upwards [hs] with p hp
    rw [← show d p = _ from ite_eq_left hp]
    exact (L p).lower
  exact ⟨{
    clear k := r (k.1,k.2.1) k.2.2
    rel := hu.congr hR (by
      change ∀ᶠ p in pu α, ∀ᶠ i in indFilter, R (atI p i) = r p i
      exact hs.mono fun p hp => .of_forall fun i => by simp [r, hp])
    cut k := (L (k.1,k.2.1)).cut k.2.2
    code k := (L (k.1,k.2.1)).code k.2.2
    le k := (L (k.1,k.2.1)).le k.2.2
    ver h k := (L (k.1,k.2.1)).ver h k.2.2
    hor h k := (L (k.1,k.2.1)).hor h k.2.2
    close := via_slice tendsto_const_nhds (.of_forall fun p => (L p).close)
    lower ε hε := (hlow _ (sub_lt_self _ hε)).mono fun _ h => h.le
  }⟩

variable (hu : U.Ultra (ExtInd.ultra α)) {β : Type*}
  (p : Penalty β)
  {b : β → y.Cut} {r r' : ∀ i, β → (u i).Cut}
  (hr : ∀ z, l.relCut (fun i => r i z) (b z))
  (hr' : ∀ z, l.relCut (fun i => r' i z) (b z))

include hu hr hr'
omit [S.Full]

/-- Pressure comparison uniform on all molds; used for changing representatives. -/
theorem eventually_move {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (ExtInd.ultra α).toFilter, ∀ (M : Mold D (u i)) t c,
      M.W t (c + p.push (r i)) - M.W t (c + p.push (r' i)) < ε := by
  have hgap (z) : Tendsto (fun i => gap (r i z) (r' i z)) (ExtInd.ultra α) (𝓝 0) := by
    simpa using hu.tendsto_gap (hr z) (hr' z)
  have hsum := p.tendsto_sum (f := fun i z => gap (r i z) (r' i z)) (g := fun _ => 0)
    (fun z _ => hgap z)
  rw [Penalty.sum_zero] at hsum
  filter_upwards [hsum.eventually (gt_mem_nhds hε)] with i hi M t c
  rw [M.ax.comm, M.ax.comm t c]
  exact (M.ax.move_push_add ..).trans_lt hi

theorem pressure_move {t w : ℝ}
    (h : Tendsto (fun ij => (M ij.1 ij.2).W t (p.push (r ij.1))) (joint α).toFilter (𝓝 w)) :
    Tendsto (fun ij => (M ij.1 ij.2).W t (p.push (r' ij.1))) (joint α).toFilter (𝓝 w) := by
  apply h.congr_dist
  rw [tendsto_order]
  refine ⟨fun a ha => .of_forall fun _ => ha.trans_le dist_nonneg, fun ε hε => ?_⟩
  rw [eventually_plusJ]
  filter_upwards [eventually_move hu p hr hr' hε, eventually_move hu p hr' hr hε] with i hi hi'
  apply Eventually.of_forall
  intro j
  rw [Real.dist_eq, abs_sub_lt_iff]
  simpa only [zero_add] using And.intro (hi (M i j) t 0) (hi' (M i j) t 0)

theorem eventually_sh_move {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (ExtInd.ultra α).toFilter, ∀ (M : Mold D (u i)) t m C,
      sh M.W len t m (p.push (r i)) C - sh M.W len t m (p.push (r' i)) C < ε := by
  have h : 0 < ε/4 := by positivity
  filter_upwards [eventually_move hu p hr hr' h, eventually_move hu p hr' hr h] with i hi hi' M t m C
  unfold sh
  have h1 := hi M t 0
  have h2 := hi M (t - m) 0
  simp only [zero_add] at h1 h2
  linarith only [h1, h2, hi' M t (Penalty.one m C)]

def TwoSh {α : Type} [Preorder α] [(atTop : Filter α).NeBot] {u : ExtInd α → D.A.N.Obj}
    (H V : ∀ i, ℕ → Mold D (u i)) (t m : ℝ) (q : ∀ i, Penalty (u i).Cut) (w : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ ij in (joint α).toFilter, ∀ C,
    w - ε ≤ sh (H ij.1 ij.2).W len t m (q ij.1) C + sh (V ij.1 ij.2).W len t m (q ij.1) C

theorem shadow_move {V : ∀ i, ℕ → Mold D (u i)} {t m w : ℝ}
    (h : TwoSh M V t m (fun i => p.push (r i)) w) :
    TwoSh M V t m (fun i => p.push (r' i)) w := by
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  rw [eventually_plusJ]
  filter_upwards [eventually_plusJ.mp (h _ he), eventually_sh_move hu p hr hr' he] with i hi hi'
  filter_upwards [hi] with j hj C
  change w - ε ≤ sh (M i j).W len t m _ C + sh (V i j).W len t m _ C
  specialize hj C
  linarith only [hj, hi' (M i j) t m C, hi' (V i j) t m C]

end OAI.NumberTheory.BSD.C10.Scan
