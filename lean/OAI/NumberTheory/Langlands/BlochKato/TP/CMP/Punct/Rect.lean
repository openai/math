module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Screen
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Gauge.BooleanReal
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Prism.Envelope

/-!
# From rectangular cells to joint support

Input finite or right-infinite intervals, with chosen submodules, split
at interior points on rays. Finite right cells carry finite weight;
a shrinking width open at the top gives zero intersection there.
These hypotheses realize a Laurent module screen. The proof constructs
coordinate projections then uses the Boolean envelope.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open scoped ENNReal
open Function

/-- System of rectangular cells. -/
public structure Rect (E : Point) (X : Type) [AddCommGroup X] [Module E.R X]
    (ι : Type) [DecidableEq ι] where
  cell (s : ι → ℝ) (t : ι → WithTop ℝ) : Submodule E.R X
  zero (s t) (i) : t i ≤ (s i : WithTop ℝ) → cell s t = ⊥
  mono {s t s' t'} : s' ≤ s → t ≤ t' → cell s t ≤ cell s' t'
  split (s t) (i) (b : ℝ) : t i = ⊤ → s i < b →
    cell s (update t i b) ⊔ cell (update s i b) t = cell s t ∧
    Disjoint (cell s (update t i b)) (cell (update s i b) t)
  cover (x : X) : ∃ s, x ∈ cell s ⊤
  solid (s t) : Solid (cell s t)
  finite (s t) : (∀ i, t i ≠ ⊤) → wt (cell s t) < ⊤
  thin (s t i) (b : ℝ) (x : X) : (∀ j, t j ≠ ⊤) → t i ≤ (b : WithTop ℝ) →
    (∀ a < b, x ∈ cell (update s i a) t) → x = 0
  tail (s i) (x : X) : (∀ a, x ∈ cell (update s i a) ⊤) → x = 0

namespace Rect

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  {ι : Type} [DecidableEq ι]
  (D : Rect E X ι)

include D in
public theorem loc : Loc E X := by
  -- Use directedness of all-ray cells.
  exact Loc.of_cover _ (fun s => D.solid s ⊤)
    (fun s s' => ⟨s ⊓ s', D.mono inf_le_left le_rfl, D.mono inf_le_right le_rfl⟩) D.cover

def low (i : ι) (b : ℝ) := ⨆ s, D.cell s (update ⊤ i b)
def high (i : ι) (b : ℝ) := ⨆ s, D.cell (update s i b) ⊤

variable {s : ι → ℝ} {t : ι → WithTop ℝ} {x : X} {i : ι} {b : ℝ}

theorem le_low (h : t i ≤ (b : WithTop ℝ)) : D.cell s t ≤ D.low i b :=
  le_iSup_of_le s (D.mono le_rfl (le_update_iff.mpr ⟨h, fun _ _ => le_top⟩))

theorem le_high (h : b ≤ s i) : D.cell s t ≤ D.high i b :=
  le_iSup_of_le s (D.mono (update_le_iff.mpr ⟨h, fun _ _ => le_rfl⟩) le_top)

theorem low_mono (i : ι) : Monotone (D.low i) :=
  fun _ _ h => iSup_le fun _ => D.le_low (by simpa)

theorem high_anti (i : ι) : Antitone (D.high i) :=
  fun _ _ h => iSup_le fun _ => D.le_high (by simpa)

theorem upd {s s' : ι → ℝ} (h : s ≤ s') (i b) : update s i b ≤ update s' i b :=
  update_le_update_iff.mpr ⟨le_rfl, fun j _ => h j⟩

theorem compl (i : ι) (b : ℝ) : IsCompl (D.low i b) (D.high i b) := by
  constructor
  · refine Submodule.disjoint_def.mpr fun x hx hx' => ?_
    obtain ⟨s, hs⟩ := (Submodule.mem_iSup_of_directed (fun s => D.cell s (update ⊤ i b))
      (fun s t => ⟨s ⊓ t, D.mono inf_le_left le_rfl, D.mono inf_le_right le_rfl⟩)).mp hx
    obtain ⟨t, ht⟩ := (Submodule.mem_iSup_of_directed (fun s => D.cell (update s i b) ⊤)
      (fun s t => ⟨s ⊓ t, D.mono (upd inf_le_left i b) le_rfl,
                  D.mono (upd inf_le_right i b) le_rfl⟩)).mp hx'
    rcases lt_or_ge (s i) b with h|h
    · have dsp := (D.split (s ⊓ t) ⊤ i b rfl (by simp [h])).2
      exact Submodule.disjoint_def.mp dsp x (D.mono inf_le_left le_rfl hs)
        (D.mono (upd inf_le_right i b) le_rfl ht)
    · rw [D.zero _ _ i (by simpa)] at hs
      exact hs
  · refine codisjoint_iff.mpr (top_unique (fun x _ => ?_))
    obtain ⟨s, hs⟩ := D.cover x
    rcases lt_or_ge (s i) b with h|h
    · rw [← (D.split s ⊤ i b rfl h).1] at hs
      exact sup_le_sup (D.le_low (by simp)) (D.le_high (by simp)) hs
    · exact Submodule.mem_sup_right (D.le_high h hs)

def proj (i : ι) (b : ℝ) := Submodule.projection _ _ (D.compl i b)

theorem fix (hx : x ∈ D.low i b) : D.proj i b x = x :=
  Submodule.projection_apply_of_mem_left _ hx

theorem kill : D.proj i b x = 0 ↔ x ∈ D.high i b :=
  Submodule.projection_apply_eq_zero_iff _

theorem step (ht : t i = ⊤) (b : ℝ) (hx : x ∈ D.cell s t) :
    D.proj i b x ∈ D.cell s (update t i b) ∧
    x - D.proj i b x ∈ D.cell (update s i b) t := by
  rcases lt_or_ge (s i) b with h|h
  · rw [← (D.split s t i b ht h).1] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, D.fix (D.le_low (by simp) hy), D.kill.mpr (D.le_high (by simp) hz), add_zero,
      add_sub_cancel_left]
    exact ⟨hy,hz⟩
  · rw [D.kill.mpr (D.le_high h hx), sub_zero]
    exact ⟨Submodule.zero_mem _,
      D.mono (update_le_iff.mpr ⟨h, fun _ _ => le_rfl⟩) le_rfl hx⟩

theorem stable (i b) (hx : x ∈ D.cell s t) : D.proj i b x ∈ D.cell s t := by
  rcases le_total (t i) (b : WithTop ℝ) with h|h
  · rw [D.fix (D.le_low h hx)]
    exact hx
  · have he : x ∈ D.cell s (update t i ⊤) :=
      D.mono le_rfl (le_update_iff.mpr ⟨le_top, fun _ _ => le_rfl⟩) hx
    have hc := (D.step (update_self ..) b he).1
    rw [update_idem] at hc
    exact D.mono le_rfl (update_le_iff.mpr ⟨h, fun _ _ => le_rfl⟩) hc

theorem idem (i b) : IsIdempotentElem (D.proj i b) :=
  Submodule.isIdempotentElem_projection _

@[simp] theorem range (i b) : (D.proj i b).range = D.low i b :=
  Submodule.range_projection _

@[simp] theorem ker (i b) : (D.proj i b).ker = D.high i b :=
  Submodule.ker_projection _

theorem comm (i b j c) : Commute (D.proj i b) (D.proj j c) := by
  rw [LinearMap.IsIdempotentElem.commute_iff (D.idem i b), D.ker, D.range,
    Module.End.mem_invtSubmodule, Module.End.mem_invtSubmodule]
  exact ⟨iSup_le fun s _ h => D.le_low (by simp) (D.stable j c h),
    iSup_le fun s _ h => D.le_high (by simp) (D.stable j c h)⟩

theorem tail_high (i : ι) (hx : ∀ a, x ∈ D.high i a) : x = 0 := by
  obtain ⟨s, hs⟩ := D.cover x
  exact D.tail s i x (fun a => by simpa [D.kill.mpr (hx a)] using (D.step (i := i) rfl a hs).2)

variable [Finite ι]

theorem mem_cell : x ∈ D.cell s t ↔
    ∀ i, x ∈ D.high i (s i) ∧ ∀ b : ℝ, t i = b → x ∈ D.low i b := by
  refine ⟨fun h i => ⟨D.le_high le_rfl h, fun b hb => D.le_low hb.le h⟩, fun h => ?_⟩
  have H (r : Finset ι) :
      ∃ s' t', x ∈ D.cell s' t' ∧ (∀ i ∈ r, s' i = s i ∧ t' i = t i) ∧
        (∀ i ∉ r, t' i = ⊤) := by
    induction r using Finset.induction_on with
    | empty =>
      obtain ⟨s₀, hx⟩ := D.cover x
      exact ⟨s₀, ⊤, hx, by simp, fun _ _ => rfl⟩
    | @insert i r hi ih =>
      obtain ⟨s', t', hx, he, ht⟩ := ih
      refine ⟨update s' i (s i), update t' i (t i), ?_, ?_, ?_⟩
      · have hx' := (D.step (ht i hi) (s i) hx).2
        rw [D.kill.mpr (h i).1, sub_zero] at hx'
        cases e : t i with
        | top =>
          rw [← ht i hi, update_eq_self]
          exact hx'
        | coe b =>
          have := (D.step (ht i hi) b hx').1
          rwa [D.fix ((h i).2 b e)] at this
      · rw [Finset.forall_mem_insert]
        refine ⟨by simp, fun j hj => ?_⟩
        have ne : j ≠ i := fun e => hi (e ▸ hj)
        simpa [ne] using he j hj
      · intro j hj
        simp only [Finset.mem_insert, not_or] at hj
        rw [update_of_ne hj.1, ht j hj.2]
  let := Fintype.ofFinite ι
  obtain ⟨s', t', hx, he, -⟩ := H Finset.univ
  rwa [← funext (fun i => (he i (Finset.mem_univ i)).1),
    ← funext (fun i => (he i (Finset.mem_univ i)).2)]

omit [Finite ι] in
def base : Set (Module.End E.R X) := {f | ∃ i b, f = D.proj i b}

omit [Finite ι] in
def center := Subring.centralizer D.base

omit [Finite ι] in
theorem central (i b) : D.proj i b ∈ D.center := by
  rintro _ ⟨j,c,rfl⟩
  exact D.comm j c i b

omit [Finite ι] in
theorem mul_le_range (f g : Module.End E.R X) :
    (f * g).range ≤ f.range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨g x,rfl⟩

theorem quadrant (s : ι → ℝ) :
    ∃ f ∈ D.center, f.range = D.cell s ⊤ ∧ ∀ x ∈ D.cell s ⊤, f x = x := by
  have h (r : Finset ι) : ∃ f ∈ D.center, (∀ i ∈ r, f.range ≤ D.high i (s i)) ∧
      ∀ x ∈ D.cell s ⊤, f x = x := by
    induction r using Finset.induction_on with
    | empty => exact ⟨1, D.center.one_mem, by simp, fun _ _ => rfl⟩
    | @insert i r hi ih =>
      obtain ⟨f,hf,hr,hx⟩ := ih
      refine ⟨(1 - D.proj i (s i)) * f,
        D.center.mul_mem (D.center.sub_mem D.center.one_mem (D.central _ _)) hf, ?_, ?_⟩
      · rw [Finset.forall_mem_insert]
        constructor
        · apply (mul_le_range ..).trans
          rw [← LinearMap.IsIdempotentElem.ker_eq_range_one_sub (D.idem ..), D.ker]
        · have hc : Commute (D.proj i (s i)) f := hf _ ⟨_,_,rfl⟩
          rw [((Commute.one_left f).sub_left hc).eq]
          exact fun j hj => (mul_le_range ..).trans (hr j hj)
      · intro x hm
        rw [Module.End.mul_apply, hx x hm, LinearMap.sub_apply, D.kill.mpr (D.le_high le_rfl hm)]
        simp
  let := Fintype.ofFinite ι
  obtain ⟨f,hf,hr,hx⟩ := h Finset.univ
  exact ⟨_, hf, le_antisymm (fun _ hm => D.mem_cell.mpr fun i =>
    ⟨hr i (Finset.mem_univ i) hm, fun b hb => (WithTop.coe_ne_top hb.symm).elim⟩)
    (fun x hm => ⟨x,hx x hm⟩), hx⟩

theorem detector (hx : x ≠ 0) :
    ∃ f ∈ D.center, f x ≠ 0 ∧ ∃ s u : ι → ℝ, f.range ≤ D.cell s (fun i => u i) := by
  obtain ⟨s,hs⟩ := D.cover x
  have h (r : Finset ι) : ∃ f ∈ D.center, f x ≠ 0 ∧ f.range ≤ D.cell s ⊤ ∧
      ∀ i ∈ r, ∃ b, f.range ≤ D.low i b := by
    induction r using Finset.induction_on with
    | empty =>
      obtain ⟨f,hf,hr,h⟩ := D.quadrant s
      exact ⟨f,hf,by rw [h x hs]; exact hx,hr.le,by simp⟩
    | @insert i r hi ih =>
      obtain ⟨f,hf,hn,hs,h⟩ := ih
      obtain ⟨b,hb⟩ : ∃ b, D.proj i b (f x) ≠ 0 :=
        not_forall.mp fun h => hn (D.tail_high i fun a => D.kill.mp (h a))
      have hle : (D.proj i b * f).range ≤ f.range := by
        rw [hf _ ⟨i,b,rfl⟩]
        exact mul_le_range ..
      refine ⟨_, D.center.mul_mem (D.central i b) hf, hb, hle.trans hs, ?_⟩
      rw [Finset.forall_mem_insert]
      exact ⟨⟨b,(mul_le_range ..).trans (D.range ..).le⟩,
        fun j hj => (h j hj).imp (fun _ => hle.trans)⟩
  let := Fintype.ofFinite ι
  obtain ⟨f,hf,hn,hs,h⟩ := h Finset.univ
  choose u hu using fun i => h i (Finset.mem_univ _)
  refine ⟨f,hf,hn,s,u,fun y hy => D.mem_cell.mpr fun i =>
    ⟨D.le_high le_rfl (hs hy), fun b hb => ?_⟩⟩
  exact (WithTop.coe_eq_coe.mp hb) ▸ hu i hy

def prism : Prism E X where
  base := D.base
  comm := by rintro _ ⟨_,_,rfl⟩; exact D.central _ _
  cover x := by
    obtain ⟨s,hs⟩ := D.cover x
    obtain ⟨f,hf,hr,h⟩ := D.quadrant s
    exact ⟨f,hf,hr ▸ D.solid s ⊤, x,h x hs⟩
  detect x h := by
    by_contra hx
    obtain ⟨f,hf,hn,s,t,hr⟩ := D.detector hx
    exact hn (h f hf ((wt_mono hr).trans_lt (D.finite _ _ (fun _ => WithTop.coe_ne_top))))

open Prism.B

def cut (i : ι) (a : ℝ) : D.prism.B :=
  Prism.ofBase (D := D.prism) ⟨i,a,rfl⟩ (D.idem i a)

@[simp] theorem range_cut (i a) : (D.cut i a).op.range = D.low i a := D.range i a

@[simp] theorem range_compl_cut (i a) : (D.cut i a)ᶜ.op.range = D.high i a := by
  rw [← ker_eq_range_compl]; exact D.ker i a

theorem cut_mono (i : ι) : Monotone (D.cut i) := by
  intro a b h; rw [← range_le, range_cut, range_cut]
  exact D.low_mono i h

/-- Any nonzero Boolean value holds somewhere on a bounded cell. -/
theorem bound (d : D.prism.B) (hd : d ≠ ⊥) :
    ∃ x ∈ d.op.range, x ≠ 0 ∧ ∃ s u : ι → ℝ, x ∈ D.cell s (fun i => u i) := by
  obtain ⟨x, hx⟩ : ∃ x, d.op x ≠ 0 := by
    by_contra! hf
    apply hd
    exact Subtype.ext (Subtype.ext (LinearMap.ext hf))
  obtain ⟨f,hf,hn,s,t,hr⟩ := D.detector hx
  exact ⟨_, ⟨f x, DFunLike.congr_fun (d.commute hf).eq x⟩, hn, s, t, hr ⟨_,rfl⟩⟩

section
variable [Loc E X]

def gauge : Gauge ι D.prism.B where
  cut := D.cut
  mono := D.cut_mono
  bounded d hd := by
    obtain ⟨x,hx,hn,s,u,h⟩ := D.bound d hd
    rw [D.mem_cell] at h
    let c : D.prism.B := hull (Submodule.span E.R {x})
    have ch (a) : c ≤ a ↔ x ∈ a.op.range := (hull_gc ..).trans (Submodule.span_singleton_le_iff_mem ..)
    refine ⟨c, (ch d).mpr hx, ?_, fun i =>
      ⟨⟨u i, by rw [ch, range_cut]; exact (h i).2 _ rfl⟩,
       s i, by rw [ch, range_compl_cut]; exact (h i).1⟩⟩
    exact fun e => hn (by simpa using (ch ⊥).mp e.le)
  continuous i b := by
    refine le_antisymm (iSup₂_le fun a ha => D.cut_mono i ha.le) ?_
    let c := ⨆ a < b, D.cut i a
    suffices D.cut i b ⊓ cᶜ = ⊥ by
      simpa [c] using le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr this)
    by_contra hn
    obtain ⟨x,hx,n,s,u,h⟩ := D.bound _ hn
    rw [range_inf, range_cut] at hx
    rw [D.mem_cell] at h
    let t := update (fun j => (u j : WithTop ℝ)) i (b : WithTop ℝ)
    refine n (D.thin s t i b x (fun j => ?_) (by simp [t]) (fun a ha => D.mem_cell.mpr ?_))
    · by_cases e : j = i <;> simp [e,t]
    · intro j
      rcases eq_or_ne j i with rfl|hne
      · have hh : cᶜ.op.range ≤ (D.cut j a)ᶜ.op.range :=
          range_le.mpr (compl_le_compl (le_iSup₂ (f := fun a (_ : a < b) => D.cut j a) a ha))
        rw [range_compl_cut] at hh
        simpa [t] using And.intro (hh hx.2) hx.1
      · simpa [t,hne] using h j

def raw : Screen E X (ι → ℝ) where
  cut s := (D.gauge.value s).op
  bottom := by simp
  top := by simp
  inter _ _ := by rw [Gauge.value_inter, op_inf]
  open_compl h := by rw [D.gauge.value_compl_open h, op_compl]
  closed s h := by rw [D.gauge.value_iInter s h, range_iInf]

theorem part_lt (i : ι) (b : ℝ) :
    D.raw.part {p | p i < b} = D.low i b := by
  rw [Screen.part_eq_range]
  change (D.gauge.value _).op.range = _
  rw [Gauge.value_cut]; exact D.range_cut i b

theorem part_ge (i : ι) (b : ℝ) :
    D.raw.part {p | b ≤ p i} = D.high i b := by
  rw [Screen.part_eq_range, show {p : ι → ℝ | b ≤ p i} = {p | p i < b}ᶜ by ext; simp]
  change (D.gauge.value _).op.range = _
  rw [Gauge.value_compl_open _ (isOpen_lt (continuous_apply _) continuous_const), Gauge.value_cut]
  exact D.range_compl_cut i b

end

/-- Every rectangular assignment is realized by a screen. -/
public theorem screen : ∃ S : Screen E X (ι → ℝ), ∀ s t,
    D.cell s t = S.part {p | ∀ i, s i ≤ p i ∧ (p i : WithTop ℝ) < t i} := by
  have := D.loc
  refine ⟨D.raw, fun s t => Submodule.ext fun x => ?_⟩
  rw [D.mem_cell, Screen.mem_part, Screen.on_all]
  refine forall_congr' fun i => ?_
  rw [Set.ofPred_and, Screen.on_inter, ← Screen.mem_part, D.part_ge]
  refine and_congr Iff.rfl ?_
  cases t i <;> simp [← Screen.mem_part, D.part_lt]

end Rect
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
