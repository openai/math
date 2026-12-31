module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.EulerPaste

/-!
# Euler mosaic completion

Each locus has a solo price and a metric measured exactly by every scalar-energy
radius up to a coefficient (allowed to be zero). Prices for the pasted patches
extend to every combination of points in the metric closure, by the mixed oscillation
law. This is our fixed-stage completion for SW D1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Section EulerLaw Set Filter Topology

structure Locus {D : DivSys} (M : Type) [Lattice M] [Twists M D] where
  d : D
  Pt : Type
  [metric : PseudoMetricSpace Pt]
  [zero : Zero Pt]
  hit : Pt → M → Prop
  solo : ℝ
  coeff : D → ℝ

attribute [instance] Locus.metric Locus.zero

variable {M : Type} [Lattice M] {D : DivSys} [Twists M D]

namespace Locus

structure Law (V : Locus M) (adm : M → Prop) (o : M) (χ : M → ℝ) : Prop where
  zero : V.hit 0 o
  patch {x m} (h : V.hit x m) : Patch adm o V.d m
  value {x m} (h : V.hit x m) : χ m = V.solo * dist x 0 ^ 2
  nonneg (e) : 0 ≤ V.coeff e
  radius {x y m n} (h : V.hit x m) (k : V.hit y n) {e} (he : V.d ⊓ e = 0) :
    radius χ V.d e m n = V.coeff e * dist x y

def Ready (V : Locus M) (x : V.Pt) : Prop :=
  x ∈ closure {x | ∃ m, V.hit x m}

lemma ready (V : Locus M) {x m} (h : V.hit x m) : V.Ready x := subset_closure ⟨m,h⟩

lemma Ready.approx {V : Locus M} {x : V.Pt} (h : V.Ready x) :
    ∃ (y : ℕ → V.Pt) (m : ℕ → M), (∀ n, V.hit (y n) (m n)) ∧ Tendsto y atTop (𝓝 x) := by
  obtain ⟨y,hy,l⟩ := mem_closure_iff_seq_limit.mp h
  choose m hm using hy
  exact ⟨y,m,hm,l⟩

end Locus

structure Board {D : DivSys} (M : Type) [Lattice M] [Twists M D] (ι : Type) where
  atLoc : ι → Locus M

namespace Board

variable {ι : Type}

instance : CoeFun (Board M ι) (fun _ => ι → Locus M) := ⟨atLoc⟩

variable (B : Board M ι)

abbrev Pt := (i : ι) → (B i).Pt
abbrev d (i : ι) := (B i).d

def Ready (x : B.Pt) : Prop := ∀ i, (B i).Ready (x i)
def Hit (x : B.Pt) (m : ι → M) : Prop := ∀ i, (B i).hit (x i) (m i)

variable [Fintype ι]

abbrev raw (o : M) (m : ι → M) := paste o Finset.univ B.d m

open Classical
def swing (f r : ι → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, (B i).coeff (B.d j) * f i * ((B j).coeff (B.d i) * r j)

def shake (x y : B.Pt) :=
  B.swing (fun i => dist (x i) (y i)) (fun i => max (dist (x i) 0) (dist (y i) 0))

@[simp] lemma shake_self (x) : B.shake x x = 0 := by simp [shake,swing]

@[fun_prop] lemma continuous_shake : Continuous (fun p : B.Pt × B.Pt => B.shake p.1 p.2) := by
  unfold shake swing; fun_prop

def solo (x : B.Pt) := ∑ i, (B i).solo * dist (x i) 0 ^ 2

@[fun_prop] lemma continuous_solo : Continuous B.solo := by unfold solo; fun_prop

/-- Lower envelope (mixed price). -/
def offset (o : M) (χ : M → ℝ) (x : B.Pt) : ℝ :=
  sSup {a | ∃ y m, B.Hit y m ∧ a = χ (B.raw o m) - B.solo y - B.shake x y}

def pay (o : M) (χ : M → ℝ) (x : B.Pt) : ℝ := B.offset o χ x + B.solo x

structure Law (adm : M → Prop) (o : M) (χ : M → ℝ) : Prop where
  split : Split Finset.univ B.d
  loc (i) : (B i).Law adm o χ
  euler : EulerLaw adm χ
  base : adm o

variable {B} {x y : B.Pt} {m n : ι → M}

omit [Fintype ι] in
lemma Hit.ready (h : B.Hit x m) : B.Ready x := fun i => (B i).ready (h i)

omit [Fintype ι] in
lemma Ready.approx (h : B.Ready x) :
    ∃ (y : ℕ → B.Pt) (m : ℕ → ι → M), (∀ n, B.Hit (y n) (m n)) ∧ Tendsto y atTop (𝓝 x) := by
  choose y m hm l using fun i => (h i).approx
  exact ⟨_,_,fun n i => hm i n,tendsto_pi_nhds.mpr l⟩

omit [Fintype ι] in
lemma Ready.induction {p : B.Pt → Prop} (h : B.Ready x)
    (c : IsClosed {y | p y}) (k : ∀ y m, B.Hit y m → p y) : p x := by
  obtain ⟨y,m,hm,l⟩ := h.approx
  exact c.mem_of_tendsto l (Eventually.of_forall fun i => k _ _ (hm i))

namespace Law

variable {adm : M → Prop} {o : M} {χ : M → ℝ} (L : B.Law adm o χ)
include L

lemma hit_zero : B.Hit 0 (fun _ => o) := fun i => (L.loc i).zero

lemma mosaic (h : B.Hit x m) : Mosaic adm o Finset.univ B.d m :=
  fun i _ => (L.loc i).patch (h i)

lemma paste (h : B.Hit x m) : Paste o Finset.univ B.d m (B.raw o m) :=
  (L.mosaic h).whole L.split

lemma adm_raw (h : B.Hit x m) : adm (B.raw o m) :=
  L.euler.admissible L.split L.base (L.mosaic h)

lemma raw_osc (h : B.Hit x m) (k : B.Hit y n) :
    |(χ (B.raw o m) - B.solo x) - (χ (B.raw o n) - B.solo y)| ≤ B.shake x y := by
  have e : ∑ i, (χ (m i) - χ (n i)) = B.solo x - B.solo y := by
    unfold solo
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [(L.loc i).value (h i),(L.loc i).value (k i)]
  rw [sub_sub_sub_comm, ← e]
  refine (L.euler.osc L.split L.base (L.mosaic h) (L.mosaic k)).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have ne := (Finset.mem_erase.mp hj).1
  have hs := L.split.apart (Finset.mem_univ _) (Finset.mem_univ _) ne
  -- Patch d projections may be defeq.
  rw [ite_eq_right ne,(L.loc i).radius (h i) (k i) hs.symm,
    (L.loc j).radius (h j) (L.loc j).zero hs,(L.loc j).radius (k j) (L.loc j).zero hs]
  rw [← mul_max_of_nonneg _ _ ((L.loc j).nonneg _)]

omit L in
lemma shake_comm (x y : B.Pt) : B.shake x y = B.shake y x := by
  simp [shake,dist_comm,max_comm]

lemma offset_raw (hx : B.Ready x) (k : B.Hit y n) :
    |B.offset o χ x - (χ (B.raw o n) - B.solo y)| ≤ B.shake x y := by
  let S : Set ℝ := {a | ∃ z m, B.Hit z m ∧ a = χ (B.raw o m) - B.solo z - B.shake x z}
  let c := χ (B.raw o n) - B.solo y
  have hi : c + B.shake x y ∈ upperBounds S := by
    rintro _ ⟨z,m,h,rfl⟩
    refine hx.induction (p := fun u =>
      χ (B.raw o m) - B.solo z - B.shake u z ≤ c + B.shake u y)
      (isClosed_le (by fun_prop) (by fun_prop)) fun u b hb => ?_
    have r := sub_le_iff_le_add'.mp (abs_le.mp (L.raw_osc hb k)).2
    refine (sub_le_comm.mp ?_).trans r
    rw [shake_comm]
    exact (abs_le.mp (L.raw_osc h hb)).2
  have lo : c - B.shake x y ∈ S := ⟨_,_,k,rfl⟩
  change |sSup S - c| ≤ _
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (csSup_le ⟨_,lo⟩ hi),
    sub_le_comm.mpr (le_csSup ⟨_,hi⟩ lo)⟩

lemma pay_hit (h : B.Hit x m) : B.pay o χ x = χ (B.raw o m) := by
  have z := L.offset_raw h.ready h
  rw [shake_self, abs_nonpos_iff,sub_eq_zero] at z
  rw [pay,z,sub_add_cancel]

lemma offset_osc (hx : B.Ready x) (hy : B.Ready y) :
    |B.offset o χ x - B.offset o χ y| ≤ B.shake x y := by
  rw [← add_zero (B.shake ..), ← B.shake_self y]
  refine hy.induction (p := fun u => |B.offset o χ x - B.offset o χ y| ≤
    B.shake x u + B.shake y u) (isClosed_le continuous_const (by fun_prop)) fun u b hb => ?_
  refine (abs_sub_le _ _ _).trans (add_le_add (L.offset_raw hx hb) ?_)
  rw [abs_sub_comm]
  exact L.offset_raw hy hb

lemma osc (hx : B.Ready x) (hy : B.Ready y) :
    |B.pay o χ x - B.pay o χ y - (B.solo x - B.solo y)| ≤ B.shake x y := by
  rw [pay,pay,add_sub_add_comm,add_sub_cancel_right]
  exact L.offset_osc hx hy

lemma tendsto_offset {α : Type*} {l : Filter α} {f : α → B.Pt} (hx : B.Ready x)
    (hf : ∀ᶠ a in l, B.Ready (f a)) (lim : Tendsto f l (𝓝 x)) :
    Tendsto (fun a => B.offset o χ (f a)) l (𝓝 (B.offset o χ x)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have c : Continuous (fun u => B.shake u x) := by fun_prop
  have d := (c.tendsto x).comp lim
  dsimp only [Function.comp_def] at d
  rw [shake_self] at d
  simp_rw [Real.dist_eq]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (hf.mono fun _ h => L.offset_osc h hx) d

lemma tendsto_pay {α : Type*} {l : Filter α} {f : α → B.Pt} (hx : B.Ready x)
    (hf : ∀ᶠ a in l, B.Ready (f a)) (lim : Tendsto f l (𝓝 x)) :
    Tendsto (fun a => B.pay o χ (f a)) l (𝓝 (B.pay o χ x)) :=
  (L.tendsto_offset hx hf lim).add ((B.continuous_solo.tendsto x).comp lim)

lemma tendsto_hit {α : Type*} {l : Filter α} {f : α → B.Pt} {g : α → ι → M}
    (hx : B.Ready x)
    (h : ∀ᶠ a in l, B.Hit (f a) (g a)) (lim : Tendsto f l (𝓝 x)) :
    Tendsto (fun a => χ (B.raw o (g a))) l (𝓝 (B.pay o χ x)) :=
  (L.tendsto_pay hx (h.mono fun _ k => k.ready) lim).congr' (h.mono fun _ k => L.pay_hit k)

end Law
end Board
end Descent
end OAI.NumberTheory.Langlands.BlochKato
