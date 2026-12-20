module

public import OAI.NumberTheory.BSD.C02.Entropy.FullPages
public import OAI.NumberTheory.BSD.C04.Ambient.Model
public import OAI.NumberTheory.BSD.C04.B.Complete.Field
public import OAI.NumberTheory.BSD.C04.Cells.Surj
public import OAI.NumberTheory.BSD.C04.D.Cost
public import OAI.NumberTheory.BSD.C04.D.Laws
public import OAI.NumberTheory.BSD.C04.D.Sym
public import OAI.NumberTheory.BSD.C04.Down.Project
public import OAI.NumberTheory.BSD.C04.First.Geometry.Chart
public import OAI.NumberTheory.BSD.C04.First.Profiles.Labels
public import OAI.NumberTheory.BSD.C04.High
public import OAI.NumberTheory.BSD.C04.Vertical
public import OAI.NumberTheory.BSD.LogPrime

import OAI.NumberTheory.BSD.C04.Down.Limit
import OAI.NumberTheory.BSD.C04.First.ChartExists
import OAI.NumberTheory.BSD.C04.First.Profiles.Avoid
import OAI.NumberTheory.BSD.C04.Herm.Basic
import OAI.NumberTheory.BSD.C04.Indep
import OAI.NumberTheory.BSD.C04.Slot.Parts
import OAI.NumberTheory.ShaFiniteness.Green.Defined
import OAI.NumberTheory.ShaFiniteness.Green.Height

/-!
# Tools for constructing profile diagrams

This module has three parts. Model tools are mostly about lattice limits.
Views are the data in a chart for reading profile cuts; we also discuss
their use for frames and cost estimates (in particular sign and color
variations). Finally we set up the mixed independence tests and parameters.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

/-!
## Model tools for profiles

* `AmbientModel.onAbove`: given a surjection from the initial ambient
  onto a residual limit, replace the residual limit by the interval above
  the projection kernel in the initial ambient. In constructing the
  profiles we work directly with this new model. Height here is indeed the
  full relaxed height since the ambient surjection respects it.
* Local independence/inclusion criteria for a first model of pages.
* Grouping independent cuts after specialization.
-/

section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open OAI.NumberTheory.BSD.C02

namespace OAI.NumberTheory.BSD.C04
namespace AmbientModel

/-! ### Working in the interval -/

section Pullback

variable {I : Type} {U : Ultrafilter I} {K : I → NF} {A : ∀ i, CA (K i)}
  {k s : I → ℝ} {C : ∀ i, (A i).L}
  {B : Ambient.{1} Sector}

/-- Carry a model along an ambient isomorphism (surjection of trivial
kernel). -/
abbrev pullTo (M : AmbientModel U A k s C)
    (P : B.Surj M.a) (h : P.ker = ⊥) :
    AmbientModel U A k s C where
  toModelParams := M.toModelParams
  a := B
  r := {
    lim x := P.pull (M.r.lim x)
    nonneg := M.r.nonneg
    surj z := by
      obtain ⟨x, hx⟩ := M.r.surj (P.push z)
      exact ⟨x, (congrArg P.pull hx).trans (P.pull_push_of_le (by simp [h]))⟩
    tendsto_len x := by
      rw [P.len_pull, h, len_bot, add_zero]
      exact M.r.tendsto_len x
    lim_inf x y := by rw [M.r.lim_inf, P.pull_inf]
    lim_sup x y := by rw [M.r.lim_sup, P.pull_sup]
  }
  ht_le hx := (P.ht_pull _).trans_le (M.ht_le hx)
  ht_opt z := by
    obtain ⟨x, hx, hx'⟩ := M.ht_opt (P.push z)
    have he := P.pull_push_of_le (x := z) (by simp [h])
    rw [← P.ht_pull, he] at hx'
    exact ⟨x, (congrArg P.pull hx).trans he, hx'⟩
  tendsto_gap v d x y := by
    change Tendsto _ _ (nhds (B.localGap v d (P.pull _) (P.pull _)))
    rw [P.localGap_pull]
    exact M.tendsto_gap v d x y

/-- Carry a model to the interval above the projection kernel. -/
abbrev onAbove (M : AmbientModel U A k s C)
    (P : B.Surj M.a) (x : B.L) (hx : B.ht x = 0) (h : P.ker = x) :
    AmbientModel U A k s C :=
  M.pullTo (P.fromAbove x hx h.ge) (P.fromAbove_ker_eq_bot _ _ h.symm)

variable (M : FirstModel U A k) (P : B.Surj M.a)
    (x : B.L) (hx : B.ht x = 0) (h : P.ker = x)

lemma onAbove_lim (y) :
    ((M.onAbove P x hx h).r₁.lim y).1 = P.pull (M.r₁.lim y) :=
  P.coe_aboveIso_symm_apply x h.symm _

lemma onAbove_push (y) :
    P.push ((M.onAbove P x hx h).r₁.lim y).1 = M.r₁.lim y := by
  rw [onAbove_lim, P.push_pull]

lemma onAbove_le {y z} (hz : x ≤ z) (hy : M.r₁.lim y ≤ P.push z) :
    ((M.onAbove P x hx h).r₁.lim y).1 ≤ z := by
  rw [onAbove_lim]
  exact (P.pull_mono hy).trans_eq (P.pull_push_of_le (h.le.trans hz))

lemma onAbove_eq {y z} (hz : x ≤ z) (hy : M.r₁.lim y = P.push z) :
    ((M.onAbove P x hx h).r₁.lim y).1 = z := by
  rw [onAbove_lim, hy, P.pull_push_of_le (h.le.trans hz)]

lemma onAbove_eq_q {y z} (hy : M.r₁.lim y = P.push z) :
    (M.onAbove P x hx h).r₁.lim y = (B.q x hx).push z :=
  Subtype.ext ((onAbove_lim ..).trans (by rw [hy, P.pull_push, h]; rfl))

lemma onAbove_ge_q {y z} (hy : P.push z ≤ M.r₁.lim y) :
    (B.q x hx).push z ≤ (M.onAbove P x hx h).r₁.lim y := by
  rw [(B.q x hx).push_le, B.q_pull, onAbove_lim]
  exact P.push_le.mp hy

end Pullback

/-! ### Local tests -/

private lemma avg_zero (v : Sector) {K : NF} {f : K.Pl → ℝ}
    (h : ∀ w ∈ v.group K, f w = 0) : v.avg K f = 0 := by
  rw [Sector.avg_apply, Finset.sum_eq_zero, zero_div]
  exact fun w hw => by rw [h w hw, mul_zero]

section Local
variable {I : Type} {U : Ultrafilter I} {K : I → NF} {k : I → ℝ}
  {s : I → HeckeWeil.Ent.Scale} {reg : ∀ i, HeckeWeil.Ent.Reg (s i)}
  {P : ∀ i, FullPages (s i) (K i)}
  (M : FirstModel U (fun i => (P i).ca (reg i)) k)
  (v : Sector) {x y : ∀ i, (P i).G.Cut (reg i)}

lemma gap_of_spec_le {d : ℝ}
    (h : ∀ᶠ i in U, ∀ w ∈ v.group (K i), (P i).spec w d (x i) ≤ (P i).spec w d (y i)) :
    M.a.localGap v d (M.r₁.lim x) (M.r₁.lim y) = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (M.tendsto_gap₁ v d x y) tendsto_const_nhds ?_
  filter_upwards [h] with i hi
  refine mul_eq_zero_of_right _ (avg_zero v fun w hw => ?_)
  rw [← FullPages.loc_spec, ← FullPages.loc_spec]
  exact gap_of_le ((P i).loc_le_loc.mpr (hi _ hw))

lemma tapeIncl {D : ℝ}
    (h : ∀ d, 0 < d → d < D →
      ∀ᶠ i in U, ∀ w ∈ v.group (K i), (P i).spec w d (x i) ≤ (P i).spec w d (y i)) :
    TapeIncl M.a.overlap v D (M.r₁.lim x) (M.r₁.lim y) := by
  intro d hd hD
  refine (M.a.localGap_eq_zero_iff v hd.le).mp ?_
  refine tendsto_nhds_unique_of_eventuallyEq (l := nhdsWithin d (Set.Iio d))
    ((M.a.isLocalGap v).tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds tendsto_const_nhds)
    tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsLT hd] with e he
  exact M.gap_of_spec_le v (h e he.1 (he.2.trans_le hD))

lemma overlap_of_spec_disjoint {d : ℝ}
    (h : ∀ᶠ i in U, ∀ w ∈ v.group (K i),
      Disjoint ((P i).spec w d (x i)) ((P i).spec w d (y i))) :
    M.a.overlap v d (M.r₁.lim x) (M.r₁.lim y) = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (M.tendsto_overlap₁ v d x y) tendsto_const_nhds ?_
  filter_upwards [h] with i hi
  refine mul_eq_zero_of_right _ (avg_zero v fun w hw => ?_)
  rw [← FullPages.loc_spec, ← FullPages.loc_spec, ← FullPages.loc_inf,
    FullPages.len_loc, (hi _ hw).eq_bot, len_bot]

lemma tapeIndep {α : Type} [Finite α] {f : α → ∀ i, (P i).G.Cut (reg i)}
    (h : ∀ d, 0 < d →
      ∀ᶠ i in U, ∀ w ∈ v.group (K i), iSupIndep (fun j => (P i).spec w d (f j i))) :
    TapeIndep M.a.overlap v (fun j => M.r₁.lim (f j)) := by
  intro d hd j
  rw [← M.r₁.lim_biSup (· ≠ j)]
  refine M.overlap_of_spec_disjoint v ?_
  filter_upwards [h d hd] with i hi
  intro w hw
  exact (iSupIndep_image_iff ((P i).spec_mono w d) (le_max_right d 0) ((P i).len_spec w d)).mp
    (hi w hw) j

end Local

end AmbientModel

/-- Local independence inherited by smaller cuts. -/
lemma TapeIndep.sub {A : Ambient Sector} {v : Sector} {α : Type} {x y : α → A.L}
    (h : TapeIndep A.overlap v y) (hxy : ∀ i, x i ≤ y i) : TapeIndep A.overlap v x := by
  intro d hd i
  exact (le_trans (A.overlap_mono v le_rfl (hxy i) (iSup₂_mono fun j _ => hxy j))
    (h d hd i).le).antisymm (A.overlap_nonneg ..)

/-! ### Regrouping cells and atoms -/

namespace First

variable {L M : Type*} [RankLat L] [RankLat M]

/-- Abstract the blocks at one component: cells indexed by `C` (boxes × tints),
symbols indexed by `G` (wall or point), labels `J g` (a growing set of
division labels for wall symbols). Each label contributes an atom in each
cell, namely a prefix. Ultimately we take the join per symbol; we need to
derive independence and length of these cuts. -/
structure Batch (C : Type) {G : Type} (J : G → Type) (L : Type*) where
  cell : C → L
  atom : C → (Σ g, J g) → L

namespace Batch

variable {C G : Type} {J : G → Type} (b : Batch C J L)

/-- All atoms for one group. -/
def group (g : G) : L :=
  ⨆ c, ⨆ j : J g, b.atom c ⟨g, j⟩

lemma atom_le_group (c : C) (g : G) (j : J g) :
    b.atom c ⟨g,j⟩ ≤ b.group g := le_iSup₂_of_le c j le_rfl

/-- Cell containment. -/
def Inside : Prop := ∀ c j, b.atom c j ≤ b.cell c

/-- Layered independence, possibly after specialization. -/
structure Split (π : L → M) : Prop where
  cell : iSupIndep (fun c => π (b.cell c))
  atom (c) : iSupIndep (fun j => π (b.atom c j))

section
variable [Fintype C] [Fintype G] [∀ g, Fintype (J g)]

private lemma split_aux (hi : b.Inside)
    (π : L → M) (hπ : Monotone π) {d : ℝ} (hd : 0 ≤ d)
    (hlen : ∀ x, len (π x) = d * len x) (h : b.Split π) :
    iSupIndep (fun g => π (b.group g)) ∧
      ∀ g, len (π (b.group g)) = ∑ c, ∑ j, len (π (b.atom c ⟨g,j⟩)) := by
  have ub g : len (π (b.group g)) ≤ ∑ c, ∑ j, len (π (b.atom c ⟨g,j⟩)) := by
    simp_rw [hlen, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((len_iSup_le _).trans (Finset.sum_le_sum fun _ _ => len_iSup_le _)) hd
  have rows : iSupIndep (fun c => ⨆ j, π (b.atom c j)) :=
    h.cell.mono fun c => iSup_le fun j => hπ (hi c j)
  have lb : (∑ g, ∑ c, ∑ j, len (π (b.atom c ⟨g,j⟩))) ≤ len (⨆ g, π (b.group g)) := by
    calc
      _ = len (⨆ c, ⨆ j, π (b.atom c j)) := by
        rw [rows.len_iSup, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [(h.atom c).len_iSup, Fintype.sum_sigma]
      _ ≤ _ := len_mono <| iSup₂_le fun c j =>
        le_iSup_of_le j.1 <| hπ (b.atom_le_group c j.1 j.2)
  refine ⟨iSupIndep_of_sum_le_len_iSup ((Finset.sum_le_sum fun g _ => ub g).trans lb),
    fun g => ?_⟩
  by_contra hn
  exact not_lt_of_ge (lb.trans (len_iSup_le _))
    (Finset.sum_lt_sum (fun g _ => ub g) ⟨g, Finset.mem_univ _, (ub g).lt_of_ne hn⟩)

lemma split_group (hi : b.Inside)
    (π : L → M) (hπ : Monotone π) {d : ℝ} (hd : 0 ≤ d)
    (hlen : ∀ x, len (π x) = d * len x) (h : b.Split π) :
    iSupIndep (fun g => π (b.group g)) :=
  (split_aux b hi π hπ hd hlen h).1

lemma indep_group (hi : b.Inside) (h : b.Split id) : iSupIndep b.group :=
  split_group b hi id monotone_id zero_le_one (fun _ => (one_mul _).symm) h

lemma len_group (hi : b.Inside) (h : b.Split id) (g : G) :
    len (b.group g) = ∑ c, ∑ j, len (b.atom c ⟨g,j⟩) :=
  (split_aux b hi id monotone_id zero_le_one (fun _ => (one_mul _).symm) h).2 g

end

end Batch

namespace Batch

section
variable {I : Type} {U : Ultrafilter I} {K : I → NF} {k : I → ℝ}
    {s : I → HeckeWeil.Ent.Scale} {reg : ∀ i, HeckeWeil.Ent.Reg (s i)}
    {P : ∀ i, FullPages (s i) (K i)}
    (N : FirstModel U (fun i => (P i).ca (reg i)) k)
    {C G : Type} [Fintype C] [Fintype G] {J : I → G → Type} [∀ i g, Fintype (J i g)]
    (b : ∀ i, Batch C (J i) ((P i).G.Cut (reg i)))

/-- Cellwise saturation: a cut containing limiting fragments of one group
and with length no greater than the limiting share occupied by that group's
atoms is contained in (indeed equal to) the limiting group. Use for wall
symbols. -/
lemma le_group_of_fraction (hb : ∀ᶠ i in U, (b i).Inside ∧ (b i).Split id)
    (g : G) (r : ℝ)
    (h : ∀ᶠ i in U,
      (∑ c, ∑ j, len ((b i).atom c ⟨g,j⟩)) = total ((P i).G.Cut (reg i)) * r)
    {x : N.a.L} (hx : ∀ c, N.r₁.lim (fun i => ⨆ j, (b i).atom c ⟨g,j⟩) ≤ x)
    (hl : len x ≤ total N.a.L * r) :
    x ≤ N.r₁.lim (fun i => (b i).group g) := by
  have hl' : len (N.r₁.lim (fun i => (b i).group g)) = total N.a.L * r := by
    refine tendsto_nhds_unique_of_eventuallyEq (N.r₁.tendsto_len _)
      (N.r₁.tendsto_top.mul_const r) ?_
    filter_upwards [hb, h] with i hbi hi
    rw [(b i).len_group hbi.1 hbi.2, hi, mul_assoc, len_top]
  refine (eq_of_len ?_ (hl.trans_eq hl'.symm)).ge
  unfold group
  rw [N.r₁.lim_iSup (fun c i => ⨆ j, (b i).atom c ⟨g,j⟩)]
  exact iSup_le hx

/-- Criterion for mixed independence. In general `b` will be chosen
differently for generic independence and for each required sector. -/
lemma independent (hb : ∀ᶠ i in U, (b i).Inside ∧ (b i).Split id)
    (x : G → N.a.L)
    (hx : ∀ g, x g ≤ N.r₁.lim (fun i => (b i).group g)) :
    iSupIndep x ∧
      ∀ v : Sector, (∀ d, 0 < d →
        ∀ᶠ i in U, ∀ w ∈ v.group (K i), (b i).Split ((P i).spec w d)) →
        TapeIndep N.a.overlap v x := by
  constructor
  · refine (N.r₁.indep ?_).mono hx
    exact hb.mono fun i hi => (b i).indep_group hi.1 hi.2
  intro v hv
  refine (N.tapeIndep v ?_).sub hx
  intro d hd
  filter_upwards [hb, hv d hd] with i hbi hi w hw
  exact (b i).split_group hbi.1 _ ((P i).spec_mono w d) (le_max_right ..)
    ((P i).len_spec w d) (hi w hw)

end
end Batch
end First
end OAI.NumberTheory.BSD.C04
end

section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.BSD.C02

namespace OAI.NumberTheory.BSD.C04.First.Profiles

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure View (E : Geo) (X : State ι) (F : NF) where
  c : Chart ι
  hc : c.A = X.1
  p : ι → Pt
  hp : ∀ i, p i ∈ Defined E F.field

/-- Single-column fiber. -/
def fiber (v : Col ι) (P : Pt) : Set (ι → Pt) :=
  {x | ∑ j, v j • x j = P}

omit [DecidableEq ι] in
lemma fiber_neg (v : Col ι) (P : Pt) : fiber (-v) (-P) = fiber v P := by
  ext x
  simp [fiber, Finset.sum_neg_distrib]

omit [DecidableEq ι] in
lemma fiber_add {u v w : Col ι} (hw : ∀ i, w i = u i + v i) (P Q : Pt) :
    fiber u P ∩ fiber v Q ⊆ fiber w (P + Q) := by
  intro x
  simp only [fiber, Set.mem_inter_iff, Set.mem_ofPred_eq, hw, add_smul, Finset.sum_add_distrib]
  rintro ⟨rfl, rfl⟩; rfl

variable {E : Geo} {X Y : State ι} {F : NF}

namespace View
variable (v : View E X F)

/-- Horizontal fiber. -/
def locus (m : Finset ι) : Set (ι → Pt) :=
  {x | ∀ i ∈ m, v.c.act x i = v.p i}

@[simp] lemma locus_empty : v.locus ∅ = Set.univ := by
  ext; simp [locus]

lemma locus_single (i) : v.locus {i} = fiber (v.c.v i) (v.p i) := by
  ext; simp [locus, fiber, Chart.act]

lemma locus_anti : Antitone v.locus :=
  fun _ _ h _ hx i hi => hx i (h hi)

/-- Vertical labels in a tint. -/
def vert (g : F.Gal) : ι → Pt := (Tint.mk F g).vert E ∘ v.p

lemma defined (g : F.Gal) (i) : v.vert g i ∈ Defined E F.field :=
  (Tint.mk F g).vert_defined (v.hp i)

lemma alg (g : F.Gal) (i) : v.vert g i ∈ Algebraic E :=
  Defined.algebraic _ (v.defined g i)

lemma vertical_iff (g : F.Gal) (m : Finset ι) (x : ι → Pt) :
    (∀ i ∈ m, v.c.act x i = v.vert g i) ↔
    (((Tint.mk F g).vert E).symm ∘ x) ∈ v.locus m := by
  simp only [locus, Set.mem_ofPred_eq, Chart.act, vert, Function.comp_apply,
    ← map_zsmul, ← map_sum, AddEquiv.symm_apply_eq]

lemma vertical_sub {w : View E Y F} {m n : Finset ι} (h : v.locus m ⊆ w.locus n)
    (g : F.Gal) (x : ι → Pt) :
    (∀ i ∈ m, v.c.act x i = v.vert g i) →
    ∀ i ∈ n, w.c.act x i = w.vert g i := by
  rw [vertical_iff, vertical_iff]
  exact fun hx => h hx

variable {K : NF}

/-- Use a larger tint field. -/
def raise (h : F ≤ K) : View E X K :=
  ⟨v.c, v.hc, v.p, fun i => Defined.mono h (v.hp i)⟩

lemma vert_raise (h : F ≤ K) (g : K.Gal) :
    (v.raise h).vert g = v.vert (NF.res h g) :=
  funext fun i => Tint.vert_refine h rfl (v.hp i)

/-- Constant horizontal labels. -/
def constant {c : Chart ι} (hc : c.A = X.1) {P : Pt}
    (hP : P ∈ Defined E F.field) : View E X F :=
  ⟨c, hc, fun _ => P, fun _ => hP⟩

lemma locus_constant {c : Chart ι} (hc : c.A = X.1) {P : Pt}
    (hP : P ∈ Defined E F.field) (i) :
    (constant hc hP).locus {i} = fiber (c.v i) P := locus_single _ i

theorem nonempty (E : Geo) (hX : X.Ok) (F : NF) : Nonempty (View E X F) := by
  obtain ⟨c, hc⟩ := Chart.exists_chart hX.1
  exact ⟨constant hc ((Defined E F.field).zero_mem)⟩

end View

/-! ### Adapting to a frame -/

variable {α : Type}

/-- A view giving all prescribed column directions (up to sign) and labels.
With more than one prescribed column, the chart must be coordinate. -/
structure Fit (E : Geo) (X : State ι) (a : α → Col ι) (F : NF) (P : α → Pt) where
  v : View E X F
  e : α ↪ ι
  fit (i) : (v.c.v (e i) = a i ∧ v.p (e i) = P i) ∨
    (v.c.v (e i) = -a i ∧ v.p (e i) = -P i)
  diag : v.c.M = 1 ∨ Subsingleton α

namespace Fit

variable {a : α → Col ι} {P : α → Pt} (f : Fit E X a F P)

lemma span (i : α) : X.span (a i) = (f.v.c.a (f.e i) : ℝ) := by
  rw [State.span, ← f.v.c.span, f.v.hc]
  rcases f.fit i with h|h
  · rw [h.1]
  · simp only [h.1, Col.vec_neg, Herm.span, Herm.quad_neg_vec]

lemma locus_single (i : α) :
    f.v.locus {f.e i} = fiber (a i) (P i) := by
  rw [View.locus_single]
  rcases f.fit i with h|h
  · rw [h.1, h.2]
  · rw [h.1, h.2, fiber_neg]

lemma signed (i : α) : f.v.p (f.e i) = P i ∨ f.v.p (f.e i) = -P i :=
  (f.fit i).imp And.right And.right

lemma locus_sub (m : Finset ι) (i : α) (hi : f.e i ∈ m) :
    f.v.locus m ⊆ fiber (a i) (P i) := by
  rw [← f.locus_single]
  exact f.v.locus_anti (Finset.singleton_subset_iff.mpr hi)

lemma place_frame [Nonempty ι] (hX : X.Ok) (ha : ValidFrame X.1 a) :
    ∃ (c : Chart ι) (e : α ↪ ι), c.A = X.1 ∧ (c.M = 1 ∨ Subsingleton α) ∧
      ∀ i, (c.v (e i)).Parallel (a i) := by
  classical
  rcases subsingleton_or_nontrivial α with h|h
  · let j : ι := Classical.ofNonempty
    let e : α ↪ ι := ⟨fun _ => j, fun _ _ _ => Subsingleton.elim ..⟩
    rcases isEmpty_or_nonempty α with h'|⟨⟨i⟩⟩
    · obtain ⟨c,hc⟩ := Chart.exists_chart hX.1
      exact ⟨c,e,hc,.inr h,isEmptyElim⟩
    · obtain ⟨c,hc,hv⟩ := Chart.exists_v hX.1 j (a i)
      refine ⟨c,e,hc,.inr h,fun k => ?_⟩
      rw [Subsingleton.elim k i]
      exact .inl hv
  obtain ⟨c,hc,hv,hm⟩ := Chart.exists_diag hX.1 (fun _ _ h => ha.diag h)
  obtain ⟨j,hinj,hj⟩ := ha.exists_signed
  refine ⟨c,⟨fun i => (j i).idx, hinj⟩,hc,.inl hm,fun i => ?_⟩
  rw [hv, hj]
  exact (j i).parallel_axis.symm

/-- Construct a frame view. The chart and axis embedding are chosen
independently of the box, the color field and the labels. -/
def make [Nonempty ι] (hX : X.Ok) (ha : ValidFrame X.1 a)
    (hP : ∀ i, P i ∈ Defined E F.field) :
    Fit E X a F P := by
  classical
  let c := (place_frame hX ha).choose
  let e := (place_frame hX ha).choose_spec.choose
  have hc : c.A = X.1 := (place_frame hX ha).choose_spec.choose_spec.1
  have hd : c.M = 1 ∨ Subsingleton α := (place_frame hX ha).choose_spec.choose_spec.2.1
  have he : ∀ i, (c.v (e i)).Parallel (a i) := (place_frame hX ha).choose_spec.choose_spec.2.2
  let p₀ (i : α) : Pt := if c.v (e i) = a i then P i else -P i
  let p := Function.extend (e : α → ι) p₀ (fun _ => 0)
  have eq i : p (e i) = p₀ i := e.injective.extend_apply ..
  have hp (j : ι) : p j ∈ Defined E F.field := by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [eq]
      unfold p₀
      split
      · exact hP i
      · exact AddSubgroup.neg_mem _ (hP i)
    · rw [show p j = 0 from Function.extend_apply' _ _ _ hj]
      exact AddSubgroup.zero_mem _
  refine ⟨⟨c, hc, p, hp⟩, e, ?_, hd⟩
  intro i
  by_cases h : c.v (e i) = a i
  · exact .inl ⟨h,(eq i).trans (ite_eq_left h)⟩
  · exact .inr ⟨(he i).resolve_left h,(eq i).trans (ite_eq_right h)⟩

end Fit

/-! ### Marked weights -/

/-- Marked subset of full axes carrying weights from `β`. -/
def mask (m : Finset ι) (β : ι → ℝ) : ι → ℝ := (m : Set ι).indicator β

def event (m : Finset ι) (β t : ℝ) : LowerSet (Age ι) :=
  profileSupport t (mask m (fun _ => β))

omit [Fintype ι] in
lemma mask_apply (m : Finset ι) (β : ι → ℝ) (i : ι) :
    mask m β i = if i ∈ m then β i else 0 := by
  simp [mask, Set.indicator]

lemma event_empty (β t : ℝ) :
    event (ι := ι) ∅ β t = Age.uPrefix t := by
  unfold event
  rw [show mask ∅ (fun _ : ι => β) = 0 by ext; simp [mask_apply]]
  exact TapeAtom.event_age t

lemma event_single (i : ι) (β t : ℝ) :
    event {i} β t = TapeAtom.event (.pt i β t) := by
  unfold event
  rw [show mask {i} (fun _ => β) = (TapeAtom.pt i β t).weight
        by ext; simp [mask_apply, TapeAtom.weight]]
  rfl

lemma pull_pt [Fintype α] (e : α ↪ ι) (i : α) (β t : ℝ) :
    agePull e (TapeAtom.event (.pt i β t)) = event {e i} β t := by
  unfold TapeAtom.event event
  refine agePull_profileSupport e ?_ ?_ t
  · intro j
    classical
    simp only [mask_apply, TapeAtom.weight]
    exact if_congr (Finset.mem_singleton.trans e.injective.eq_iff) rfl rfl
  · intro j hj
    have h : j ≠ e i := fun h => hj ⟨i,h.symm⟩
    simp [mask_apply, h]

lemma pull_all [Fintype α] (e : α ↪ ι) (β t : ℝ) :
    agePull e (profileSupport t (fun _ => β)) = event (Finset.univ.map e) β t := by
  refine agePull_profileSupport e ?_ ?_ t
  · intro; simp [mask_apply]
  · intro j hj
    have h : j ∉ Finset.univ.map e := by simpa [Set.mem_range] using hj
    rw [mask_apply, ite_eq_right h]

lemma locus_pair_sub {a : Bool → Col ι} {P : Bool → Pt}
    (f : Fit E X a F P)
    {w : Col ι} (hw : ∀ i, w i = a false i + a true i) :
    f.v.locus (Finset.univ.map f.e) ⊆ fiber w (P false + P true) :=
  Set.Subset.trans (Set.subset_inter (f.locus_sub _ _ (by simp)) (f.locus_sub _ _ (by simp)))
    (fiber_add hw _ _)

/-- Any frame weights can be extended to a marked list of permitted
full positive weights. -/
lemma Fit.weights [Fintype α] {a : α → Col ι} {P : α → Pt} (f : Fit E X a F P)
    (β : α → ℝ) (hb : ∀ i, 0 ≤ β i) :
    ∃ (γ : ι → ℝ) (m : Finset ι), (∀ j, 0 < γ j) ∧ (f.v.c.M = 1 ∨ ∃ r, ∀ j, γ j = r) ∧
      (∀ i, mask m γ (f.e i) = β i) ∧ ∀ j, j ∉ Set.range f.e → mask m γ j ≤ 0 := by
  classical
  let b (i : α) := if 0 < β i then β i else 1
  have hpos i : 0 < b i := by unfold b; split <;> positivity
  obtain ⟨γ, hp, hd, he⟩ : ∃ γ : ι → ℝ, (∀ j, 0 < γ j) ∧
      (f.v.c.M = 1 ∨ ∃ r, ∀ j, γ j = r) ∧ ∀ i, γ (f.e i) = b i := by
    rcases f.diag with h|h
    · refine ⟨Function.extend f.e b (fun _ => 1), fun j => ?_, .inl h, fun i =>
        f.e.injective.extend_apply ..⟩
      by_cases hj : ∃ i, f.e i = j
      · obtain ⟨i,rfl⟩ := hj
        rw [f.e.injective.extend_apply]
        exact hpos i
      · rw [Function.extend_apply' _ _ _ hj]
        exact zero_lt_one
    · rcases isEmpty_or_nonempty α with h₀|⟨⟨i⟩⟩
      · exact ⟨fun _ => 1, fun _ => zero_lt_one, .inr ⟨_,fun _ => rfl⟩, isEmptyElim⟩
      · exact ⟨fun _ => b i, fun _ => hpos i, .inr ⟨_,fun _ => rfl⟩, fun j =>
          congrArg b (Subsingleton.elim ..)⟩
  refine ⟨γ, (Finset.univ.filter (fun i => 0 < β i)).map f.e, hp, hd, ?_, ?_⟩
  · intro i
    by_cases h : 0 < β i <;> simp [mask_apply, he, b, h]
    exact le_antisymm (hb i) (not_lt.mp h)
  · intro j hj
    rw [mask_apply, ite_eq_right]
    rintro h
    obtain ⟨i,-,hi⟩ := Finset.mem_map.mp h
    exact hj ⟨i,hi⟩

/-! ### Uniformity of the height estimates in frames -/

/-- All signed conjugates of the labels. -/
def variants (E : Geo) (P : α → Pt) : Set (α → Pt) :=
  {Q | ∀ i, Q i ∈ Set.range (fun s => E.auto s (P i)) ∪
                  Set.range (fun s => E.auto s (-P i))}

lemma variants_finite [Fintype α] {P : α → Pt} (h : ∀ i, P i ∈ Algebraic E) :
    (variants E P).Finite :=
  Set.Finite.pi' fun i => (Label.finite_range_auto (h i)).union
    (Label.finite_range_auto ((Algebraic E).neg_mem (h i)))

/-- Increase a vertical additivity threshold for use with horizontal
labels, possibly some sign changes. This needs no new dependencies. -/
def threshold (E : Geo) (T : AgeError.Input) : AgeError.Input :=
  fun a P K B f g δ => sSup ((fun Q => T a Q K B f g δ) '' variants E P)

namespace Fit

variable {a : α → Col ι} {P : α → Pt} (f : Fit E X a F P) (g : F.Gal)

lemma selected_variant : f.v.vert g ∘ f.e ∈ variants E P := by
  intro i
  rcases f.signed i with h|h
  · left
    exact ⟨_,by simp only [Function.comp_apply, View.vert, h, Tint.vert]; rfl⟩
  · right
    exact ⟨_,by simp only [Function.comp_apply, View.vert, h, Tint.vert]; rfl⟩

lemma height_selected (i) : height E ((f.v.vert g ∘ f.e) i) = height E (P i) := by
  simp only [View.vert, Function.comp_apply, Tint.height_vert _
    (Defined.algebraic _ (f.v.hp (f.e i)))]
  rcases f.signed i with h|h
  · rw [h]
  · rw [h, height_neg]

include f in
lemma labels_alg (i : α) : P i ∈ Algebraic E := by
  have hm := Defined.algebraic _ (f.v.hp (f.e i))
  rcases f.signed i with h|h <;> rw [h] at hm
  · exact hm
  · simpa using (Algebraic E).neg_mem hm

open HeckeWeil.AR

variable [Fintype α] {L : Type*} [RankLat L] {B : Box}

/-- Height estimates with specific label input. -/
def Estimates (X : State ι) (B : Box) {r : α → ℝ} (D : DownRep B.h r L)
    (ht : L → WithTop ℝ) (E : Geo) (C : ℝ) (T : AgeError.Input) (F : NF) (P : α → Pt) : Prop :=
  D.CostBound ht (fun u d =>
    ageBound E C X.2 B.band u F r P d) ∧
  D.CostAdd ht (X.boxRank B) X.2 (T r P F B)

variable {ht : L → WithTop ℝ} {C : ℝ} {T : AgeError.Input}

lemma estimates {r : ι → ℝ} (D : DownRep B.h r L)
    (h : Estimates X B (D.res f.e) ht E C T F (f.v.vert g ∘ f.e))
    {r' : α → ℝ} (hr : ∀ i, r' i = r (f.e i)) :
    Estimates X B (D.resTo f.e hr) ht E C (threshold E T) F P := by
  obtain rfl : r' = r ∘ f.e := funext hr
  refine ⟨?_, ?_⟩
  · simpa only [DownRep.res, ageBound, height_selected] using h.1
  · intro z z' δ hz hz₁ hz₂ hz' hz'₁ hz'₂ hδ hT
    refine h.2 z z' δ hz hz₁ hz₂ hz' hz'₁ hz'₂ hδ (le_trans ?_ hT)
    exact le_csSup (((variants_finite f.labels_alg).image _).bddAbove)
      ⟨_, f.selected_variant g, rfl⟩

end Fit
end OAI.NumberTheory.BSD.C04.First.Profiles
end

/-!
## Mixed independence data, labels, and boxes

For a mixed independence test, prepare the array of labels to use
(vertical wall divisions or tint translates of point labels), depths,
and the envelopes (boxes × colors) in which to witness independence.
-/

section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter
open OAI.NumberTheory.BSD.C02

namespace OAI.NumberTheory.BSD.C04.First.Profiles

variable {ι : Type} [Fintype ι] {α κ : Type} [Fintype α] [Fintype κ]
  {E : Geo} {X : State ι}

lemma commonField_one {P : Pt} (hp : P ∈ Algebraic E) : ∃ F : NF, P ∈ Defined E F.field := by
  obtain ⟨K, _nf, h⟩ := exists_defined hp
  exact ⟨promote (hull K), Defined.mono ((le_hull K).trans (le_promote _)) h⟩

lemma commonField (P : α → Pt) (hp : ∀ i, P i ∈ Algebraic E) :
    ∃ F : NF, ∀ i, P i ∈ Defined E F.field := by
  choose f hf using fun i => commonField_one (hp i)
  have : Nonempty NF := ⟨IField⟩
  obtain ⟨F, hF⟩ := Finite.bddAbove_range f
  exact ⟨F, fun i => Defined.mono (show f i ≤ F from hF (Set.mem_range_self i)) (hf i)⟩

/-- A test for mixed independence at one state. -/
structure Mix (E : Geo) (X : State ι) (α κ : Type) [Fintype α] [Fintype κ] where
  B : Box
  hu : B.m ≤ X.2
  v : Col ι
  hv : v.Allowed
  P : α → Pt
  hP : ∀ i, P i ∈ Algebraic E
  hpi : Function.Injective P
  β : ℝ
  hβ : 0 < β
  t : α → ℝ
  ht : ∀ i, t i ∈ Set.Icc 0 B.h
  j : κ → ℤ
  hj : Function.Injective j
  a : κ → ℚ
  ha : ∀ i, 0 ≤ a i
  hspan : (∑ i, t i / β) + (∑ i, (a i : ℝ)) ≤ X.span v

namespace Mix

variable (m : Mix E X α κ)

abbrev symbol {pr : Set Nat.Primes} : α ⊕ κ → TapeSym ι pr :=
  TapeSym.mixed m.B.band m.v m.P m.β m.t m.j m.a

open Label

/-- Slots per symbol. Dummy slot for a point, division label for a wall. -/
def slot (l : ℕ) : α ⊕ κ → Finset Pt
| .inl _ => {0}
| .inr i => divs l m.v (m.j i)

abbrev Slots (l : ℕ) := Σ g, ↥(m.slot l g)

/-- Total depth per symbol. -/
def depth : α ⊕ κ → ℝ
| .inl i => m.t i / m.β
| .inr i => m.a i

lemma depth_nn (g : α ⊕ κ) : 0 ≤ m.depth g := by
  cases g with
  | inl i => exact div_nonneg (m.ht i).1 m.hβ.le
  | inr i => simp [depth, m.ha]

lemma sum_depth : ∑ g, m.depth g ≤ X.span m.v := by
  rw [Fintype.sum_sum_type]; exact m.hspan

lemma depth_le (g : α ⊕ κ) : m.depth g ≤ X.span m.v :=
  (Finset.single_le_sum (fun i _ => m.depth_nn i) (Finset.mem_univ g)).trans m.sum_depth

lemma slot_pos (l : ℕ) (g : α ⊕ κ) : 0 < (m.slot l g).card := by
  cases g <;> simp [slot, card_divs, sq_pos_of_pos (L_pos _)]

/-- Depth per slot of a symbol. -/
def wt (l : ℕ) (g : α ⊕ κ) : ℝ := m.depth g / (m.slot l g).card

lemma wt_nn (l : ℕ) (g : α ⊕ κ) : 0 ≤ m.wt l g := div_nonneg (m.depth_nn _) (by positivity)

lemma wt_le (l : ℕ) (g : α ⊕ κ) : m.wt l g ≤ X.span m.v :=
  (div_le_self (m.depth_nn _) (by exact_mod_cast m.slot_pos l g)).trans (m.depth_le g)

lemma slot_mass (l : ℕ) (g : α ⊕ κ) : ∑ _i : m.slot l g, m.wt l g = m.depth g := by
  simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by exact_mod_cast (m.slot_pos l g).ne')

lemma fit (l : ℕ) : ∑ j : m.Slots l, m.wt l j.1 ≤ X.span m.v := by
  simpa only [Fintype.sum_sigma, slot_mass] using m.sum_depth

lemma wt_pt (l : ℕ) (i : α) : m.wt l (.inl i) = m.t i / m.β := by
  simp [wt, slot, depth]

lemma wt_wall (l : ℕ) (i : κ) : m.wt l (.inr i) = (m.a i : ℝ) / (L l : ℝ)^2 := by
  simp [wt, slot, depth, card_divs]

/-- Label for each slot (depends on color for point slots). -/
def lab (c : Tint) {l : ℕ} : m.Slots l → Pt
| ⟨.inl i, _⟩ => c.vert E (m.P i)
| ⟨.inr _, p⟩ => p.val

lemma ev_injective (c : Tint) :
    ∀ᶠ l in atTop, Function.Injective (m.lab c (l := l)) := by
  have h₁ : ∀ᶠ l in atTop, ∀ (i j : κ), i ≠ j →
      Disjoint (divs l m.v (m.j i)) (divs l m.v (m.j j)) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr
      fun h => ev_disjoint_divs _ (m.hj.ne h)
  have h₂ : ∀ᶠ l in atTop, ∀ i j, c.vert E (m.P i) ∉ divs l m.v (m.j j) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => ev_notMem_divs ..
  filter_upwards [h₁,h₂] with l h₁ h₂
  rintro ⟨i|i, p⟩ ⟨j|j, q⟩ e
  · obtain rfl : i = j := m.hpi ((c.vert E).injective e)
    have : p = q := Subtype.ext
      ((Finset.mem_singleton.mp p.property).trans (Finset.mem_singleton.mp q.property).symm)
    cases this; rfl
  · change c.vert E (m.P i) = q.val at e
    exact False.elim (h₂ i j (e.symm ▸ q.property))
  · change p.val = c.vert E (m.P j) at e
    exact False.elim (h₂ j i (e ▸ p.property))
  · change p.val = q.val at e
    obtain rfl : i = j := by
      by_contra hn
      exact Finset.disjoint_left.mp (h₁ _ _ hn) p.property (e.symm ▸ q.property)
    cases Subtype.ext e; rfl

lemma ev_separate (c : Tint) {r : Nat.Primes}
    (hr : E.Good r) (hs : TapeSplit E r m.P) :
    ∀ᶠ l in atTop, ∀ (e : ℂ ≃+* Cp r) (p q : m.Slots l),
      contact E (.fin e) (m.lab c p) (m.lab c q) = 0 := by
  have h : ∀ᶠ l in atTop, ∀ i j, ∀ Q ∈ divs l m.v (m.j j), ∀ e : ℂ ≃+* Cp r,
      contact E (.fin e) (c.vert E (m.P i)) Q = 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun _ =>
      ev_contact_divs hr (c.vert_alg_iff.mpr (m.hP i)) _ _
  filter_upwards [h] with l hl
  rintro e ⟨i|i, p⟩ ⟨j|j, q⟩
  · exact c.contact_vert_zero e (fun e => hs.2 e i j)
  · exact hl i j q.val q.property e
  · rw [contact_comm]
    exact hl j i p.val p.property e
  · exact contact_eq_zero_dyad hr e (divs_dyad p.property) (divs_dyad q.property)

/-- A tint field carries the fixed horizontal labels. -/
def Based (F : NF) : Prop := ∀ i, m.P i ∈ Defined E F.field

lemma exists_based : ∃ F, m.Based F := commonField _ m.hP

lemma exists_based_unram {r : Nat.Primes} (hr : E.Good r) (hs : TapeSplit E r m.P) :
    ∃ F : NF, m.Based F ∧ Unram F.field r := by
  obtain ⟨L, _nf, _gal, hu, h⟩ := hs.1
  exact ⟨promote L, fun i => Defined.mono (le_promote _) (h i),
    unram_promote L (by have := hr.1; omega) hu⟩

structure Ready (F K : NF) (l : ℕ) : Prop where
  le : F ≤ K
  inj (g : F.Gal) : Function.Injective (m.lab ⟨F,g⟩ (l := l))
  defined (g : F.Gal) (p : m.Slots l) : m.lab ⟨F,g⟩ p ∈ Defined E K.field

variable {I : Type} {U : Ultrafilter I} {K : I → NF} {n : I → ℕ} {F : NF}

lemma ev_ready (hh : High U K n) (hF : m.Based F) :
    ∀ᶠ i in U, m.Ready F (K i) (n i) := by
  have hi : ∀ᶠ l in atTop, ∀ g : F.Gal, Function.Injective (m.lab ⟨F,g⟩ (l := l)) :=
    eventually_all.mpr fun _ => m.ev_injective _
  filter_upwards [hh.exhausts F.field, hh.tendsto.eventually hi,
    hh.contains (fun l => gridField E (L l ^ 2))] with i hK hi hr
  refine ⟨hK, hi, ?_⟩
  rintro g ⟨j|j,p⟩
  · exact Defined.mono hK ((Tint.mk F g).vert_defined (hF j))
  · exact Defined.mono hr (grid_defined _ _ (divs_grid p.property))

def Separated (F : NF) (r : Nat.Primes) (l : ℕ) : Prop :=
  ∀ (g : F.Gal) (e : ℂ ≃+* Cp r) (p q : m.Slots l),
    contact E (.fin e) (m.lab ⟨F,g⟩ p) (m.lab ⟨F,g⟩ q) = 0

lemma ev_separated (hh : High U K n) (F : NF)
    {r : Nat.Primes} (hr : E.Good r) (hs : TapeSplit E r m.P) :
    ∀ᶠ i in U, m.Separated F r (n i) :=
  hh.tendsto.eventually (eventually_all.mpr fun _ => m.ev_separate _ hr hs)

end Mix

/-! ### Envelopes of boxes -/

lemma ell_period {r : Nat.Primes} (hr : E.Good r) (I : Band) :
    I.ell ≤ logp r := by
  have h3 : (3 : ℝ) ≤ r.val := by
    have := hr.1
    exact_mod_cast (show 3 ≤ r.val by omega)
  refine I.ell_le.trans (le_trans ?_ (Real.log_le_log (by norm_num) h3))
  exact le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num))

lemma usable_of_active {r : Nat.Primes} (hr : E.Good r) (B : Box)
    {w : ℝ} (hw : B.h * logp r ≤ w) : B.m ≤ w :=
  (mul_le_mul_of_nonneg_left (ell_period hr _) B.pos.le).trans hw

/-- Boxes with a common thickness exhausting the width. -/
structure Envelope (w : ℝ) where
  x : ℝ
  l : ℝ
  bands : Finset Band
  parts : Band.Parts bands x (x + l)
  h : ℝ
  pos : 0 < h
  mass : h * l = w

namespace Envelope

variable {w : ℝ} (e : Envelope w)

def box (I : e.bands) : Box := ⟨I, e.h, e.pos⟩

def Covers (B : Box) : Prop := B.band ∈ e.bands ∧ B.h ≤ e.h

lemma apart : Pairwise (fun i j => (e.box i).Apart (e.box j)) :=
  fun i j h => e.parts.apart i.property j.property (Subtype.val_injective.ne h)

lemma sum_mass : ∑ i, (e.box i).m = w := by
  simp only [box, Box.m]
  rw [← Finset.mul_sum, Finset.sum_coe_sort, e.parts.sum_ell,
    add_sub_cancel_left, e.mass]

lemma usable (I : e.bands) : (e.box I).m ≤ w :=
  (Finset.single_le_sum (fun i _ => (e.box i).m_pos.le)
    (Finset.mem_univ I)).trans_eq e.sum_mass

/-- Cell index type. -/
abbrev Block (F : NF) := ↥(e.bands) × F.Gal

lemma block_mass (F : NF) :
    ∑ j : e.Block F, (e.box j.1).m = w * F.deg := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [sum_mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [NF.card_gal, mul_comm]

lemma block_apart (F : NF) :
    Pairwise (fun j k : e.Block F => j.2 = k.2 → (e.box j.1).Apart (e.box k.1)) :=
  fun _ _ hn h => e.apart (fun h' => hn (Prod.ext h' h))

/-- Grow any usable box to some envelope. -/
lemma cover {B : Box} (hw : B.m ≤ w) : ∃ e : Envelope w, e.Covers B := by
  refine ⟨⟨B.band.lo, B.band.ell, {B.band}, ?_, w/B.band.ell,
    div_pos (B.m_pos.trans_le hw) B.band.ell_pos,
    div_mul_cancel₀ _ B.band.ell_pos.ne'⟩, ?_⟩
  · rw [Band.ell, add_sub_cancel]
    exact Band.Parts.singleton _
  · exact ⟨Finset.mem_singleton_self _, (le_div_iff₀ B.band.ell_pos).mpr hw⟩

variable {r : Nat.Primes}

lemma parts_period (hp : e.l = logp r) :
    Band.Parts e.bands e.x (e.x + logp r) := hp ▸ e.parts

lemma mass_period (hp : e.l = logp r) :
    e.h * logp r = w := hp ▸ e.mass

/-- Cover a family of active bands. -/
lemma grow_period {h : ℝ} (hh : 0 < h) (hw : h * logp r ≤ w)
    (s : Finset Band) (ha : (s : Set Band).Pairwise Band.Apart)
    (hfit : ∃ x, ∀ I ∈ s, x ≤ I.lo ∧ I.hi ≤ x + logp r) :
    ∃ e : Envelope w, e.l = logp r ∧ h ≤ e.h ∧ s ⊆ e.bands := by
  obtain ⟨x,hx⟩ := hfit
  obtain ⟨t,ht,hs⟩ := Band.exists_parts_extend
    (le_add_of_nonneg_right (logp_pos r).le) ha hx
  have hle := (le_div_iff₀ (logp_pos r)).mpr hw
  exact ⟨⟨x, logp r, t, ht, _, hh.trans_le hle, div_mul_cancel₀ _ (logp_pos r).ne'⟩,
    rfl, hle, hs⟩

lemma cover_period (hr : E.Good r) {B : Box} (hw : B.h * logp r ≤ w) :
    ∃ e : Envelope w, e.l = logp r ∧ e.Covers B := by
  obtain ⟨e, hl, hh, hs⟩ := grow_period B.pos hw {B.band} (by simp) (by
    refine ⟨B.band.lo, ?_⟩
    simp
    exact (sub_le_iff_le_add'.mp (ell_period hr B.band)))
  exact ⟨e, hl, hs (Finset.mem_singleton_self _), hh⟩

end Envelope
end OAI.NumberTheory.BSD.C04.First.Profiles
end
