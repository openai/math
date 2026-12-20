module
public import OAI.NumberTheory.BSD.C04.First.Indexed
public import OAI.NumberTheory.BSD.C04.First.Detection.Radix
public import OAI.NumberTheory.BSD.C04.First.Detection.Component
import OAI.NumberTheory.BSD.C04.Ambient.Match
import OAI.NumberTheory.BSD.C04.Down.Flag

/-!
# Projection of tests

Here we tie together the various calculations on components and their
limits. At every valid index, for every chart there is a *route*
from the initial tape to this residual tape. We use the geometry
input for this; the projection also incorporates all scalar width
decrements through the radix mechanism.

We don't need compatibility of particular matrix choices across
routes. We prove:

* The profile lemma: on any route we may test a locus with weights
  and detect precisely the resulting partial profile. This also
  gives comparisons under locus containment, for **every other
  route**, even on a different index.
* Wall detection: a given short-list (one or two axes) patch can
  be detected by a specified cut. Again the same cut has properties
  on other routes (maps to bottom if covered).

Both statements follow the same recipe: the appropriate scripts
give a specified limiting flag by compiling to probes. Thus the slices
given by raw tests bound its cuts. The projection carries the slices
to limits in the residual tape that we can bound using the component
comparison lemmas.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter

namespace OAI.NumberTheory.BSD.C04.First
open C02 Label GeoInj

variable {E : Geo} {b : GRW} {pr : Set Nat.Primes}
variable {I : Type} {u : Ultrafilter I} {K : I → NF} {n : I → ℕ} {C : ℝ}
variable {H : ∀ i, Hub C (b.scale (K i)) (K i)} {M : Initial u H b.W}

/-- Common hypotheses for the indexing construction. -/
structure Ready (E : Geo) (pr : Set Nat.Primes) (n : I → ℕ)
    (M : Initial u H b.W) (σ : SpecSet M.a.L) : Prop where
  primes : ∀ p ∈ pr, 2 < p.val
  high : High u K n
  crit : FirstCriterion M.r₁ n (generator E H) σ.flag

/-- Projection from initial to residual, with comparison matrix
and transport of raw cuts. -/
structure Route (E : Geo) (n : I → ℕ) (M : Initial u H b.W)
    (ξ : b.Index pr) (c : Chart (Fin b.g))
    (R : Residual u H c (b.state ξ).2) where
  valid : b.Valid ξ
  agree : c.A = (b.state ξ).1
  width_le : (b.state ξ).2 ≤ b.W
  proj : M.a.Surj R.a
  prim (p : pr) (t : ℝ) :
    proj.push (M.prim p t) ≤ R.prim p (t - ξ.2 p)
  mat : TinyMatrix u K (fun i => b.coord (K i)) (fun i => c.coord (K i))
  cross : ∀ᶠ i in u, Crossing E ξ c (n i) (mat.a i) (mat.r i)
  raw {B : Box} {s : ℕ → Script (Fin b.g) B} {z : Tint}
    (ho : ∀ᶠ i in u, (s (n i)).Over E z (K i))
    (hf : ∀ᶠ i in u, (s (n i)).spread.Fits (b.state ξ).2) (e : ℝ) :
    proj.push (M.r₁.lim fun i => (s (n i)).raw E (H i) b.W z e) =
      R.r₁.lim fun i => castRaw (H i) E (mat.a i) (mat.r i) (b.state ξ).2 (s (n i)) z e

variable {σ : SpecSet M.a.L} {ξ : b.Index pr} {c : Chart (Fin b.g)}

open Topology in
private theorem exists_matrix [GeometryAPI]
    (hh : High u K n) (hξ : b.Valid ξ) (hc : c.A = (b.state ξ).1) :
    ∃ mat : TinyMatrix u K (fun i => b.coord (K i)) (fun i => c.coord (K i)),
      ∀ᶠ i in u, Crossing E ξ c (n i) (mat.a i) (mat.r i) := by
  have he : c.A + WallExp.weight ξ.1 = b.base.1 := by
    rw [hc, GRW.state, Prod.fst_sub, TIndex.deg_fst, sub_add_cancel]
  obtain ⟨d, _, h⟩ := GeometryAPI.gateway E c ξ.1.support ξ.1
    (fun w _ => hξ.1.1 w) (by simp_rw [← Col.sq_eq, Wall.sq_col]; exact he)
  choose F hF using h
  choose! A hA using fun i => hF (n i) (K i)
  have ev := (hh.nf F).mono hA
  let r (i : I) := d / (L (n i) : ℝ)^2
  have hr : Tendsto r u (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide)).comp
      (tendsto_real_L.comp hh.tendsto))
  exact ⟨⟨A, r, hr, ev.mono fun _ hi => hi.price, ev.mono fun _ hi => hi.inj⟩,
    ev.mono fun _ hi => ⟨_, rfl, hi⟩⟩

section
variable [UFree u] (h : Ready E pr n M σ)
include h

theorem Ready.initial (w : ℝ) : Nonempty (Initial u H w) :=
  ⟨tapeLim H _ w h.high.exhausts (fun _ => b.mass_pos)
    (tendsto_const_nhds.congr fun _ => (b.mass_mul_vol _).symm)⟩

theorem Ready.residual (c : Chart (Fin b.g)) (w : ℝ) : Nonempty (Residual u H c w) :=
  ⟨tapeLim H _ w h.high.exhausts (fun _ => b.mass_pos)
    (tendsto_const_nhds.congr fun _ => (c.mass_mul_vol _).symm)⟩

variable [GeometryAPI] [TapeProjAPI] [Hub.RepAPI] [Hub.VDownAPI]

theorem Ready.route (hξ : b.Valid ξ) (hc : c.A = (b.state ξ).1)
    (R : Residual u H c (b.state ξ).2) :
    Nonempty (Route E n M ξ c R) := by
  let mid (w : ℝ) := (h.initial w).some
  let w := (b.state ξ).2
  let N := mid w
  obtain ⟨P, it⟩ := Itinerary.exists_itinerary M N mid hξ.1.2 rfl
  obtain ⟨mat, hc'⟩ := exists_matrix (E := E) h.high hξ hc
  refine ⟨⟨hξ, hc, it.le, (mat.proj N R).comp P, ?_, mat, hc', ?_⟩⟩
  · intro p t
    rw [Ambient.Surj.comp_push, it.prim]
    exact mat.proj_push_prim_le N R p _
  · intro B s z ho hf e
    rw [Ambient.Surj.comp_push, it.raw ho hf]
    refine Eq.trans (congrArg _ (N.r₁.lim_congr ?_))
      (mat.proj_push_lim N R fun i => (s (n i)).raw E (H i) (w + mat.r i) z e)
    filter_upwards [ho, hf, mat.price] with i ho hf hp
    exact (Script.raw_ident (H i) ho hf (le_add_of_nonneg_right hp.nonneg) e).symm

end

variable {B : Box} {z : Tint} {R : Residual u H c (b.state ξ).2}

/-- Readout of a script available on a tail. -/
private def Readout (E : Geo) (n : I → ℕ) (M : Initial u H b.W)
    (s : ℕ → Script (Fin b.g) B) (z : Tint) (f : F M.a.L) : Prop :=
  (∀ᶠ i in u, (s (n i)).Over E z (K i)) ∧
  Slices f (fun e => M.r₁.lim fun i => (s (n i)).raw E (H i) b.W z e)

namespace Route

private theorem project (r : Route E n M ξ c R)
    {s : ℕ → Script (Fin b.g) B} {f : F M.a.L}
    (hr : Readout E n M s z f)
    (hf : ∀ᶠ i in u, (s (n i)).spread.Fits (b.state ξ).2) :
    Slices (r.proj.flag f) (fun e => R.r₁.lim fun i =>
      castRaw (H i) E (r.mat.a i) (r.mat.r i) (b.state ξ).2 (s (n i)) z e) := by
  simp_rw [← r.raw hr.1 hf]
  exact hr.2.push r.proj.isPush

private theorem slices_subprofile (β : Fin b.g → ℝ) (S) (p) :
    Slices (subprofile E R B z β S p)
      (fun e => R.r₁.lim fun i =>
        ((H i).vdown E (c.layout (K i)) (b.state ξ).2 B z p).cut (partialTest B.h β S e)) := by
  refine Slices.of_scut (DownRep.profile_nonneg ..) (fun _ he => ?_)
  exact DownRep.scut_flag _ (profileScore_antitone ..) he

variable [Hub.RepAPI] [Hub.VDownAPI]
  (h : Ready E pr n M σ)
include h

private theorem readout [Hub.ProbeAPI] {s : ℕ → Script (Fin b.g) B}
    (ha : ∀ j, (s j).Alg E) (hs : ∀ j, (s j).Pos) (hf : ∀ j, (s j).spread.Fits b.W)
    {A : ℝ} (hA : 0 ≤ A) (hb : ∀ j, ∀ x ∈ (s j).points, (s j).d x ≤ A)
    (z : Tint) :
    ∃ f, σ.flag f ∧ Readout E n M s z f := by
  obtain ⟨f, hf, hr⟩ := Script.slices h.high h.crit ha hs hf hA hb z
  exact ⟨f, hf, Script.eventually_over h.high ha z, hr⟩

section Profile
variable (r : Route E n M ξ c R)
  (hu : B.m ≤ (b.state ξ).2)
  {β : Fin b.g → ℝ} (hb : ∀ i, 0 < β i) (he : c.M = 1 ∨ ∀ j k, β j = β k)
  (S : Finset (Fin b.g)) {p : Fin b.g → Pt} (hp : ∀ i, p i ∈ Algebraic E)
  {f : F M.a.L}
include hu hb he hp

private theorem le_profile {P : ℕ → Finset (Fin b.g → Pt)}
    (hr : Readout E n M (fun j => Script.profile B (P j) β) z f)
    (hloc : ∀ j, ∀ x ∈ P j, ∀ i ∈ S, c.act x i = p i) :
    r.proj.flag f ≤ subprofile E R B z β S p := by
  refine (r.project hr (.of_forall fun _ => Spread.same_fits hu)).le_of_lt
    (slices_subprofile ..) fun _ _ hs hst => R.r₁.lim_mono ?_
  filter_upwards [r.cross, hr.1, h.high.exhausts.defined_all hp] with i hc ho hp
  exact cast_le_same (H i) hc ho (Script.profile_pos hb) he (Spread.same_fits hu)
    (Script.profile_upper hb r.valid.1 hs.le hst S _) rfl (partialTest_dep S hb hs.le) hp (hloc _)

private theorem profile_le {G : ℕ → Fin b.g → Finset Pt}
    (hr : Readout E n M (fun j => Script.profile B (lifts c (G j)) β) z f)
    (ha : ∀ j, AllIn (G j) (Algebraic E)) (hf : ∀ j, Fills S (L j ^ 3) (G j))
    (hpg : ∀ j, ∀ i ∈ S, p i ∈ G j i) :
    subprofile E R B z β S p ≤ r.proj.flag f := by
  refine (slices_subprofile ..).le_of_lt
    (r.project hr (.of_forall fun _ => Spread.same_fits hu))
    fun _ _ hs hst => R.r₁.lim_mono ?_
  have ht := (hs.trans hst).le
  have hl := Script.eventually_profile_lower B hb r.valid.1 ht hst S c.spans
  filter_upwards [r.cross, hr.1, h.high.exhausts.defined_all hp, eventually_allIn h.high ha,
    h.high.tendsto.eventually hl] with i hc ho hp hg hl
  exact le_cast (H i) hc ho (Script.profile_pos hb) he (Spread.same_fits hu) (hl _)
    (partialTest_dep S hb ht) hu (pow_pos (L_pos _) _) (hf _) hg (fun _ h => h) hp (hpg _)

/-- Profile lemma (for one tint, using vertical labels). -/
theorem profile [Hub.ProbeAPI] (z : Tint) :
    ∃ f, 0 ≤ f ∧ σ.flag f ∧
      r.proj.flag f = subprofile E R B z β S p ∧
      ∀ {ξ' : b.Index pr} {c' R'} (r' : Route E n M ξ' c' R')
        (_hu' : B.m ≤ (b.state ξ').2)
        (_he' : c'.M = 1 ∨ ∀ j k, β j = β k)
        (S' : Finset (Fin b.g)) (p' : Fin b.g → Pt) (_hp' : ∀ j, p' j ∈ Algebraic E)
        (_h : ∀ x, (∀ j ∈ S, c.act x j = p j) → ∀ j ∈ S', c'.act x j = p' j),
        r'.proj.flag f ≤ subprofile E R' B z β S' p' := by
  choose G ha hf hm using fun j => exists_profile_array S p hp (L j ^ 3)
  obtain ⟨f, hf', hr⟩ := readout h (s := fun j => Script.profile B (lifts c (G j)) β)
    (fun j _ hx => (ha j).lift hx) (fun _ => Script.profile_pos hb)
    (fun _ => Spread.same_fits (hu.trans r.width_le)) B.pos.le (fun _ _ _ => le_rfl) z
  have hloc j x (hx : x ∈ lifts c (G j)) i (hi : i ∈ S) : c.act x i = p i := by
    simpa only [hm j i hi, Finset.mem_singleton] using mem_lifts.mp hx i
  refine ⟨f, hr.2.nonneg, hf', le_antisymm (r.le_profile h hu hb he S hp hr hloc)
    (r.profile_le h hu hb he S hp hr ha hf (fun j i hi => by simp [hm j i hi])), ?_⟩
  intro ξ' c' R' r' hu' he' S' p' hp' h'
  exact r'.le_profile h hu' hb he' S' hp' hr (fun j x hx => h' x (hloc j x hx))

end Profile

section Patch

/-- Guard condition on a detecting cut. An index covering the bills
plus T on the lift sets has this cut contained in every kernel. -/
def Guarded (E : Geo) (n : I → ℕ) (M : Initial u H b.W) (ξ : b.Index pr)
    (c : Chart (Fin b.g)) (G : ℕ → Fin b.g → Finset Pt) (T : ℝ) (x : M.a.L) : Prop :=
  ∀ {ξ' : b.Index pr} {c' R'} (r' : Route E n M ξ' c' R'),
    (∀ᶠ j in atTop, ∀ y ∈ lifts c (G j), T + bill ξ j y ≤ bill ξ' j y) →
      x ≤ r'.proj.ker

variable (r : Route E n M ξ c R)
  {G : ℕ → Fin b.g → Finset Pt} {T : ℝ} (ht : 0 < T)
include r ht

private theorem upper {f}
    (hr : Readout E n M (fun j => Script.patch B ξ j T (lifts c (G j))) z f) :
    Guarded E n M ξ c G T (scut f 0) := by
  intro ξ' c' R' r' hcov
  have hf := h.high.tendsto.eventually (Spread.eventually_tall_fits B r'.valid.2.2)
  rw [← r'.proj.push_eq_bot, ← r'.proj.scut_flag]
  refine bot_unique ((r'.project hr hf).scut_le_of_slices le_rfl fun _ he =>
    le_trans (R'.r₁.lim_mono ?_) R'.r₁.lim_bot.le)
  filter_upwards [r'.cross, hr.1, hf, h.high.tendsto.eventually hcov] with i hc ho hf hcov
  exact cast_le (H i) hc ho (Script.patch_pos r.valid.1 ht) (.inr (fun _ _ => rfl)) hf
    (Script.patch_upper r.valid.1 ht _ hcov he)
    (fun _ _ _ _ => (DownRep.cut_bot _).le)

variable [Hub.CellAPI] {S : Finset (Fin b.g)}
  (hg : ∀ j, Patched E S j (G j)) (hS : S.card ≤ 2)
  (ha : ∀ i ∈ S, T ≤ c.spans i)
include hg hS ha

private theorem lower (hu : B.m ≤ (b.state ξ).2) {f}
    (hr : Readout E n M (fun j => Script.patch B ξ j T (lifts c (G j))) z f) :
    limPatch R.r₁ (fun i => c.layout (K i)) E n B z S G T ≤ r.proj.push (scut f 0) := by
  rw [← r.proj.scut_flag]
  refine limPatch_le R.r₁ _ h.high hu hg hS (fun i => c.mass_mul_vol (K i)) ht ha
    (fun t _ hlt => ?_)
  obtain ⟨e, he, hl⟩ := Script.eventually_patch_lower B r.valid.1 ht hlt S c.spans
  refine le_trans ?_ ((r.project hr (.of_forall fun i =>
    Spread.tall_fits_full hu (n i))).le_scut le_rfl he)
  refine R.r₁.lim_mono ?_
  filter_upwards [r.cross, hr.1, eventually_allIn h.high (fun j => (hg j).alg),
    h.high.tendsto.eventually hl] with i hc ho hg' hl
  exact patch_le_cast (H i) hc ho (Script.patch_pos r.valid.1 ht) (.inr (fun _ _ => rfl))
    (Spread.tall_fits_full hu _) (hl _) hu (hg _).fills hg' (fun _ h => h)

variable [Hub.ProbeAPI]

/-- Detecting a patch. -/
theorem detect (hu : B.m ≤ (b.state ξ).2) (z : Tint) :
    ∃ x, σ.cut x ∧ Guarded E n M ξ c G T x ∧
      limPatch R.r₁ (fun i => c.layout (K i)) E n B z S G T ≤ r.proj.push x := by
  obtain ⟨A, hA, hb⟩ := bill_bounded r.valid.1
  obtain ⟨f, hf, hr⟩ := readout h (s := fun j => Script.patch B ξ j T (lifts c (G j)))
    (fun j _ hx => (hg j).alg.lift hx)
    (fun _ => Script.patch_pos r.valid.1 ht)
    (Spread.tall_fits_full (hu.trans r.width_le))
    (add_nonneg ht.le hA) (fun j x _ => add_le_add le_rfl (hb j x)) z
  exact ⟨_, σ.cut_scut hf 0, r.upper h ht hr, r.lower h ht hg hS ha hu hr⟩

/-- Detecting the patch fraction of the total rank. -/
theorem detect_fraction :
    ∃ x, σ.cut x ∧ Guarded E n M ξ c G T x ∧
      (b.state ξ).rank * fraction c.spans S T ≤ len (r.proj.push x) := by
  obtain ⟨B, hu⟩ : ∃ B : Box, B.m = (b.state ξ).2 :=
    ⟨⟨default, _, div_pos r.valid.2.2 (Band.ell_pos default)⟩,
      div_mul_cancel₀ _ (Band.ell_pos default).ne'⟩
  obtain ⟨i, _⟩ := (h.high.tendsto.eventually (eventually_ge_atTop 0)).exists
  let F := K i
  choose x hx hd hp using fun g : F.Gal => r.detect h ht hg hS ha hu.le ⟨F, g⟩
  refine ⟨_, σ.cut_iSup x hx, fun r' hcov => iSup_le fun g => hd g r' hcov, ?_⟩
  have he : (b.state ξ).rank = c.A.det * B.m := by
    rw [State.rank, ← r.agree, c.pd.delta, hu, max_eq_left r.valid.2.2.le]
  rw [r.proj.push_iSup, he, ← len_limPatch_all R.r₁ _ h.high hu.le hg hS
    (fun i => c.mass_mul_vol (K i)) ht ha F]
  exact len_mono (iSup_mono hp)

end Patch
end Route
end OAI.NumberTheory.BSD.C04.First
