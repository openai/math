module

public import OAI.NumberTheory.BSD.Central.Arith.Defs
public import OAI.NumberTheory.BSD.Central.Arith.Projects
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.Central.Arith.Eval
public import OAI.NumberTheory.BSD.C03.Coord.Place
import OAI.NumberTheory.BSD.Central.Arith.Cp
import OAI.NumberTheory.BSD.C03.Lit.Budget
public import OAI.NumberTheory.BSD.C03.Coord.Local
import OAI.NumberTheory.BSD.C03.Coord.Red
import OAI.NumberTheory.BSD.C03.Lit.Approx
import OAI.NumberTheory.BSD.C03.Place.Coprime
import OAI.NumberTheory.BSD.C03.Form.TwistMaps

/-!
# Sectors for regions

Region inclusion yields sector projectors. Partitioning into places
of a number field gives splittings (also for extensions).

For an arithmetic system and a local evaluation on a finite rational
place we construct a world selecting the same sectors, at once for all
regions within the place.
-/

open OAI.NumberTheory.ShaFiniteness Stage Obj
noncomputable section
public section

namespace OAI.NumberTheory.BSD

open Lit AC

theorem AC.BarePlace.Branch.refl {A : AC} (v : A.BarePlace) : v.Branch v :=
  ⟨Unit, inferInstance, fun _ => v, (), ⟨fun _ => .refl _,
    fun _ _ h => False.elim (h (Subsingleton.elim ..)), by simp⟩, rfl⟩

variable {Ω F K : Amb} [NumberField F] [NumberField K] {p : Option Nat.Primes}

theorem Spot.region_le_restrict (v : Spot F p) (h : F ≤ Ω) (k : K ≤ F) :
    v.region h ≤ (v.restrict k).region (k.trans h) :=
  v.budget_le_restrict h k

namespace AC.Coord

variable {A : AC} [A.Tensor] (c : A.Coord Ω) [c.HasPlaces] {r q : Region Ω}

theorem each_here (h : q ≤ r) : (c.here r).Each (c.here q) := by
  intro t ht X M
  rw [c.shift_here, c.shift_here]
  exact Form.twist_le_twist (c.line_mono (smul_le_smul_of_nonpos_left h ht)) le_rfl

private theorem exists_diff (h : q < r) :
    ∃ s : Region Ω, s ≤ r ∧ (∀ w, w ∈ q → w ∉ s) ∧ s.budget = r.budget - q.budget := by
  have disj {w} (hw : w ∈ q) : (r.budget - q.budget) w = 0 := by
    rw [Budget.sub_apply, Region.budget_mem hw, Region.budget_mem (Region.le_iff.mp h.le hw), sub_self]
  let s : Region Ω := {
    budget := r.budget - q.budget
    bits w := by
      by_cases hw : w ∈ q
      · exact .inl (disj hw)
      rw [Budget.sub_apply, Region.budget_notMem hw, sub_zero]
      exact r.bits w
    exists_one := by
      have hn := h.not_ge
      rw [Region.le_iff] at hn
      push Not at hn
      obtain ⟨w, hr, hq⟩ := hn
      exact ⟨w, by rw [Budget.sub_apply, Region.budget_mem hr, Region.budget_notMem hq, sub_zero]⟩
  }
  exact ⟨s, sub_le_self _ q.nonneg,
    fun _ hq hs => zero_ne_one ((disj hq).symm.trans hs), rfl⟩

theorem branch_here (h : q ≤ r) : (c.here r).Branch (c.here q) := by
  rcases h.eq_or_lt with rfl|hlt
  · exact .refl _
  obtain ⟨s, hs, hdisj, hbudget⟩ := exists_diff hlt
  refine ⟨Bool, inferInstance, fun b => c.here (if b then q else s), true, ⟨?_, ?_, ?_⟩, rfl⟩
  · rintro (_|_)
    · exact c.each_here hs
    · exact c.each_here h
  · rintro (_|_) (_|_) hn
    · contradiction
    · exact (c.coprime_here hdisj).symm
    · exact c.coprime_here hdisj
    · contradiction
  · simp [n_here, hbudget]

theorem splits (h : F ≤ Ω) (p) :
    (c.place p).Splits (fun v : Spot F p => c.loc v h) where
  each v := c.each_here (v.region_le_rat h)
  pairwise _ _ hne := c.coprime_loc hne h
  wt := by simp [c.n_loc, c.n_place]

theorem splits_restrict (h : F ≤ Ω) (k : K ≤ F) (u : Spot K p)
    [Fintype {v : Spot F p // v.restrict k = u}] :
    (c.loc u (k.trans h)).Splits
      (fun v : {v : Spot F p // v.restrict k = u} => c.loc v.val h) where
  each := by
    rintro ⟨v, rfl⟩
    exact c.each_here (v.region_le_restrict h k)
  pairwise _ _ hne := c.coprime_loc (fun h => hne (Subtype.ext h)) h
  wt := by
    classical
    simp only [c.n_loc]
    convert u.sum_weight_restrict k using 1
    exact (Finset.sum_subtype _ (by simp) Spot.weight).symm

section
variable {X Y : Space} {f : X.Mat Y} (t : ℝ)

/-- See also `Coord.Red`. -/
theorem approx_localCost (h : X.grade = Y.grade) (hf : f.LocalCost r 0) :
    ∃ g : X.Mat Y, g.Good Ω ∧ g.LocalCost r 0 ∧ (f - g).LocalCost r (-t) := by
  obtain ⟨g, hg, e⟩ := hf.approx ((-t) ⊓ 0) h
  refine ⟨g, hg, ?_, e.mono inf_le_left⟩
  simpa only [sub_sub_cancel] using hf.sub (e.mono inf_le_right)

variable (hr : q ≤ r)
include hr

open BarePlace in
theorem down_lmap (h : X.grade = Y.grade) (hf : f.LocalCost r 0) :
    (c.here r).down (c.here q) t (c.obj Y).obj ∘ₒ c.lmap r t f =
      c.lmap q t f ∘ₒ (c.here r).down (c.here q) t (c.obj X).obj := by
  obtain ⟨g, hg, hg0, e⟩ := approx_localCost t h hf
  have m := c.models_approx hf hg hg0 e
  have n := c.models_approx (hf.anti hr) hg (hg0.anti hr) (e.anti hr)
  obtain ⟨L, a, b, s, ha⟩ := m.span
  rw [← Hom.cancel_right ha.2, Hom.assoc, Hom.assoc, m.pre a b s,
    Rmap, Rmap, (c.each_here hr).down_natural, (c.each_here hr).down_natural,
    ← Hom.assoc, n.pre a b s]

theorem block_lmap (h : X.grade = Y.grade) (hf : f.LocalCost r 0) :
    (c.here r).block (c.here q) (c.lmap r t f) = c.lmap q t f :=
  ((c.branch_here hr).block_eq_iff _ _).mpr (c.down_lmap t hr h hf)

theorem block_lscalar {s} (hs : (Space.Mat.scalar .unit s).LocalCost r 0) :
    (c.here r).block (c.here q) (c.lscalar r t s) = c.lscalar q t s := by
  have m := c.branch_here hr
  rw [lscalar, lscalar, m.block_comp, m.block_comp, m.block_red, m.block_red, c.block_lmap t hr rfl hs]

theorem down_lscalar {s} (hs : (Space.Mat.scalar .unit s).LocalCost r 0) :
    (c.here r).down (c.here q) t A.unit.obj ∘ₒ c.lscalar r t s =
      c.lscalar q t s ∘ₒ (c.here r).down (c.here q) t A.unit.obj :=
  ((c.branch_here hr).block_eq_iff _ _).mp (c.block_lscalar t hr hs)

end

end AC.Coord

namespace ArithSys

variable (S : ArithSys)

theorem projects (v : Spot F p) : (S.rat p).Projects (S.spot v) :=
  ⟨(S.branch v).each, S.down_spec v⟩

theorem branch_restrict (v : Spot F p) (k : K ≤ F) :
    (S.spot (v.restrict k)).Branch (S.spot v) :=
  S.coord.branch_here (v.region_le_restrict le_top k)

theorem projects_restrict (v : Spot F p) (k : K ≤ F) :
    (S.spot (v.restrict k)).Projects (S.spot v) :=
  (S.projects _).fork (S.projects v) (S.branch_restrict v k).each

theorem splits_restrict (k : K ≤ F) (u : Spot K p)
    [Fintype {v : Spot F p // v.restrict k = u}] :
    (S.spot u).Splits (fun v : {v : Spot F p // v.restrict k = u} => (S.spot v.val).toBarePlace) :=
  S.coord.splits_restrict le_top k u

open BarePlace RankCircuits EC

/-- All local weight lies over a given world. -/
structure WorldOver (p : Nat.Primes) (ω : (S.place p).Eval) (w : ℂ ≃+* Cp p) : Prop where
  wt_ker_down {r} (hr : r ≤ .rat (some p)) (hw : World.fin w ∈ r) (t) (X : S.A.C.Obj) :
    ω.slice.wt ((S.place p).down (S.coord.here r) t X).ker.sub = 0

theorem exists_worldOver [EvalGap] (p : Nat.Primes) (ω : (S.place p).Eval) :
    ∃ w, S.WorldOver p ω w := by
  have step (F : Amb) [NumberField F] :=
    ω.selects_exists (S.splits F (some p))
  choose v hv using step
  obtain ⟨w, hw⟩ := exists_cp_spot_limit v
  refine ⟨w, ⟨fun {r} hr hrw t X => ?_⟩⟩
  obtain ⟨F, _, hvw⟩ := hw r hrw
  exact ((hv F).of_each (S.coord.each_here hvw)).len_ker_down (S.coord.branch_here hr) t X

end ArithSys
end OAI.NumberTheory.BSD
