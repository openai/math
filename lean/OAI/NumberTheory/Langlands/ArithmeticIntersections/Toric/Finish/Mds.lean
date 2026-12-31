module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Finish.Stock.Price
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups
public import OAI.NumberTheory.Langlands.Finset.Direct
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.NumberTheory.Langlands.PlacesBasic
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.SatMonoReduce
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp

/-!
# Independence over unramified sectors
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Finish
open Mixed Filter
open scoped Ac
open Arith
open scoped Topology RankMetric

lemma push_sum {C : Ac} [Abel C] {X Y : C} (g : Mor X Y)
    {α : Type} (f : Finset α) (a : α → Sb X) :
    g.push (f.sup a) = f.sup fun i => g.push (a i) := by
  classical
  induction f using Finset.induction_on <;> simp_all [Mor.push_sup,Mor.push_bot]

lemma push_indep {C : Ac} [Abel C] {X Y : C} {g : Mor X Y} (hg : g.Monic)
    {α : Type} (f : Finset α) (a : α → Sb X) :
    f.SupIndep (fun i => g.push (a i)) ↔ f.SupIndep a := by
  simp only [Finset.SupIndep,disjoint_iff,← push_sum,← hg.push_inf]
  rw [← Mor.push_bot g]
  simp only [hg.push_injective.eq_iff]

lemma indep_limit {α L : Type} [Lattice L] [OrderBot L] [MetricSpace L]
    [Ranked L] [RankMetric L] {f : Finset α} {a : ℕ → α → L} {b : α → L}
    (ha : ∀ n, f.SupIndep (a n)) (lim : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i))) :
    f.SupIndep b := by
  classical
  have g (t : Finset α) : Tendsto (fun n => t.sup (a n)) atTop (𝓝 (t.sup b)) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert _ _ _ ih => simpa using (lim _).sup_nhds ih
  intro t ht i hi no
  exact disjoint_iff.mpr (tendsto_nhds_unique ((lim i).inf_nhds (g t)) (tendsto_const_nhds.congr
    fun n => (disjoint_iff.mp (ha n ht hi no)).symm))

abbrev sp {R : Arith} (v : R.Place) (x y : ℝ) {A : R.Bundle} := v.canSpec.sp x y A
abbrev spot (B : Base) {F : LField} (v : FinPlace F) := B.place F (.finite v)

namespace Stock

variable {B : Base} [B.Valid] (s : Stock B)
variable {a b : Shape} {I K : Box 0.54} {i : ℕ} {P Q : Site} {k d u w : ℝ}

variable (v : B.R.Place) (x y : ℝ)

abbrev rEv (a I w) := (v.reduce x y).map ((s.tape a).ev I w)
abbrev rRad (a q I u w) := (v.reduce x y).map ((s.tape a).radS q I u w)
abbrev rRes (a I K w) := (v.reduce x y).map ((s.tape a).res I K w)

lemma ev_monic (a) (hw : I.mass < w) : (s.rEv v x y a I w).Monic :=
  ((s.laws a).ev_sat hw).reduce_monic ..

lemma res_monic (a) (le : K ≤ I) (w) : (s.rRes v x y a I K w).Monic :=
  ((s.laws a).res_sat w le).reduce_monic ..

variable {v} {q : Nat.Primes}

lemma rad_iso (away : (B.prime q).Coprime v) (a I) (le : u ≤ w) :
    (s.rRad v x y a q I u w).IsIso := ((s.laws a).sharp q I le).away away x y

variable [HaveCanSpec]

lemma ev_sp (a) (hw : I.mass < w) (z : (s.S a I w).Cut) :
    (s.rEv v x y a I w).push (sp v x y z) =
      sp v x y ((s.ev a I w).push z) :=
  v.canSpec.push_sp_sat _ _ _ _ ((s.laws a).ev_sat hw) _

lemma res_sp (a) (le : K ≤ I) (z : (s.S a K w).Cut) :
    (s.rRes v x y a I K w).push (sp v x y z) =
      sp v x y ((s.res a I K w).push z) :=
  v.canSpec.push_sp_sat _ _ _ _ ((s.laws a).res_sat w le) _

lemma rad_sp (away : (B.prime q).Coprime v)
    {z : (s.tape a).CutFam I} (inv : z.Invariant) (le : u ≤ w) :
    (s.rRad v x y a q I u w).push (sp v x y (z w)) = sp v x y (z u) := by
  have h := v.canSpec.push_sp_le x y _ _ _ (inv q le).le
  refine eq_of_le_of_rk_ge h ((B.R.deg_push_of_monic
    (s.rad_iso x y away a I le).monic _).trans ?_).ge
  change rk (sp v x y (z w)) = rk _
  rw [v.canSpec.rk_sp,v.canSpec.rk_sp, ← inv q le]
  congr 1
  exact ((len _).sb_push_monic ((s.laws a).radSG_iso q I le).monic _).symm

end Stock

lemma away_prime (B : Base) [B.Valid] (p : Nat.Primes) : ∃ q, (B.prime q).Coprime (B.prime p) := by
  obtain ⟨q,h⟩ := exists_ne p
  exact ⟨_,B.coprime_prime h⟩

lemma away (B : Base) [B.Valid] [B.R.GroupingKit] {F : LField} (v : FinPlace F) :
    ∃ q, (B.prime q).Coprime (spot B v) := by
  obtain ⟨q,h⟩ := away_prime B v.p
  exact ⟨q, (((B.groups_prime F v.p).api.coprime_iff _).mp h.symm ⟨v,rfl⟩).symm⟩

/-- Sector where triangle laws hold. -/
structure Lens where
  F : GField
  v : FinPlace F
  hp : 5 ≤ v.p.val
  ram : v.ramIdx ℚ = 1

abbrev Lens.loc (l : Lens) (B : Base) := spot B l.v
abbrev Lens.ok (l : Lens) (P : Site) := P.Over l.F.toLField
abbrev Lens.sep (l : Lens) (P Q : Site) := Site.dist l.v P Q = 1

namespace Stock

open Langlands

variable {B : Base} [B.Valid] (s : Stock B)
variable {a b : Shape} {I K : Box 0.54} {i : ℕ} {P Q : Site} {k d u w : ℝ}
variable [Arith.HaveCanSpec] [B.R.GroupingKit]

lemma lens_indep (l : Lens) {x y : ℝ} (h : x ≤ y) (a : Shape) (I w i)
    (f : Finset Site) (D : Site → ℝ)
    (over : ∀ P ∈ f, l.ok P) (sep : (f : Set Site).Pairwise l.sep)
    (total : (∑ P ∈ f, a.frac i (D P)) ≤ 1) :
    f.SupIndep fun P => sp (l.loc B) x y (s.M a I i P (D P) w) := by
  let loc := l.loc B
  refine indep_limit (a := fun n P => sp loc x y (s.E a I i P (n+1) (D P) w)) ?_
    (fun P => ((loc.canSpec.continuous_sp ..).tendsto _).comp (s.tendsto_M ..))
  intro n
  obtain ⟨q,hq⟩ := away B l.v
  let k : ℝ := n+1
  have hk : 0 < k := by unfold k; positivity
  have ev := ((eventually_gt_atTop I.mass).and (eventually_ge_atTop w)).and
    ((eventually_all_finset f).mpr fun P hp =>
      (fits a I.band i (over P hp) hk (D P)).and (s.eq_pull a I i P hk (D P)))
  obtain ⟨u,⟨hu,le⟩,g⟩ := ev.exists
  let z (v : ℝ) (P : Site) := sp loc x y (s.E a I i P k (D P) v)
  change f.SupIndep (z w)
  have tr : z w = fun P => (s.rRad loc x y a q I w u).push (z u P) :=
    funext fun P => (s.rad_sp x y hq (s.invariant a I i P hk (D P)) le).symm
  rw [tr]
  refine (push_indep (s.rad_iso x y hq a I le).monic _ _).mpr ?_
  apply (push_indep (s.ev_monic loc x y a hu) _ _).mp
  have t : f.SupIndep fun P => sp loc x y (s.T a u I.band i P k (D P)) :=
    fun t sub P hp no => disjoint_iff.mpr
      ((s.has.triangles _ _ (I.mass_pos.trans hu).le).sp_indep l.v f D trivial
        (fun Q hQ => (g Q hQ).1) l.hp l.ram h sep total P hp t sub no)
  refine t.antitone_fun fun P hp => ?_
  dsimp only [z]
  rw [s.ev_sp _ _ _ hu, (g P hp).2, Mor.push_pull]
  exact loc.canSpec.sp_mono _ _ _ inf_le_left

omit [HaveCanSpec] in
lemma lens_exists (f : Finset Site) :
    ∃ l : Lens, (∀ P ∈ f, l.ok P) ∧ (f : Set Site).Pairwise l.sep := by
  obtain ⟨n,hp⟩ := sites f id
  let F := (DyadRoot.cyclo n).toLField
  have a : ∀ᶠ v : FinPlace F in cofinite, ∀ P ∈ f, ∀ Q ∈ f, P ≠ Q → Site.dist v P Q = 1 := by
    simp only [eventually_all_finset]
    intro P h Q h'
    by_cases e : P = Q
    · simp [e]
    have g : P.det' F Q ≠ 0 := mt ((hp P h).det'_eq_zero (hp Q h')).mp e
    have t : (P.det' F Q : F) ≠ 0 := by exact_mod_cast g
    exact (Place.eventually_iff_finite.mp (Place.eventually_abv_eq_one t)).mono fun _ h _ => h
  have b : ∀ᶠ v : FinPlace F in cofinite, 5 ≤ v.p.val := by
    have t : Set.Finite {p : Nat.Primes | p.val < 5} :=
      (Set.finite_Iio 5).preimage Subtype.val_injective.injOn
    exact (t.biUnion (fun p _ => FinPlace.finite_over F p)).subset fun v hv =>
      Set.mem_biUnion (not_le.mp (show ¬ 5 ≤ v.p.val from hv)) rfl
  obtain ⟨v,hv,h⟩ := (b.and a).exists
  exact ⟨⟨_,v,hv,DyadRoot.ramIdx_cyclo v (by omega)⟩,hp,fun P g Q => h P g Q⟩

omit [HaveCanSpec] in
lemma lift_indep {L N α : Type} [Lattice L] [Lattice N] [Ranked L] [Ranked N]
    [BoundedOrder L] [BoundedOrder N] (r : RankMono L N)
    (zero : rk (⊥ : L) = 0) (pos : 0 < r.scale) (f : Finset α) (z : α → L)
    (h : f.SupIndep (fun P => r (z P))) : f.SupIndep z := by
  apply Finset.supIndep_of_sum_le_rk_sup zero
  rw [← mul_le_mul_iff_right₀ pos,Finset.mul_sum]
  simp only [← r.rk_apply]
  rw [← h.rk_sup (by rw [← r.map_bot, r.rk_apply,zero,mul_zero])]
  exact rk_mono (Finset.sup_le fun _ h => r.monotone (Finset.le_sup h))

lemma indep (a : Shape) (I w i) (f : Finset Site) (D : Site → ℝ)
    (total : (∑ P ∈ f, a.frac i (D P)) ≤ 1) :
    f.SupIndep fun P => s.M a I i P (D P) w := by
  obtain ⟨l,h,sep⟩ := lens_exists f
  refine lift_indep ((l.loc B).canSpec.spMono 0 1 (s.S a I w)) (Sb.rk_bot _) ?_ f _
    (s.lens_indep l zero_le_one a I w i f D h sep total)
  rw [Specialization.spMono_scale]
  exact mul_pos (l.loc B).weight_pos (by simp [width])

lemma mds (a : Shape) (I w i) (f : Finset Site) (D : Site → ℝ)
    (total : (∑ P ∈ f, a.frac i (D P)) ≤ 1) :
    rk (f.sup fun P => s.M a I i P (D P) w) =
      (s.S a I w).rank * ∑ P ∈ f, a.frac i (D P) := by
  rw [(s.indep a I w i f D total).rk_sup (Sb.rk_bot _),Finset.mul_sum]
  simp_rw [s.rank_M]

end Stock
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Finish
