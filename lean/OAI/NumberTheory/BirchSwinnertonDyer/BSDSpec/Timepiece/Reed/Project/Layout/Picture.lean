module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Project.Layout.Tube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.MassAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GaussAPI

/-! From lattice families to subobjects. Mass bounds and splitting law. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed

namespace Project.Layout

open _root_.CategoryTheory CategoryTheory Limits BSD Common.Hodge SharedCat P3 Jump Marker
open scoped Classical

variable {p : Nat.Primes} {C : Type 1} [SmallCategory C] [Abelian C]
  [Length C] [Length.Complete C] {M : Type} {L : Levels}
  {W : Windows p (len : C → ℝ) L} {τ : Tuning} {S : Stack (Cp p) M W}

variable (P : Layout τ S) {ι : Type}

variable {α : Type}

section Shrink
variable {u : Ultrafilter ℕ} {a : ι → Ori} {ε : ℝ}
  {X Y Z : ℕ → Mlat p ι}

def Shrink (u : Ultrafilter ℕ) (a : ι → Ori) (ε : ℝ) (X Y : ℕ → Mlat p ι) :=
  ∀ᶠ k in (u : Filter ℕ), ∀ r : LocalInt (Cp p),
    ↑(((k : ℕ) : ℝ) * ε) ≤ valp p r.val → ∀ f ∈ cube p a k ⊓ X k, r.val • f ∈ Y k

def Sums (u : Ultrafilter ℕ) (a : ι → Ori) (X Y Z : ℕ → Mlat p ι) :=
  ∀ᶠ k in (u : Filter ℕ),
    cube p a k ⊓ X k = (cube p a k ⊓ Y k) ⊔ (cube p a k ⊓ Z k)

theorem Shrink.sums {V W} (h : Sums u a X Y Z)
    (hy : Shrink u a ε Y V) (hz : Shrink u a ε Z W) :
    Shrink u a ε X (fun k => V k ⊔ W k) := by
  filter_upwards [h,hy,hz] with k hk hv hw r hr f hf
  rw [hk] at hf
  obtain ⟨f,hff,g,hg,rfl⟩ := Submodule.mem_sup.mp hf
  exact Submodule.mem_sup.mpr ⟨_, hv r hr _ hff, _, hw r hr _ hg, (smul_add ..).symm⟩

theorem Shrink.mass [Fintype ι] (hu : (u : Filter ℕ) ≤ atTop)
    (hε : 0 < ε) (h : Shrink u a (ε/2) X Y) (D) :
    limitMass u a D X ≤ limitMass u a D Y + ε := by
  refine le_of_tendsto_of_tendsto (tendsto_mass ..)
    ((tendsto_mass ..).add_const ε) ?_
  have ev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2/ε))
  filter_upwards [h, hu ev] with k hk hk'
  have hk' : 2 ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hk'
  let t := (k : ℝ) * (ε/2)
  let n := ⌈t⌉₊
  have hn : (n : ℝ) ≤ k * ε :=
    (Nat.ceil_lt_add_one (show 0 ≤ t by unfold t; positivity)).le.trans (by unfold t; linarith)
  let r : Cp p := (p.val : Cp p) ^ n
  have hv : valp p r = ↑(n : ℝ) := by simp [r, AddValuation.map_pow]
  have hr : ‖r‖ ≤ 1 := by rw [← valp_nonneg p, hv]; simp
  refine mass_shrink hε.le hr (hv.le.trans (WithTop.coe_le_coe.mpr hn)) ?_
  exact hk ⟨r,hr⟩ ((WithTop.coe_le_coe.mpr (Nat.le_ceil t)).trans hv.ge)

variable {A : Finset (Spot p ι)}

open MvPolynomial in
theorem shrink_bank (hε : 0 < ε)
    (hA : (A : Set _) ⊆ trials (tests u a X)) :
    Shrink u a ε X (bank a A) := by
  have ev : ∀ᶠ k in (u : Filter ℕ), ∀ s ∈ A, ∀ f ∈ cube p a k ⊓ X k, ∀ x ∈ s.q.1,
      ↑((k : ℝ) * (s.b - ε)) ≤ valp p (MvPolynomial.eval x f) := by
    rw [A.eventually_all]
    intro s hs
    obtain ⟨q,hq,h⟩ := hA hs
    have lt : s.b - ε < q.2 := (sub_lt_self _ hε).trans_le h.2
    filter_upwards [hq _ lt] with k hk f hf x hx using hk f hf x (h.1 hx)
  filter_upwards [ev] with k hk r hr f h
  rw [mem_bank]
  refine ⟨(cube p a k).smul_mem r h.1, fun s hs x hx => ?_⟩
  rw [smul_eq_C_mul, map_mul, eval_C, AddValuation.map_mul]
  refine le_trans ?_ (add_le_add hr (hk s hs f h x hx))
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  exact le_of_eq (by ring)

def zones (c : α → TriTest p ι) :=
  Set.range (fun i => (c i).q)

theorem levels_tests [Fintype ι] (hu : (u : Filter ℕ) ≤ atTop)
    (c : α → TriTest p ι) :
    zones c ⊆ tests u a (levels c) := by
  rintro _ ⟨i,rfl⟩
  exact tests_anti (Eventually.of_forall fun _ => inf_le_of_right_le (iInf_le _ i))
    ((c i).q_tests hu a)

theorem levels_shrink [Fintype ι] [Finite α] (hu : (u : Filter ℕ) ≤ atTop)
    (c : α → TriTest p ι) (a) (hε : 0 < ε) :
    ∃ A : Batch (zones c), Shrink u a ε (bank a A.val) (levels c) := by
  choose g hg h using fun i => (c i).finite_gauss a hε
  let := Fintype.ofFinite α
  let A := Finset.univ.biUnion g
  have ha : (A : Set _) ⊆ trials (zones c) := by
    intro s hs
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hs
    exact ⟨_, ⟨i,rfl⟩, hg i s hi⟩
  refine ⟨⟨A, ha⟩, ?_⟩
  filter_upwards [hu (eventually_all.mpr h)] with k hk r hr f hf
  refine (Submodule.mem_iInf _).mpr fun i => ?_
  have hx := hk i f hf.1 fun d hd => by
    exact ((mem_bank ..).mp hf.2).2 d (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hd⟩)
  rw [Tri.mem_level] at hx
  rw [TriTest.level, Tri.mem_level]
  intro j
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, AddValuation.map_mul]
  refine le_trans ?_ (add_le_add hr (hx j))
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  exact le_of_eq (by ring)

end Shrink

variable [Fintype ι] {D : L.Index}

def pic (D) (a : ι → Ori) (X) :=
  P.tube D a (tests τ.u a X)

variable {a : ι → Ori} {X Y Z : ℕ → Mlat p ι}
  {A B : Finset (Spot p ι)}

omit [Length.Complete C] in
theorem weight_le (h : ∀ ε, 0 < ε → Shrink τ.u a ε X Y) :
    P.weight D a X ≤ P.weight D a Y :=
  mul_le_mul_of_nonneg_right
    (le_of_forall_pos_le_add fun _ hε => Shrink.mass τ.large hε
      (h _ (half_pos hε)) D.dur) (P.wt_nonneg D)

theorem le_size_pic (ha : Independent a) (X) :
    P.weight D a X ≤ size (P.pic D a X) := by
  refine ge_of_tendsto ((continuous_size.tendsto _).comp
    (P.tube_limit D a (tests τ.u a X))) ?_
  refine Eventually.of_forall fun A => ?_
  rw [Function.comp_apply, P.size_plate D ha]
  exact P.weight_le fun _ hε => shrink_bank hε A.property

omit [Length.Complete C] in
theorem approx_weight {x} (h : ∀ ε, 0 < ε → x ≤ (limitMass τ.u a D.dur X + ε) * (P.wt D)) :
    x ≤ P.weight D a X := by
  have t : Tendsto (fun ε => (limitMass τ.u a D.dur X + ε) * (P.wt D)) (𝓝[>] 0)
      (𝓝 (P.weight D a X)) := by
    simpa [weight] using
      ((tendsto_const_nhds (x := limitMass τ.u a D.dur X)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := 0)))).mul_const (P.wt D)
  exact ge_of_tendsto t (mem_of_superset self_mem_nhdsWithin h)

theorem tube_zones_le (ha : Independent a) [Finite α] (c : α → TriTest p ι) :
    size (P.tube D a (zones c)) ≤ P.weight D a (levels c) := by
  refine P.approx_weight fun ε hε => ?_
  obtain ⟨A,h⟩ := levels_shrink τ.large c a (half_pos hε)
  refine (size_mono (P.tube_le A.property)).trans ?_
  rw [P.size_plate D ha]
  exact mul_le_mul_of_nonneg_right (h.mass τ.large hε D.dur) (P.wt_nonneg D)

theorem pic_levels (ha : Independent a) [Finite α] (c : α → TriTest p ι) :
    P.pic D a (levels c) = P.tube D a (zones c) :=
  eq_of_le_of_size_le (P.tube_anti (levels_tests τ.large c))
    ((P.tube_zones_le ha c).trans (P.le_size_pic ha _))

theorem size_pic (ha : Independent a) (hx : Replica τ.u a X) :
    size (P.pic D a X) = P.weight D a X := by
  refine le_antisymm ?_ (P.le_size_pic ha _)
  rcases le_or_gt D.dur 0 with hd|hd
  · refine (size_le_len _).trans ?_
    rw [W.length, le_antisymm hd D.dur_zero_le, mul_zero]
    exact mul_nonneg (ge_of_tendsto (tendsto_mass ..)
      (Eventually.of_forall fun _ => mass_nonneg _)) (P.wt_nonneg D)
  refine P.approx_weight fun ε hε => ?_
  obtain ⟨β,hβ,c,hc,h⟩ := hx D.dur hd ε hε
  have h0 : zones c ⊆ tests τ.u a X := by rintro _ ⟨i,rfl⟩; exact hc i
  exact le_trans (size_mono (P.tube_anti h0)) ((P.tube_zones_le ha c).trans
    (mul_le_mul_of_nonneg_right h (P.wt_nonneg D)))

section Split

omit [Length.Complete C] in
theorem weight_sup (D) (a : ι → Ori) (A B : Finset (Spot p ι)) :
    P.weight D a (fun k => bank a A k ⊔ bank a B k) +
      P.weight D a (bank a (A ∪ B)) ≤
    P.weight D a (bank a A) + P.weight D a (bank a B) := by
  simp only [weight, ← add_mul]
  refine mul_le_mul_of_nonneg_right (le_of_tendsto_of_tendsto
    ((tendsto_mass ..).add (tendsto_mass ..))
    ((tendsto_mass ..).add (tendsto_mass ..))
    (Eventually.of_forall fun k => ?_)) (P.wt_nonneg D)
  simp only [bank_union]
  exact mass_modular_le (bank_le _ k) (bank_le _ k)

variable (ha : Independent a) (h : Sums τ.u a X Y Z) (hx : Replica τ.u a X)

include ha h in
theorem size_plate_sup
    (hA : (A : Set _) ⊆ trials (tests τ.u a Y))
    (hB : (B : Set _) ⊆ trials (tests τ.u a Z))
    (hm : P.plate D a A ⊓ P.plate D a B = P.plate D a (A ∪ B)) :
    P.weight D a X ≤ size (P.plate D a A ⊔ P.plate D a B) := by
  have l := P.weight_sup D a A B
  rw [← P.size_plate D ha, ← hm, ← P.size_plate D ha, ← P.size_plate D ha,
    ← size_inf_add_size_sup, add_comm] at l
  refine le_trans ?_ ((add_le_add_iff_left _).mp l)
  exact P.weight_le fun _ hε =>
    Shrink.sums h (shrink_bank hε hA) (shrink_bank hε hB)

omit [Fintype ι] in
include h in
theorem tests_split :
    tests τ.u a X ⊆ tests τ.u a Y ∧ tests τ.u a X ⊆ tests τ.u a Z := by
  constructor
  · refine tests_anti ?_
    filter_upwards [h] with k hk
    exact le_trans (hk ▸ le_sup_left) (inf_le_right (a := cube p a k))
  · refine tests_anti ?_
    filter_upwards [h] with k hk
    exact le_trans (hk ▸ le_sup_right) (inf_le_right (a := cube p a k))

include ha h hx

theorem split_tall
    (hA : (A : Set _) ⊆ trials (tests τ.u a Y))
    (hB : (B : Set _) ⊆ trials (tests τ.u a Z))
    (ht : ∀ s ∈ B, (score P.κ a s).cost ≤ D.dur) :
    P.pic D a X ≤ P.plate D a A ⊔ P.plate D a B := by
  apply inf_eq_left.mp
  refine eq_of_le_of_size_le inf_le_left ?_
  rw [P.size_pic ha hx]
  refine ge_of_tendsto ((continuous_size.tendsto _).comp
    ((P.tube_limit D a (tests τ.u a X)).inf_nhds tendsto_const_nhds)) ?_
  refine Eventually.of_forall ?_
  rintro ⟨C,hC⟩
  have hm : P.plate D a (C ∪ A) ⊓ P.plate D a (C ∪ B) =
      P.plate D a ((C ∪ A) ∪ (C ∪ B)) := by
    rw [← P.plate_union D a C _ ht, ← inf_assoc,
      inf_eq_left.mpr (P.plate_anti D a Finset.subset_union_left), P.plate_union D a _ _ ht]
    congr 1; exact (by ext; simp; tauto)
  have c₁ := hC.trans (trials_mono (tests_split h).1)
  have c₂ := hC.trans (trials_mono (tests_split h).2)
  refine (P.size_plate_sup ha h (by rw [Finset.coe_union]; exact Set.union_subset c₁ hA)
    (by rw [Finset.coe_union]; exact Set.union_subset c₂ hB) hm).trans ?_
  exact size_mono (le_inf
    (sup_le (P.plate_anti D a Finset.subset_union_left) (P.plate_anti D a Finset.subset_union_left))
    (sup_le_sup (P.plate_anti D a Finset.subset_union_right) (P.plate_anti D a Finset.subset_union_right)))

theorem split_finite (A : Batch (tests τ.u a Y)) (B : Batch (tests τ.u a Z)) :
    P.pic D a X ≤ P.plate D a A.val ⊔ P.plate D a B.val := by
  obtain ⟨j,hj,eq,ht⟩ := P.plate_high D a B.val
  rw [pic, ← P.tube_short hj eq, ← P.plate_short hj eq a A.val,
    ← P.plate_short hj eq a B.val, ← Subobject.push_sup]
  exact Subobject.push_mono _ (P.split_tall ha h hx A.property B.property ht)

theorem pic_split :
    P.pic D a X = P.pic D a Y ⊔ P.pic D a Z := by
  apply le_antisymm
  · refine ge_of_tendsto
      ((P.tube_limit D a (tests τ.u a Y)).sup_nhds tendsto_const_nhds)
      (Eventually.of_forall fun A => ?_)
    exact ge_of_tendsto
      (tendsto_const_nhds.sup_nhds (P.tube_limit D a (tests τ.u a Z)))
      (Eventually.of_forall fun B => P.split_finite ha h hx A B)
  · exact sup_le (P.tube_anti (tests_split h).1) (P.tube_anti (tests_split h).2)

end Split
end Project.Layout
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
