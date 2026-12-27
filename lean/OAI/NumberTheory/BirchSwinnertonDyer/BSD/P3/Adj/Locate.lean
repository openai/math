module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adj.Fused
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.ProfileApprox
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic

/-!
# Finite-window localization for orbit support

Successful observations remain possible inside arbitrarily small
neighborhoods of some point. Binary cuts: times and places use additive
splitting of a test; labels use splitting the edge with a smooth bump and
preserving nonzero measured rank (twist can change). Compactness combines
the five coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Adj
open SharedCat P2 Marker Common.Hodge
open scoped NNReal
attribute [-simp] End.one_def End.mul_def
-- Keep a common ambient context (e.g. pole hypotheses) on auxiliary lemmas

variable {p : Nat.Primes}

open Set Filter TopologicalSpace
open scoped Topology

section

variable {α β : Type*} {P : Set α →o Prop} {l l' : Filter α}

/-- Can split a successful localization along neighborhoods. -/
def Can (P : Set α →o Prop) (l : Filter α) : Prop :=
  ∀ U ∈ l, ∃ V ∈ l, ∀ s, P s → P (s ∩ U) ∨ P (s ∩ Vᶜ)

lemma Can.inf (h : Can P l) (k : Can P l') : Can P (l ⊓ l') := by
  intro _ hU
  obtain ⟨A,ha,B,hb,rfl⟩ := mem_inf_iff.mp hU
  obtain ⟨C,hc,h⟩ := h A ha
  obtain ⟨D,hd,k⟩ := k B hb
  refine ⟨C ∩ D,mem_inf_iff.mpr ⟨_,hc,_,hd,rfl⟩,fun s p => ?_⟩
  rcases h s p with u|u
  · rcases k _ u with v|v
    · exact .inl (by rwa [← inter_assoc])
    · exact .inr (P.monotone (fun _ x => ⟨x.1.1,fun a => x.2 a.2⟩) v)
  · exact .inr (P.monotone (fun _ x => ⟨x.1,fun a => x.2 a.1⟩) u)

lemma Can.locate [TopologicalSpace α] {K : Set α}
    (h : ∀ x, Can P (𝓝 x)) (k : IsCompact K) (pk : P K) (n : ¬P ∅) :
    ∃ x ∈ K, ∀ U ∈ 𝓝 x, P U := by
  by_contra! nope
  suffices ∀ s, P s → P (s ∩ Kᶜ) from n (by simpa using this K pk)
  refine k.induction_on (p := fun U => ∀ s, P s → P (s ∩ Uᶜ)) (by simp)
    (fun _ _ sub h s p => P.monotone (inter_subset_inter_right s (compl_subset_compl.mpr sub)) (h s p))
    (fun _ _ h k s p => by rw [compl_union,← inter_assoc]; exact k _ (h _ p)) ?_
  intro x hx
  obtain ⟨U,u,nu⟩ := nope x hx
  obtain ⟨V,v,h⟩ := h x U u
  exact ⟨V,mem_nhdsWithin_of_mem_nhds v,fun s p =>
    (h s p).resolve_left (mt (P.monotone inter_subset_right) nu)⟩

end

private lemma cut_seam {K U : Set TimeAxis} (k : IsCompact K) (u : IsOpen U)
    (h : K ⊆ U) (E : Cut Seam) :
    ∃ F G : Cut Seam, E = F + G ∧ (∀ x, 0 < F.val x → x ∈ U) ∧ (∀ x, 0 < G.val x → x ∉ K) := by
  obtain ⟨b,b0,bs,⟨r,br⟩,bu,bk,b1⟩ := Profile.exists_bump_one k u h
  obtain ⟨L,bL,eL⟩ := (b.eventually_atLevel.and E.val.toProfile.eventually_atLevel).exists
  let f := Seam.ofCompact (fun x => b x * E.val x)
    ⟨L,fun _ _ h => congrArg₂ _ (bL h) (eL h)⟩
    (fun g => (bs.contDiff g).mul (E.val.smooth.contDiff g))
    ⟨r,fun x hx => br _ (left_ne_zero_of_mul hx)⟩
  refine ⟨⟨f, fun x => mul_nonneg (b0 x) (E.property x)⟩,
    ⟨E.val-f,sub_nonneg.mpr (fun x => mul_le_of_le_one_left (E.property x) (b1 x))⟩,
    Subtype.ext (add_sub_cancel _ _).symm,
    fun x hx => bu (subset_tsupport _ (left_ne_zero_of_mul hx.ne')),fun x hx he => ?_⟩
  change 0 < E.val x - b x * E.val x at hx
  simp [bk x he] at hx

variable {B : ℝ} {E : Cut Seam}

lemma exists_bounded (h : E.val.Compact) : ∃ B, Bounded E.val B := by
  obtain ⟨c,hc⟩ := E.val.toProfile.bounded
  obtain ⟨r,hr⟩ := h
  exact ⟨max 1 (max c r),le_max_left ..,
    fun x => le_max_of_le_right (le_max_of_le_left ((le_abs_self _).trans (hc x))),
    fun x hx => le_max_of_le_right (le_max_of_le_right (hr x hx.ne'))⟩

lemma Bounded.mono (h : Bounded E.val B) {F : Cut Seam} (le : F ≤ E) :
    Bounded F.val B :=
  ⟨h.one,fun x => (le x).trans (h.thick x),fun x hx => h.span x (hx.trans_le (le x))⟩

lemma Bounded.cp (h : Bounded E.val B) : E.val.Compact :=
  ⟨B,fun x hx => h.span x ((E.property x).lt_of_ne hx.symm)⟩

abbrev Site (p : Nat.Primes) :=
  TimeAxis × (ℝ × PhasePlace p) × (ℝ × PhasePlace p)

abbrev period (p : Nat.Primes) : Set ℝ := Ico 0 (Phase.period p)

/-- footprint of possible sites (no compatibility imposed). -/
def box (E : Cut Seam) (t : OrbitTest p) : Set (Site p) :=
  {x | 0 < E.val x} ×ˢ
    (((t.Bx ∩ period p) ×ˢ (t.sx : Set _)) ×ˢ ((t.By ∩ period p) ×ˢ (t.sy : Set _)))

variable {I P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
  [Finite I] [LinearOrder I]
  [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

local notation "T" => Twist I P Seam
variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A}
  [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
  {c : ℝ} (S : Sounder X Q c)
  {x y : I} (xy : Twins x y)

local notation "Op" => TowerEnd X (pairAxes p x y)
local notation "wire" => S.wire p xy.ne
variable {L H : WindowActions p (TowerEnd X (pairAxes p x y))}

/-- Successful localization packet. -/
structure Pack (L H : WindowActions p Op) (s : ℝ≥0) (B : ℝ)
    (tests : Finset (k0 p × k0 p)) where
  E : Cut Seam
  bound : Bounded E.val B
  d : T
  t : OrbitTest p
  exact_tests : t.tests = tests
  success : wire (Bounded.cp (E := E) bound) s d (t.eval L H) ≠ 0

def feasible (L H : WindowActions p Op) (s : ℝ≥0) (B : ℝ) (tests : Finset (k0 p × k0 p)) :
    Set (Site p) →o Prop where
  toFun A := ∃ k : Pack S xy L H s B tests, box k.E k.t ⊆ A
  monotone' _ _ h := fun ⟨_,s⟩ => ⟨_,s.trans h⟩

variable {S xy} (f : Fused S xy L H) {s : ℝ≥0} {tests : Finset (k0 p × k0 p)}
variable (k : Pack S xy L H s B tests)

namespace Pack
local notation "e" => OrbitTest.eval (Pack.t k) L H

lemma cp
    {Q : C ⥤ A} [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    {c : ℝ} {S : Sounder X Q c} {x y : I} {xy : Twins x y}
    {L H : WindowActions p (TowerEnd X (pairAxes p x y))}
    {s : ℝ≥0} {tests : Finset (k0 p × k0 p)} (k : Pack S xy L H s B tests)
    : k.E.val.Compact := k.bound.cp

lemma rank_pos : 0 < S.rank p xy.ne k.cp s k.d e := by
  refine (rk_nonneg _).lt_of_ne (Ne.symm (fun h => k.success ?_))
  exact (rk_eq_zero _).mp h

include f k

lemma dur_pos : 0 < s := by
  by_contra! h
  have hr := (k.rank_pos.trans_le (rk_le_len_source _))
  rw [f.clean.length k.cp] at hr
  simp [nonpos_iff_eq_zero.mp h] at hr

omit f k in
lemma idem
    {Q : C ⥤ A} [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    {c : ℝ} {S : Sounder X Q c} {x y : I} {xy : Twins x y}
    {L H : WindowActions p (TowerEnd X (pairAxes p x y))} (f : Fused S xy L H)
    {s : ℝ≥0} {tests : Finset (k0 p × k0 p)} (k : Pack S xy L H s B tests)
    : IsIdempotentElem (k.t.eval L H) := k.t.idem f.joint

omit f k in
lemma inert
    {Q : C ⥤ A} [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    {c : ℝ} {S : Sounder X Q c} {x y : I} {xy : Twins x y}
    {L H : WindowActions p (TowerEnd X (pairAxes p x y))} (f : Fused S xy L H)
    {s : ℝ≥0} {tests : Finset (k0 p × k0 p)} (k : Pack S xy L H s B tests)
    : Inert L H (k.t.eval L H) := ⟨k.t.clear_left f.joint,k.t.clear_right f.joint⟩

lemma place_x : L.place k.t.sx * e = e :=
  ((k.t.eval_mul_iff f.joint _).mp (k.idem f)).2.1.2

lemma place_y : H.place k.t.sy * e = e :=
  ((k.t.eval_mul_iff f.joint _).mp (k.idem f)).2.2.2

omit f k in
private lemma time
    {Q : C ⥤ A} [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    {c : ℝ} {S : Sounder X Q c} {x y : I} {xy : Twins x y}
    {L H : WindowActions p (TowerEnd X (pairAxes p x y))}
    {s : ℝ≥0} {tests : Finset (k0 p × k0 p)} (k : Pack S xy L H s B tests)
    {M : WindowActions p (TowerEnd X (pairAxes p x y))} (h : M.Laws)
    {U} (hu : M.time U * k.t.eval L H = k.t.eval L H) :
    MeasurableSet U ∧
      M.time (U ∩ period p) * k.t.eval L H = k.t.eval L H ∧ (U ∩ period p).Nonempty := by
  have ne : k.t.eval L H ≠ 0 := fun hz => k.success (by rw [hz,map_zero])
  have m : MeasurableSet U := by
    by_contra n
    rw [Events.not_measurable _ n,zero_mul] at hu
    exact ne hu.symm
  have he : M.time (U ∩ period p) * k.t.eval L H = k.t.eval L H := by
    rw [M.time.inter m measurableSet_Ico,h.time_range,mul_one,hu]
  refine ⟨m,he,nonempty_iff_ne_empty.mpr (fun h => ?_)⟩
  rw [h,Events.empty,zero_mul] at he
  exact ne he.symm

lemma time_x : MeasurableSet k.t.Bx ∧
    L.time (k.t.Bx ∩ period p) * e = e ∧ (k.t.Bx ∩ period p).Nonempty :=
  k.time f.joint.left ((k.t.eval_mul_iff f.joint _).mp (k.idem f)).2.1.1

lemma time_y : MeasurableSet k.t.By ∧
    H.time (k.t.By ∩ period p) * e = e ∧ (k.t.By ∩ period p).Nonempty :=
  k.time f.joint.right ((k.t.eval_mul_iff f.joint _).mp (k.idem f)).2.2.1

lemma meets :
    ∃ u ∈ box k.E k.t, u.1.g • u.2.2.2.val = u.2.1.2.val := by
  by_contra h
  obtain ⟨a,ha⟩ := (k.time_x f).2.2
  obtain ⟨b,hb⟩ := (k.time_y f).2.2
  have hz := f.shift.place k.cp s k.d k.t.sx k.t.sy (fun t ht v w he hv hw =>
    h ⟨(t,(a,v),(b,w)),⟨ht,⟨ha,hv⟩,hb,hw⟩,he⟩)
  have he : (L.place k.t.sx * H.place k.t.sy) * e = e := by
    rw [mul_assoc,k.place_y f,k.place_x f]
  exact k.success (by rw [← he,map_mul,hz,zero_mul])

lemma box_nonempty : (box k.E k.t).Nonempty :=
  let ⟨_,m,_⟩ := k.meets f; ⟨_,m⟩

end Pack

local notation "ok" => feasible S xy L H s B tests

include f in
private lemma can_first (a : TimeAxis) : Can ok (comap Prod.fst (𝓝 a)) := by
  rintro U ⟨_,h,hu⟩
  obtain ⟨V,hv,vo,va⟩ := mem_nhds_iff.mp h
  obtain ⟨K,hk,ka,kv⟩ := exists_compact_subset vo va
  refine ⟨Prod.fst ⁻¹' K,mem_comap.mpr ⟨_,mem_interior_iff_mem_nhds.mp ka,Subset.rfl⟩,?_⟩
  rintro M ⟨k,m⟩
  obtain ⟨F,G,eq,hf,hg⟩ := cut_seam hk vo kv k.E
  have fl : F ≤ k.E := by rw [eq]; exact le_add_of_nonneg_right G.property
  have gl : G ≤ k.E := by rw [eq]; exact le_add_of_nonneg_left F.property
  have fb := k.bound.mono fl
  have gb := k.bound.mono gl
  have pos := k.rank_pos
  rw [f.clean.rank_edge_add k.cp fb.cp gb.cp eq _ _ _ (k.idem f)] at pos
  have sub {E : Cut Seam} (h : E ≤ k.E) : box E k.t ⊆ M :=
    fun _ i => m ⟨i.1.trans_le (h _),i.2⟩
  simp only [Sounder.rank] at pos
  have pos_add_cases_of_lt {a b : ℝ} (h : 0 < a+b) : 0 < a ∨ 0 < b := by
    by_contra!; linarith
  rcases pos_add_cases_of_lt pos with hp|hp
  · exact .inl ⟨⟨F,fb,_,_,k.exact_tests,(rk_pos _).mp hp⟩,fun _ i =>
      ⟨sub fl i,hu (hv (hf _ i.1))⟩⟩
  · exact .inr ⟨⟨G,gb,_,_,k.exact_tests,(rk_pos _).mp hp⟩,fun _ i =>
      ⟨sub gl i,hg _ i.1⟩⟩

private lemma can_test {α : Type*} (proj : Site p → α) (l : Filter α)
    (h : ∀ u ∈ l, ∃ v ∈ l, v ⊆ u ∧
      ∀ k : Pack S xy L H s B tests, ∃ t r : OrbitTest p,
        t.tests = tests ∧ r.tests = tests ∧
        box k.E t ⊆ box k.E k.t ∩ proj ⁻¹' v ∧
        box k.E r ⊆ box k.E k.t ∩ (proj ⁻¹' v)ᶜ ∧
        t.eval L H + r.eval L H = k.t.eval L H) :
    Can ok (comap proj l) := by
  rintro U ⟨_,hu,su⟩
  obtain ⟨v,hv,sv,h⟩ := h _ hu
  refine ⟨_,preimage_mem_comap hv,?_⟩
  rintro M ⟨k,m⟩
  obtain ⟨t,r,et,er,bt,br,eq⟩ := h k
  have a := k.success
  rw [← eq,map_add] at a
  by_cases ht : wire k.cp s k.d (t.eval L H) = 0
  · rw [ht,zero_add] at a
    exact .inr ⟨⟨_,k.bound,k.d,_,er,a⟩,fun x i => ⟨m (br i).1,(br i).2⟩⟩
  · exact .inl ⟨⟨_,k.bound,k.d,_,et,ht⟩,fun x i => ⟨m (bt i).1,su (sv (bt i).2)⟩⟩

private lemma add_time
    {I P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
    [Finite I] [LinearOrder I] [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C} {x y : I}
    (M : WindowActions p (TowerEnd X (pairAxes p x y))) {b v} (hb : MeasurableSet b)
    (hv : MeasurableSet v) :
    M.time (b∩v) + M.time (b∩vᶜ) = M.time b := by
  rw [Events.inter _ hb hv,Events.inter _ hb hv.compl,Events.compl _ hv,← mul_add,
    add_sub_cancel,mul_one]

private lemma add_place
    {I P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
    [Finite I] [LinearOrder I] [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C} {x y : I}
    {M : WindowActions p (TowerEnd X (pairAxes p x y))} (h : M.Laws) (s v) :
    M.place (s ⊓ v) + M.place (s ⊓ vᶜ) = M.place s := by
  rw [h.place_inf,h.place_inf,h.place_compl,← mul_add,add_sub_cancel,mul_one]

include f

private lemma can (a : Site p) : Can ok (𝓝 a) := by
  rcases a with ⟨a,⟨_,_⟩,_,_⟩
  simp only [nhds_prod_eq,prod_eq_inf,comap_inf,comap_comap]
  refine (can_first f a).inf ((Can.inf ?_ ?_).inf (.inf ?_ ?_))
  · refine can_test _ _ fun u hu => ?_
    obtain ⟨v,vu,vo,va⟩ := mem_nhds_iff.mp hu
    refine ⟨_,vo.mem_nhds va,vu,fun k =>
      ⟨{k.t with Bx := k.t.Bx ∩ v}, {k.t with Bx := k.t.Bx ∩ vᶜ},
        k.exact_tests,k.exact_tests,?_,?_,?_⟩⟩
    case refine_3 =>
      dsimp only [OrbitTest.eval,OrbitTest.bands,WindowActions.band]
      rw [← mul_add,← add_mul,← add_mul,add_time _ (k.time_x f).1 vo.measurableSet]
    all_goals
      rintro _ ⟨h,g,i⟩
      exact ⟨⟨h,⟨⟨g.1.1.1,g.1.2⟩,g.2⟩,i⟩,g.1.1.2⟩
  · refine can_test _ _ fun u hu => ?_
    obtain ⟨s,hs,va,vu⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp hu
    let v : Clopens (PhasePlace p) := ⟨s,hs⟩
    refine ⟨_,v.isOpen.mem_nhds va,vu,fun k =>
      ⟨{k.t with sx := k.t.sx ⊓ v}, {k.t with sx := k.t.sx ⊓ vᶜ},
        k.exact_tests,k.exact_tests,?_,?_,?_⟩⟩
    case refine_3 =>
      dsimp only [OrbitTest.eval,OrbitTest.bands,WindowActions.band]
      rw [← mul_add,← add_mul,← mul_add,add_place f.joint.left]
    all_goals
      rintro _ ⟨h,g,i⟩
      exact ⟨⟨h,⟨g.1,g.2.1⟩,i⟩,g.2.2⟩
  · refine can_test _ _ fun u hu => ?_
    obtain ⟨v,vu,vo,va⟩ := mem_nhds_iff.mp hu
    refine ⟨_,vo.mem_nhds va,vu,fun k =>
      ⟨{k.t with By := k.t.By ∩ v}, {k.t with By := k.t.By ∩ vᶜ},
        k.exact_tests,k.exact_tests,?_,?_,?_⟩⟩
    case refine_3 =>
      dsimp only [OrbitTest.eval,OrbitTest.bands,WindowActions.band]
      rw [← mul_add,← mul_add,← add_mul,add_time _ (k.time_y f).1 vo.measurableSet]
    all_goals
      rintro _ ⟨h,i,g⟩
      exact ⟨⟨h,i,⟨⟨g.1.1.1,g.1.2⟩,g.2⟩⟩,g.1.1.2⟩
  · refine can_test _ _ fun u hu => ?_
    obtain ⟨s,hs,va,vu⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp hu
    let v : Clopens (PhasePlace p) := ⟨s,hs⟩
    refine ⟨_,v.isOpen.mem_nhds va,vu,fun k =>
      ⟨{k.t with sy := k.t.sy ⊓ v}, {k.t with sy := k.t.sy ⊓ vᶜ},
        k.exact_tests,k.exact_tests,?_,?_,?_⟩⟩
    case refine_3 =>
      dsimp only [OrbitTest.eval,OrbitTest.bands,WindowActions.band]
      rw [← mul_add,← mul_add,← mul_add,add_place f.joint.right]
    all_goals
      rintro _ ⟨h,i,g⟩
      exact ⟨⟨h,i,⟨g.1,g.2.1⟩⟩,g.2.2⟩

omit f

variable (S xy L H s B tests) in
/-- A site where arbitrarily tight localization is possible (preserving
nonzero measurements, the residue tests, and the bound). -/
def Stable (z : TimeAxis) (tx ty : ℝ) (wx wy : PhasePlace p) : Prop :=
  ∀ U ∈ 𝓝 (z,(tx,wx),(ty,wy)), ok U

private lemma compact_time (p : Nat.Primes) (b : Set ℝ) :
    IsCompact (closure (b ∩ period p)) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (inter_subset_right.trans Ico_subset_Icc_self) isClosed_Icc)

include f

lemma Pack.locate :
    ∃ z ∈ tsupport k.E.val,
      ∃ tx ∈ closure (k.t.Bx ∩ period p),
      ∃ ty ∈ closure (k.t.By ∩ period p),
      ∃ wx ∈ k.t.sx, ∃ wy ∈ k.t.sy, Stable B S xy L H s tests z tx ty wx wy := by
  have cp := (show IsCompact (tsupport k.E.val) from k.cp.hasCompactSupport).prod
    (((compact_time p k.t.Bx).prod k.t.sx.isClosed.isCompact).prod
      ((compact_time p k.t.By).prod k.t.sy.isClosed.isCompact))
  have n : ¬ok ∅ :=
    fun ⟨r,h⟩ => not_nonempty_empty ((r.box_nonempty f).mono h)
  obtain ⟨⟨_,⟨_,_⟩,_,_⟩,⟨a,⟨b,c⟩,d,g⟩,h⟩ := Can.locate (can f) cp
    ⟨k,fun _ i => ⟨subset_tsupport _ i.1.ne',⟨subset_closure i.2.1.1,i.2.1.2⟩,
      subset_closure i.2.2.1,i.2.2.2⟩⟩ n
  exact ⟨_,a,_,b,_,d,_,c,_,g,h⟩

variable {z : TimeAxis} {tx ty : ℝ} {wx wy : PhasePlace p}
  (h : Stable B S xy L H s tests z tx ty wx wy)
include h

lemma Stable.place : z.g • wy.val = wx.val := by
  have c : IsClosed {u : Site p | u.1.g • u.2.2.2.val = u.2.1.2.val} :=
    isClosed_eq ((TimeType.continuous_g.comp continuous_fst).smul (by fun_prop)) (by fun_prop)
  by_contra ne
  obtain ⟨k,sub⟩ := h _ (c.isOpen_compl.mem_nhds ne)
  obtain ⟨u,m,e⟩ := k.meets f
  exact sub m e

lemma Stable.dur_pos : 0 < s :=
  let ⟨k,_⟩ := h univ univ_mem
  k.dur_pos f

lemma Stable.get {Z X Y U V} (z' : Z ∈ 𝓝 z) (xt : X ∈ 𝓝 tx) (yt : Y ∈ 𝓝 ty)
    (xw : U ∈ 𝓝 wx) (yw : V ∈ 𝓝 wy) :
    ∃ k : Pack S xy L H s B tests, (∀ z, 0 < k.E.val z → z ∈ Z) ∧
      k.t.Bx ∩ period p ⊆ X ∧ k.t.By ∩ period p ⊆ Y ∧
      (k.t.sx : Set _) ⊆ U ∧ (k.t.sy : Set _) ⊆ V := by
  obtain ⟨k,sub⟩ := h _ (prod_mem_nhds z' (prod_mem_nhds
    (prod_mem_nhds xt xw) (prod_mem_nhds yt yw)))
  have n := k.box_nonempty f
  have cut {α β : Type} {a b : Set α} {c d : Set β} (h : a ×ˢ c ⊆ b ×ˢ d)
      (n : (a ×ˢ c).Nonempty) : a ⊆ b ∧ c ⊆ d :=
    (prod_subset_prod_iff.mp h).resolve_right (not_or.mpr ⟨n.fst.ne_empty,n.snd.ne_empty⟩)
  obtain ⟨a,r⟩ := cut sub n
  obtain ⟨b,c⟩ := cut r n.snd
  obtain ⟨t,u⟩ := cut b n.snd.fst
  obtain ⟨v,w⟩ := cut c n.snd.snd
  exact ⟨k,fun _ h => a h,t,v,u,w⟩

end BSD.P3.Adj

end OAI.NumberTheory.BirchSwinnertonDyer
