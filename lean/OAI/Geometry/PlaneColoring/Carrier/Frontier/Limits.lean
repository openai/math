module

public import OAI.Geometry.PlaneColoring.LimitingFrontier
public import OAI.GeometricTopology.Continuum.BoundaryBumping

/-!
# Local limit continua

We only need continua in finite neighborhoods. Slice the late observers in
a projected ball, and take a compact ultralimit. This yields a nontrivial
projected continuum within the projected frontier.
-/

open OAI.GeometricTopology.Continuum

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Carrier.Frontier

open Set Filter _root_.Topology Metric

/-! ### Limits of continua -/

abbrev tail : Filter ℕ := (Ultrafilter.of atTop : Ultrafilter ℕ)

lemma tail_le : tail ≤ atTop := Ultrafilter.of_le _

lemma converge {X : Type*} [TopologicalSpace X] {K : Set X} {f : ℕ → X}
    (hc : IsCompact K) (hf : ∀ᶠ n in tail, f n ∈ K) : ∃ x ∈ K, Tendsto f tail (𝓝 x) :=
  isCompact_iff_ultrafilter_le_nhds.mp hc ((Ultrafilter.of atTop).map f)
    (le_principal_iff.mpr hf)

lemma select {X : Type*} {p : ℕ → X → Prop} (h : ∀ᶠ n in tail, ∃ x, p n x) :
    ∃ f : ℕ → X, ∀ᶠ n in tail, p n (f n) := by
  classical
  obtain ⟨_,x,-⟩ := h.exists
  refine ⟨fun n => if hn : ∃ x, p n x then hn.choose else x, h.mono fun n hn => ?_⟩
  simpa only [dite_eq_left hn] using hn.choose_spec

lemma tail_by_contra {p : ℕ → Prop} (h : (∀ᶠ n in tail, ¬p n) → False) : ∀ᶠ n in tail, p n :=
  (Ultrafilter.eventually_or.mp (Eventually.of_forall fun n => em (p n))).resolve_right h

def limit (L : ℕ → Set ℂ) : Set ℂ :=
  {x | ∃ f, Tendsto f tail (𝓝 x) ∧ ∀ᶠ n in tail, f n ∈ L n}

namespace limit

variable {L : ℕ → Set ℂ} {x : ℂ}

lemma mem (hc : ∀ᶠ n in tail, IsCompact (L n))
    (h : ∀ A ∈ 𝓝 x, ∀ᶠ n in tail, (L n ∩ A).Nonempty) : x ∈ limit L := by
  have ex : ∀ᶠ n in tail, ∃ y ∈ L n, IsMinOn (fun z => dist z x) (L n) y := by
    filter_upwards [hc,h univ univ_mem] with n hn hL
    exact hn.exists_isMinOn (hL.mono inter_subset_left)
      (continuous_id.dist continuous_const).continuousOn
  obtain ⟨f,hf⟩ := select ex
  refine ⟨f, Metric.tendsto_nhds.mpr fun ε hε => ?_, hf.mono fun _ h => h.1⟩
  filter_upwards [hf, h _ (ball_mem_nhds x hε)] with n hn hit
  obtain ⟨z,hz,d⟩ := hit
  exact lt_of_le_of_lt (hn.2 hz) d

lemma hit (hx : x ∈ limit L) {A} (hA : A ∈ 𝓝 x) : ∀ᶠ n in tail, (L n ∩ A).Nonempty := by
  obtain ⟨f,hf,hm⟩ := hx
  filter_upwards [hm, hf hA] with n h k
  exact ⟨_,h,k⟩

lemma closed (hc : ∀ᶠ n in tail, IsCompact (L n)) : IsClosed (limit L) := by
  refine isClosed_iff_frequently.mpr fun x hx => mem hc fun A hA => ?_
  obtain ⟨_,hy,h⟩ := (hx.and_eventually (eventually_eventually_nhds.mpr hA)).exists
  exact hit hy h

lemma subset {K} (hK : IsClosed K) (h : ∀ᶠ n in tail, L n ⊆ K) : limit L ⊆ K := by
  rintro x ⟨_,hf,hm⟩
  exact hK.mem_of_tendsto hf (h.mp (hm.mono fun _ h s => s h))

lemma meets {K} (hK : IsCompact K) (h : ∀ᶠ n in tail, (L n ∩ K).Nonempty) :
    (limit L ∩ K).Nonempty := by
  obtain ⟨f,hf⟩ := select (p := fun n x => x ∈ L n ∩ K) h
  obtain ⟨x,hx,lim⟩ := converge hK (hf.mono fun _ h => h.2)
  exact ⟨x, ⟨f,lim,hf.mono fun _ h => h.1⟩, hx⟩

lemma preconnected {K} (hK : IsCompact K)
    (h : ∀ᶠ n in tail, IsCompact (L n) ∧ IsPreconnected (L n) ∧ L n ⊆ K) :
    IsPreconnected (limit L) := by
  have hc := closed (h.mono fun _ h => h.1)
  apply isPreconnected_closed_iff.mpr
  rintro S T hS hT cov ⟨x,hx,xS⟩ ⟨y,hy,yT⟩
  by_contra n
  have disj : Disjoint (limit L ∩ S) (limit L ∩ T) :=
    disjoint_left.mpr fun _ p q => n ⟨_,p.1,p.2,q.2⟩
  obtain ⟨A,B,hA,hB,sA,tB,d⟩ := normal_separation (hc.inter hS) (hc.inter hT) disj
  have gaps : ∀ᶠ n in tail, (L n ∩ (K \ (A ∪ B))).Nonempty := by
    filter_upwards [h, hit hx (hA.mem_nhds (sA ⟨hx,xS⟩)), hit hy (hB.mem_nhds (tB ⟨hy,yT⟩))]
      with n hn a b
    have : ¬ L n ⊆ A ∪ B := by
      intro s
      obtain ⟨_,_,ha,hb⟩ := hn.2.1 A B hA hB s a b
      exact disjoint_left.mp d ha hb
    obtain ⟨_,hz,p⟩ := not_subset.mp this
    exact ⟨_,hz,hn.2.2 hz,p⟩
  obtain ⟨z,hz,-,p⟩ := meets (hK.diff (hA.union hB)) gaps
  exact p ((cov hz).imp (fun s => sA ⟨hz,s⟩) (fun t => tB ⟨hz,t⟩))

end limit

/-! ### Slices of observers -/

variable {P : Post} {C : Carrier P} (F : C.Frontier)

lemma frontier_limit (b) : limit (F.Γ b) = F.K := by
  ext x
  constructor
  · intro hx
    by_contra hn
    obtain ⟨A,hA,h⟩ := F.upper b x hn
    obtain ⟨_,⟨_,hm,ha⟩,d⟩ := ((limit.hit hx hA).and (h.filter_mono tail_le)).exists
    exact disjoint_left.mp d hm ha
  · intro hx
    exact limit.mem (Eventually.of_forall (F.compact b)) fun A hA =>
      (F.lower b x hx A hA).filter_mono tail_le

structure Slice (b : Bool) (x : ℂ) (W : Set ℂ) where
  B : Set ℂ
  B_compact : IsCompact B
  sub : B ⊆ W
  L : ℕ → Set ℂ
  late : ∀ᶠ n in tail, IsCompact (L n) ∧ IsPreconnected (L n) ∧
    L n ⊆ F.Γ b n ∩ C.proj ⁻¹' B
  center : x ∈ limit L
  size : (C.proj '' limit L).Nontrivial

namespace Slice
variable {F} {b : Bool} {x : ℂ} {W : Set ℂ} (S : F.Slice b x W)

def piece := C.proj '' limit S.L

lemma late_sub : ∀ᶠ n in tail, S.L n ⊆ C.proj ⁻¹' S.B :=
  S.late.mono fun _ h => h.2.2.trans inter_subset_right

lemma limit_sub : limit S.L ⊆ C.proj ⁻¹' S.B :=
  limit.subset (S.B_compact.isClosed.preimage C.proper.continuous) S.late_sub

lemma piece_sub : S.piece ⊆ W := (image_subset_iff.mpr S.limit_sub).trans S.sub

lemma compact : IsCompact S.piece :=
  ((C.proper.isCompact_preimage S.B_compact).of_isClosed_subset
    (limit.closed (S.late.mono fun _ h => h.1)) S.limit_sub).image C.proper.continuous

lemma preconnected : IsPreconnected S.piece :=
  (limit.preconnected (C.proper.isCompact_preimage S.B_compact)
    (S.late.mono fun _ h => ⟨h.1,h.2.1,h.2.2.trans inter_subset_right⟩)).image _
      C.proper.continuous.continuousOn

lemma in_K : limit S.L ⊆ F.K := by
  rw [← F.frontier_limit b]
  rintro z ⟨f,hf,hm⟩
  exact ⟨f,hf,(hm.and S.late).mono fun _ h => (h.2.2.2 h.1).1⟩

end Slice

lemma slice (b : Bool) {x} (hx : x ∈ F.K) {W} (hW : W ∈ 𝓝 (C.proj x)) :
    Nonempty (F.Slice b x W) := by
  obtain ⟨r,hr,ball⟩ := nhds_basis_closedBall.mem_iff.mp hW
  let R := min r (F.D/3)
  have pos : 0 < R := lt_min hr (by linarith [F.pos])
  let B := closedBall (C.proj x) R
  let A := C.proj ⁻¹' B
  have Ac : IsCompact A := C.proper.isCompact_preimage (isCompact_closedBall ..)
  have small : Metric.diam B < F.D :=
    (diam_closedBall pos.le).trans_lt (by
      have : R ≤ F.D/3 := min_le_right ..
      linarith [F.pos])
  obtain ⟨f,hf,hm⟩ := (show x ∈ limit (F.Γ b) by rwa [F.frontier_limit])

  have nb {y} (e : C.proj y = C.proj x) : A ∈ 𝓝 y :=
    C.proper.continuous.tendsto y (by rw [e]; exact closedBall_mem_nhds _ pos)
  have ex : ∀ᶠ n in tail, ∃ L ⊆ F.Γ b n ∩ A, IsCompact L ∧ IsPreconnected L ∧
      f n ∈ L ∧ (L ∩ frontier A).Nonempty := by
    filter_upwards [hm,hf (nb rfl)] with n hn ha
    refine bump (F.connected b n).isPreconnected
      ((F.compact b n).inter_right Ac.isClosed) ?_ ⟨hn,ha⟩
    intro h
    have := diam_mono (image_subset_iff.mpr h) isBounded_closedBall
    exact not_lt_of_ge ((F.diam b n).trans this) small
  obtain ⟨L,hL⟩ := select ex
  have lim : x ∈ limit L := ⟨f,hf,hL.mono fun _ h => h.2.2.2.1⟩
  have fc := Ac.of_isClosed_subset isClosed_frontier Ac.isClosed.frontier_subset
  obtain ⟨y,hy,hy'⟩ := limit.meets fc (hL.mono fun _ h => h.2.2.2.2)
  have ne : C.proj y ≠ C.proj x := fun e => hy'.2 (mem_interior_iff_mem_nhds.mpr (nb e))
  exact ⟨⟨B, isCompact_closedBall .., (closedBall_subset_closedBall (min_le_left ..)).trans ball,
    L, hL.mono (fun _ h => ⟨h.2.1,h.2.2.1,h.1⟩), lim, _,⟨y,hy,rfl⟩,_,⟨x,lim,rfl⟩,ne⟩⟩

end OAI.Geometry.PlaneColoring.Carrier.Frontier
