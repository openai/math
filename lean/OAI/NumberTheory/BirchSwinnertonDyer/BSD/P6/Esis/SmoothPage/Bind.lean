module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageWindow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.SmoothPage.Rigid

/-!
## Extending from a patch in one page

A periodic smooth form on page M can be realized over W (open patch in
the base) by a form on the Book, if it is consistent on self-overlaps there
and zero over W except on the preimage of some closed subset of the Book
contained in that region. Closedness can be checked
using compact height slices in one representative region.

-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate Matrix Module Function Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace BSD.P6.Esis
namespace SmoothPage

open Pennant Edge

variable {D t : ℕ} {X : Type} [TopologicalSpace X] {B : Scene X}
variable (b : Book D t B) {α β : B.Form} {M N : Label D} {x : Plane t}
variable {f g : (flat t).Form} {z : ℂ}

def region (M : Label D) (W : Set ℂ) : Set X :=
  b.ch M '' {x | x.1 ∈ W}

lemma region_mono (M) {U W} (h : U ⊆ W) : region b M U ⊆ region b M W :=
  image_mono (fun _ => @h _)

lemma mem_region (M) {W} (hx : x.1 ∈ W) : b.ch M x ∈ region b M W := ⟨x,hx,rfl⟩


lemma compact_region (M) {W : Set ℂ} (hp : ∀ z ∈ W, 0 < z.im) (hc : IsCompact W) :
    IsCompact (region b M W) := by
  let box := W ×ˢ closedBall (0 : Fiber t) 1
  have e : region b M W = b.ch M '' box := by
    refine Subset.antisymm ?_ (image_mono fun _ h => h.1)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨n,hn⟩ := Screen.covered x.2
    exact ⟨addL n x,⟨hx,hn⟩,b.periodic _ _ _ (hp _ hx)⟩
  rw [e]
  exact (hc.prod (isCompact_closedBall _ _)).image_of_continuousOn fun _ hx =>
    (b.smoothAt M (hp _ hx.1)).continuousAt.continuousWithinAt

lemma closed_region (M) {W : Set ℂ} (hp : ∀ z ∈ W, 0 < z.im)
    (hc : ∀ H, IsCompact (W ∩ {z | z.im ≤ H})) :
    IsClosed (region b M W) := by
  have := B.t2
  have := B.locallyCompactSpace
  rw [isClosed_iff_frequently]
  intro q hq
  obtain ⟨S,cs,ns⟩ := exists_compact_mem_nhds q
  obtain ⟨H,hH⟩ := b.height cs
  have cl := (compact_region b M (fun z hz => hp z hz.1) (hc H)).isClosed
  refine region_mono b M inter_subset_left (isClosed_iff_frequently.mp cl q ?_)
  apply (hq.and_eventually (eventually_mem_set.mpr ns)).mono
  rintro _ ⟨⟨x,hx,rfl⟩,h⟩
  exact ⟨x,⟨hx,hH M _ (hp _ hx) h⟩,rfl⟩

variable {W : Set ℂ}

/-- Realize compatible patch data, ignoring regularity. -/
lemma bind_raw
    (hp : ∀ z ∈ W, 0 < z.im) (per : Periodic f)
    (over : ∀ γ, tag γ M = M → ∀ x, x.1 ∈ W → mz γ x.1 ∈ W →
      (flat t).pull (flat t) (move γ) f x = f x) :
    ∃ α, (∀ x, x.1 ∈ W → b.pull M α x = f x) ∧
      (∀ q ∉ region b M W, α q = 0) := by
  have loc (q : X) : ∃ α, (∀ x, x.1 ∈ W → b.ch M x = q → b.pull M α x = f x) ∧
      (q ∉ region b M W → α q = 0) := by
    by_cases h : q ∈ region b M W
    swap
    · exact ⟨0, fun x hx e => (h ⟨x,hx,e⟩).elim, fun _ => rfl⟩
    obtain ⟨x,hx,rfl⟩ := h
    obtain ⟨j,hj⟩ := b.local_ch M x (hp _ hx)
    refine ⟨B.pull (flat t) j f, fun y hy e => ?_, fun h => (h ⟨x,hx,rfl⟩).elim⟩
    obtain ⟨γ,n,eM,rfl⟩ := b.trans' (hp _ hy) (hp _ hx) e
    rw [← b.pull_switch γ _ _ _ (hp _ hy), ← over γ eM.symm y hy hx, ← eM]
    apply Stage.pull_eq
    rw [← b.pull_periodic _ _ n _ (move_pos γ (hp _ hy)), ← per n _ (move_pos γ (hp _ hy))]
    exact hj.pull_left f
  choose α hα using loc
  exact ⟨fun q => α q q, fun x hx => (hα _).1 x hx rfl, fun q => (hα q).2⟩

lemma bind
    (hp : ∀ z ∈ W, 0 < z.im) (ho : IsOpen W) (hn : Nice f) (per : Periodic f)
    (over : ∀ γ, tag γ M = M → ∀ x, x.1 ∈ W → mz γ x.1 ∈ W →
      (flat t).pull (flat t) (move γ) f x = f x)
    {K : Set X} (hc : IsClosed K) (hs : K ⊆ region b M W)
    (off : ∀ x, x.1 ∈ W → b.ch M x ∉ K → f x = 0) :
    ∃ α, (∀ q, B.Good α q) ∧ B.supp α ⊆ region b M W ∧
      ∀ x, x.1 ∈ W → (flat t).Agree x (b.pull M α) f := by
  obtain ⟨α,hα,out⟩ := bind_raw b hp per over
  have supp : B.supp α ⊆ region b M W := by
    refine Subset.trans (B.supp_subset hc ?_) hs
    intro q hq
    by_cases h : q ∈ region b M W
    · obtain ⟨x,hx,rfl⟩ := h
      exact (b.pull_eq_zero _ (hp _ hx)).mp ((hα x hx).trans (off x hx hq))
    · exact out q h
  have ok (x) (hx : x.1 ∈ W) : (flat t).Agree x (b.pull M α) f :=
    (continuous_fst.continuousAt.eventually (ho.eventually_mem hx)).mono hα
  refine ⟨α,fun q => B.good_of_supp ?_,supp,ok⟩
  intro hq
  obtain ⟨x,hx,rfl⟩ := supp hq
  exact (b.good_pull _ (hp _ hx)).mp ((hn _ (hp _ hx)).congr (ok _ hx).symm)

lemma bind_cut
    (hp : ∀ z ∈ W, 0 < z.im) (ho : IsOpen W) (hn : Nice f) (per : Periodic f)
    {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (over : ∀ γ, tag γ M = M → ∀ x, x.1 ∈ W → mz γ x.1 ∈ W →
      u (mz γ x.1) = u x.1 ∧ (flat t).pull (flat t) (move γ) f x = f x)
    {K : Set X} (hc : IsClosed K) (hs : K ⊆ region b M W)
    (off : ∀ x, x.1 ∈ W → b.ch M x ∉ K → u x.1 = 0) :
    ∃ α, (∀ q, B.Good α q) ∧ B.supp α ⊆ region b M W ∧
      (∀ x, x.1 ∈ W → (∀ᶠ z in 𝓝 x.1, u z = 1) →
        b.pull M (B.d α) x = (flat t).d f x) ∧
      (∀ x, x.1 ∈ W → f x = 0 → (flat t).d f x = 0 →
        α (b.ch M x) = 0 ∧ B.d α (b.ch M x) = 0) := by
  let w : Plane t → ℂ := fun x => u x.1
  have hw : (flat t).Smooth (Room ℂ) w := Stage.smooth_room_iff.mpr
    (Complex.ofRealCLM.contDiff.comp (hu.comp contDiff_fst))
  obtain ⟨α,hα,hsupp,h⟩ := bind b (M := M) (f := w • f) hp ho
    (fun x hx => (hn x hx).smul_fn (hw x)) (by
      intro n x hx
      rw [Pi.smul_apply',Pi.smul_apply', per n x hx]
      rfl) (by
      intro γ e x hx hm
      obtain ⟨h1,h2⟩ := over γ e x hx hm
      rw [Stage.pull_smul_fn,Pi.smul_apply',Pi.smul_apply',h2]
      exact congrArg (fun c : ℝ => (c : ℂ) • f x) h1) hc hs (by
      intro x hx h
      simp [w,off x hx h])
  refine ⟨α,hα,hsupp,fun x hx h1 => ?_, fun x hx hz dz => ?_⟩
  · rw [b.pull_d M (hp _ hx) (hα _)]
    refine Stage.d_congr _ ((h x hx).trans ?_)
    filter_upwards [continuous_fst.continuousAt.eventually h1] with y hy
    simp [w,hy]
  · rw [← b.pull_eq_zero _ (hp _ hx), ← b.pull_eq_zero _ (hp _ hx),
      b.pull_d M (hp _ hx) (hα _), (h x hx).eq, (h x hx).d.eq,
      (hn x (hp _ hx)).d_smul_fn (hw x)]
    simp [hz,dz]

/-- Local input: adjust a periodic closed form by d of a periodic form,
without changing a fiber where data are rigid, so as to produce rigidity
on every fiber. -/
def LocalFreeze (t : ℕ) : Prop :=
  ∀ f : (flat t).Form, Nice f → Closed f → Periodic f →
    ∃ g, Nice g ∧ Periodic g ∧ Stiff (f + (flat t).d g) ∧
    ∀ x, 0 < x.1.im → Rigid f x.1 → g x = 0 ∧ (flat t).d g x = 0

/-- A smooth adjustment invisible on all rigid fibers. -/
def Retouch (α β : B.Form) : Prop :=
  (∀ q, B.Good β q) ∧
    ∀ M x, 0 < x.1.im → Rigid (b.pull M α) x.1 →
      β (b.ch M x) = 0 ∧ B.d β (b.ch M x) = 0

lemma retouch_zero (α : B.Form) : Retouch b α 0 :=
  ⟨fun _ => B.good_zero, fun _ _ _ _ => by simp⟩

variable {b} in
lemma Retouch.rigid (h : Retouch b α β) (hz : 0 < z.im) (hr : Rigid (b.pull M α) z) :
    Rigid (b.pull M (α + B.d β)) z :=
  hr.congr (fun v => (b.pull_eq_iff M (x := (z,v)) hz).mpr (by
    rw [Pi.add_apply, (h.2 M (z,v) hz hr).2, add_zero]))

variable {b} in
lemma Retouch.trans {γ} (h : Retouch b α β) (k : Retouch b (α + B.d β) γ) :
    Retouch b α (β + γ) := by
  refine ⟨fun q => (h.1 q).add (k.1 q), fun M x hx hr => ?_⟩
  simp [h.2 M x hx hr, k.2 M x hx (h.rigid hx hr)]

variable {b} in
lemma Retouch.compact [NeZero D] (h : Retouch b α β) (ha : IsCompact (B.supp α)) :
    IsCompact (B.supp β) := by
  rw [b.compact_iff] at ha ⊢
  intro M
  have pos : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    tendsto_comap.eventually (eventually_gt_atTop _)
  filter_upwards [ha M, pos] with z hz hp v
  have hr : Rigid (b.pull M α) z := fun _ _ => by rw [hz,hz]
  exact (b.pull_eq_zero M (x := (z,v)) hp).mpr (h.2 M (z,v) hp hr).1

open Sector

lemma single_patch (hD : 4 ≤ D) (h : LocalFreeze t) (M)
    (ha : ∀ q, B.Good α q) (da : B.d α = 0) :
    ∃ β, Retouch b α β ∧ ∀ z ∈ narrow, Rigid (b.pull M (α + B.d β)) z := by
  obtain ⟨g,ng,pg,sg,hg⟩ := h _ (nice_pull b ha M) (closed_pull b ha da M)
    (b.pull_periodic M α)
  have hr := closed_region b M (W := tsupport roof)
    (fun _ hz => pos (roof_supp hz)) (Sector.compact (isClosed_tsupport _) roof_supp)
  obtain ⟨β,hβ,supp,onW,off⟩ := bind_cut b (M := M) (fun _ => pos) wide_open ng pg
    roof_smooth (by
      intro γ e x hx hm
      obtain rfl := unique hD hx hm e
      refine ⟨by simp, ?_⟩
      rw [show move 1 = (fun x : Plane t => x) from funext move_one, Stage.pull_id])
    hr (region_mono b M roof_supp)
    (fun x _ h => image_eq_zero_of_notMem_tsupport fun hx => h ⟨x,hx,rfl⟩)
  refine ⟨β,⟨hβ,fun N x hx hxr => ?_⟩, fun z hz => ?_⟩
  · by_cases h : b.ch N x ∈ B.supp β
    · obtain ⟨y,hy,e⟩ := supp h
      have hp := pos hy
      have hyr : Rigid (b.pull M α) y.1 := by
        obtain ⟨γ,n,hM,hxy⟩ := b.trans hx hp e.symm
        rw [hM,hxy]
        exact rigid_tag b γ hx hxr
      rw [← e]
      exact off y hy (hg y hp hyr).1 (hg y hp hyr).2
    · exact ⟨B.eq_zero_of_notMem_supp h,
        B.eq_zero_of_notMem_supp (fun hh => h (B.supp_d β hh))⟩
  · refine (sg z (pos (Sector.sub hz))).congr (fun v => ?_)
    rw [map_add,Pi.add_apply,Pi.add_apply,onW (z,v) (Sector.sub hz) (roof_eq hz)]

lemma freeze [NeZero D] (hD : 4 ≤ D) (h : LocalFreeze t)
    (ha : ∀ q, B.Good α q) (da : B.d α = 0) :
    ∃ β, (∀ q, B.Good β q) ∧ (IsCompact (B.supp α) → IsCompact (B.supp β)) ∧
      Frozen b (α + B.d β) := by
  classical
  have aux (s : Finset (Label D)) :
      ∃ β, Retouch b α β ∧
      ∀ M ∈ s, ∀ z ∈ narrow, Rigid (b.pull M (α + B.d β)) z := by
    induction s using Finset.induction with
    | empty => exact ⟨0,retouch_zero b _,by simp⟩
    | @insert M s _ ih =>
      obtain ⟨β,hβ,rβ⟩ := ih
      obtain ⟨γ,hγ,rγ⟩ := single_patch b hD h M
        (fun q => (ha q).add (hβ.1 q).d)
        (by rw [map_add,da,B.d_d hβ.1,add_zero])
      refine ⟨_,hβ.trans hγ,fun N hN z hz => ?_⟩
      rw [map_add B.d,← add_assoc]
      rcases Finset.mem_insert.mp hN with rfl|hN
      · exact rγ z hz
      · exact hγ.rigid (pos (Sector.sub hz)) (rβ N hN z hz)
  obtain ⟨β,hβ,rβ⟩ := aux Finset.univ
  refine ⟨β,hβ.1,hβ.compact,fun M z hz => ?_⟩
  obtain ⟨γ,hγ⟩ := Sector.cover hz
  exact rigid_switch b γ hz (rβ _ (Finset.mem_univ _) _ hγ)

end SmoothPage
end BSD.P6.Esis

end
end OAI.NumberTheory.BirchSwinnertonDyer
