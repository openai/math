module

public import OAI.Geometry.PlaneColoring.Carrier.Frontier.Limits
import OAI.Geometry.PlaneColoring.Carrier.Properties

/-!
# Exterior active entries

An active token along late observers cannot stabilize by the trace rule.
Consequently it has an exterior occurrence at its projection. We use this
only on compact sets and along a fixed ultrafilter.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Carrier.Frontier

open Set Filter _root_.Topology Metric

variable {P : Post} {C : Carrier P} (F : C.Frontier)

def Shows (b : Bool) (x : ℂ) (i : Color) :=
  ∃ t, C.ActEntry (F.U b) x t ∧ P.Occ t (C.proj x) ∧ P.color t = i

structure Spot (b : Bool) (f : ℕ → ℂ) (x : ℂ) : Prop where
  lim : Tendsto f tail (𝓝 x)
  late : ∀ᶠ n in tail, f n ∈ F.Γ b n

structure Entry (b : Bool) (f : ℕ → ℂ) (x : ℂ) (a : ℕ → P.Token) (t : P.Token) : Prop
    extends F.Spot b f x where
  tok : Tendsto a tail (𝓝 t)
  act : ∀ᶠ n in tail, C.ActEntry (F.U b) (f n) (a n)

lemma other (b) (i : Color) : ∃ j ∈ F.U b, j ≠ i := by
  obtain ⟨u,hu,v,hv,h⟩ := Finset.one_lt_card.mp (show 1 < (F.U b).card by rw [F.card]; decide)
  by_cases e : u = i
  · exact ⟨v,hv,e ▸ h.symm⟩
  · exact ⟨u,hu,e⟩

variable {F} {b : Bool} {x : ℂ} {f : ℕ → ℂ} {a : ℕ → P.Token} {t : P.Token}

namespace Spot

lemma proj (s : F.Spot b f x) : Tendsto (C.proj ∘ f) tail (𝓝 (C.proj x)) :=
  (C.proper.continuous.tendsto x).comp s.lim

lemma mem (s : F.Spot b f x) : x ∈ F.K := by
  rw [← F.frontier_limit b]
  exact ⟨f,s.lim,s.late⟩

lemma trace (s : F.Spot b f x) :
    ∀ᶠ n in tail, C.Trace (F.U b) (F.cmp b n) (F.Γ b n) (f n) x :=
  (s.lim.eventually (F.trace b x s.mem)).mp (s.late.mono fun _ h p => p _ h)

lemma entry_of (s : F.Spot b f x)
    (h : ∀ᶠ n in tail, C.ActEntry (F.U b) (f n) (a n)) :
    ∃ t, F.Entry b f x a t := by
  obtain ⟨K,hK,bd⟩ := C.pal_bounds x
  have : ∀ᶠ n in tail, a n ∈ K :=
    (h.and (s.lim.eventually bd)).mono fun _ p => p.2 _ p.1.1
  obtain ⟨t,-,ht⟩ := converge hK this
  exact ⟨t,s,ht,h⟩

lemma entry (s : F.Spot b f x) : ∃ a t, F.Entry b f x a t := by
  obtain ⟨a,ha⟩ := select (p := fun n => C.ActEntry (F.U b) (f n))
    (s.late.mono fun n h => F.active b n h)
  exact ⟨a,s.entry_of ha⟩

end Spot

namespace Entry

variable (e : F.Entry b f x a t)
include e

lemma active : C.ActEntry (F.U b) x t :=
  (C.closed_actEntry _).mem_of_tendsto (e.lim.prodMk_nhds e.tok) e.act

lemma distinct : ∀ᶠ n in tail, a n ≠ t := by
  filter_upwards [e.act,e.trace] with n h tr eq
  rw [eq] at h
  obtain ⟨j,hj,d⟩ := F.other b (P.color t)
  obtain ⟨_,_,_,_,_,_,_,_,bad⟩ := tr t t h e.active rfl (fun _ _ => rfl) j hj d
  exact bad rfl

lemma exterior : ∀ᶠ n in tail, P.Occ (a n) (C.proj (f n)) := by
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds (C.proj x)
  let S := {u | P.Firm u ∧ ∃ k ∈ K, P.Pos u k} \ {t}
  have hc : IsClosed S := (P.finite_firm_over hK).sdiff.isClosed
  have ht : Sᶜ ∈ 𝓝 t := hc.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  filter_upwards [e.tok ht, e.proj hx, e.act, e.distinct] with n hn hm ha d
  have pos := C.position ha.1
  exact (P.occ_or_firm pos).resolve_right fun firm => hn ⟨⟨firm,_,hm,pos⟩, d⟩

lemma color : ∀ᶠ n in tail, P.color (a n) = P.color t :=
  e.tok.eventually (P.lc_color.eventually_eq t)

lemma agree : ∀ᶠ n in tail, ∀ u, P.Firm u → P.nu (a n) u = P.nu t u :=
  (e.tok.eventually (P.lc_firm_row.eventually_eq t)).mono fun _ h u hu => congrFun h ⟨u,hu⟩

lemma occ : P.Occ t (C.proj x) :=
  P.isClosed_occ.mem_of_tendsto (e.tok.prodMk_nhds e.proj) e.exterior

lemma shows : F.Shows b x (P.color t) := ⟨_,e.active,e.occ,rfl⟩

lemma shows_of {i} (hi : ∀ᶠ n in tail, P.color (a n) = i) : F.Shows b x i := by
  obtain ⟨_,p,q⟩ := (hi.and e.color).exists
  rw [← p,q]
  exact e.shows

end Entry

variable {i : Color}

lemma Shows.ex (s : F.Shows b x i) : i ∈ P.exPal (C.proj x) := by
  obtain ⟨_,_,h,rfl⟩ := s
  exact P.mem_exPal.mpr ⟨_,h,rfl⟩

lemma Shows.side (s : F.Shows b x i) : i ∈ F.U b := by
  obtain ⟨_,h,_,rfl⟩ := s
  exact h.2.1

lemma Shows.raw (s : F.Shows b x i) : i ∈ P.raw (C.proj x) :=
  P.exPal_subset _ s.ex

variable (F)

lemma shows (b) (hx : x ∈ F.K) : ∃ i, F.Shows b x i := by
  rw [← F.frontier_limit b] at hx
  obtain ⟨f,hf,hm⟩ := hx
  obtain ⟨_,_,e⟩ := Spot.entry (show F.Spot b f x from ⟨hf,hm⟩)
  exact ⟨_,e.shows⟩

lemma exterior_compact (b : Bool) {K} (hc : IsCompact K) :
    ∀ᶠ n in tail, ∀ y ∈ F.Γ b n ∩ K, ∀ t,
      C.ActEntry (F.U b) y t → P.Occ t (C.proj y) := by
  apply tail_by_contra
  intro bad
  push Not at bad
  obtain ⟨f,hf⟩ := select bad
  obtain ⟨x,-,lim⟩ := converge hc (hf.mono fun _ h => h.1.2)
  have s : F.Spot b f x := ⟨lim,hf.mono fun _ h => h.1.1⟩
  obtain ⟨a,ha⟩ := select (hf.mono fun _ h => h.2)
  obtain ⟨_,e⟩ := s.entry_of (ha.mono fun _ h => h.1)
  obtain ⟨_,⟨_,n⟩,occ⟩ := (ha.and e.exterior).exists
  exact n occ

lemma two_raw (hx : x ∈ F.K) : 2 ≤ (P.raw (C.proj x)).card := by
  obtain ⟨i,hi⟩ := F.shows false hx
  obtain ⟨j,hj⟩ := F.shows (!false) hx
  refine Finset.one_lt_card.mpr ⟨_, hi.raw, _, hj.raw, ?_⟩
  rintro rfl
  have := hj.side
  rw [F.compl, Finset.mem_compl] at this
  exact this hi.side

/-- Small physical neighborhood in which one half sees only one raw color. -/
structure Patch (b : Bool) (W : Set ℂ) (i : Color) : Prop where
  mem : i ∈ F.U b
  mono : ∀ z ∈ W, ∀ j ∈ P.raw z, j ∈ F.U b → j = i

private lemma low : ∃ x ∈ F.K, (P.raw (C.proj x)).card < 4 := by
  by_contra! h
  obtain ⟨x,hx⟩ := F.nonempty
  obtain ⟨S⟩ := F.slice false hx univ_mem
  refine S.size.not_subsingleton (P.raw_dust ?_ S.compact S.preconnected)
  rintro _ ⟨z,hz,rfl⟩
  exact le_antisymm (P.raw_card _) (h z (S.in_K hz))

lemma patch : ∃ b W i, F.Patch b W i ∧ ∃ x, Nonempty (F.Slice b x W) := by
  obtain ⟨x,hx,h⟩ := F.low
  have : ∃ b, (P.raw (C.proj x) ∩ F.U b).card ≤ 1 := by
    by_contra! n
    have := Finset.card_inter_add_card_sdiff (P.raw (C.proj x)) (F.U false)
    rw [Finset.sdiff_eq_inter_compl, ← F.compl] at this
    have := n false
    have := n (!false)
    omega
  obtain ⟨b,hb⟩ := this
  obtain ⟨i,hi⟩ := F.shows b hx
  let W := {z | P.raw z ⊆ P.raw (C.proj x)}
  refine ⟨b,W,i,⟨hi.side, fun z hz j r m => ?_⟩, x, F.slice b hx (P.raw_usc _)⟩
  exact Finset.card_le_one.mp hb j (Finset.mem_inter.mpr ⟨hz r, m⟩) i
    (Finset.mem_inter.mpr ⟨hi.raw, hi.side⟩)

variable {F} {W : Set ℂ}

private lemma single_token {U} {L} (hc : IsPreconnected L) (ha : L ⊆ C.active U)
    (un : ∀ x ∈ L, ∀ t u, C.ActEntry U x t → C.ActEntry U x u → t = u) :
    {t | ∃ x ∈ L, C.ActEntry U x t}.Subsingleton := by
  apply IsPreconnected.subsingleton
  let D (A : Set P.Token) := {x | ∃ t, C.ActEntry U x t ∧ t ∈ A}
  have cl {A} (h : IsClosed A) : IsClosed (D A) :=
    P.isClosed_exists C.proper.continuous
      ((C.closed_actEntry _).inter (h.preimage continuous_snd)) fun _ _ h => C.position h.1.1
  apply isPreconnected_closed_iff.mpr
  rintro A B hA hB cov ⟨t,⟨x,hx,e⟩,ht⟩ ⟨u,⟨y,hy,f⟩,hu⟩
  have sub : L ⊆ D A ∪ D B := by
    intro z hz
    obtain ⟨v,hv⟩ := ha hz
    exact (cov (a := v) ⟨z,hz,hv⟩).imp (fun h => ⟨_,hv,h⟩) (fun h => ⟨_,hv,h⟩)
  obtain ⟨z,hz,⟨v,p,hv⟩,w,q,hw⟩ := isPreconnected_closed_iff.mp hc _ _
    (cl hA) (cl hB) sub ⟨x,hx,t,e,ht⟩ ⟨y,hy,u,f,hu⟩
  obtain rfl := un z hz v w p q
  exact ⟨v,⟨z,hz,p⟩,hv,hw⟩

/-- One token along the continuum, with exterior occurrences throughout. -/
lemma Slice.along (S : F.Slice b x W) (p : F.Patch b W i) :
    ∃ f a t, F.Entry b f x a t ∧ P.color t = i ∧
      ∀ᶠ n in tail, ∀ z ∈ S.L n, P.Occ (a n) (C.proj z) := by
  obtain ⟨f,lim,hf⟩ := S.center
  have s : F.Spot b f x := ⟨lim,(hf.and S.late).mono fun _ h => (h.2.2.2 h.1).1⟩
  obtain ⟨a,t,e⟩ := s.entry
  refine ⟨f,a,t,e,p.mono _ (S.sub (S.limit_sub S.center)) _ e.shows.raw e.shows.side,?_⟩
  have ext := F.exterior_compact b (C.proper.isCompact_preimage S.B_compact)
  filter_upwards [S.late,hf,e.act,ext] with n h hn ha occ
  obtain ⟨-,hc,sub⟩ := h
  have active : S.L n ⊆ C.active (F.U b) := fun _ hz => F.active _ _ (sub hz).1
  have col {z} (hz : z ∈ S.L n) {u} (hu : C.ActEntry (F.U b) z u) : P.color u = i :=
    p.mono _ (S.sub (sub hz).2) _ (P.occ_raw (occ z (sub hz) u hu)) hu.2.1
  have un := single_token hc active fun z hz u v eu ev =>
    P.occ_unique (occ z (sub hz) u eu) (occ z (sub hz) v ev)
      ((col hz eu).trans (col hz ev).symm)
  intro z hz
  obtain ⟨u,hu⟩ := active hz
  have : a n = u := un ⟨_,hn,ha⟩ ⟨_,hz,hu⟩
  rw [this]
  exact occ z (sub hz) u hu

end OAI.Geometry.PlaneColoring.Carrier.Frontier
