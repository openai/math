module

public import OAI.Geometry.PlaneColoring.Pants.Step

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pants

open Set Filter _root_.Topology Metric
open scoped ComplexConjugate

/-! Nested observers and the limiting frontier. No sphere compactification
or Hausdorff metric needed here: use the upper/lower limit property at finite points. -/

namespace Setup

variable {P : Post} {C : Carrier P} (S : Setup C)

structure Run where
  o : ℕ → S.Observer
  τ : ℕ → ℝ
  z : ∀ n, (o n).Zone (τ n)
  step : ∀ n, Observer.Step (z n) (o (n+1))
  tend : Tendsto τ atTop (𝓝 0)

lemma run : Nonempty S.Run := by
  obtain ⟨τ, -, ht, tend⟩ := exists_seq_strictAnti_tendsto' S.pos
  let z (n) (o : S.Observer) : o.Zone (τ n) :=
    Classical.choice (o.zone (ht n).1 (ht n).2.le)
  choose f hf using fun n o => (z n o).expand
  obtain ⟨o₀⟩ := S.start
  let o : ℕ → S.Observer := Nat.rec o₀ f
  exact ⟨⟨o, τ, fun n => z n (o n), fun n => hf n (o n), tend⟩⟩

variable {S}

namespace Run

variable (r : S.Run) {m n : ℕ}

lemma mono (h : m ≤ n) : (r.o m).K ⊆ (r.o n).K := by
  induction n,h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact ih.trans ((r.step n).grow.trans interior_subset)

lemma avoid (h : m < n) (he : (r.o n).b = (r.o m).b) :
    Disjoint (r.o n).Γ (r.z m).Ω :=
  (r.step m).avoid _ he (r.mono h)

lemma either (b : Bool) (m) : ∃ n ≥ m, (r.o n).b = b := by
  by_cases h : (r.o m).b = b
  · exact ⟨_, le_rfl, h⟩
  · refine ⟨_, Nat.le_succ m, ?_⟩
    rw [(r.step m).flip]
    revert h
    cases (r.o m).b <;> cases b <;> simp

lemma active (b) (m) : ∃ n ≥ m, (r.o n).b = b ∧ (r.o n).Active := by
  obtain ⟨k,hmk,rfl⟩ := r.either b m
  by_cases ha : (r.o k).Active
  · exact ⟨k,hmk,rfl,ha⟩
  · obtain ⟨n,hkn,he⟩ := r.either (r.o k).b (k+1)
    have hn : k < n := hkn
    refine ⟨n,hmk.trans hn.le,he,?_⟩
    by_contra ha'
    obtain ⟨x,hx⟩ := (r.o n).around.conn.nonempty
    exact disjoint_left.mp (r.avoid hn he) hx ((r.z k).inactive ha _ he ha' hx)

def V := ⋃ n, interior (r.o n).K

lemma op : IsOpen r.V := isOpen_iUnion fun _ => isOpen_interior

lemma nonempty : (frontier r.V).Nonempty := by
  have h : S.L.p ∉ r.V := by
    intro hw
    obtain ⟨n,hn⟩ := mem_iUnion.mp hw
    exact (r.o n).misses hn
  exact nonempty_frontier_iff.mpr
    ⟨⟨_,mem_iUnion.mpr ⟨0,(r.o 0).around.interior_p⟩⟩, nonempty_compl.mp ⟨_,h⟩⟩

lemma sub (n) : (r.o n).K ⊆ r.V := (r.step n).grow.trans (fun _ h => mem_iUnion.mpr ⟨_,h⟩)

lemma lower (x) (hx : x ∈ frontier r.V) (A) (ha : A ∈ 𝓝 x) :
    ∀ᶠ n in atTop, ((r.o n).Γ ∩ A).Nonempty := by
  obtain ⟨ε,pos,hε⟩ := Metric.mem_nhds_iff.mp ha
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx.1 ε pos
  obtain ⟨m,hm⟩ := mem_iUnion.mp hy
  filter_upwards [eventually_ge_atTop m] with n hn
  have hy' := r.mono hn (interior_subset hm)
  have hxv : x ∉ r.V := fun h => hx.2 (by rwa [r.op.interior_eq])
  obtain ⟨z,hzb,hzf⟩ := hits_frontier (convex_ball x ε).isPreconnected
    ⟨y,by rwa [mem_ball,dist_comm],hy'⟩
    ⟨x,mem_ball_self pos,fun h => hxv (r.sub n h)⟩
  exact ⟨_,hzf,hε hzb⟩

lemma upper (x) (hx : x ∉ frontier r.V) :
    ∃ A ∈ 𝓝 x, ∀ᶠ n in atTop, Disjoint (r.o n).Γ A := by
  by_cases hc : x ∈ closure r.V
  · have hv : x ∈ interior r.V := by
      by_contra h
      exact hx ⟨hc,h⟩
    obtain ⟨m,hm⟩ := mem_iUnion.mp (interior_subset hv)
    refine ⟨_, isOpen_interior.mem_nhds hm, ?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    exact disjoint_left.mpr fun _ hz hz' => hz.2 (interior_mono (r.mono hn) hz')
  · exact ⟨_, isClosed_closure.isOpen_compl.mem_nhds hc, Eventually.of_forall fun n =>
      disjoint_left.mpr fun _ hz hz' => hz' (subset_closure (r.sub n
        ((r.o n).around.compact.isClosed.frontier_subset hz)))⟩

lemma limit_avoid (m) (x) (hx : x ∈ frontier r.V) : x ∈ S.X \ (r.z m).Ω := by
  let A := (side C (S.U (r.o m).b) ∩ S.X) \ (r.z m).Ω
  have hc : IsClosed A := (r.z m).piece.diff
  suffices x ∈ A from ⟨this.1.2,this.2⟩
  by_contra hn
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (r.lower x hx _ (hc.isOpen_compl.mem_nhds hn))
  obtain ⟨n,h,he⟩ := r.either (r.o m).b (max k (m+1))
  obtain ⟨hkn,hmn⟩ := max_le_iff.mp h
  obtain ⟨y,hy,hyn⟩ := hk n hkn
  have hs := (r.o n).side hy
  rw [he] at hs
  exact hyn ⟨⟨hs,(r.o n).ext hy⟩,disjoint_left.mp (r.avoid hmn he) hy⟩

lemma trace (x) (hx : x ∈ frontier r.V) :
    ∀ᶠ y in 𝓝 x, ∀ n, y ∈ (r.o n).Γ →
      C.Trace (S.U (r.o n).b) (r.z n).cmp (r.o n).Γ y x := by
  have hx' := (r.limit_avoid 0 x hx).1
  have hh : ∀ᶠ y in 𝓝[S.X] x, S.H.g y ∈ ball (S.H.g x) S.δ :=
    (S.contH x hx').tendsto.eventually (isOpen_ball.eventually_mem (mem_ball_self S.pos))
  have hl : ∀ᶠ y in 𝓝[S.X] x, S.L.g y ∈ ball (S.L.g x) S.δ :=
    (S.contL x hx').tendsto.eventually (isOpen_ball.eventually_mem (mem_ball_self S.pos))
  filter_upwards [eventually_nhdsWithin_iff.mp (hh.and hl)] with y hy
  intro n hyn
  obtain ⟨hh,hl⟩ := hy ((r.o n).ext hyn)
  exact (r.z n).trace _ hyn _ (r.limit_avoid n x hx) hh hl

end Run

theorem frontier_exists (S : Setup C) : Nonempty C.Frontier := by
  obtain ⟨r⟩ := S.run
  choose f hle he ha using r.active
  have tend (b) : Tendsto (f b) atTop atTop :=
    tendsto_atTop_mono (hle b) tendsto_id
  refine ⟨{
    U := S.U
    K := frontier r.V
    Γ := fun b n => (r.o (f b n)).Γ
    τ := fun b n => r.τ (f b n)
    cmp := fun b n => (r.z (f b n)).cmp
    D := S.δ
    card := S.card
    compl := S.complU
    nonempty := r.nonempty
    compact := fun b n => (r.o _).around.compact_frontier
    connected := fun b n => (r.o _).around.conn
    active := ?_
    pos := S.pos
    diam := fun b n => (r.o _).diam
    tendsto := fun b => r.tend.comp (tend b)
    upper := ?_
    lower := fun b x hx A hA => (tend b).eventually (r.lower x hx A hA)
    trace := ?_
  }⟩
  · intro b n
    have h := ha b n
    unfold Observer.Active at h
    rwa [he] at h
  · intro b x hx
    obtain ⟨A,hA,h⟩ := r.upper x hx
    exact ⟨A,hA,(tend b).eventually h⟩
  · intro b x hx
    filter_upwards [r.trace x hx] with y hy
    intro n hyn
    have h := hy _ hyn
    rwa [he] at h

end Setup
end OAI.Geometry.PlaneColoring.Pants
