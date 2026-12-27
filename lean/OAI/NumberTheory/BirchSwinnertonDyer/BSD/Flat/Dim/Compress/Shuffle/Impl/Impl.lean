module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle.Shrink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Providers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle.ReadShrink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BridgeAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Step.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Saturation
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Geometry and assembly of shuffle providers

We apply the bridge and six-point inequality to show every `Six`
motif good. The expander theorem gives arbitrarily large graphs
for the port step; we turn each possibly-loopy permutation into
two loop-free permutations covering its nonloops, and add a cycle.
Thus the supplies dominate the original expansion and are connected
without further hypotheses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle

namespace Impl

def Good (m : Motif) := ∀ d, Allowed d → m.GoodFor d

/-! ## Six-point inequality -/

theorem six (m : Six) : Good m.motif := by
  intro d h
  apply m.good d h.self h.comm
  intro j
  obtain ⟨X,_,_,_,_,f,hf⟩ := h.realize
  have h := CAT.six_point (f m.A) (f m.B) (f (m.C j)) (f (m.D j))
    (f (m.middle false j)) (f (m.middle true j))
  simp only [hf] at h
  exact h

/-! ## Port supply graphs -/

section
variable {V : Type} [Fintype V]

/-- A permutation can be made loopless with any single nonloop
allowed to break (insert a cycle through all fixed points). -/
private lemma repair (g : Equiv.Perm V) (x : V) (hx : g x ≠ x) :
    ∃ h : Equiv.Perm V, (∀ u, h u ≠ u) ∧ (∀ u, g u ≠ u → u ≠ x → h u = g u) := by
  let F : Set V := {u | g u = u} ∪ {x}
  obtain ⟨c,hc,hs⟩ := F.to_countable.exists_cycleOn
  refine ⟨c.trans g, ?_, ?_⟩
  · intro u h
    change g (c u) = u at h
    by_cases hu : g u = u
    · have ux : u ≠ x := by rintro rfl; contradiction
      have hF : u ∈ F := .inl hu
      exact hc.apply_ne ⟨u,hF,x,.inr rfl,ux⟩ hF
        (g.injective (h.trans hu.symm))
    have hcu : c u ≠ u := by intro e; rw [e] at h; contradiction
    have hcu' : g (c u) ≠ c u := by rwa [h,ne_comm]
    have hF : u ∈ F := hs hcu
    have ux : u = x := Or.resolve_left hF hu
    have vx : c u = x := Or.resolve_left (hc.apply_mem_iff.mpr hF) hcu'
    exact hcu (vx.trans ux.symm)
  · intro u hu ux
    have he : c u = u := by
      by_contra e
      exact ux (Or.resolve_left (hs e) hu)
    exact congrArg g he

/-- Each nonloop remains in at least one of two derangements. -/
private lemma cover (g r : Equiv.Perm V) (hr : ∀ u, r u ≠ u) :
    ∃ h : Bool → Equiv.Perm V, (∀ b u, h b u ≠ u) ∧
      ∀ u, g u ≠ u → h false u = g u ∨ h true u = g u := by
  by_cases hn : ∃ x, g x ≠ x
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨h,hd,hk⟩ := repair g x hx
    obtain ⟨h',hd',hk'⟩ := repair g (g x) (g.injective.ne hx)
    refine ⟨fun b => if b then h' else h, ?_, ?_⟩
    · rintro (_|_)
      · exact hd
      · exact hd'
    · intro u hu
      by_cases ux : u = x
      · subst u
        exact .inr (hk' x hx hx.symm)
      · exact .inl (hk u hu ux)
  · exact ⟨fun _ => r, fun _ => hr, fun u hu => (hn ⟨u,hu⟩).elim⟩

private lemma augment [Nontrivial V] {I : Type} [Fintype I] (g : I → Equiv.Perm V) :
    ∃ e : Option (I × Bool) → Equiv.Perm V,
      (∀ i u, e i u ≠ u) ∧
      (∀ f : V → Bool, (∀ i u, f u = f (e i u)) → ∀ x y, f x = f y) ∧
      (∀ d, Allowed d →
        (∑ i, ∑ u, d u (g i u)^2) ≤
        (∑ i, ∑ u, d u (e i u)^2)) := by
  obtain ⟨r,hc,-⟩ := (Set.univ : Set V).to_countable.exists_cycleOn
  have hr (u) : r u ≠ u := hc.apply_ne Set.nontrivial_univ (Set.mem_univ u)
  choose h hd hk using fun i => cover (g i) r hr
  refine ⟨fun i => i.elim r (fun j => h j.1 j.2), ?_, ?_, ?_⟩
  · rintro (_|⟨i,b⟩)
    · exact hr
    · exact hd i b
  · intro f hf x y
    obtain ⟨n,rfl⟩ := hc.exists_pow_eq' Set.finite_univ (Set.mem_univ x) (Set.mem_univ y)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      exact ih.trans (hf none _)
  · intro d hd
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    refine le_trans ?_ (le_add_of_nonneg_left
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun u _ => ?_)
    change _ ≤ d u (h i true u)^2 + d u (h i false u)^2
    by_cases hu : g i u = u
    · rw [hu, hd.self]
      norm_num
      positivity
    rcases hk i u hu with hh|hh
    · rw [hh]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [hh]
      exact le_add_of_nonneg_right (sq_nonneg _)

end

theorem port_good (p : Port)
    (h : ∀ d, Allowed d →
      (∑ u, ∑ v, d u v ^ 2) ≤
        p.K * (2:ℝ)^p.m * ∑ i, ∑ u, d u (p.edge i u)^2) :
    Good p.motif := by
  intro d hd
  change (∑ t : p.Dem, 1 * d t.2.1 t.2.2 ^ 2) ≤
    (2 * p.K * p.deg) * (∑ e : p.Edge, d e.2 (p.edge e.1 e.2)^2)
  simp only [Fintype.sum_prod_type, one_mul, Fintype.sum_bool, Port.deg, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [← two_mul, mul_assoc 2, mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (h d hd) zero_le_two

/-- Port data at a fixed output exponent, with bounded factor. -/
theorem port_family {k : ℕ} (step : Step k) (minimum : ℕ) :
    ∃ (i : ℕ) (ρ : ℝ), minimum ≤ i ∧ 0 < ρ ∧
      ∀ N : ℕ, ∃ p : Port, N ≤ p.m ∧ p.d = 2^i ∧
        2 * (4*p.K+3) * p.d = ρ ∧ Good p.motif := by
  obtain ⟨K,c,hK,-,h⟩ := step.expansions
  let C := Option (Fin c × Bool)
  let i := max minimum (Fintype.card (Option C))
  have slots : Fintype.card (Option C) ≤ 2^i :=
    (le_max_right ..).trans Nat.lt_two_pow_self.le
  refine ⟨i,2 * (4*K+3) * (2^i:ℕ),le_max_left ..,by positivity,?_⟩
  obtain ⟨pad⟩ := Padding.exists_of_card slots
  intro N
  obtain ⟨m,hm,g,hg⟩ := h (N+1)
  have hh : 1 < 2^m := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  have : Nontrivial (Fin (2^m)) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hh)
  obtain ⟨e,hd,hc,he⟩ := augment g
  let p : Port := {
    m := m
    K := K
    pos := hK
    d := 2^i
    C := C
    edge := e
    derange := hd
    connected := hc
    pad := pad
  }
  refine ⟨p,Nat.le_of_succ_le hm,rfl,rfl,port_good p (fun d h => ?_)⟩
  exact (hg d h).trans (mul_le_mul_of_nonneg_left (he d h) (by positivity))

/-! ## Assembly -/

private lemma port_regular (p : Port) (h : Good p.motif) :
    Regular Good p.deg p.d (2 * (4*p.K+3) * p.d) := by
  obtain ⟨C,hC⟩ := port_reads p
  let T := C + p.d + p.m + 1
  have cle : C ≤ T := by unfold T; omega
  have dle : p.d ≤ T := by unfold T; omega
  have mle : p.m ≤ T := by unfold T; omega
  refine ⟨p.motif,p.price,T,h,?_⟩
  intro b hb q S hd hh hs hn
  obtain ⟨f⟩ := p.build_exists S hd (mle.trans hh)
  have fit : FitsFrame T p.d f.frame := by
    constructor
    · rfl
    · change f.plane.t ≤ S.h
      have := f.high; omega
    · change S.h ≤ f.plane.t + T
      have := f.high; omega
    · exact f.arcs.trans (Nat.mul_le_mul_right _ dle)
    · change 1 ≤ T; unfold T; omega
  exact ⟨f.frame,fit,f.factor.le,f.layout,f.pays,
    (hC b (cle.trans hb) S hs hn f).mono (b.tier_mono cle)⟩

private lemma shrink_regular (p : Shrink) : Regular Good p.d p.d' Six.factor := by
  obtain ⟨C,hC⟩ := shrink_reads p
  let T := C + p.six.ratio + p.d + p.cost
  have cle : C ≤ T := by unfold T; omega
  have rle : p.six.ratio ≤ T := by unfold T; omega
  have dle : p.d ≤ T := by unfold T; omega
  have mle : p.cost ≤ T := by unfold T; omega
  refine ⟨p.six.motif,Six.price,T,six _,?_⟩
  intro b hb q S hd hh hs hn
  obtain ⟨f⟩ := p.build_exists S hd (mle.trans hh)
  have fit : FitsFrame T p.d' f.frame := by
    constructor
    · rfl
    · change f.plane.t ≤ S.h
      have := f.high; omega
    · change S.h ≤ f.plane.t + T
      have := f.high; omega
    · exact f.arcs.le.trans (Nat.mul_le_mul_right _ rle)
    · exact dle
  exact ⟨f.frame,fit,f.factor.le,f.layout,f.pays,
    (hC b (cle.trans hb) S hs hn f).mono (b.tier_mono cle)⟩

theorem shrink : HasShrink Good := by
  refine ⟨Six.factor,Six.factor_pos,Six.factor_lt,fun i _ => ⟨Shrink.threshold i, ?_⟩⟩
  intro j hj
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact shrink_regular ⟨i,r⟩

theorem ports {k : ℕ} (step : Step k) : HasPorts Good := by
  intro minimum
  obtain ⟨i,ρ,h₁,h₂,h⟩ := port_family step minimum
  refine ⟨i,ρ,h₁,h₂,?_⟩
  intro N
  obtain ⟨p,hN,hd,rfl,hg⟩ := h N
  refine ⟨p.m,hN,?_⟩
  rw [← hd]
  exact port_regular p hg

end Impl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle
