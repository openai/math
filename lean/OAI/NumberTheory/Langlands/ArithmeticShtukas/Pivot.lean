module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carriage
public import OAI.NumberTheory.Langlands.ToriEdge
import OAI.NumberTheory.Langlands.Idele.Coin
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Road

/-!
# Joining excursions

A pivot excursion overlaps both given idèle offset families. We
arrange enough spacing to use a single prime for adjustments.
P5 `pulse:transfer` final paragraph.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

variable {s : Stage g.d.N} {S : Finset Nat.Primes}
  {r : TimeGroup K → Idele g.E → Prop}

omit [Evaluators K] in
private lemma board_lim (hr : g.RoundTrip r)
    {z : I → Idele g.E} {z₀} (hz : Tendsto z U.f (𝓝 z₀)) :
    ∃ (x : I → TimeGroup K) (x₀ : TimeGroup K), Tendsto x U.f (𝓝 x₀) ∧
      x₀.1 = (Idele.time _ z₀)⁻¹ ∧
      ∀ i, g.frob (x i) = 1 ∧ r (x i) (z i) := by
  choose x hx using fun i => hr.board (z i)
  have ht : Tendsto (fun i => (x i).1) U.f (𝓝 (Idele.time _ z₀)⁻¹) :=
    ((Idele.time _).continuous.continuousAt.tendsto.comp hz).inv.congr
      fun i => (hr.time (hx i).2).symm
  obtain ⟨k,_,hk⟩ := isCompact_univ.ultrafilter_le_nhds'
    (U.ultra.map fun i => (x i).2) (show Set.univ ∈ U.f from univ_mem)
  exact ⟨x, (_,k), ht.prodMk_nhds hk, rfl, hx⟩

private lemma narrow_gaps {m} {f k : Fin m → ℝ} {B D P}
    (h : Spacing.Gaps f (B + D) P) (e : ∀ i, |k i - f i| ≤ D) :
    Spacing.Gaps k B P where
  low := h.low
  start i := by linarith [h.start i, (abs_le.mp (e i)).1]
  stop i := by linarith [h.stop i, (abs_le.mp (e i)).2]
  gap {i j} hij := by
    linarith [h.gap hij, (abs_le.mp (e i)).2, (abs_le.mp (e j)).1]

variable [HasDonors g K]

/-- Choose an eligible lifted excursion overlapping any two converging
offset families to left and right. -/
lemma Config.RoundTrip.pivot (hr : g.RoundTrip r)
    {x : Ramp g.clock I} (hx : g.Variegated s U x) (hS : S.Nonempty)
    {a b : I → s.Packet → Idele g.E}
    (ha : ∃ z, Tendsto a U.f (𝓝 z))
    (hb : ∃ z, Tendsto b U.f (𝓝 z)) :
    ∃ (e : Excursion g K s I) (c : I → s.Packet → Idele g.E),
      g.SplitAt e.d ∧ e.n = 0 ∧
      e.Eligible S U x ∧ e.Lift U r c ∧
      (∀ i, g.setup.Overlap S (a i) (c i)) ∧
      (∀ i, g.setup.Overlap S (c i) (b i)) := by
  obtain ⟨p,hp⟩ := hS
  obtain ⟨a₀,ha⟩ := ha
  obtain ⟨b₀,hb⟩ := hb
  obtain ⟨D,hD,coin⟩ := Idele.overlap_time (E := g.E) p U.f
  obtain ⟨N,hN⟩ := Spacing.size_stable hx
  obtain ⟨w,hw,hs⟩ := Road.exists_wide g K s S (B := N + D) (by positivity) 1
  choose z z₀ hz hd h₁ h₂ using fun j =>
    coin _ _ _ _ (tendsto_pi_nhds.mp ha j) (tendsto_pi_nhds.mp hb j)
      (w.pre j).1.toAdd
  choose y y₀ hy ht hcurr using fun j => board_lim hr (hz j)
  let e : Excursion g K s I := ⟨w.d,0,fun i j => y j i⟩
  have curr (i) : e.curr i = e.pre i := by simp [e,Excursion.curr]
  have pre : Tendsto e.pre U.f (𝓝 y₀) := tendsto_pi_nhds.mpr hy
  have gaps : Spacing.Gaps (fun j => (y₀ j).1.toAdd) N e.d.P :=
    narrow_gaps hw.gaps (fun j => by simpa only [ht] using hd j)
  refine ⟨e, (fun i j => z j i), hs, rfl, ⟨⟨hx.nonempty, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨t,hc,ht⟩ := hx.all k hk
    refine ⟨_, Config.tendsto_relag pre hc, Spacing.range ht (fun j => ?_) gaps⟩
    refine le_of_tendsto (tendsto_pi_nhds.mp hc j).abs (hN.mono fun i hi => ?_)
    exact Spacing.size_le.mp hi.le k hk j
  · refine ⟨hw.prime, by simp [e], .of_forall fun i => ?_, y₀, pre⟩
    rw [curr]
    exact fun j => (hcurr j i).1
  · refine ⟨⟨z₀, tendsto_pi_nhds.mpr hz⟩, .of_forall fun i => ?_⟩
    rw [curr]
    exact fun j => (hcurr j i).2
  · exact fun i => .inl (fun j => h₁ j i)
  · exact fun i => .inr ⟨p,hp,fun j => h₂ j i⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
