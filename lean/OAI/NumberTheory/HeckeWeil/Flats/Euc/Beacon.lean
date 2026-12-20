module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Parallel

/-! Finite lit probe by compactness.

`Strip.lit` for finite palettes nearly saturating antipodal distances.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Filter Topology

variable {k : ℕ}

/-- Finite subset in Euclidean space, including center, probes and antipodes; also a tolerance. -/
structure Palette (k L : ℕ) where
  M : ℕ
  le : L ≤ M
  ε : ℝ
  pos : 0 < ε
  t : Set (Space k)
  finite : t.Finite
  zero : 0 ∈ t
  lamp (a : Axis k) : Euc.lamp L a ∈ t
  plus (j : Fin k) : (M : ℝ) • unit j ∈ t
  minus (j : Fin k) : (-(M : ℝ)) • unit j ∈ t

variable {L : ℕ}

/-- Constraints on two copies. -/
structure Palette.Holds (r : Palette k L) (p : Price ℚ (Bool × Space k)) : Prop where
  cap (b) : ∀ x ∈ r.t, ∀ y ∈ r.t, p.d (b, x) (b, y) ≤ dist x y + r.ε
  link : ∀ x ∈ r.t, p.d (false, x) (true, x) ≤ 1
  saturate (b) (j : Fin k) :
    2 * r.M ≤ p.d (b, (-(r.M : ℝ)) • unit j) (b, (r.M : ℝ) • unit j) + r.ε

/-- If near saturation, can detect displacement by a probe. -/
def Beacon (r : Palette k L) (η : ℝ) :=
  ∀ p : Price ℚ (Bool × Space k), r.Holds p →
    ∃ a, p.d (false, 0) (true, 0) + k * (L : ℝ) ≤ k * p.d (false, 0) (true, lamp L a) + η

/-- Contrapose: if all finite palettes fail `Beacon` here, we can take limits with palettes
growing, antipodes receding, tolerance shrinking. In the limit the two copies are exact
charts by antipodal saturation. -/
lemma beacon_limit [Laws] (k0 : 1 ≤ k) (h : ¬Flat (k + 1))
    {η : ℝ} (pos : 0 < η)
    {ι : Type} (U : Ultrafilter ι) (r : ι → Palette k L)
    (long : Tendsto (fun i => ((r i).M : ℝ)) U atTop)
    (fine : Tendsto (fun i => (r i).ε) U (𝓝 0))
    (mem : ∀ x, ∀ᶠ i in U, x ∈ (r i).t) :
    ∃ i, Beacon (r i) η := by
  by_contra! g
  unfold Beacon at g
  push Not at g
  choose P holds dark using g
  have cap (b) (x y) : ∀ᶠ i in U, (P i).d (b, x) (b, y) ≤ dist x y + (r i).ε := by
    filter_upwards [mem x, mem y] with i hx hy
    exact (holds i).cap _ x hx y hy
  have link (x) : ∀ᶠ i in U, (P i).d (false, x) (true, x) ≤ 1 := by
    filter_upwards [mem x] with i hx
    exact (holds i).link x hx
  have bounded (u v) : ∃ c, ∀ᶠ i in U, (P i).d u v ≤ c := by
    obtain ⟨b, x⟩ := u; obtain ⟨b', y⟩ := v
    use dist x y + 2
    filter_upwards [cap b x y, link y, fine.eventually_le_const zero_lt_one]
      with i c l small
    have a : (P i).d (b, y) (b', y) ≤ 1 := by
      cases b <;> cases b'
      · rw [d_self]; norm_num
      · exact l
      · rw [d_comm]; exact l
      · rw [d_self]; norm_num
    linarith [d_tri (P i) (b, x) (b, y) (b', y)]
  obtain ⟨q, lim⟩ := ultralimit U P bounded
  have full (b) (x y) : q.d (b, x) (b, y) = dist x y := by
    let f := Prod.mk b (β := Space k)
    have c : Contract (q.pull f) := by
      intro v w
      rw [Price.d_pull, ← add_zero (dist ..)]
      exact le_of_tendsto_of_tendsto (lim ..) (tendsto_const_nhds.add fine) (cap ..)
    rw [← Price.d_pull q f x y]
    refine congrFun₂ (c.fill (fun j => c.exact ?_)) x y
    refine axis_limit (P := fun i => (P i).pull f)
      (fun u v => by simpa using lim (f u) (f v)) long fine ?_ ?_ ?_
    · exact .of_forall (fun i => by simpa [f] using (holds i).saturate b j)
    · intro u
      filter_upwards [mem u] with i hu
      rw [Price.d_pull]
      exact (holds i).cap b _ ((r i).minus _) u hu
    · intro u
      filter_upwards [mem u] with i hu
      rw [Price.d_pull]
      exact (holds i).cap b _ ((r i).plus _) u hu
  have strip : Strip q (Prod.mk false) (Prod.mk true) :=
    ⟨full _, full _, fun x => le_of_tendsto (lim ..) (link x)⟩
  obtain ⟨a, lit⟩ := strip.lit k0 h L
  have loss := le_of_tendsto_of_tendsto (((lim ..).const_mul _).add_const _)
    ((lim ..).add_const _) (.of_forall fun i => (dark i a).le)
  linarith

/-- Palette including any given finite set; `n` controls catalyst radius and precision. -/
def paint (L n : ℕ) (s : Finset (Space k)) : Palette k L where
  M := n + L
  le := by omega
  ε := 1 / (n + 1 : ℝ)
  pos := by positivity
  t := insert 0 (Set.range (lamp L) ∪
    (Set.range (fun j => ((n + L : ℕ) : ℝ) • unit j) ∪
    (Set.range (fun j => (-((n + L : ℕ) : ℝ)) • unit j) ∪ (s : Set (Space k)))))
  finite := ((Set.finite_range _).union
    ((Set.finite_range _).union ((Set.finite_range _).union s.finite_toSet))).insert _
  zero := .inl rfl
  lamp a := .inr (.inl ⟨a, rfl⟩)
  plus j := .inr (.inr (.inl ⟨j, rfl⟩))
  minus j := .inr (.inr (.inr (.inl ⟨j, rfl⟩)))

lemma beacon [Laws] (k0 : 1 ≤ k) (h : ¬Flat (k + 1)) (L : ℕ)
    {η : ℝ} (pos : 0 < η) :
    ∃ r : Palette k L, Beacon r η := by
  let U := Ultrafilter.of (atTop ×ˢ atTop : Filter (ℕ × Finset (Space k)))
  have le : (U : Filter (ℕ × Finset (Space k))) ≤ atTop ×ˢ atTop := Ultrafilter.of_le _
  have left : Tendsto Prod.fst (U : Filter (ℕ × Finset (Space k))) atTop :=
    tendsto_fst.mono_left le
  have right : Tendsto Prod.snd (U : Filter (ℕ × Finset (Space k))) atTop :=
    tendsto_snd.mono_left le
  obtain ⟨i, b⟩ := beacon_limit k0 h pos U (fun i => paint L i.1 i.2)
    (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f := Prod.fst)
      (g := fun i => i.1 + L) (fun i => Nat.le_add_right ..) left))
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp left)
    (fun x => (right.eventually (eventually_finset_mem_atTop x)).mono
      (fun i hx => .inr (.inr (.inr (.inr hx)))))
  exact ⟨_, b⟩

end OAI.NumberTheory.HeckeWeil.Flats.Euc
