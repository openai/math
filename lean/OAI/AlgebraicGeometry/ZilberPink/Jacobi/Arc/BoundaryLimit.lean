module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Arc.LaurentTransfer

/-!
# Reading the limit at a boundary point
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic AG Set Filter _root_.Topology

variable {X : Type} [Var X] [QForm X]
variable {D : Type} [TopologicalSpace D]

variable {u : D → X} {d : D}

omit [TopologicalSpace D] in
lemma above {p : D → Prop} (h : ∀ᶠ d' in comap u (qnhds (u d)), p d') : p d := by
  let := qzar X
  exact (eventually_comap.mp h).self_of_nhds d rfl

lemma tip_rim (u : D → X) (d) : tip d ≤ rim u (u d) := fun _ h => above (d:=d) (rim_iff.mp h)

lemma rim_ne (u : D → X) (d) : NeBot (rim u (u d)) := NeBot.mono inferInstance (tip_rim u d)

variable {Y : Type} [Var Y] [QForm Y] {g : D × ℂ → Y}

/-- Arc-centered evaluation at z. -/
structure Pool (u : D → X) (d : D) (g : D × ℂ → Y) (z : Y) : Prop where
  settle {O : Set Y} : ZO O → Defined O → z ∈ O →
    ∀ᶠ w in rim u (u d), g w ∈ O
  listen (h : Y → ℂ) : QMorphAt h z → LeadingFamily u (u d) (h ∘ g)
  limit : ∃ l : Filter (D × ℂ), NeBot l ∧ l ≤ tip d ∧ Tendsto g l (𝓝 z)

lemma LaurentControl.pool [CompactSpace Y] {y} (h : LaurentControl u (u d) g y) : ∃ z, Pool u d g z := by
  let v := Ultrafilter.of (tip d)
  let z := (v.map g).lim
  have t : Tendsto g v (𝓝 z) := (v.map g).le_nhds_lim
  have a := Ultrafilter.of_le (tip d)
  have b : (v : Filter _) ≤ rim u (u d) := a.trans (tip_rim ..)
  have f (s : Set Y) (k : ZO s) (c : Defined s) (m : z ∈ s) : y ∈ s := by
    by_contra ne
    obtain ⟨_,hs,ns⟩ := ((t.eventually (k.isOpen.mem_nhds m)).and
      (((h.law _ k.zk.compl c.compl).mpr ne).filter_mono b)).exists
    exact ns hs
  exact ⟨z,
    fun {_} k c m => (h.law _ k.zk c).mpr (f _ k c m),
    fun p hp => h.read _ (f _ zo_qmorphAt defined_qmorphAt hp),
    _,inferInstance,a,t⟩

lemma tip_pow (d : D) (n : ℕ) :
    Tendsto (fun z => z.2 ^ n) (tip d) (𝓝 ((0:ℂ)^n)) :=
  (continuousAt_snd.tendsto.mono_left (tip_le d)).pow n

namespace Pool
variable {z} (p : Pool u d g z)
include p

lemma crown {f : Y → ℂ} (q : QMorphAt f z) :
    f ∘ g =ᶠ[rim u (u d)] 0 ∨ ∃ (n : ℕ), ∃ a, Crown u (u d) (f ∘ g) a n := by
  rcases p.listen f q with h | ⟨a,n,c⟩
  · exact Or.inl h
  cases n with
  | ofNat n => exact Or.inr ⟨n,a,c⟩
  | negSucc n =>
    obtain ⟨l,_,b,t⟩ := p.limit
    have ca := (above c.2.2).2.mono_left b
    simp only [zpow_negSucc, div_inv_eq_mul] at ca
    have v := (q.morphAt.holAt.continuousAt.tendsto.comp t).mul
      ((tip_pow d (n+1)).mono_left b)
    exact (c.2.1 ((tendsto_nhds_unique ca v).trans (by simp))).elim

lemma unique {f : Y → ℂ} (q : QMorphAt f z) {x}
    (t : Tendsto (f ∘ g) (tip d) (𝓝 x)) : x = f z := by
  obtain ⟨l,_,b,s⟩ := p.limit
  exact tendsto_nhds_unique (t.mono_left b) (q.morphAt.holAt.continuousAt.tendsto.comp s)

lemma lead {f : Y → ℂ} (q : QMorphAt f z)
    (ne : ∀ᶠ w in rim u (u d), f (g w) ≠ 0) (zero : f z = 0) :
    ∃ (n : ℕ), n ≠ 0 ∧ ∃ a, Crown u (u d) (f ∘ g) a n := by
  rcases p.crown q with e | ⟨n,a,c⟩
  · have := rim_ne u d
    obtain ⟨_,nz,z⟩ := (ne.and e).exists
    exact (nz z).elim
  refine ⟨n,?_,a,c⟩
  rintro rfl
  exact c.2.1 ((p.unique q (by simpa [Function.comp_def] using (above c.2.2).2)).trans zero)

lemma scalar {f : Y → ℂ} (q : QMorphAt f z) :
    ∃ a : X → ℂ, QMorphAt a (u d) ∧
      ∀ᶠ v in comap u (qnhds (u d)), Tendsto (f ∘ g) (tip v) (𝓝 (a (u v))) := by
  rcases p.crown q with e | ⟨n,a,c⟩
  · exact ⟨_,QMorph.zero.qmorphAt _, (rim_iff.mp e).mono
      fun _ e => tendsto_const_nhds.congr' (EventuallyEq.symm e)⟩
  refine ⟨_, c.1.mul ((QMorph.zero.pow n).qmorphAt _), ?_⟩
  filter_upwards [c.2.2] with v cv
  refine (cv.2.mul (tip_pow v n)).congr' ?_
  filter_upwards [tip_ne v] with w nw
  rw [zpow_natCast,div_mul_cancel₀ _ (pow_ne_zero _ nw)]

end Pool
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
