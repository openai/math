module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsControl

/-!
# Parameters in the space of news

We work throughout directly with representatives in `News` as in *Smooth Branching*.
`newsSmall` is the zero-neighborhood filter for the Schwartz topology; in
particular elements of an event in this filter need **not** be pulses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

open SmoothBranching

/-- Schwartz news tending to zero, in all the seminorms. -/
def newsSmall : Filter News :=
  ⨅ n : ℕ, 𝓟 {f | f.Schwartz ∧ News.Control n n f (1 / (n + 1))}

lemma newsSmall_basis : newsSmall.HasAntitoneBasis
    (fun n : ℕ => {f | f.Schwartz ∧ News.Control n n f (1 / (n + 1))}) := by
  refine (fun h => ⟨hasBasis_iInf_principal h.directed_ge, h⟩) ?_
  intro m n h f hf
  refine ⟨hf.1, (hf.2.lower h (by exact_mod_cast h)).mono ?_⟩
  gcongr

instance : newsSmall.IsCountablyGenerated := newsSmall_basis.isCountablyGenerated

lemma eventually_newsSmall_schwartz : ∀ᶠ f in newsSmall, f.Schwartz :=
  newsSmall_basis.eventually_iff.mpr ⟨0, trivial, fun _ h => h.1⟩

lemma eventually_newsSmall_control (k : ℕ) (w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in newsSmall, News.Control k w f ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine newsSmall_basis.eventually_iff.mpr ⟨max (max k ⌈w⌉₊) n, trivial, fun f h =>
    (h.2.lower ((le_max_left ..).trans (le_max_left ..))
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans (le_max_left ..))))).mono
        (le_trans ?_ hn.le)⟩
  gcongr
  exact le_max_right ..

variable {ι : Type*} {l : Filter ι} {f g : ι → News}

lemma tendsto_newsSmall :
    Tendsto f l newsSmall ↔ (∀ᶠ i in l, News.Schwartz (f i)) ∧
      ∀ k w ε, 0 < ε → ∀ᶠ i in l, News.Control k w (f i) ε :=
  ⟨fun h => ⟨h.eventually eventually_newsSmall_schwartz,
    fun k w _ hε => h.eventually (eventually_newsSmall_control k w hε)⟩,
   fun h => newsSmall_basis.tendsto_right_iff.mpr fun n _ =>
     h.1.and (h.2 n n (1 / (n + 1)) (by positivity))⟩

lemma pure_le_newsSmall : pure (0 : News) ≤ newsSmall :=
  fun _ h =>
    let ⟨_, hn⟩ := newsSmall_basis.mem_iff.mp h
    hn ⟨.zero', .zero (by positivity)⟩

instance : newsSmall.NeBot := neBot_of_le pure_le_newsSmall

lemma tendsto_newsSmall_add (hf : Tendsto f l newsSmall) (hg : Tendsto g l newsSmall) :
    Tendsto (fun i => f i + g i) l newsSmall := by
  obtain ⟨sf, cf⟩ := tendsto_newsSmall.mp hf
  obtain ⟨sg, cg⟩ := tendsto_newsSmall.mp hg
  refine tendsto_newsSmall.mpr ⟨(sf.and sg).mono (fun _ h => h.1.add h.2), fun k w ε hε => ?_⟩
  filter_upwards [sf, sg, cf k w _ (half_pos hε), cg k w _ (half_pos hε)]
    with i hs ht h₁ h₂
  simpa only [add_halves] using h₁.add h₂ hs.toSmooth ht.toSmooth

lemma tendsto_newsSmall_neg (hf : Tendsto f l newsSmall) :
    Tendsto (fun i => -(f i)) l newsSmall :=
  let h := tendsto_newsSmall.mp hf
  tendsto_newsSmall.mpr ⟨h.1.mono (fun _ h => h.neg),
    fun k w ε hε => (h.2 k w ε hε).mono fun _ h => h.neg⟩

lemma tendsto_newsSmall_sub (hf : Tendsto f l newsSmall) (hg : Tendsto g l newsSmall) :
    Tendsto (fun i => f i - g i) l newsSmall := by
  simpa only [sub_eq_add_neg] using tendsto_newsSmall_add hf (tendsto_newsSmall_neg hg)

/-- Open in the Schwartz topology. -/
def NewsOpen (U : Set News) : Prop :=
  ∀ f ∈ U, f.Schwartz ∧ ∀ᶠ g in newsSmall, f + g ∈ U

lemma exists_newsOpen_subset {U : Set News} (h : U ∈ newsSmall) :
    ∃ V ⊆ U, NewsOpen V ∧ 0 ∈ V := by
  let V := {f : News | f.Schwartz ∧ ∀ᶠ g in newsSmall, f + g ∈ U}
  refine ⟨V, ?_, ?_, .zero', by simpa⟩
  · intro f hf
    simpa using pure_le_newsSmall hf.2
  · rintro f ⟨hf, hU⟩
    have hb : ∀ᶠ gh in newsSmall ×ˢ newsSmall, f + (gh.1 + gh.2) ∈ U :=
      (tendsto_newsSmall_add tendsto_fst tendsto_snd).eventually hU
    refine ⟨hf, ?_⟩
    filter_upwards [eventually_newsSmall_schwartz, hb.curry] with g hg hgh
    exact ⟨hf.add hg, by simpa [add_assoc] using hgh⟩

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Jointly smooth pulse family. -/
structure PulseFamily (D : Set X) (n : X → News) : Prop where
  smooth : ∀ z ∈ D, News.Smooth (n z)
  cd : ∀ z ∈ D, ∀ p ∈ NP.cyl, ContDiffAt ℝ ∞ (Function.uncurry n) (z, p)
  support : ∃ R : ℝ, ∀ z ∈ D, ∀ p, R ≤ |p 0| → n z p = 0

variable {D D' : Set X} {n m : X → News}

lemma PulseFamily.compactTime (h : PulseFamily D n) {z} (hz : z ∈ D) :
    News.CompactTime (n z) :=
  let ⟨R, hR⟩ := h.support
  ⟨R, hR z hz⟩

lemma PulseFamily.mono (h : PulseFamily D n) (hs : D' ⊆ D) : PulseFamily D' n where
  smooth _ hz := h.smooth _ (hs hz)
  cd _ hz := h.cd _ (hs hz)
  support := h.support.imp fun _ hR z hz => hR z (hs hz)

lemma PulseFamily.add (h : PulseFamily D n) (h' : PulseFamily D m) :
    PulseFamily D (fun z => n z + m z) where
  smooth _ hz := (h.smooth _ hz).add (h'.smooth _ hz)
  cd _ hz p hp := (h.cd _ hz p hp).add (h'.cd _ hz p hp)
  support := by
    obtain ⟨R, hR⟩ := h.support
    obtain ⟨S, hS⟩ := h'.support
    refine ⟨max R S, fun z hz p hp => ?_⟩
    obtain ⟨hr, hs⟩ := max_le_iff.mp hp
    rw [Pi.add_apply, hR z hz p hr, hS z hz p hs, add_zero]

lemma PulseFamily.const (g : News) (hg : g.Smooth) (hc : g.CompactTime) :
    PulseFamily D (fun _ => g) where
  smooth _ _ := hg
  cd _ _ p hp := (hg.angular p hp).cd.comp _ contDiffAt_snd
  support :=
    let ⟨R, h⟩ := hc
    ⟨R, fun _ _ => h⟩

lemma PulseFamily.smul (h : PulseFamily D n) (c : ℝ) :
    PulseFamily D (fun z => c • n z) where
  smooth _ hz := (h.smooth _ hz).smul c
  cd _ hz p hp := (h.cd _ hz p hp).const_smul c
  support := h.support.imp fun _ hR z hz p hp => by
    rw [Pi.smul_apply, hR z hz p hp, smul_zero]

end

variable {Y : Type} {D D' : Set (ℝ × Y)} {n m : ℝ × Y → News}

def StrengthAffine (D : Set (ℝ × Y)) (n : ℝ × Y → News) : Prop :=
  ∀ y, ∃ f g : News, ∀ b : ℝ, (b, y) ∈ D → n (b, y) = f + b • g

lemma StrengthAffine.mono (h : StrengthAffine D n) (hs : D' ⊆ D) : StrengthAffine D' n :=
  fun y =>
    let ⟨f, g, H⟩ := h y
    ⟨f, g, fun _ hz => H _ (hs hz)⟩

lemma StrengthAffine.add (h : StrengthAffine D n) (h' : StrengthAffine D m) :
    StrengthAffine D (fun z => n z + m z) :=
  fun y => by
    obtain ⟨f, g, h₁⟩ := h y
    obtain ⟨f', g', h₂⟩ := h' y
    refine ⟨f + f', g + g', fun _ hz => ?_⟩
    dsimp only
    rw [h₁ _ hz, h₂ _ hz, smul_add, add_add_add_comm]

lemma StrengthAffine.const (g : News) : StrengthAffine D (fun _ => g) :=
  fun _ => ⟨g, 0, fun _ _ => by rw [smul_zero, add_zero]⟩

lemma StrengthAffine.smul (h : StrengthAffine D n) (c : ℝ) :
    StrengthAffine D (fun z => c • n z) :=
  fun y => by
    obtain ⟨f, g, H⟩ := h y
    refine ⟨c • f, c • g, fun _ hz => ?_⟩
    dsimp only
    rw [H _ hz, smul_add, smul_comm c]

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Smooth coordinates `(b, y, s) ↦ n (b, y) + s` on a nonempty open set,
when `D` is nonempty open and `s` ranges over a zero neighborhood (open)
in Schwartz news, restricted to the kernel of `L`. The functional `L`
supplied here is continuous even for pointwise convergence.
-/
structure NewsChart (D : Set (ℝ × Y)) (n : ℝ × Y → News) : Prop
    extends PulseFamily D n where
  affine : StrengthAffine D n
  proj : ∃ (L : News →L[ℝ] ℝ × Y) (a : ℝ × Y), ∀ z ∈ D, L (n z) = a + z

lemma NewsChart.mono (h : NewsChart D n) (hs : D' ⊆ D) : NewsChart D' n :=
  let ⟨L, a, H⟩ := h.proj
  ⟨h.toPulseFamily.mono hs, h.affine.mono hs, L, a, fun _ hz => H _ (hs hz)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
