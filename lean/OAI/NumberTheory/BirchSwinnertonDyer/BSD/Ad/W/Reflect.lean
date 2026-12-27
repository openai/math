module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Reflect.Fold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Transplant

/-!
# Reflection on closed surfaces

The bridge principle compares cost changes on a compact patch before
finiteness of energy is known. If changing the field from f to f' and
similarly F to F' on the other surface, matching on the patch,
finiteness for f,F,F' implies finiteness for f', and
`energy f' − energy f = energy F' − energy F`.

Thus reflection propagates: change a field in a patch adapted to the torus,
and extend the two local fields to the torus. Match energy changes,
mirror energy changes, and Dirichlet changes. Thus if reflection holds
before change it still holds. Reach any field starting from a constant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate


namespace W
universe u

variable {X : Type u} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
variable {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]

lemma Alter.resolve {p : Patch S T} {K : Set S} {f f' : S → X} {F F' : T → Y}
    (a : Alter p K f f' F F')
    (hf' : ∀ z, NiceAt f' z) (hf : Lower f')
    (h : Tendsto (fun s => s.cost f) (feed S) (𝓝 (energy f)))
    (hF : Tendsto (fun t => t.cost F) (feed T) (𝓝 (energy F)))
    (hF' : Tendsto (fun t => t.cost F') (feed T) (𝓝 (energy F'))) :
    FiniteEnergy f' ∧ energy f' - energy f = energy F' - energy F := by
  rw [sub_eq_iff_eq_add]
  refine hf.eq hf' (fun ε hε => ?_)
  obtain ⟨u,hu,hku,hp⟩ := exists_compact_between a.compact p.open_source a.source
  intro hn
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨_,⟨s,t,hs,ht,ha⟩,hb,hs',ht'⟩ := ((Mesh.aligned p hu hp).and
    ((bridge a hku hδ).and
      ((feed_thin ((Metric.tendsto_nhds.mp h _ hδ).and hn)).and
        (feed_thin (Metric.tendsto_nhds.mp (hF'.sub hF) _ hδ))))).exists
  obtain ⟨e₁,en⟩ := hs' s hs
  have e₂ := ht' t ht
  rw [Real.dist_eq] at e₁ e₂
  apply en
  rw [abs_lt]
  constructor <;> linarith only [abs_lt.mp (hb s t hs ht ha), abs_lt.mp e₁, abs_lt.mp e₂]

omit [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  [GoodMetric T] [CompactSpace T] [ConnectedSpace T] in
lemma alter_id {p : Patch S T} {K : Set S} (hK : IsCompact K)
    {f f' : S → X} {g g' : T → X}
    (hf : ∀ z, NiceAt f z) (hf' : ∀ z, NiceAt f' z)
    (hg : ∀ z, NiceAt g z) (hg' : ∀ z, NiceAt g' z)
    (r : Rel p K f g) (r' : Rel p K f' g')
    (e : EqOn f f' Kᶜ) (e' : EqOn g g' (p '' K)ᶜ) :
    Alter p K f f' g g' := by
  refine ⟨hK,r.source,continuous_of_nice hf,continuous_of_nice hf',
    continuous_of_nice hg,continuous_of_nice hg',e,e',fun z hz =>
      ⟨_, (r.germ z hz).and (r'.germ z hz), fun _ => id, ?_,
        fun _ h => h.1, fun _ h => h.2⟩⟩
  exact ⟨fun _ _ => isometry_id, fun _ _ => Preserves.id,
    ⟨_, fun x => (LipschitzWith.const x).lipschitzOnWith⟩, fun _ _ _ h => h⟩

/-- Standing lower-bound hypothesis (later discharged via insertion). -/
def Sound (X : Type u) [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X] : Prop :=
  ∀ {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
    {f : S → X}, (∀ z, NiceAt f z) → Lower f

lemma constant_resolution (hs : Sound X) (o : X) :
    FiniteEnergy (fun _ : S => o) ∧ energy (fun _ : S => o) = 0 := by
  refine (hs fun _ => niceAt_const).eq (fun _ => niceAt_const) (fun ε hε => ?_)
  exact (Eventually.of_forall fun s => by simpa [Sample.cost,Function.comp_def] using hε).frequently

variable [MeasurableSpace S] [BorelSpace S]
variable [MeasurableSpace T] [BorelSpace T]

omit [GoodMetric S] [CompactSpace S] [ConnectedSpace S] [MeasurableSpace S] [BorelSpace S]
  [CAT0 X] [CompleteSpace X] [WSpace X] in
lemma mirror_nice {f : S → X} (hf : ∀ z, NiceAt f z) :
    ∀ z, NiceAt (f ∘ ofMirror) z :=
  fun _ => (niceAt_ofMirror ..).mpr (hf _)

omit [GoodMetric S] [ConnectedSpace S] in
lemma dir_finite {M : Type*} [MetricSpace M] {f : S → M} (h : ∀ z, NiceAt f z) :
    (dir M).mass f univ < ∞ :=
  dir_mass_lt_top isCompact_univ (fun _ _ => h _)

structure Resolved (f : S → X) : Prop where
  nice : ∀ z, NiceAt f z
  finite : FiniteEnergy f
  mirror_finite : FiniteEnergy (f ∘ ofMirror)
  reflection : energy f + energy (f ∘ ofMirror) = 2 * ((dir X).mass f).real univ

namespace Resolved
variable {f f' : S → X}

lemma constant (hs : Sound X) (o : X) : Resolved (fun _ : S => o) := by
  obtain ⟨h,e⟩ := constant_resolution (S:=S) hs o
  obtain ⟨h',e'⟩ := constant_resolution (S:=Mirror S) hs o
  exact ⟨fun _ => niceAt_const,h,h',by simp [dir_const, Function.comp_def,e,e']⟩

lemma lim (hf : Resolved f) (hs : Sound X) :
    Tendsto (fun s => s.cost f) (feed S) (𝓝 (energy f)) :=
  (hs hf.nice).tendsto hf.nice hf.finite

lemma lim' (hf : Resolved f) (hs : Sound X) :
    Tendsto (fun s => s.cost (f ∘ ofMirror)) (feed (Mirror S)) (𝓝 (energy (f ∘ ofMirror))) :=
  (hs (mirror_nice hf.nice)).tendsto (mirror_nice hf.nice) hf.mirror_finite

lemma step (hs : Sound X) (good : ∀ {g : T → X}, (∀ z, NiceAt g z) → Resolved g)
    (hf : Resolved f) (hf' : ∀ z, NiceAt f' z)
    (p : Patch S T) {K : Set S} (hK : IsCompact K) (hp : K ⊆ p.source)
    (e : EqOn f f' Kᶜ) :
    Resolved f' := by
  obtain ⟨g,g',hn,hn',r,r',e'⟩ := extend_pair p hK hp
    (fun _ _ => hf.nice _) (fun _ _ => hf' _) e (f Classical.ofNonempty)
  have hg := good hn
  have hg' := good hn'
  obtain ⟨h₁,h₂⟩ := (alter_id hK hf.nice hf' hn hn' r r' e e').resolve hf' (hs hf')
    (hf.lim hs) (hg.lim hs) (hg'.lim hs)
  have hk : IsCompact (ofMirror ⁻¹' K) := hK
  obtain ⟨h₃,h₄⟩ := (alter_id hk (mirror_nice hf.nice) (mirror_nice hf') (mirror_nice hn)
    (mirror_nice hn') r.mirror r'.mirror e e').resolve (mirror_nice hf') (hs (mirror_nice hf'))
    (hf.lim' hs) (hg.lim' hs) (hg'.lim' hs)
  refine ⟨hf',h₁,h₃,?_⟩
  have d := charge_delta (dir X) hK.isClosed e (dir_finite hf.nice) (dir_finite hf')
  rw [r.real _ hK.measurableSet,r'.real _ hK.measurableSet,
    ← charge_delta _ (r.compact hK).isClosed e' (dir_finite hn) (dir_finite hn')] at d
  linarith only [hf.reflection,hg.reflection,hg'.reflection,d,h₂,h₄]

lemma propagate (hs : Sound X) (good : ∀ {g : T → X}, (∀ z, NiceAt g z) → Resolved g)
    (hf : ∀ z, NiceAt f z) : Resolved f := by
  let P (K : Set S) := ∀ ⦃g : S → X⦄, Resolved g →
    ∃ g', Resolved g' ∧ EqOn g' f (K ∪ {x | g x = f x})
  suffices h : P univ by
    obtain ⟨g,hg,e⟩ := h (constant hs (f Classical.ofNonempty))
    rwa [show g = f from funext fun _ => e (Or.inl trivial)] at hg
  refine isCompact_univ.induction_on ?_ ?_ ?_ ?_
  · exact fun _ hg => ⟨_,hg,by simp [EqOn]⟩
  · intro _ _ hsub ht _ hg
    obtain ⟨_,h,e⟩ := ht hg
    exact ⟨_,h,e.mono (union_subset_union hsub Subset.rfl)⟩
  · intro _ _ h₁ h₂ _ hg
    obtain ⟨_,hg₁,e₁⟩ := h₁ hg
    obtain ⟨_,hg₂,e₂⟩ := h₂ hg₁
    refine ⟨_,hg₂,?_⟩
    rintro x ((hx|hx)|hx)
    · exact e₂ (.inr (e₁ (.inl hx)))
    · exact e₂ (.inl hx)
    · exact e₂ (.inr (e₁ (.inr hx)))
  · intro x _
    obtain ⟨p,hp⟩ := patch_exists (T:=T) x
    obtain ⟨K,hK,hx,hkp⟩ := exists_compact_between isCompact_singleton p.open_source
      (singleton_subset_iff.mpr hp)
    obtain ⟨φ,hφ,hoff⟩ := shade_exists isCompact_singleton
      (fun _ hz => mem_interior_iff_mem_nhds.mp (hx hz))
    refine ⟨{y | φ y = 1}, nhdsWithin_le_nhds (hφ.one x rfl), fun g hg =>
      ⟨_,step hs good hg (fun z => (hφ.nice z).mix (hg.nice z) (hf z)) p
        hK hkp (fun z hz => by simp [hoff _ hz]),?_⟩⟩
    rintro z ((hz : φ z = 1)|(hz : g z = f z)) <;> simp [hz]

end Resolved

theorem resolve (B : Reflect.Bench.{u}) (hs : Sound X) {f : S → X}
    (hf : ∀ z, NiceAt f z) : Resolved f := by
  refine Resolved.propagate (T:=Torus) hs (fun {_} hg => ?_) hf
  obtain ⟨a,b,c⟩ := B.reflect hg (hs hg) (hs (mirror_nice hg))
  exact ⟨hg,a,b,c⟩

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
