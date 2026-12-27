module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Transplant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Torus

/-!
# Charges from closed surface tests

On a Busemann target every nice germ can be represented on a closed surface.
Thus patch-compatible measures on global nice fields there (`Seed`)
are equivalent to a charge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate


namespace W

section
variable {S : Type} [TopologicalSpace S] [Surface S]
variable {T : Type} [TopologicalSpace T] [Surface T]
variable {X : Type*}

lemma Rel.exists_nhds {p : Patch S T} {f : S → X} {g : T → X} {x : S}
    (h : Rel p {x} f g) : ∃ K ∈ 𝓝 x, Rel p K f g := by
  have he := h.germ x (mem_singleton x)
  exact ⟨_, inter_mem (p.source_mem_nhds (h.source (mem_singleton x)))
    (he.eventually_nhds), inter_subset_left, fun _ hx => hx.2⟩

end

section
variable {X : Type*} [MetricSpace X] [Busemann X]
variable {S : Type} [TopologicalSpace S] [Surface S]

lemma germ_torus {f : S → X} {x} (hf : NiceAt f x) :
    ∃ (p : Patch S Torus) (g : Torus → X),
      (∀ z, NiceAt g z) ∧ ∃ K ∈ 𝓝 x, Rel p K f g := by
  obtain ⟨p,hp⟩ := patch_exists (T:=Torus) x
  obtain ⟨g,hg,hr⟩ := extend_one p isCompact_singleton (singleton_subset_iff.mpr hp)
    (by simpa using hf) (f x)
  exact ⟨_,_,hg,hr.exists_nhds⟩

end

variable {X : Type*} [MetricSpace X]

lemma charge_ext_torus [Busemann X] {c d : Charge X}
    (h : ∀ g : Torus → X, (∀ z, NiceAt g z) → c.mass g = d.mass g) : c = d := by
  refine Charge.ext_plane fun f => ?_
  ext K hK
  rw [← measure_inter_conull (c.off f), ← measure_inter_conull (d.off f)]
  refine measure_eq_local (hK.inter isOpen_niceAt.measurableSet) fun x hx => ?_
  obtain ⟨_,g,hg,_,hn,r⟩ := germ_torus hx.2
  refine ⟨_,hn,fun _ hs _ ht => ?_⟩
  rw [(r.mono ht).mass _ hs, (r.mono ht).mass _ hs,h g hg]

/-- Patch-compatible measures on global nice fields, closed surfaces. -/
structure Seed (X : Type*) [MetricSpace X] where
  pay {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
    [MeasurableSpace S] [BorelSpace S]
      (f : S → X) (h : ∀ z, NiceAt f z) : Measure S
  rule {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
    [MeasurableSpace S] [BorelSpace S]
      {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]
    [MeasurableSpace T] [BorelSpace T]
      {f : S → X} {g : T → X} (hf : ∀ z, NiceAt f z) (hg : ∀ z, NiceAt g z)
      {p : Patch S T} {K} (hK : MeasurableSet K) (r : Rel p K f g) :
    pay f hf K = pay g hg (p '' K)

namespace Seed

variable (d : Seed X)

structure Model {S : Type} [TopologicalSpace S] [Surface S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] (f : S → X) where
  T : Type
  [metric : MetricSpace T]
  [surface : Surface T]
  [good : GoodMetric T]
  [compact : CompactSpace T]
  [connected : ConnectedSpace T]
  [measurable : MeasurableSpace T]
  [borel : BorelSpace T]
  g : T → X
  nice : ∀ z, NiceAt g z
  p : Patch S T
  s : Set S
  meas : MeasurableSet s
  rel : Rel p s f g

attribute [instance] Model.metric Model.surface Model.good Model.compact Model.connected
  Model.measurable Model.borel

section
variable {S : Type} [TopologicalSpace S] [Surface S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
variable {f : S → X}

def piece (m : Model f) :=
  Measure.map m.p.symm ((d.pay m.g m.nice).restrict m.p.target)

lemma piece_eq (m : Model f) {s} (hs : MeasurableSet s) (h : s ⊆ m.s) :
    d.piece m s = d.pay m.g m.nice (m.p '' s) := by
  have hc : ContinuousOn m.p.symm m.p.target := m.p.symm.continuousOn
  rw [piece,Measure.map_apply_of_aemeasurable
    (hc.aemeasurable m.p.open_target.measurableSet) hs,
    Measure.restrict_apply' m.p.open_target.measurableSet,
    m.p.image_eq (h.trans m.rel.source),inter_comm]

def global (f : S → X) :=
  (⨆ m : Model f, (d.piece m).restrict m.s).restrict {x | NiceAt f x}

lemma off : d.global f {x | NiceAt f x}ᶜ = 0 := by
  rw [global, Measure.restrict_apply' isOpen_niceAt.measurableSet, compl_inter_self, measure_empty]

lemma global_eq (m : Model f) :
    d.global f m.s = d.pay m.g m.nice (m.p '' m.s) := by
  rw [global, Measure.restrict_apply m.meas,
    inter_eq_left.mpr (show m.s ⊆ {x | NiceAt f x} from fun _ hx => (m.rel.nice hx).mpr (m.nice _)),
    ← d.piece_eq m m.meas Subset.rfl]
  refine measure_iSup_patch _ Model.s Model.meas ?_ m _ m.meas Subset.rfl
  intro i j t ht hi hj
  rw [piece_eq _ _ ht hi,piece_eq _ _ ht hj]
  have ri := i.rel.mono hi
  have rj := j.rel.mono hj
  have he : i.p.symm '' (i.p '' t) = t := by
    rw [image_image, image_congr (f:=fun x => i.p.symm (i.p x)) (g:=id) (fun _ hx => i.p.left_inv (ri.source hx)), image_id]
  have r := ri.symm.trans (q:=j.p) (F:=j.g) (by rw [he]; exact rj)
  rw [d.rule i.nice j.nice (i.p.measurable_image ht ri.source) r]
  congr 1
  change (j.p ∘ i.p.symm) '' _ = _
  rw [image_comp,he]

lemma read {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]
    [MeasurableSpace T] [BorelSpace T]
    {p : Patch S T} {g : T → X} (hg : ∀ z, NiceAt g z)
    {K} (hK : MeasurableSet K) (r : Rel p K f g) :
    d.global f K = d.pay g hg (p '' K) :=
  d.global_eq ⟨_,_,hg,_,_,hK,r⟩

lemma compat [Busemann X] {T : Type} [TopologicalSpace T] [Surface T]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    {p : Patch S T} {g : T → X}
    {K} (hK : MeasurableSet K) (r : Rel p K f g) :
    d.global g (p '' K) = d.global f K := by
  have e : (p '' K) ∩ {y | NiceAt g y} = p '' (K ∩ {x | NiceAt f x}) := by
    ext
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,h⟩
      exact ⟨_,⟨hx,(r.nice hx).mpr h⟩,rfl⟩
    · rintro ⟨x,⟨hx,h⟩,rfl⟩
      exact ⟨⟨_,hx,rfl⟩,(r.nice hx).mp h⟩
  rw [← measure_inter_conull (d.off (f:=g)), ← measure_inter_conull (d.off (f:=f)),e]
  refine measure_image_local (hK.inter isOpen_niceAt.measurableSet)
    (fun _ hx => p.étAt (r.source hx.1)) (p.injOn.mono (inter_subset_left.trans r.source))
    (fun x hx => ?_)
  obtain ⟨q,F,hF,u,hu,r'⟩ := germ_torus ((r.nice hx.1).mp hx.2)
  refine ⟨p ⁻¹' u, p.continuousAt (r.source hx.1) hu, fun v hv hvK hvu => ?_⟩
  have r₁ := r.mono (hvK.trans inter_subset_left)
  have r₂ := r'.mono (image_subset_iff.mpr hvu)
  rw [d.read hF (p.measurable_image hv r₁.source) r₂,
    d.read hF hv (r₁.trans r₂), image_image]
  rfl

end

def charge [Busemann X] : Charge X where
  mass := d.global
  off _ := d.off
  compat _ _ _ _ hs hp h := d.compat hs ⟨hp,h⟩

lemma charge_pay [Busemann X] {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
    [MeasurableSpace S] [BorelSpace S]
    {f : S → X} (hf : ∀ z, NiceAt f z) :
    d.charge.mass f = d.pay f hf := by
  ext s hs
  simpa [charge] using d.read hf hs (Rel.refl s f)

end Seed

/-! ## Charge identities and reflection -/

def plusCharge (c d : Charge X) : Charge X where
  mass f := c.mass f + d.mass f
  off _ := by rw [Measure.add_apply,c.off,d.off,add_zero]
  compat p _ _ _ hs hp h := by
    rw [Measure.add_apply,Measure.add_apply,c.compat p hs hp h,d.compat p hs hp h]

def reflected (c : Charge X) : Charge X where
  mass {S} _ _ _ _ _ f := c.mass (X:=Mirror S) (f ∘ ofMirror)
  off := by
    intro S _ _ _ _ _ f
    have e : {y | NiceAt (f ∘ ofMirror) y} = ofMirror ⁻¹' {x | NiceAt f x} :=
      ext fun _ => niceAt_ofMirror ..
    have h := c.off (f ∘ ofMirror)
    rw [e] at h
    exact h
  compat := by
    intro S T _ _ _ _ _ _ _ _ _ _ p f g s hs hp h
    have r : Rel p s f g := ⟨hp,h⟩
    exact (r.mirror.mass c hs).symm

open scoped ComplexConjugate

lemma reflected_plane (c : Charge X) (f : ℂ → X)
    {s : Set ℂ} (hs : MeasurableSet s) :
    (reflected c).mass f s = c.mass (f ∘ conj) (conj '' s) := by
  let p := (Patch.refl ℂ).mirror.symm
  have r : Rel p (ofMirror ⁻¹' s) (f ∘ ofMirror) (f ∘ conj) :=
    ⟨by simp [p], fun _ _ => Eventually.of_forall fun _ => by simp [p]⟩
  exact r.mass c hs

def Balance (c d : Charge X) : Prop :=
  plusCharge c (reflected c) = plusCharge d d

lemma Balance.of_plane {c d : Charge X}
    (h : ∀ (f : ℂ → X) {s : Set ℂ}, MeasurableSet s →
      c.mass f s + c.mass (f ∘ conj) (conj '' s) = 2 * d.mass f s) :
    Balance c d := by
  refine Charge.ext_plane fun f => ?_
  ext s hs
  simpa only [plusCharge,Measure.add_apply,reflected_plane _ _ hs,two_mul]
    using h f hs

lemma Balance.eq {c d : Charge X} (h : Balance c d) {S : Type} [TopologicalSpace S] [Surface S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (f : S → X) (s : Set S) :
    c.mass f s + c.mass (f ∘ ofMirror) (ofMirror ⁻¹' s) = 2 * d.mass f s := by
  have he := congrArg (fun q : Charge X => q.mass f s) h
  simp only [plusCharge,Measure.add_apply] at he
  rw [two_mul]
  exact he

lemma Balance.plane {c d : Charge X} (h : Balance c d)
    (f : ℂ → X) {s : Set ℂ} (hs : MeasurableSet s) :
    c.mass f s + c.mass (f ∘ conj) (conj '' s) = 2 * d.mass f s := by
  rw [← reflected_plane _ _ hs]
  exact h.eq _ _


lemma Balance.of_torus [Busemann X] {c d : Charge X}
    (h : ∀ f : Torus → X, (∀ z, NiceAt f z) → ∀ s, MeasurableSet s →
      c.mass f s + c.mass (f ∘ ofMirror) (ofMirror ⁻¹' s) = 2 * d.mass f s) :
    Balance c d := by
  refine charge_ext_torus (fun f hf => ?_)
  ext s hs
  simp only [plusCharge,Measure.add_apply]
  rw [← two_mul]
  exact h f hf s hs

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
