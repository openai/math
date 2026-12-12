module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.SynchronizationMaps
public import OAI.AlgebraicGeometry.ZilberPink.Transport.GeneratedClass
public import OAI.AlgebraicGeometry.ZilberPink.Transport.DiscSampling

/-! Normalizing pp and specialization demands into reports. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
open Grid ValuedLattice Nonstandard Availability Filter
open OAI.NumberTheory.Transcendence Groups PeriodBounds

variable [M : World] [Arith M] [RegisterKit M] {S : Scale} {P : Protocol S}
  {A B : Wire}

lemma Refocus.prod {x : P.Sample A} {y : P.Center A}
    {u : P.Sample B} {v : P.Center B}
    (h : Refocus x y) (k : Refocus u v) :
    Refocus (pair x u) (pair y v) := by
  intro q
  obtain ⟨f,hf,fx,C,c,fy⟩ := h q
  obtain ⟨g,hg,gu,D,d,gv⟩ := k q
  refine ⟨_,hf.prod hg,fun z => by simp [fx,gu,pair],?_⟩
  rcases le_total (sExp (-C * S.k)) (sExp (-D * S.k)) with e|e
  · exact ⟨C,c,fun z hz => by rw [fy z hz,gv z (hz.trans e)]⟩
  · exact ⟨D,d,fun z hz => by rw [fy z (hz.trans e),gv z hz]⟩

lemma Refocus.const (y : P.Center A) : Refocus (fun q => y q.seat) y :=
  fun q => ⟨_,.const _ (y q),fun _ => rfl,0,.zero,fun _ _ => rfl⟩

private def post (t : SynchronizedClass P.samples) : Pool P.centers where
  gen y := ∃ x, t.Sync x ∧ Refocus x y
  small := by rintro _ _ ⟨_,h,_⟩; exact h.small
  merge := by
    rintro _ _ _ _ ⟨_,h,f⟩ ⟨_,k,g⟩
    exact ⟨_,_,⟨_,h.prod k,f.prod g⟩,.refl _⟩

private lemma ready_post (t : SynchronizedClass P.samples) : (post t).Ready where
  nonneg := t.nonneg
  top s := .self ⟨_,t.top s,.const ⊤⟩
  bot s := .self ⟨_,t.bot s,.const ⊥⟩

private def afterFocus (t : SynchronizedClass P.samples) : SynchronizedClass P.centers :=
  (post t).traffic (ready_post t)

inductive Transportable : {A : Wire} → P.Sample A → Prop
  | of {n : ★ FI} {R : ★ Region} {x : P.Sample (stereo n R)}
    (dim : Standard ☆(Fintype.card n.α))
    (len : Limited ((☆(R.len) : ★ ℕ) / S.ρ))
    (music : PiecewiseMinimality x) : Transportable x

theorem normalize
    (sampling : ∃ F : Filter P.GridChoice, F.NeBot ∧ ∀ r : Report P, ∀ᶠ d in F, r.Agrees d)
    (nonneg : 0 ≤ S.ρ) (s : Pool P.samples)
    (hne : ∃ A, ∃ x : P.Sample A, s.gen x)
    (hm : ∀ {A} {x : P.Sample A}, s.gen x → Transportable x) :
    ∃ L : P.Link, ∀ {A} {x : P.Sample A}, s.gen x → L.sample.Sync x := by
  obtain ⟨F,hf,sampling⟩ := sampling
  obtain ⟨_,_,hs⟩ := hne
  let t := s.plus.traffic ((Pool.Hit.self hs).ready nonneg)
  refine ⟨⟨t,afterFocus t,?_,F,?_⟩,fun h => (Pool.Hit.self h).plus nonneg⟩
  · exact fun h k => Pool.Hit.self (P := post t) ⟨_,h,k⟩
  intro Z z hz
  change (post t).Hit z at hz
  obtain ⟨Y,y,⟨w,hw,spec⟩,two,zdef⟩ := hz
  change s.plus.Hit w at hw
  obtain ⟨_,_,g,one,wdef⟩ := hw
  obtain ⟨gx,⟨⟨sa,rfl⟩,⟨sb,rfl⟩⟩⟩ := g
  obtain ⟨dim,len,music⟩ := hm gx
  rw [← funext wdef] at spec
  rw [← funext zdef]
  exact sampling ⟨_,dim,_,len,s.small gx,_,music,_,_,sa,sb,Y,Z,one,two,y,spec⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
