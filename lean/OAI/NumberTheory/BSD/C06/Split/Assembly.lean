module

public import OAI.NumberTheory.BSD.C06.Split.Gap
public import OAI.NumberTheory.BSD.C06.Match.MatchAPI
public import OAI.NumberTheory.BSD.C06.Match.CompactAPI
import OAI.NumberTheory.BSD.C06.Split.Winning
import OAI.NumberTheory.BSD.C06.Match.IntegralLimit
import OAI.NumberTheory.BSD.Prob.Label.UltraMass
import OAI.NumberTheory.BSD.Prob.Law.Limits
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.C03.Strong.Equivalence
import OAI.NumberTheory.BSD.C03.Transport.Link
import OAI.NumberTheory.BSD.C06.Split.Triangle
import OAI.NumberTheory.BSD.C06.Split.TransportLabel

noncomputable section

namespace OAI.NumberTheory.BSD.C06.Split
open Filter ShaFiniteness Stage TopologicalSpace

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
variable [PolishSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {S : AC.Site}

/-! ## Tools for the assembly -/

section sim

variable {ι : Type*} {C : ι → Stage} {D E : Stage}
variable [∀ i, (C i).Full] [D.Full] [E.Full]
variable [∀ i, (C i).Tensor] [D.Tensor] [E.Tensor]
variable [∀ i, (C i).TensorVol] [D.TensorVol]
variable {T : Transport C D} [T.Exact] [T.Monoidal]
variable {F : AddFun E D} {G : ∀ i, AddFun E (C i)}
variable [F.Monoidal] [∀ i, (G i).Monoidal]
variable [F.RExact] [∀ i, (G i).RExact]
variable [F.Scaling] [∀ i, (G i).Scaling]

private theorem survives {X : E.Obj} {z : Label (X ⊗ₒ X).Cut K}
    {U : Ultrafilter ι} {s : ι → ℝ}
    (h : T.Limit U s) {a : T.Accompanies F G} (ha : a.IsMonoidal)
    (hs : ∀ᶠ i in U, (G i).SplitsLabel z) :
    F.SplitsLabel z :=
  h.isSplit ((ha.tens (a.compat_app X) (a.compat_app X)).label z) hs

variable {κ : Type 1}

private abbrev Request (K : Type) [MeasurableSpace K] [Group K]
    (Y : κ → E.Obj) : Type 1 :=
  (i : κ) × {z : Label (Y i ⊗ₒ Y i).Cut K // z.IsCocycle}

omit [CompactSpace K] in
private theorem fulfill [E.TensorVol] {Y : κ → E.Obj}
    (hY : ∀ X : E.Obj, ∃ i, Nonempty (X ≅ₒ Y i))
    (h : ∀ r : Request K Y, F.SplitsLabel r.2.val) :
    F.MapsSplit K := by
  intro X z hz
  obtain ⟨i, ⟨e⟩⟩ := hY X
  have : F.SplitsLabel (z.iso (e.tens e)) := h ⟨i, _, hz.iso e⟩
  have := this.iso e.symm
  rw [← Obj.Iso.tens_symm, Label.iso_iso_symm] at this
  exact this

omit [CompactSpace K] in
private theorem trivial_case [E.TensorVol] {X : E.Obj} (hX : X.vol = 0)
    (z : Label (X ⊗ₒ X).Cut K) :
    F.SplitsLabel z := by
  refine (AddFun.Link.rel_label ..).isSplit ⟨.const 1, ?_⟩
  have : Subsingleton (X ⊗ₒ X) := Obj.vol_eq_zero.mp (by simp [hX])
  exact Subsingleton.elim ..

end sim

open AC MeasureTheory
open scoped Topology

/-! ## Trials over all extension sites -/

private def Anchor.over (a : Anchor S.A K) (g : S.Ext) : Anchor g.T.A K where
  X := g.F.bundle a.X
  neutral := (g.F.root a.X).neutral_iff.mpr a.neutral
  pos := (g.F.root a.X).rank_eq.symm ▸ a.pos
  label := ((g.F.G.root a.X.fiber).tens (g.F.G.root a.X.fiber)).label a.label
  integral := a.integral.link ((g.F.root a.X).tens (g.F.root a.X)) (AddFun.Link.rel_label ..)
  cocycle := (AddFun.Link.rel_label ..).isCocycle a.cocycle

private structure Trial (a : Anchor S.A K) (g : S.Ext) where
  B : g.T.A.Bundle
  C : g.T.A.Bundle
  b : Vertex (a.over g) B
  c : Vertex (a.over g) C
  e : Edge b c

private theorem target (a : Anchor S.A K) :
    ∃ s, (∀ g, (a.over g).Bound s) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (f : S.Ext) (p : Trial a f),
        Centered p.B ε ∧ Centered p.C ε ∧ 0 < surplus (s - ε) p.e.label.mass := by
  let g := Site.Ext.refl S
  have he := (a.over g).edge.total
  obtain ⟨s,h,h'⟩ := threshold (fun p : Σ f, Trial a f => p.2.e.label.mass)
    (fun _ => inferInstance) ⟨⟨g, _,_,_,_,(a.over g).edge⟩,
      he.symm ▸ mul_pos (a.over g).pos (a.over g).pos⟩
  refine ⟨s, fun _ _ _ _ _ e => h ⟨_, _,_,_,_,e⟩, fun ε hε => ?_⟩
  obtain ⟨⟨f,p⟩,hp⟩ := h' _ (sub_lt_self s hε)
  obtain ⟨_,_,_,_,e,hs,hB,hC⟩ := p.e.center hp hε
  exact ⟨f, ⟨_,_,_,_,e⟩, hB,hC,hs⟩

/-! ## The trimmed ultralimit -/

section

variable {a : Anchor S.A K} {u : Ultrafilter ℕ}
variable {f : ℕ → S.Ext} {g : S.Ext} {t : Site.BundleLimit u f g}

/-- Trimmed transport: there is an untrimmed limit in between. -/
private structure Bridge (t : Site.BundleLimit u f g)
    (X : ∀ i, (f i).T.A.Bundle) (x : g.T.A.Bundle) where
  mid : t.D.Bundle
  L : t.P.Link X mid
  R : t.inc.Link x mid

namespace Bridge

variable {X Y Z : ∀ i, (f i).T.A.Bundle} {x y z : g.T.A.Bundle}
variable {l : Bridge t X x} {m : Bridge t Y y} {n : Bridge t Z z}

private def tens (l : Bridge t X x) (m : Bridge t Y y) :
    Bridge t (fun i => X i ⊗ᵦ Y i) (x ⊗ᵦ y) :=
  ⟨_, l.L.tens m.L, l.R.tens m.R⟩

private theorem normalized (t : Site.BundleLimit u f g) (h : Tendsto (fun i => (X i).law) u (𝓝 1)) :
    ∃ x, Nonempty (Bridge t X x) ∧ x.Neutral ∧ x.rank = 1 := by
  obtain ⟨d,⟨L⟩⟩ := t.P.has (X := X) h.law_ui
  obtain ⟨x,⟨R⟩⟩ := t.inc.exists_bundle d
  have : x.law = 1 := R.law_eq.symm.trans (tendsto_nhds_unique L.tendsto_law h)
  have hr : x.rank = 1 := by simp [← x.mass_law, this]
  exact ⟨x, ⟨⟨_,L,R⟩⟩, Bundle.neutral_iff_law.mpr (by simp [hr,this,Law.amp]), hr⟩

private def Rel (l : Bridge t X x) (p : ∀ i, Label (X i).Cut K) (q : Label x.Cut K) : Prop :=
  ∃ w : Label l.mid.Cut K, l.L.fiber.relLabel p w ∧ l.R.fiber.relLabel q w

omit [Group K] [IsTopologicalGroup K] in
private theorem lift (l : Bridge t X x) {p : ∀ i, Label (X i).Cut K}
    (hp : ∀ i, (p i).Integral (X i)) : ∃ q, l.Rel p q ∧ q.Integral x := by
  obtain ⟨w,hw⟩ := l.L.fiber.exists_relLabel p
  obtain ⟨q,hq,hw'⟩ := (l.L.label_integral hw (Eventually.of_forall hp)).exists_related l.R
  exact ⟨q,⟨w,hw,hw'⟩,hq⟩

omit [Group K] [IsTopologicalGroup K] [PolishSpace K] [CompactSpace K] in
private theorem Rel.mass {p : ∀ i, Label (X i).Cut K} {q : Label x.Cut K} (h : l.Rel p q) :
    Tendsto (fun i => (p i).massFin) u (𝓝 q.massFin) := by
  obtain ⟨w,hw,hw'⟩ := h
  rw [← show w.massFin = q.massFin from FiniteMeasure.toMeasure_injective hw'.mass]
  simpa using hw.relUltra.tendsto_mass (l.L.fiber.cutLimit t.P.limit)

omit [CompactSpace K] in
private theorem Rel.triangle
    {p : ∀ i, Label (X i ⊗ᵦ Y i).Cut K} {p' : Label (x ⊗ᵦ y).Cut K}
    {q : ∀ i, Label (Y i ⊗ᵦ Z i).Cut K} {q' : Label (y ⊗ᵦ z).Cut K}
    {r : ∀ i, Label (X i ⊗ᵦ Z i).Cut K} {r' : Label (x ⊗ᵦ z).Cut K}
    (hp : (l.tens m).Rel p p') (hq : (m.tens n).Rel q q') (hr : (l.tens n).Rel r r')
    (h : ∀ i, Label.Triangle (p i) (q i) (r i)) : Label.Triangle p' q' r' := by
  obtain ⟨_,hp,hp'⟩ := hp
  obtain ⟨_,hq,hq'⟩ := hq
  obtain ⟨_,hr,hr'⟩ := hr
  exact (hp'.triangle_iff hq' hr').mp (hp.triangle hq hr h)

omit [CompactSpace K] in
private theorem diagonal (a : Anchor S.A K) (t : Site.BundleLimit u f g) :
    ∃ l : Bridge t (fun i => (a.over (f i)).X) (a.over g).X,
      (l.tens l).Rel (fun i => (a.over (f i)).label) (a.over g).label := by
  let v i := (f i).F.root a.X
  let b : g.F.Link a.X (a.over g).X := g.F.root a.X
  let r := t.inc.root (a.over g).X
  let k := r.comp b
  have comp := (t.diag.compat_link v k).fiber
  have ob : (b.fiber.tens b.fiber).relLabel a.label (a.over g).label := rfl
  have last := (r.fiber.tens r.fiber).rel_label (a.over g).label
  have start := ob.trans last
  rw [AddFun.Link.tens_comp] at start
  refine ⟨⟨_, t.diag.link v k, r⟩, _, ?_, last⟩
  exact (t.diag.monoidalG.tens comp comp).relLabel (fun _ => rfl) start

end Bridge

private theorem tendsto_trial (t : Site.BundleLimit u f g) (p : ∀ i, Trial a (f i))
    (hB : Tendsto (fun i => (p i).B.law) u (𝓝 1))
    (hC : Tendsto (fun i => (p i).C.law) u (𝓝 1)) :
    ∃ q : Trial a g, q.B.Neutral ∧ q.C.Neutral ∧ q.B.rank = 1 ∧ q.C.rank = 1 ∧
      Tendsto (fun i => (p i).e.label.massFin) u (𝓝 q.e.label.massFin) := by
  obtain ⟨l,hl⟩ := Bridge.diagonal a t
  obtain ⟨B,⟨m⟩,nB,rB⟩ := Bridge.normalized t hB
  obtain ⟨C,⟨n⟩,nC,rC⟩ := Bridge.normalized t hC
  obtain ⟨b,hb,ib⟩ := (m.tens l).lift fun i => (p i).b.integral
  obtain ⟨c,hc,ic⟩ := (n.tens l).lift fun i => (p i).c.integral
  obtain ⟨e,he,ie⟩ := (m.tens n).lift fun i => (p i).e.integral
  exact ⟨⟨B,C, ⟨b, ib, hb.triangle hl hb fun i => (p i).b.triangle⟩,
    ⟨c, ic, hc.triangle hl hc fun i => (p i).c.triangle⟩,
    ⟨e, ie, he.triangle hc hb fun i => (p i).e.triangle⟩⟩,
    nB, nC, rB, rC, he.mass⟩

end

private theorem winner [Site.CompactAPI] (a : Anchor S.A K) :
    ∃ (g : S.Ext) (q : Trial a g) (s : ℝ), q.e.Wins s := by
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have := UFree.of_nat hu
  obtain ⟨s,bound,approx⟩ := target a
  obtain ⟨ε,_,pos,hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have he := hε.mono_left hu
  choose f p hB hC hpos using fun i => approx _ (pos i)
  obtain ⟨g,_,⟨t⟩,_⟩ := Site.CompactAPI.limit u f
  obtain ⟨q,nB,nC,rB,rC,ht⟩ := tendsto_trial t p (tendsto_centered hB he) (tendsto_centered hC he)
  refine ⟨g,q,s,bound g,le_antisymm (bound g q.e) ?_,nB,nC,rB,rC⟩
  have hs := he.const_sub s
  rw [sub_zero] at hs
  exact ge_of_tendsto' (tendsto_surplus ht hs) fun i => (hpos i).le

/-! ## Return to neutral objects -/

variable {X : S.A.N.Obj} {z : Label (X ⊗ₒ X).Cut K}

private abbrev Agrees (z : Label (X ⊗ₒ X).Cut K)
    (w : Label ((S.A.nb X) ⊗ᵦ (S.A.nb X)).Cut K) : Prop :=
  ((S.A.nG.root X).tens (S.A.nG.root X)).relLabel z w

section
omit [CompactSpace K]

omit [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [PolishSpace K] [BorelSpace K] in
private theorem agrees (z : Label (X ⊗ₒ X).Cut K) :
    Agrees z (S.A.nG.label z) := by
  rw [Agrees, S.A.nG_root_tens]
  exact z.rel_functor _

private def base (hX : 0 < X.vol) (hz : z.IsCocycle) : Anchor S.A K where
  X := S.A.nb X
  neutral := S.A.nb_neutral X
  pos := hX
  label := S.A.nG.label z
  integral := z.integral_nG
  cocycle := (agrees z).isCocycle hz

private abbrev push (g : S.Ext) (z : Label (X ⊗ₒ X).Cut K) :=
  ((g.F.N.root X).tens (g.F.N.root X)).label z

omit [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [PolishSpace K] [BorelSpace K] in
private theorem Agrees.next {w : Label ((S.A.nb X) ⊗ᵦ (S.A.nb X)).Cut K}
    (h : Agrees z w) (g : S.Ext)
    {w' : Label ((g.F.bundle (S.A.nb X)) ⊗ᵦ (g.F.bundle (S.A.nb X))).Cut K}
    (hg : ((g.F.G.root _).tens (g.F.G.root _)).relLabel w w') :
    Agrees (push g z) w' := by
  have sq := g.F.nbLink_compatG (g.F.N.root X)
  exact ((sq.tens sq g.F.monoidal_nSqG).relLabel h (AddFun.Link.rel_label ..)).mpr hg

private theorem of_unary {x : Label (S.A.nb X).Cut K}
    (h : Agrees z x.coboundary) (hx : x.Integral (S.A.nb X)) :
    z.IsSplit := by
  obtain ⟨v, rfl⟩ := (Label.integral_iff_mem_nG X x).mp hx
  exact ⟨v, AddFun.Link.injective_label _
    ((v.rel_functor S.A.nG).coboundary.eq.trans h.eq.symm)⟩

private theorem combine (g : S.Ext) (j : g.T.Ext) (h : j.F.N.SplitsLabel (push g z)) :
    (g.trans j).F.N.SplitsLabel z :=
  ((AddFun.splitsLabel_comp_iff (AddFun.Link.rel_label ..) j.F.N).mpr h).congr
    (e := (j.F.nComp g.F.toMap).symm) (j.F.monoidal_nComp g.F.toMap).symm

end

section
variable [Site.CompactAPI] [Match.Api]

private theorem single (hz : z.IsCocycle) : ∃ f : S.Ext, f.F.N.SplitsLabel z := by
  rcases X.vol_nonneg.eq_or_lt with h | h
  · exact ⟨.refl S, trivial_case h.symm z⟩
  let a := base h hz
  obtain ⟨g,q,s,w⟩ := winner a
  obtain ⟨j,x,hx,r⟩ := w.hit
  have : Agrees (push g z) (a.over g).label := (agrees z).next g rfl
  exact ⟨_, combine g j (of_unary (this.next j r) hx)⟩

/-! ## Simultaneity -/

private theorem all_requests :
    ∃ g : S.Ext, g.T.A.TorsionComplete ∧ g.F.N.MapsSplit K := by
  obtain ⟨_,Y,hY⟩ := Bounded.skeleton (C := S.A.N)
  have step (i : Request K Y) (f : S.Ext) :
      ∃ g, (f.trans g).F.N.SplitsLabel i.2.val := by
    have : (push f i.2.val).IsCocycle := (AddFun.Link.rel_label ..).isCocycle i.2.property
    obtain ⟨g,hg⟩ := single this
    exact ⟨g, combine f g hg⟩
  obtain ⟨g,hc,hg⟩ := Site.simultaneous
    (fun (i : Request K Y) (f : S.Ext) => f.F.N.SplitsLabel i.2.val)
    (fun _ f g h => combine f g ((AddFun.Link.rel_label ..).isSplit h))
    step
    (fun l _ => survives l.limit l.mono)
  exact ⟨g, hc, fulfill hY hg⟩

public theorem split : Gap where
  exists_mapsSplit S K _ _ _ _ _ _ _ := by
    let := metrizableSpaceMetric K
    exact all_requests

end
end OAI.NumberTheory.BSD.C06.Split
