module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.HomeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Snap
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Clap

/-!
# Harbor law

For sampling at home, use a clipped seed with constant row width,
by snapping and the resulting isomorphism in sections.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open _root_.CategoryTheory LatticeModifications Supply Emission Filter DG
open scoped Ac

section
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J}
  {x : Years K S} {y : Years K T} {m : S.Records} {n : T.Records} {g : Face}
  {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
  {π : (W.bind R).Reindex U} {p : x.Buttons} {s : ℕ → ℕ}

lemma harbor_of_home {f : (x.venue U .direct g m).C ⟶ (y.venue V .direct g n).C}
    (h : Antennas.Home f) : Harbor x U m y V n f := by
  rintro b z A ⟨v,a,⟨e⟩⟩
  obtain ⟨w,r,⟨t⟩⟩ := h v
  exact ⟨w,r.symm.trans a,⟨f.h.mapIso e ≪≫ t⟩⟩

lemma beam_clip [ClapLaw] [SnapLaw] (h : x.Choir π p s g m)
    {b : Beam g} {z A} (a : A ∈ b.home x U m z) :
    let c := x.clips π g m
    ∃ v : c.Clip, (∀ i, v.width i = b.width (-z)) ∧
      Nonempty (A ≅ ((x.scene U g m).gen .direct).obj (⟨v.grain,v.grown⟩,0)) := by
  intro c
  obtain ⟨v,vw,⟨e⟩⟩ := a
  obtain ⟨_,t⟩ := h.full
  obtain ⟨w,r,f,y⟩ := t.snap v
  have s : c.Still w.val (fun _ => v.val.width) :=
    (h.clips_valid.ae _).mp y
  obtain ⟨u⟩ := Years.Snapping.aux t (mode := .direct) (SnapLaw.snapping t .direct) w v r f 0
  exact ⟨⟨w.val,w.property,_,h.clips_valid.eligible w.property s⟩,
    fun _ => vw,⟨e ≪≫ u.symm⟩⟩

lemma scan_bay_of_choir [ClapLaw] [SnapLaw] [BareLaw] (h : x.Choir π p s g m) :
    Bay (g := g) x U m x π m ((bareDepot K .direct).scan x π g m) := by
  intro b z A a
  obtain ⟨v,vw,⟨e⟩⟩ := beam_clip h a
  obtain ⟨Y,r,⟨u⟩⟩ := ((BareLaw.valid K .direct).sampled h).issues
  let f := (bareDepot K .direct).scan x π g m
  refine ⟨Y.obj (v,0), ⟨f.h.mapIso e ≪≫ (Graph.Rep.isoAt u (v,0)).symm⟩, ?_⟩
  let c := x.clips π g m
  have ok := h.clips_valid.total g.plainHead.eff
  filter_upwards [ok.ok (v,0)] with i d
  let l := c.lift g.plainHead.eff i
  let w := l.obj (v,0) d
  exact ⟨w.1,vw i,⟨Graph.Rep.isoAt (r i).some (v,0) ≪≫
    l.iso (x.clipRows π g m .direct i) (v,0) d⟩⟩

end

open Antennas

theorem harbor_proof [HomeLaw] [ClapLaw] [SnapLaw] [BareLaw] : HarborLaw where
  air h := harbor_of_home (HomeLaw.air h)
  incl h := harbor_of_home (HomeLaw.incl h)
  back h a b d r e := harbor_of_home (HomeLaw.back h a b d r
    ⟨(DMap.hComp ..).symm ≪≫ eqToIso (congrArg DMap.h e) ≪≫ DMap.hId _⟩)
  scan h := scan_bay_of_choir h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
