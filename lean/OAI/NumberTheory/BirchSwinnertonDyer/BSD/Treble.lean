module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Stand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.EpochPulse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Portrait.Gaze

/-!
# Positive glints on grid

Positive terms of our eventual Flash are stellar glints on
positive faces, corrected for floor expansion of depths.
We show the adjacent-depth and motion label criteria hold.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 P4.Snake Perf Dawn P6 Epoch Motion

namespace P2.Txn

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {P : Type*} [Category.{0} P] [Preadditive P] {X : Sh I T (Obj P)}
  {F : P ⥤ P} [F.Additive] {a : TMap T T} {S : Txn (Obj.change F) a X X}
  {t : T} {x y : P} {g : Glint X t x}

lemma TracksGlint.post {f} (h : S.TracksGlint g f) {i : x ≅ y} {k}
    (e : F.map i.hom ≫ k = f ≫ i.hom) :
    S.TracksGlint (g.post i) k := by
  obtain ⟨⟨l,p⟩,w⟩ := h
  refine ⟨⟨l,?_⟩,w⟩
  change S.repMap g.hat.rep g.hat.rep l ≫ g.pin ≫ i.hom = F.map (g.pin ≫ i.hom) ≫ k
  rw [← Category.assoc,p,Category.assoc,F.map_comp,Category.assoc,e]

end P2.Txn

namespace P6.Jazz.Era

open Cabinet

variable {e : Epoch} {T : Theme} {q : ℝ → ℝ}
  (E : Era e T q) (c : Clef) (i : c.Faces T)


variable {ps : List (Cut (E.X.W c.voice).T)}
  {u : (E.X.W c.voice).T}

/-- Correct to nominal cut (upper Glint coefficient). -/
def crestIso : (E.post c i).hem Grid.spend E.deep ≅ Grid.upper _ (E.treble c i) :=
  let i := asIso (E.front _ (E.treble c i))
  i

@[instance_reducible]
def starAt (hp : ps = (E.post c i).ps)
    (hu : u = (E.post c i).hat E.deep (E.sky (apex i)) ∅) :=
  ((E.post c i).shine Grid.spend (E.open_post c i) hp hu).post (E.crestIso c i)

/-- Glint over grid. -/
@[instance_reducible]
def positive :
    Glint ((E.bank.player c.voice).stave (c.tip i) (rays i))
      (E.X.height (c.tip i) (c.rest T))
      (Grid.upper _ (E.treble c i)) :=
  E.starAt c i (E.post_cuts c i) (E.pitch c i)

lemma positive_lit : (E.positive c i).Lit :=
  ((E.post c i).shine_lit Grid.spend (E.open_post c i) (E.post_cuts c i) (E.pitch c i)).post _


variable (hp : ps = (E.post c i).ps)
  (hu : u = (E.post c i).hat E.deep (E.sky (apex i)) ∅)

attribute [local irreducible] LegTwist.instPartialOrder

/-! ## Adjacent-depth label -/

section
variable (r : Beat.Turn)

private abbrev slideHi :
    (r.via (E.X.zone c.voice)).obj ((E.post c i).hem Grid.spend E.deep) ⟶
      (E.post c i).hem Grid.spend E.deep :=
  (Grid.prec _).π ((Grid.point _).obj (E.treble c i)) (r.shift E.deep) E.deep


private lemma peakUp :
    r.KeepsUp (E.post c i).tray
      ((E.post c i).shine Grid.spend (E.open_post c i) rfl rfl)
      (slideHi E c i r) := by
  intro hx m
  refine ⟨⟨E.turn_hat c i r Finset.univ,?_⟩, fun j => E.turn_hat c i r {j}⟩
  have z := (E.post c i).softPin_step (E.open_post c i) r.change (E.open_post c i)
    (E.deepen_turn r) (E.sky_turn r _) (E.turn_hat c i r Finset.univ)
  exact z


private lemma starUp :
    r.KeepsUp (hs := E.X.zone c.voice) ⟨(E.post c i).w,ps⟩
      (E.starAt c i hp hu) (r.π _ (E.treble c i)) := by
  subst hp hu
  intro hx m
  refine (peakUp E c i r hx m).post ?_
  exact E.front_turn r _ (E.treble c i)


lemma positive_turn :
    E.PositiveAdvance r c.voice (E.treble c i)
      (c.tip i) (rays i) (c.rest T) (E.positive c i) := by
  have z := starUp E c i (E.post_cuts c i) (E.pitch c i) r
  exact z

end

/-! ## Motion label -/

variable {R : Ray e.R.W.arch} (h : e.Covers R.G (c.axes T))

@[instance_reducible]
def shinePulse : R.On _ (E.treble c i) :=
  (e.pulse R h (q (apex i)) (c.star i)).on


private abbrev orb :=
  (E.portrait c i h).scene.crown ((E.swell R.toLens).cab R.t) ((E.dome R.toLens (apex i)).cab R.t)

private abbrev sphere :=
  (E.portrait c i h).scene.E (E.portrait_lit c i h) Finset.univ_nonempty

/-- Exact top seal witnessing resonance. -/
private def glow :
    Seal (shelf h (E.portrait c i h).scene.tray) (orb E c i h) (sphere E c i h) :=
  ⟨(E.portrait c i h).scene.badge (E.portrait_lit c i h) _,
    (E.portrait c i h).scene.conc_film (E.portrait_lit c i h) Finset.univ_nonempty⟩

/-- Project top seal all the way to nominal cut. -/
private def shaft :
    h.dim.obj (sphere E c i h) ⟶ Cabinet.cap h (E.treble c i) :=
  h.dim.map ((E.portrait c i h).scene.pin _) ≫ E.drain h (E.treble c i)

private lemma radiant :
    h.meter.Equivar (shaft E c i h)
      (ringOut h (glow E c i h) ((E.portrait c i h).tm_hat ..))
      (buzz h (E.treble c i) (E.shinePulse c i h)) := by
  have z := (E.portrait c i h).pulse_pin (n := 1) (E.portrait_lit c i h)
    (E.top_le (visit R.toLens))
  exact z


private lemma focus :
    feed h (hiEntry h (E.treble c i)) (shaft E c i h) =
      (spy h).map ((E.post c i).softPin Grid.spend (E.open_post c i) ≫ (E.crestIso c i).hom) := by
  have z := E.drain_front h (E.treble c i)
  unfold feed at z ⊢
  erw [shaft,(steam h).map_comp,Category.assoc,z,(spy h).map_comp]
  rfl


private lemma spiral :
    Resonance h (E.post c i).tray (E.portrait c i h).scene.tray
      (E.shade c i h Finset.univ)
      ((E.post c i).stamp Grid.spend (E.open_post c i) rfl Finset.univ_nonempty)
      ((E.post c i).softPin Grid.spend (E.open_post c i) ≫ (E.crestIso c i).hom)
      (hiEntry h (E.treble c i))
      (buzz h (E.treble c i) (E.shinePulse c i h)) := by
  refine ⟨_,(E.portrait c i h).tm_hat ..,E.trace_hat c i h _,_,glow E c i h,_,radiant E c i h,?_⟩
  intro hx hy m
  refine Txn.preview ?_ (focus E c i h)
  have z := (E.post c i).softBadge_pull (Grid.measure R.toLens).budget
    (Grid.pass R.toLens) (E.open_post c i) Finset.univ_nonempty
  exact z


private lemma swirl
    {qs} (hq : qs = (E.portrait c i h).scene.ps) :
    Tremolo h ⟨(E.post c i).w,ps⟩ ⟨(E.portrait c i h).scene.w,qs⟩
      ((E.tour R.toLens).noteHeight (c.tip i) (c.rest T))
      (E.starAt c i hp hu) (hiEntry h (E.treble c i))
      (buzz h (E.treble c i) (E.shinePulse c i h)) := by
  subst hp hq
  refine ⟨E.shade c i h Finset.univ, spiral E c i h, ?_⟩
  rw [← E.shade_low c i h]
  exact fun j => ⟨_,
    E.shade_mono c i h (Finset.empty_subset {j}),
    E.shade_mono c i h (Finset.subset_univ _),
    E.angle c i h {j}⟩


lemma positive_rich :
    E.PositiveRich c.voice h (E.treble c i)
      (c.tip i) (rays i) (c.rest T) (E.positive c i)
      (E.shinePulse c i h) := by
  have z := swirl E c i (E.post_cuts c i) (E.pitch c i) h (E.portrait_cuts c i h)
  exact z

end P6.Jazz.Era
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
