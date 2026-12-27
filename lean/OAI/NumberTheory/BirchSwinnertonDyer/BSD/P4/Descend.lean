module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Breeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fair

/-!
# Transferring all gauges through fee-paying covers
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

variable {I : Type} {u : I → ℝ} {c : ℝ} {fixed : Prop}


open XTide P3.Vol

/-- One-family certificate for gauges. When the geometry has fixed-price
control we can restrict at fixed cutoffs with strong denominators. -/
structure Cargo (u : I → ℝ) {X : I → Shore R} (p : ∀ i, (X i).QPilot)
    (c : ℝ) (fixed : Prop) : Prop where
  tame : Shore.Tame u X
  tight : fixed → Tight u (fun i => (X i).toXTide)
  deckBand : fixed → FixedBandTest R.W.tameΛ.strong u
    (X:=fun i => (X i).deck) (fun i => (X i).deck_regular)
  deckStep : fixed → FixedStepTest R.W.tameΛ.strong u
    (X:=fun i => (X i).deck) (fun i => (p i).chart)
  waterBand : FlexBandTest (tameSys _) Place.sizeR u
    (X:=fun i => (X i).spindrift) (fun i => (X i).spindrift_regular)
  waterStep : FlexStepTest (tameSys _) Place.sizeR u
    (X:=fun i => (X i).spindrift) (fun i => (p i).chart.real)
  charge : ChargeTest Place.sizeR u c (fun i => (X i).spindrift)

/-- Same gauges after any re-indexing. -/
def Seaworthy (u : I → ℝ) {X : I → Shore R} (p : ∀ i, (X i).QPilot)
    (c : ℝ) (fixed : Prop) : Prop :=
  ∀ ⦃J w⦄ (s : J → I), Poly w (u ∘ s) → Cargo w (fun j => p (s j)) c fixed


variable {Y : I → Shore R} {q : ∀ i, (Y i).QPilot}

lemma Cargo.weaken (h : Cargo u q c fixed) {w} (m : Poly w u) (n : Poly u w) :
    Cargo w q c fixed where
  tame := h.tame.mono m
  tight f := (h.tight f).mono m
  deckBand f _ _ e v d _ _ mk ml := (h.deckBand f e v d (mk.mono n) (ml.mono n)).mono m
  deckStep f _ _ _ e d _ ma a b g := by
    obtain ⟨f,mf,hf⟩ := h.deckStep f e d (ma.mono n) a b g
    exact ⟨f,mf.mono m,hf⟩
  waterBand mx my e _ mv d _ _ mk ml :=
    (h.waterBand (mx.mono n) (my.mono n) e (mv.mono n) d (mk.mono n) (ml.mono n)).mono m
  waterStep mx my mz e d _ ma a b g := by
    obtain ⟨f,mf,hf⟩ := h.waterStep (mx.mono n) (my.mono n) (mz.mono n) e d (ma.mono n) a b g
    exact ⟨f,mf.mono m,hf⟩
  charge mx my e _ _ ma mb a b d := by
    obtain ⟨f,hf⟩ := h.charge (mx.mono n) (my.mono n) e (ma.mono n) (mb.mono n) a b d
    exact ⟨f,hf.mono m⟩


namespace Seaworthy

lemma of_lin (h : ∀ {J w} (s : J → I), Lin w (u ∘ s) → Cargo w (fun j => q (s j)) c fixed) :
    Seaworthy u q c fixed := by
  intro J w s m
  obtain ⟨v,⟨b,d⟩,l⟩ := (((boost_poly w).and (boost_lin w)).and m.boost).exists
  exact (h s l).weaken b d.poly

variable (h : Seaworthy u q c fixed)
include h

lemma here : Cargo u q c fixed := h id (.refl _)

lemma reindex {J w} (s : J → I) (e : Poly w (u ∘ s)) :
    Seaworthy w (fun j => q (s j)) c fixed :=
  fun _ _ t d => h (s ∘ t) (d.trans (e.comp _))

lemma mono {w} (m : Poly w u) : Seaworthy w q c fixed :=
  h.reindex id m

lemma fair (f : fixed) : Fair u q :=
  .of_prudent ⟨h.here.tame, h.here.tight f⟩
    (fun _ _ s e => (h s e).deckBand f) (fun _ _ s e => (h s e).deckStep f)

lemma breeze : Breeze u Y :=
  ⟨h.here.tame,fun _ _ s e => (h s e).waterBand,
    c,fun _ _ s e => (h s e).charge⟩

lemma cock : Weathercock u q :=
  fun _ _ s e => (h s e).waterStep

end Seaworthy


/-- Sponsor a system by one or more systems, via a cover paying a fee at `v`.
At all sufficiently wide poles, sections are obtained from the sources,
up to that pole shift. -/
structure Sponsor (u : I → ℝ) {Y : I → Shore R} (q : ∀ i, (Y i).QPilot)
    (c : ℝ) (fixed : Prop) (v : Place ℚ) where
  J : I → Type
  [finite : ∀ i, Fintype (J i)]
  X : ∀ i, J i → Shore R
  p : ∀ i j, (X i j).QPilot
  cover : ∀ i, Cover (fun j => (X i j).toXTide) (Y i).toXTide
  place (i) : (cover i).place = v
  respects (i) : ((cover i).push R.W.extend).Respects (fun j => (p i j).chart) (q i).chart
  check : Cover.Check R.W.tameA Place.sizeR u cover
  firm : fixed → Cover.Firm u cover
  cargo : Cargo (fun ij : Sigma J => u ij.1) (fun ij => p ij.1 ij.2) c fixed

attribute [local instance] Sponsor.finite

namespace Sponsor

variable {v : Place ℚ} (s : Sponsor u q c fixed v) (t : Shore.Tame u Y)

lemma respects_water (i) :
    ((s.cover i).push (realA R)).Respects (fun j => (s.p i j).chart.real) (q i).chart.real := by
  intro j _ _ h
  exact ((s.respects i j) h).iter (realΛ R)


include t

lemma deck_check :
    Cover.Check R.W.tameΛ.strong Place.sizeR u (fun i => (s.cover i).push R.W.extend) :=
  s.check.push (preserves_strong R).toPreserves s.cargo.tame.here t.here

lemma water_check :
    Cover.Check (tameSys _) Place.sizeR u (fun i => (s.cover i).push (realA R)) :=
  s.check.push R.W.preservesArchA.toPreserves s.cargo.tame.here t.here

end Sponsor

/-- Transfer all gauges: pay at the archimedean place to estimate division
at finite places, then pay at a fixed finite place to estimate readings and
shrinkage along the archimedean direction. -/
theorem Cargo.of_sponsor (t : Shore.Tame u Y)
    (t' : fixed → Tight u (fun i => (Y i).toXTide))
    (providers : ∀ v, Nonempty (Sponsor u q c fixed v)) : Cargo u q c fixed := by
  obtain ⟨s⟩ := providers (.infinite ())
  obtain ⟨v,hv⟩ := exists_ne (Place.infinite (K:=ℚ) ())
  obtain ⟨l⟩ := providers v
  have d : fixed → FixedBandTest R.W.tameΛ.strong u
      (X:=fun i => (Y i).deck) (fun i => (Y i).deck_regular) := by
    intro f x y e w hw k l mk ml
    exact (s.deck_check t).back (rX := fun i j => (s.X i j).deck_regular)
      s.cargo.tame.deck t.deck (.const ..) (.const ..) _ (.const ..)
      (fun i => Ne.symm <| (s.place i).trans_ne hw.symm) mk.moderate ml.moderate
      (s.cargo.deckBand f e w hw (mk.comp _) (ml.comp _))

  have g : FlexBandTest (tameSys _) Place.sizeR u
      (X:=fun i => (Y i).spindrift) (fun i => (Y i).spindrift_regular) := by
    intro x y mx my e w mw hw k l mk ml
    exact (s.water_check t).back (rX := fun i j => (s.X i j).spindrift_regular)
      s.cargo.tame.spindrift t.spindrift mx my e mw
      (fun i => Ne.symm <| (s.place i).trans_ne (hw i).symm) mk ml
      (s.cargo.waterBand (mx.comp _) (my.comp _) _ (mw.comp _) (fun p => hw p.1)
        (mk.comp _) (ml.comp _))
  have mv : Moderate u (fun i => Place.sizeR (l.cover i).place) :=
    (Moderate.const u (Place.sizeR v)).congr (fun i => congrArg _ (l.place i).symm)
  have he (i) := (l.place i).trans_ne hv
  exact
    { tame := t
      tight := t'
      deckBand := d
      deckStep := fun f =>
        (s.deck_check t).fixedStep ((s.firm f).push _) s.respects t.deck.here (d f)
          (s.cargo.deckStep f)
      waterBand := g
      waterStep :=
        (l.water_check t).flexStep mv he l.respects_water t.spindrift.here g l.cargo.waterStep
      charge := (l.water_check t).charge mv he t.spindrift.here g l.cargo.charge }

end BSD.P4.Shore
/-!
# From a rectangle to an arbitrary star
-/
namespace BSD.P4

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

namespace Tide

universe v u
variable {V : Type} [Nontrivial V] {C : Type u} [Category.{v} C] [Preadditive C]
variable {T U : Tide V C} {q r : ℝ} {h : q ≤ r}

lemma Step.Respects.return_leg {S : T.Step h} {D : U.Step h} {f : T ⟶ U} {g : U ⟶ T}
    (hf : S.Respects D f) (e : f ≫ g = 𝟙 _) (d : g ≫ f = 𝟙 _) :
    D.Respects S g := by
  -- Compute the would-be map on the layer as usual on a sufficiently wide space.
  obtain ⟨a,l,-⟩ := (T.X q).exists_high_ge 0
  obtain ⟨a',m,i⟩ := (T.X r).exists_high_ge a
  obtain ⟨b,n,k,-⟩ := (f.app r).both_high (f.app r) a'
  obtain ⟨b',p,j⟩ := (U.X q).exists_high_ge b
  obtain ⟨c,s,t,-⟩ := (g.app q).both_high (g.app q) b'
  obtain ⟨x,hx⟩ := (D.splits p (n.mono j)).ses.cokernel
    ((S.read.pre g).atE r (n.mono j)) (by
      rw [Form.alpha_atE, ← S.read.onE_atE _ q p s t]
      simp)

  have he : hf.map ≫ x = 𝟙 _ := by
    have := (S.splits (l.mono i) m).ses.epi
    rw [← cancel_epi (S.read.atE r m), hf.atE_map_assoc _ m (n.mono j) (k.mono le_rfl j),
      hx, Form.onE_atE, Form.pre_pre,e,Form.pre_id,Category.comp_id]
  refine ⟨x,?_⟩
  calc
    _ = ((D.read.pre f).pre g).post x := by rw [Form.pre_pre,d,Form.pre_id]
    _ = _ := by rw [Form.pre_post, ← hf.read_map, Form.post_post, he, Form.post_id]

end Tide

namespace Calm

variable {X Y : Calm R} {p : X.QPilot} {q : Y.QPilot}

lemma Legal.return_leg {f : X ⟶ Y} {g : Y ⟶ X}
    (hf : Legal p q f) (e : f ≫ g = 𝟙 _) (d : g ≫ f = 𝟙 _) :
    Legal q p g :=
  ⟨fun h => (hf.respects h).return_leg
    (by rw [← qdeck_comp,e,qdeck_id];rfl) (by rw [← qdeck_comp,d,qdeck_id];rfl)⟩



/-- Transfer diagram via raising leaf widths and activating. -/
structure Voyage (X Y Z : Calm R) (v : Place ℚ) where
  flare : X ⟶ Z
  hoist : Y ⟶ Z
  lower : Z ⟶ Y
  fee : ℝ
  nonneg : 0 ≤ fee
  epic (t) : Epic (flare.app t)
  rise : Fits hoist 0
  down : Fits lower (Finsupp.single v fee)
  id : hoist ≫ lower = 𝟙 _

namespace Voyage

variable {v : Place ℚ}

open XTide

section Point
variable {Z : Calm R} (r : Voyage X Y Z v)

abbrev dues := Finsupp.single v r.fee
abbrev post := r.flare ≫ r.lower

lemma allows_up (t a) : (r.hoist.app t).Allows a a := by
  have h := r.rise t
  rw [Fee.shift_zero] at h
  exact h.refl _

lemma allows_down (t a) : (r.lower.app t).Allows a (a + r.dues) :=
  (r.down t).allows (by rw [Fee.shift_pay])

@[instance_reducible]
def cover : Cover (fun _ : Unit => X.toXTide) Y.toXTide where
  post _ := r.post.tide
  bill t := max (r.epic t).ceil (Y.X t).ceil
  src _ t := (r.epic t).x.trans (le_max_left ..)
  tgt _ := le_max_right ..
  place := v
  raise a := a + r.dues
  mono := fun _ _ h => add_le_add_left h _
  bump a := ⟨le_add_of_nonneg_right (Finsupp.single_nonneg.mpr r.nonneg),
    fun h => by simp [dues,h]⟩
  allows _ t a := ((r.epic t).fits.refl a).comp (r.allows_down t a)


lemma respects (h : Legal p q r.post) :
    (r.cover.push R.W.extend).Respects (fun _ => p.chart) q.chart :=
  fun _ _ _ k => h.deck k

variable {t : ℝ} {a : Pole (Place ℚ)}

lemma high (ha : r.cover.bill t ≤ deg a) : (Z.X t).High a :=
  (r.epic t).y.trans ((le_max_left ..).trans ha)

@[instance_reducible]
def lift (ha : r.cover.bill t ≤ deg a) : r.cover.Lift ha where
  s _ := (r.hoist.app t).onE (r.cover.highY ha) (r.high ha) (r.allows_up t _) ≫
    ((r.epic t).split ((le_max_left ..).trans ha)).section_
  total := by
    have e : r.hoist.app t ≫ r.lower.app t = 𝟙 _ := congrArg (fun f => f.app t) r.id
    rw [Fintype.sum_unique,Category.assoc]
    rw [show r.cover.app ha default = _ from
        (Wide.Hom.onE_onE (r.cover.highX ha default) (r.high ha) (r.cover.rise ha)
          ((r.epic t).fits.refl a) (r.allows_down t a)).symm,
      ((r.epic t).split ((le_max_left ..).trans ha)).id_assoc,
      Wide.Hom.onE_onE, Wide.Hom.congr_onE e]
    exact Wide.Hom.onE_id ..

end Point

end Voyage
end Calm

namespace Calm.Voyage

open XTide

variable {I : Type} {X Y Z : I → Calm R} {u : I → ℝ} {v : Place ℚ}
variable {r : ∀ i, Voyage (X i) (Y i) (Z i) v}

lemma firm (t : Tight u (fun i => (Y i).toXTide))
    (b : ∀ q, Poly u (fun i => ((r i).epic q).ceil))
    (f : Poly u (fun i => (r i).fee)) :
    Cover.Firm u (fun i => (r i).cover) where
  bill q := (b q).max (t.ceil q)
  tight ma := ma.add (.single v f)

lemma check
    (f : Good u (fun i => (r i).flare) 0)
    (h : Good u (fun i => (r i).hoist) 0)
    (l : Good u (fun i => (r i).lower) (fun i => (r i).dues))
    (e : ∀ {t}, Poly u t → Epic.Test R.W.tameA Place.sizeR u
      (fun i => (r i).epic (t i))) :
    Cover.Check R.W.tameA Place.sizeR u (fun i => (r i).cover) where
  card := .const ..
  bill mt := (e mt).ceil.max ((h.source.here.frame mt).obj.ceil)
  small ma := ma.add l.small

  app mt ma ha := (((f.comp l).steady.app mt).here.onE ma (ma.add l.small)
    (fun i => (r i).cover.highX (ha i) ()) (fun i => (r i).cover.rise (ha i))
    (fun i => (r i).cover.allows () _ _)).reindex Sigma.fst
  bandApp mt _ mw hw _ _ mk ml :=
    ((((f.comp l).steady.app mt).here.localMap mw).app mk ml mk ml
      (fun i => (r i).cover.away (hw i) () ..) (fun i => (r i).cover.away (hw i) () ..)).reindex Sigma.fst
  lift mt ma ha :=
    ⟨fun i => (r i).lift (ha i), (((h.steady.app mt).here.onE ma ma
      (fun i => (r i).cover.highY (ha i)) (fun i => (r i).high (ha i))
      (fun i => (r i).allows_up _ _)).comp
      ((e mt).split ma (fun i => (le_max_left ..).trans (ha i)))).reindex Sigma.fst⟩

end Calm.Voyage
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
