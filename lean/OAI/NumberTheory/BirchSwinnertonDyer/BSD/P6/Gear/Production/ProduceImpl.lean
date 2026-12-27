module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Scheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Active
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Plenty
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GearChord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Ensemble
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Band
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Carrier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Layout.Grid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Motion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Wire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Fast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Same

/-!
# Assembly of Arithmetic Gear
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P3.Vol BSD.P3.Stars

namespace BSD.P6.Gear

open Epoch Motion Route

attribute [local instance] Abelian.hasFiniteBiproducts

universe v u

namespace Production

open P4 P4.Snake

variable (e : Epoch)
variable {s t z : Finset ℝ}


abbrev pitch : Pitch :=
  ⟨horizon,fun _ => e.R.b,horizon_pos⟩

section Local

variable {I : Type} {u : I → ℝ} {k l m : I → Docking}
variable (hs : e.Zone s)
variable (hk : (Bgt.basic u).Orb k) (hl : (Bgt.basic u).Orb l)
  (hm : (Bgt.basic u).Orb m) (q : ℝ → ℝ)

abbrev page : Studio (pitch e) ((e.region s).base u) :=
  ⟨space s,e.scheme hs hk q,e.fast12 hs hk q⟩

variable {T : Tempo} {J : Finset ℝ} (a : T.Tuned J) (sub : J ⊆ s)

lemma drive : Drive ((sample a sub).stars ⋙ e.scheme hs hk q) := by
  apply sample_drive
  rintro A B f (root|delay)
  · exact e.scheme_forward hs hk q f root
  · exact Forward.of_del T.pos (e.timed hs hk q f delay)

abbrev seat :=
  (page e hs hk q).seat (sample a sub) (drive e hs hk q a sub)

abbrev lyre : Lyre (e.scheme hs hk q) a sub :=
  ⟨_,(seat e hs hk q a sub).a,(seat e hs hk q a sub).drv⟩

lemma thin (n i) :
    ((((lyre e hs hk q a sub).reel).X n).l i).Thin :=
  (page e hs hk q).thin _ n i (fun _ => e.thin hs hk q _ i)

lemma ready {n : ℤ} (h : Matched T J horizon e.R.b n) :
    (seat e hs hk q a sub).Ready n :=
  ⟨h.firm.large h.short (fun _ _ => le_rfl), h.size⟩

lemma fixed : FixedLegs (lyre e hs hk q a sub).frame :=
  Studio.fixed (page e hs hk q) (sample a sub) (drive e hs hk q a sub)

lemma bounded (i) :
    RList.Bounded (fun n => (((lyre e hs hk q a sub).reel).X n).l i) :=
  hub_bounded _ _ _

lemma sparks (x : Lyre (e.scheme hs hk q) a sub) (fx : FixedLegs x.frame) (n) :
    x.reel.d n (n+1) ∈ Sparks T.δ _ _ := by
  apply spark x.drv fx
  intro i j f
  by_cases r : (starOf a sub i).val.root = (starOf a sub j).val.root
  · exact Sparks.static (e.scheme_static hs hk q ((sample a sub).stars.map f) r)
  · exact Sparks.delayed (e.timed hs hk q ((sample a sub).stars.map f)
      (starOf_delay a sub (leOfHom f) r))

abbrev ref (d : Docking) :=
  page e hs (Bgt.orb_const Bgt.spark d) q

variable {q} {r r' : ℝ → ℝ} {p p' p'' : I → End e.R.W.arch}

abbrev grow (g : e.Grows s k q t l r p) :
    Spur (page e g.source hk q) (page e g.zone hl r) (g.extend u) :=
  ⟨⟨Finset.coe_subset.mpr g.sub,rfl⟩,puff e hk hl g,puff_flows e hk hl g⟩

lemma same (g : e.Grows s k q t l r p)
    (h : e.Grows t l r z m r' p') (j : e.Grows s k q z m r' p'') :
    ((grow e hk hl g).move.trans (grow e hl hm h).move).Same (grow e hk hm j).move := by
  refine ⟨g.extend_trans u h j, fun A => ?_⟩
  erw [eqToHom_app]
  exact (e.port_trans hk hl g hm h j A).symm


def zoom (q) (i : I) {d} (hd : d = k i) {q'} (hq : q' = q) :
    Spur (page e hs hk q) (ref e hs q' d) (PCat.point _ i) := by
  subst d
  subst q'
  exact ⟨.refl _, ⟨Iso.refl _⟩, ⟨fun _ => Forward.id _, fun _ => Forward.id _⟩⟩

lemma square (i : I) {d d' : Docking} {q' : ℝ → ℝ}
    (hd : d = k i) (hd' : d' = l i) (hq : q' = q) (hr : r' = r)
    (g : e.Grows s k q t l r p)
    (j : e.Grows (I:=Unit) s (fun _ => d) q' t (fun _ => d') r' (fun _ => p i)) :
    ((grow e hk hl g).move.trans (zoom e g.zone hl r i hd' hr).move).Same
      ((zoom e g.source hk q i hd hq).move.trans
        (grow e (Bgt.orb_const Bgt.spark d) (Bgt.orb_const _ d') j).move) := by
  subst d
  subst d'
  subst q'
  subst r'
  refine ⟨rfl, fun A => ?_⟩
  erw [eqToHom_app,eqToHom_refl,Category.id_comp]
  let ks := Bgt.orb_const Bgt.spark (k i)
  let ls := Bgt.orb_const Bgt.spark (l i)
  change (j.extend _).map (𝟙 ((e.spark g.source (k i) q).obj A)) ≫ (e.port ks ls j A).hom =
    (e.port ks ls j A).hom ≫ 𝟙 _
  erw [CategoryTheory.Functor.map_id]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end Local


abbrev auxPage (hs : e.Zone s) (q) :=
  page e hs Bgt.orb_plasma q

abbrev echo (hs : e.Zone s) (q) : Echo (s := e.region s) (auxPage e hs q) :=
  ⟨e.pal hs q,e.gleam hs q,e.shiny hs q⟩

abbrev ear (R : Ray e.R.W.arch) (h : e.Covers R.G s) (q) :
    Ear (echo e h.zone q) R :=
  ⟨slots e R h q, fun hf mark => e.safe _ _ mark hf R h⟩

lemma waves (q) {p} (g : PureGrow e q s t p)
    (d : SplitZone s z t)
    (V : (e.region z).Vacuum Motion.Place.cost)
    (air : V = (d.zoneR g.zone).air)
    (a : (e.region s).Adds V (e.region t) p)
    (R : Ray e.R.W.arch) (h : e.Covers R.G t) (w : R.Wire V) (hw : R.Inside w) :
    (grow e Bgt.orb_plasma Bgt.orb_plasma g).flows.Waves a R w
      (ear e R (h.mono d.sub_left) q).act (ear e R h q).act := by
  subst V
  exact fun j => e.safe_port g d R h w hw j


open Route.Layout

section Grid

variable {p : Layout} (v : p.Viable e.toContext) (q : ℝ → ℝ)

@[instance_reducible]
def album : Album (pitch e) v.chamber where
  page s _ := auxPage e (v.live s) q
  up h ht := grow e Bgt.orb_plasma Bgt.orb_plasma (v.pureGrow h ht q)
  same h g h' := same e _ _ _ (v.pureGrow h (g.trans h') q) (v.pureGrow g h' q) _

abbrev record : Record (album e v q) :=
  fun s _ => echo e (v.live s) q

lemma vac {a : Scope} (h : a ⊆ aux) : v.chamber.vac a = (v.live a).air :=
  Region.Vacuum.ext (v.air_aux h)

variable (R : Ray e.R.W.arch)

lemma wires (h : e.Covers R.G (p.zone aux)) : Nonempty (v.chamber.Wires R) := by
  have ex (a) (ha : a ⊆ aux) : ∃ w : R.Wire (v.chamber.vac a), R.Inside w := by
    rw [vac e v ha]
    exact ⟨_,(h.mono (p.mono ha)).wire_inside⟩
  choose w hw using ex
  exact ⟨w,hw⟩

@[instance_reducible]
def choir (h : e.Covers R.G (p.zone aux)) : Choir (record e v q) R where
  ear _ hs := ear e R (h.mono (p.mono hs)) q
  w := (wires e v R h).some
  waves sub ht :=
    waves e q (v.pureGrow sub ht q) (p.split (.of_subset sub))
      _ (vac e v (Finset.sdiff_subset.trans ht)) (v.chamber.adds (.of_subset sub))
      R (h.mono (p.mono ht)) _ ((wires e v R h).some.inside _ _)


variable {q}

abbrev dialOrb (p : Layout) (s : Scope) (i : Motion.Place) :
    Bgt.spark.Orb (fun _ => p.dial s i) :=
  Bgt.orb_const ..

@[instance_reducible]
def full (hq : Set.EqOn q (fun _ => 0) p.X) (i : Motion.Place) :
    Book (pitch e) (v.chamber.atIndex i) Finset.univ where
  page s _ := ref e (v.live s) (knobs q s) (p.dial s i)
  up h _ := grow e (dialOrb ..) (dialOrb ..) (v.mixedGrow hq i h)
  same h g _ := same e (dialOrb ..) (dialOrb ..) (dialOrb ..) (v.mixedGrow hq i h)
    (v.mixedGrow hq i g) _

@[instance_reducible]
def over (hq : Set.EqOn q (fun _ => 0) p.X) (i : Motion.Place) :
    Over (album e v q) i where
  full := full e v hq i
  pt s hs := zoom e (v.live s) Bgt.orb_plasma q i (dial_aux hs i) (knobs_aux q hs)
  square h ht := square e Bgt.orb_plasma Bgt.orb_plasma i
    (dial_aux (h.trans ht) i) (dial_aux ht i)
    (knobs_aux q (h.trans ht)) (knobs_aux q ht)
    (v.pureGrow h ht q) (v.mixedGrow hq i h)


variable (q) (k : ℤ)


lemma amplifier {s : Scope} (hs : s ⊆ aux) :
    Nonempty (Ampli (e.region (p.zone s)).stage (v.chamber.p s)) := by
  rw [funext (v.air_aux hs)]
  exact carrier_ampli _

section
open Route.Chamber

variable (r : Fresh) {T : Tempo} (a : T.Tuned (p.zone (homeF r)))

structure Leaf extends Lyre (e.plasma (v.live (homeF r)) q) a (Finset.Subset.refl _) where
  fixed : FixedLegs frame
  nailed (n) : Nailed (v.chamber.p (homeF r)) (reel.X n)
  bound (i) : RList.Bounded (fun n => (reel.X n).l i)
  thin (n i) : ((reel.X n).l i).Thin

lemma leaf : Nonempty (Leaf e v q r a) := by
  obtain ⟨A⟩ := amplifier e v (aux_fresh r)
  let h := v.live (homeF r)
  let x := lyre e h Bgt.orb_plasma q a le_rfl
  exact ⟨{
    reel := A.loud x.reel
    frame := A.frame x.frame
    drv := A.driven x.drv
    fixed := A.fixed (fixed e h Bgt.orb_plasma q a le_rfl)
    nailed n := A.nailed (x.reel.X n)
    bound _ := A.bounded (Z := x.reel.X) (bounded e h Bgt.orb_plasma q a le_rfl _)
    thin _ _ := sigma_thin fun _ => thin e h Bgt.orb_plasma q a le_rfl .. }⟩

variable {e v q k r a}

@[instance_reducible]
def Leaf.bar (x : Leaf e v q r a) (ha : Matched T (p.zone (homeF r)) horizon e.R.b k) :
    Bar (album e v q) k r where
  K := x.reel
  seat := ⟨_,x.frame,x.drv⟩
  ready := ready e (v.live _) Bgt.orb_plasma q a le_rfl ha
  fixed := x.fixed
  nailed := x.nailed
  bright i n := Sparks.bright ((v.chamber.base _).can_point i) T.pos
    (sparks e _ _ _ a _ x.toLyre x.fixed n)
  bounded := x.bound

end

lemma play {T : Theme} {h : e.Zone T.all}
    (ok : Chord.Sound e T h q)
    (d : Chord.Deck e T h q)
    {m} (A : Ampli (e.region T.A).stage m) :
    ∃ a : d.Lacing, d.Plays a ∧ d.Resonant a ∧ ∀ n, Nailed m (a.L n) := by
  obtain ⟨a,hp,hr⟩ := ok d
  refine ⟨A.bind a, ?_, ?_, fun _ => A.nailed _⟩
  · intro _ _ l b
    obtain ⟨f,eq,w⟩ := hp l b
    exact ⟨f, fun n => (eq n).trans (A.snake a ..).symm, w⟩
  · intro _ j _ _ _ _ hu hw hv hw'
    exact Nonempty.map (A.signal a) (hr _ j _ _ _ _ hu hw hv hw')

/-- Each local link supplies its trio. Crucially, the restriction
maps computed in the module `OAI.NumberTheory.BirchSwinnertonDyer.BSD.GearChord` use the very same spectator moves
as the ambient album, hence equal the scroll maps definitionally.
And triple air vacuums are computed literally. -/
lemma trio (j : Tri)
    (r : Ready (p.T j) e.R.b horizon e.R.b k)
    (ok : Chord.Sound e (p.T j) (v.triple j) q) :
    ∃ t : Gear.Trio (album e v q) k j,
      ∀ (R : Ray e.R.W.arch) (h : e.Covers R.G (p.zone aux)),
        t.Sings (choir e v q R h) := by
  let T := p.T j
  let h := v.triple j
  let a := T.good.pos
  let ab := a.sub T.B_pos
  let al := a.sub T.L_pos
  obtain ⟨b⟩ := leaf e v q (.b j) ab
  obtain ⟨l⟩ := leaf e v q (.c j) al
  let d : Chord.Deck e T h q :=
    ⟨b.toLyre,l.toLyre,lyre e _ _ _ a _⟩
  let gb := v.pureGrow (splitB_LC j).left (aux_triple j) q
  let gl := v.pureGrow (splitBL_C j).right (aux_triple j) q
  obtain ⟨A⟩ := amplifier e v
    ((splitBL j).right.trans ((splitBL_C j).left.trans (aux_triple j)))
  obtain ⟨tie,play,res,sunk⟩ := play e q ok d A
  let y := seat e h Bgt.orb_plasma q a T.pos_all
  let t : Gear.Trio (album e v q) k j := {
    b := b.bar r.matchedB
    c := l.bar r.matchedC
    thin := b.thin
    Y := _
    y := y
    rb := ⟨_, rolls_view a T.pos_all _ T.B_pos⟩
    rc := ⟨_, rolls_view a T.pos_all _ T.L_pos⟩
    tie := tie
    sunk := sunk
    snake := play gl gb
  }
  refine ⟨t, fun R g u w hu hw => ?_⟩
  let W := (choir e v q R g).w
  exact res R (g.mono (p.mono (aux_triple j))) u w _ _ hu hw
    (W.inside _ _) (W.inside _ _)

lemma concert (r : ∀ j, Ready (p.T j) e.R.b horizon e.R.b k) (M : Chord e) :
    ∃ q, Set.EqOn q (fun _ => 0) p.X ∧
      ∃ α : Concert (album e v q) k, ∀ R, e.Covers R.G (p.zone aux) → α.Sings R := by
  choose q0 hq0 using fun j => M _ (r j).width (v.triple j)
  obtain ⟨q,hq,h⟩ := p.patch (fun _ => 0) q0
  choose T hT using fun j => trio e v q k j (r j) (hq0 j q (h j))
  exact ⟨q,hq,⟨record e v q,T⟩,fun R g => ⟨choir e v q R g, fun j => hT j R g⟩⟩

end Grid

abbrev reference (hs : e.Zone s) :=
  ref e hs (fun _ => 0) none


lemma plenty (M : Chord e) (hs : e.Zone s)
    {A} (x : Seat (reference e hs) A) {k} {r : PMor k A A}
    (seed : Seed A r) (tune : Tuned x r) (m : ℤ) (hm : m ≤ k - 9) (hp : 5 ≤ k) :
    Nonempty (Plenty e.toContext s (seed.aim m (by omega))) := by
  apply Plenty.of_fresh hs (seed.supported_aim m _)
  intro t ht
  obtain ⟨p,rfl,v,d,g,w⟩ := fresh hs ht
    e.R.b_pos horizon_pos e.R.b k
  obtain ⟨q,hq,α,ha⟩ := concert e v k w M
  have H : Hosts (album e v q) A r :=
    fun i => ⟨over e v hq i,x,tune⟩
  refine ⟨_,v.live aux,d,g,?_,?_⟩
  · have big : (p.T 0).B.card ≤ (p.zone aux).card :=
      Finset.card_le_card (p.mono (aux_fresh (.b 0)))
    have := (w 0).size
    omega
  have e' : v.chamber.p aux = fun i => e.p (p.zone aux) i.dock :=
    funext (v.air_aux le_rfl)
  rw [Block,p.all_zone, ← e']
  exact α.pack H seed _
    (fun R g => ha R ((v.live aux).covers g)) m hm


public theorem produce (e : Epoch) (M : Chord e) {s : Finset ℝ}
    (hs : e.Zone s) (t : ℤ) (ht : 1 ≤ t) (size : (t+9) + 2 ≤ s.card) :
    ∃ (A : CochainComplex (PCat (e.base s Bgt.spark)) ℤ)
      (p : PMor (t+9) A A) (seed : Seed A p),
      (∀ i, ((A.X i).l ()).Thin) ∧
      Nonempty (Plenty e.toContext s (seed.aim t (by omega))) ∧
      ∀ {D : Type u} [Category.{v} D] [Abelian D] [HasLimitsOfSize.{0,0} D]
        [AB5StarOfSize.{0,0} D]
        (U : PCat (e.base s Bgt.spark) ⥤ D) [U.Additive]
        (F : FaceLimit (e.spark hs none (fun _ => 0) ⋙ U))
        (i : ℤ) (hi : i ≤ t+9),
          Nonempty (image ((p.map U).H hi) ≅
            (((faceCochain 0 s).obj F.diagram).homology i)) := by
  obtain ⟨T,h⟩ := matched_target s horizon_pos e.R.b size
  let k0 := Bgt.orb_const Bgt.spark (none : Docking)
  let x := seat e hs k0 (fun _ => 0) h.firm.tuned le_rfl
  obtain ⟨r,t⟩ := x.tune (ready e _ _ _ _ _ h)
  obtain ⟨w,_⟩ := (reference e hs).live
  have seed : Seed _ r := ⟨x.go,
    (fun i => by
      obtain ⟨_,_,u,v,e⟩ := sparks e hs k0 _ _ _ (lyre e hs k0 (fun _ => 0) h.firm.tuned le_rfl) (fixed ..) i
      exact ⟨_,_,u,⟨_,T.pos,v⟩,e⟩),
    bounded e hs k0 (fun _ => 0) h.firm.tuned le_rfl _, t.delayed,(t.cert w).idem⟩
  exact ⟨_,r,seed,fun i => thin e _ _ _ _ _ i (),plenty e M hs x seed t _ (by omega) (by omega),
    fun U _ F _ hi => t.detect hi U F⟩

end Production
end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
