module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Cross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Post

/-!
# Money through the ribbon

Recording the prescribed slow station in an itinerary; identifying
the mail at that station with sampling after the direct slow-fast walk.
The aperture and era receipts are a different matter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open LatticeModifications Supply Travel Emission _root_.CategoryTheory Mountain
open scoped Ac

variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {P : S.Patch} {Q : T.Patch} {E H : Face}


abbrev spur (i : S.Pad U) : Ridge S U := ⟨i.tempo, i.name, i.data⟩

variable {i : S.Pad U}

lemma spur_stop (e : i.pal = H) : (spur i).stop H = i := by
  rw [← e]

lemma spur_card (e : i.pal = H) : (spur i).card H = i.card := by
  rw [← e]; rfl

lemma apt_palette (hi : P.Apt H H i) : i.pal = H :=
  Finset.Subset.antisymm hi.pal.2 hi.pal.1

lemma spur_apt (hi : P.Apt H H i) :
    (plot ⊤ P H).Apt (spur i) :=
  apt_of _ hi.in_time <| by rw [spur_card (apt_palette hi)]; exact hi.works

lemma of_spur_apt (e : i.pal = H) (h : (plot ⊤ P H).Apt (spur i)) :
    P.Apt H H i := by
  rw [← spur_stop e]
  exact fits_stop le_rfl h

structure Ribbon (H : Face) (j k : T.Pad V) where
  C : Ridge T V
  mB : T.Records
  mD : T.Records

variable {j k : T.Pad V}


namespace Ribbon
variable (r : Ribbon H j k)

def route : Route H (spur k) :=
  ⟨(spur j).pack H,spur j,r.C,r.mB,r.mD⟩

structure OK (Q : T.Patch) : Prop where
  j_eq : j.pal = H
  k_eq : k.pal = H
  tileB : (plot ⊤ Q H).Tile (spur j) r.C r.mB
  tileD : (plot ⊤ Q H).Tile r.C (spur k) r.mD

lemma make [Theme.GrowLaw] (can : Can (U:=V) ⊤ Q H)
    (hj : Q.Apt H H j) (hk : Q.Apt H H k)
    (le : j.tempo ≤ k.tempo) :
    ∃ r : Ribbon H j k, r.OK Q := by
  obtain ⟨c,mB,mD,B,D⟩ := (Route.valid can).via (spur_apt hj) (spur_apt hk) le
  exact ⟨⟨c,mB,mD⟩,apt_palette hj,apt_palette hk,B,D⟩

variable {r}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
    {x : Years L S} {y : Years L T} {a : x.Buttons} {b : y.Buttons}
    {s : ℕ → ℕ} {f : U.Branch V} {w : Shift x f y}


lemma OK.fits (o : r.OK Q) (leg : Leg w a b s P Q H i j) :
    r.route.Fits f ⊤ ⊤ P Q w.cable ((spur i).pack H) := by
  have src := spur_apt leg.departs
  have tgt := spur_apt leg.arrival
  have play : ({(spur j).card H} : Deck V) =
      ({(spur i).card H} : Deck U).play f.playback := by
    rw [Deck.play_singleton,leg.roll]
    rfl
  refine ⟨src,tgt,play,?_,?_,(Theme.agree_equivalence _).refl _,fun _ => rfl,o.tileB,o.tileD⟩
  · have sync : Deck.Sync f.base {(spur i).card H} {(spur j).card H} := by
      rw [play]
      exact src.valid.sync_play f.playback
    have x1 : P.OK _ _ := src.works
    have x2 : Q.OK _ _ := tgt.works
    exact (Shift.links_iff sync x1.tray x2.tray).mp leg.boarded.links
  · change Deck.Last {(spur j).card H} ((spur j).card H)
    simp [Deck.Last]


variable [Theme.GrowLaw]
    {I₀ : Type} {J₀ : I₀ → Type} {W : UFrame I₀} {Z : ∀ i, UFrame (J₀ i)}
    {D : Depot L}
    (l : D.BasicLaw) (g : y.Ground (⊤ : TempoBand V) b s Q E H)

include l g

private lemma fee
    {c d : Ridge T V} {n}
    (t : (plot ⊤ Q H).Tile c d n)
    {B : DG.DGCat.{0}}
    (m : (D.Venue V y E d.data).C ⟶ B) :
    D.incl V y E c.data n ≫ (D.fleet V y).tram.back E d.data n ≫ m =
      D.walk y Q E H (c.stop H) (d.stop H) ≫ m := by
  have k := g.step l (Travel.Realm.tile_plot ⟨g.sub,le_rfl⟩ t)
  have e : D.walk y Q E H (c.stop H) (d.stop H) ≫ D.incl V y E d.data n =
      D.incl V y E c.data n := k.eq
  have : IsIso (D.incl V y E d.data n) := k.iso
  have q : (D.fleet V y).tram.back E d.data n = inv (D.incl V y E d.data n) :=
    Tram.back_eq k.iso
  rw [← e, q, Category.assoc, IsIso.hom_inv_id_assoc]


lemma OK.mail₀ (o : r.OK Q) (π : (W.bind Z).Reindex V) :
    r.route.mail D y π E .a =
      D.walk y Q E H ((spur j).stop H) ((spur k).stop H) ≫ D.scan y π E k.data := by
  have f := (g.tracks l).comp (fits_stop g.sub o.tileB.src)
    (fits_stop g.sub o.tileB.tgt) (fits_stop g.sub o.tileD.tgt)
    o.tileB.step.1 o.tileD.step.1
  rw [← f, Category.assoc]
  exact (fee l g o.tileB (r.route.mail D y π E .c)).trans
    (congrArg (_ ≫ ·) (fee l g o.tileD (D.scan y π E k.data)))

lemma OK.mail (o : r.OK Q) (π : (W.bind Z).Reindex V) :
    r.route.mail D y π E .a = D.walk y Q E H j k ≫ D.scan y π E k.data := by
  rcases j with ⟨p,_,_,_⟩
  rcases k with ⟨q,_,_,_⟩
  have : p = H := o.j_eq; subst p
  have : q = H := o.k_eq; subst q
  exact OK.mail₀ l g o π

end Ribbon


lemma spur_tile
    (pj : j.pal = H) (pk : k.pal = H) {n} (t : ((Q.sector V E H).zone ⊤).Tile j k n) :
    (plot ⊤ Q H).Tile (spur j) (spur k) n := by
  rw [← spur_stop pj, ← spur_stop pk] at t
  exact ((Q.sector V E H).zone ⊤).plot_tile t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

