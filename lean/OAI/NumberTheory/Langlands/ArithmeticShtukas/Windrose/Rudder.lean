module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Flotilla

/-!
# Record augmentation and fee movement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Aero Supply Emission Gov

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {L : Ac.{0}} [Tensor L] {R : RGov g K L}

open _root_.CategoryTheory
variable [Serre.Available.{0}] {D : Depot L}
    {q p : Pole g K} {a : Pilot q p} {b : Spark g}
    {z w : Coord g} {f : Fuel} {r s : Rig R}

variable (h : R.Crosswind D f a.v) (hz : lot b a z)

omit [Serre.Available] in
lemma Cruise.covers {v} (cr : Cruise v z w r) {G : Face} (sub : G ⊆ w.xy.shape) :
    r.d.Covers G :=
  fun _ i => sub.trans (cr.visible _ i)

include h hz

lemma Cruise.age (cr : Cruise a.v z w r) {G : Face}
    (ne : G.Nonempty) (sub : G ⊆ w.xy.shape) :
    R.Age mainU r.d G r.m :=
  (h.noon.full hz.joint).age ⟨cr.under, fun _ i => (cr.tempo _ i).symm ▸ h.time⟩
    cr.ok ne (cr.covers sub)

lemma Cruise.augment {w'} (cr : Cruise a.v z w r) (cs : Cruise a.v z w' s)
    (k : Raise r s) {G H : Face} (le : G ⊆ H) (slots : G.slots = H.slots) :
    Theme.Records.Augment mainU G r.m H s.m 1 :=
  cr.ok.augments cs.ok cs.under.valid le slots k.sub k.agree one_pos
    (.of_factors ((h.noon.full hz.joint).flux cr.under cs.under k.sub))

abbrev up (D : Depot L) (r s : Rig R) (G : Face) :=
  D.incl mainU (R.years MainIdx) G r.m s.m

lemma Cruise.up_iso (cr : Cruise a.v z w r) (cs : Cruise a.v z w s)
    (k : Raise r s) {G : Face} (ne : G.Nonempty) (sub : G ⊆ w.xy.shape) :
    IsIso (up D r s G) := by
  have ar := cr.age h hz ne sub
  have ac := cs.age h hz ne sub
  refine h.basic.base.incl_iso
    ⟨ar.grown,ac.grown,cr.augment h hz cs k le_rfl rfl⟩ ar ac k.sub ?_
  obtain ⟨c,i⟩ := cr.under.nonempty
  exact ⟨c,i,fun _ j => ((cs.tempo _ j).trans (cr.tempo c i).symm).le⟩

variable {i j k : R.Pad mainU} {x : Swatch g}

lemma ocean (e : w ≤ z) (ne : x.shape.Nonempty) (sub : x.shape ⊆ w.xy.shape) :
    R.lineGround a.v (x.palette mainU) (z.xy.palette mainU) :=
  (h.breeze.wind hz.joint hz.joint le_rfl ne (sub.trans (Coord.xy_mono e).1)).right

variable [Theme.GrowLaw]

lemma Splash.up {m} (s : Splash a.v z w i m j)
    (e : w ≤ z) (ne : x.shape.Nonempty) (sub : x.shape ⊆ w.xy.shape) :
    R.line D a.v (x.palette mainU) (z.xy.palette mainU) i j ≫
        up D (lone j) (double i j m) x.shape =
      up D (lone i) (double i j m) x.shape := by
  have g := ocean h hz e ne sub
  obtain ⟨⟨src,tgt,st,pal,tn⟩,sta,ai,aj⟩ := s.tile
  let lk : (((R.plainPatch a.v (z.xy.palette mainU)).sector mainU x.shape
      z.xy.shape).zone ⊤).Link i j :=
    ⟨fits_narrow sub src,fits_narrow sub tgt,st,pal,tn⟩
  exact (g.step h.basic
    ⟨lk, ⟨g.era.valid.pair_layout lk,sta.works⟩,ai,aj⟩).eq

omit h hz [Theme.GrowLaw] [Serre.Available] in
lemma Cruise.tempo_lone {v} (ci : Cruise v z w (lone i)) :
    i.tempo = mainTempo :=
  ci.tempo i.card (Finset.mem_singleton_self _)

lemma Splash.twice {m n} (s : Splash a.v z w i m j) (t : Splash a.v z w j n k)
    (e : w ≤ z) (ne : x.shape.Nonempty) (sub : x.shape ⊆ w.xy.shape) :
    R.line D a.v (x.palette mainU) (z.xy.palette mainU) i j ≫
        R.line D a.v (x.palette mainU) (z.xy.palette mainU) j k =
      R.line D a.v (x.palette mainU) (z.xy.palette mainU) i k :=
  ((ocean h hz e ne sub).tracks h.basic).comp (fits_narrow sub s.tile.src)
    (fits_narrow sub s.tile.tgt) (fits_narrow sub t.tile.tgt)
    s.tile.step.1 t.tile.step.1

lemma Splash.iso {m} (s : Splash a.v z w i m j)
    (e : w ≤ z) (ne : x.shape.Nonempty) (sub : x.shape ⊆ w.xy.shape) :
    IsIso (R.line D a.v (x.palette mainU) (z.xy.palette mainU) i j) :=
  ((ocean h hz e ne sub).tracks h.basic).iso (fits_narrow sub s.tile.src)
    (fits_narrow sub s.tile.tgt) (s.left.tempo_lone.trans s.right.tempo_lone.symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
