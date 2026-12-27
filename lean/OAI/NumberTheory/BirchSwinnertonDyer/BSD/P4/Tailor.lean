module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job.Imprint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Use
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Accessor

/-!
# Tailoring the spare factor
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short

open _root_.CategoryTheory CategoryTheory

variable {C : Type*} [Category* C] {s : Scene C}
    {A X B Y : C}

/-- A readable padding of the carrier. -/
structure Support (x : Lens s X) (y : Lens s Y) where
  enter : X ⟶ Y
  exit : Y ⟶ X
  forward : x.Reads y enter
  back : y.Reads x exit
  ret : enter ≫ exit = 𝟙 _

variable {a : Lens s A} {b : Lens s B}
    {x : Lens s X} {y : Lens s Y} {f : A ⟶ B}

namespace Support
variable (p : Support x y)

def mask : Y ⟶ Y := p.exit ≫ p.enter

lemma mask_idem : p.mask ≫ p.mask = p.mask := by
  unfold mask
  rw [Category.assoc,← Category.assoc p.enter,p.ret,Category.id_comp]

lemma mask_reads : y.Reads y p.mask :=
  p.back.comp p.forward

/-- Via padding; explicit witnesses, landing in and exiting through
the indicated projector. -/
lemma via_mask (h : Via a x b f) :
    ∃ u v, a.Reads y u ∧ y.Reads b v ∧ u ≫ v = f ∧
      u ≫ p.mask = u ∧ p.mask ≫ v = v := by
  obtain ⟨_,_,hu,hv,rfl⟩ := h
  exact ⟨_,_,hu.comp p.forward,p.back.comp hv,
    by simp [reassoc_of% p.ret],
    by simp [mask,reassoc_of% p.ret],
    by simp [mask,reassoc_of% p.ret]⟩

include p in
lemma via (h : Via a x b f) : Via a y b f :=
  let ⟨_,_,hu,hv,w,_,_⟩ := p.via_mask h
  ⟨_,_,hu,hv,w⟩

end Support
end BSD.P4.Short

namespace BSD.P4.Factor.Job
open _root_.CategoryTheory CategoryTheory P2 Log Short Net ShelfSpot
open scoped NNReal
variable {α I : Type} {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞}
    {b : Budget α} {C : Catalog R M n}
    {j : Job R M n b I Φ} [Fintype I] [LinearOrder I]
    {L : ℝ≥0}


variable (j)

section
variable {K J K' : Type} {A : Walls α K} {B : Walls α J} {D : Walls α K'}
    (f : Fork A B D)
    {X : Seen R b.bump A} {Y : Seen R b.bump B}
    {u : Rig (saw R _ _) X} {v : Rig (saw R _ _) Y}
    (d : X ⟶ X) (d' : Y ⟶ Y)

omit [Fintype I] [LinearOrder I] in
lemma bright_still [Fintype I] [LinearOrder I]
    {K J K' : Type} {A : Walls α K} {B : Walls α J} {D : Walls α K'}
    (f : Fork A B D)
    {X : Seen R b.bump A} {Y : Seen R b.bump B}
    {u : Rig (saw R _ _) X} {v : Rig (saw R _ _) Y}
    (hu : u.Represented) (hv : v.Represented) (i : j.net.Pt) :
    ((Paint.pure (i.rigStill u)).times (f.here i) (Paint.pure (i.rigStill v))).Bright
      (Paint.pure (i.rigStill (u.times f v))) (.refl _) := by
  refine ⟨_,(Rig.lIso_tensor_pull f i.rr (.refl _) hu hv).symm, ?_⟩
  simp [Paint.pure,Paint.times]
  rfl

lemma poster_times (hu : u.Represented) (hv : v.Represented) :
    Like ((j.poster u d).times f (j.poster v d'))
      (j.poster (u.times f v) ((Seen.tensor f).map d d')) where
  bright i := j.bright_still f hu hv i
  hike e := (Seen.tensor (f.here e.tgt)).map_id _ _
  d _ := rfl
  bg _ _ h := (Seen.tensor (f.here (j.here h))).map_id _ _

end

variable {m : α × ℕ → ℕ} (hm : Many.Fits b.bump m)

omit [Fintype I] [LinearOrder I] in
lemma paperFits [Fintype I] [LinearOrder I] {L : ℝ≥0}
    {m : α × ℕ → ℕ} (hm : Many.Fits b.bump m) :
    Fits (Mural.flock (s:=j.ears L) hm) (j.poster (Many.rig R basement hm) (𝟙 _)) where
  bright _ _ := Paint.bright_refl _
  hike _ _ := rfl
  d _ := rfl
  bg _ _ _ := rfl

variable {j} (v : Vest j.bump)

variable (j) in
def roller : Seen R b.bump j.bump.Y ⥤ Seen R b.bump j.bump.Y :=
  (Seen.tensor (base j.bump.Y)).left (Many.obj R basement hm)

variable (j) in
instance : (roller j hm).Additive := by unfold roller; infer_instance

omit [Fintype I] [LinearOrder I] in
lemma roll_lift [Fintype I] [LinearOrder I]
    {m : α × ℕ → ℕ} (hm : Many.Fits b.bump m) (v : Vest j.bump)
    (f : v.U ⟶ v.U) (h : v.rig.Lift v.rig f) :
    let u := (Many.rig R basement hm).times (base j.bump.Y) v.rig
    u.Lift u ((roller j hm).map f) :=
  (Many.rig R basement hm).lIso_refl.hom.tensor _ h

def layered : Vest j.bump where
  U := (roller j hm).obj v.U
  rig := (Many.rig R basement hm).times (base j.bump.Y) v.rig
  d := (roller j hm).map v.d
  represented := (Many.represented R basement hm).tensor _ v.represented
  sq := by rw [← Functor.map_comp,v.sq,Functor.map_zero]
  lift := roll_lift hm v v.d v.lift
  contract h := by
    obtain ⟨f,hf,e⟩ := v.contract h
    refine ⟨_,roll_lift hm v f hf,?_⟩
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,e,(roller j hm).map_id]

lemma poster_layered :
    Like ((j.poster (Many.rig R basement hm) (𝟙 _)).times (base j.bump.Y) (portraitV v))
      (portraitV (layered hm v)) :=
  j.poster_times (base j.bump.Y) (𝟙 _) v.d (Many.represented R basement hm) v.represented



namespace Map

variable (M₀ : Map C j L)

abbrev cloth (ps : j.net.Ps Unit) :=
  j.carrier.fabric.base R j.bump.Y M₀.width ps

abbrev act (ps : j.net.Ps Unit) :=
  j.carrier.knock R j.bump.Y M₀.width ps

abbrev gallery (ps : j.net.Ps Unit) :=
  j.carrier.fabric.fixed R j.bump.Y M₀.width ps

/-- Vested unary spot. -/
structure Patch where
  ps : j.net.Ps Unit
  rig : Rig (saw R b.bump j.bump.Y) (M₀.cloth ps)
  represented : rig.Represented
  lift : rig.Lift rig (M₀.act ps)
  contract : j.bump.Contractible →
    ∃ k, rig.Lift rig k ∧ M₀.act ps ≫ k + k ≫ M₀.act ps = 𝟙 _
  mural : Mural (j.ears L) (M₀.gallery ps)
  frost : j.carrier.fabric.Frost (Paint.pure rig) mural

namespace Patch

variable {M₀} (p : M₀.Patch)

def core : Vest j.bump where
  U := M₀.cloth p.ps
  rig := p.rig
  d := M₀.act p.ps
  represented := p.represented
  sq := j.carrier.baton.square R _ (fun _ => j.sq) _ _
  lift := p.lift
  contract := p.contract

lemma fits : Fits p.mural (portraitV p.core) where
  bright i b := (p.frost i b).symm
  hike e h := j.carrier.spin_quiet R j.bump.Y e (by change ¬ (j.walk e).ring; simp [h.1]) _ _
  d h := j.carrier.spin_ring R j.bump.Y (j.hit h) rfl _ _
  bg a _ h := j.carrier.spin_quiet R j.bump.Y (j.tap a h) (by change ¬ false = true; decide) _ _

abbrev vest := layered M₀.E.fits p.core

abbrev inkV := p.mural.lamp M₀.E.fits

abbrev inkW := p.inkV.times j.trunk (j.inkO C L)

lemma fitsV : Fits p.inkV (portraitV p.vest) :=
  ((j.paperFits _).times (base j.bump.Y) p.fits).like (poster_layered _ p.core)

lemma fitsW : Fits p.inkW (portraitW C L p.vest) :=
  p.fitsV.times j.trunk (j.imprintO C L)

end Patch

abbrev outside := M₀.k.outside (j.markTime L)

abbrev line (p : M₀.Patch) :=
  M₀.k.canopy.lens M₀.E.fits j.home p.mural

abbrev path (d) := (j.inkP C L d).lens j.home

abbrev cross := j.home.hop j.active (ps:=[]) (.inc j.turn)

lemma valid :
    Via (path (C:=C) j.start) M₀.outside (path (C:=C) j.last) cross :=
  M₀.solved

theorem passage (p : M₀.Patch) (s : Short.Support M₀.outside (M₀.line p)) :
    Passage C L p.vest := by
  have t := through (j.imprintP C L j.start) p.fitsW (j.imprintP C L j.last)
    (s.via M₀.valid)
  unfold Passage
  exact t

abbrev certType :=
  Germ.Cert M₀.k.boot j.carrier.baton M₀.width 0 (j.markTime L) (j.markTime L)

def wire (z : M₀.certType) : M₀.Patch where
  ps := []
  rig := z.rig
  represented := z.represented
  lift := z.lift_onWire
  contract
    | ⟨k,h⟩ => z.contract (fun _ => k) (BoxMat.const k) (fun _ => h)
  mural := j.carrier.wireMural _ z _
  frost := j.carrier.frost_wire _ z _

def exactWire (z : M₀.certType) : Short.Support M₀.outside (M₀.line (M₀.wire z)) where
  enter := 𝟙 _
  exit := 𝟙 _
  forward := (M₀.k.canopy.wire (hm:=M₀.E.fits) (t:=j.home) z).inv
  back := (M₀.k.canopy.wire (hm:=M₀.E.fits) (t:=j.home) z).hom
  ret := Category.id_comp _

/-- Pad into the marker itself (for P5). -/
def marker : M₀.Patch where
  ps := [iarch () (j.markTime L)]
  rig := M₀.k.boot.rig _ _
  represented := M₀.k.boot.represented _ _
  lift := j.carrier.baton.lift _ _ _
  contract
    | ⟨k,h⟩ => j.carrier.baton.contract _ _ _ (fun _ => k) (BoxMat.const k) (fun _ => h)
  mural := j.carrier.pinMural M₀.k.boot _ _ _
  frost := j.carrier.frost_pin _ _ _ _

abbrev ticketType :=
  Germ.SeedTicket Φ M₀.k.boot j.carrier.baton M₀.width 0 (j.markTime L) (j.markTime L)

abbrev extend := M₀.k.cove.ext M₀.E.fits j.home

def padded (z : M₀.ticketType) : Short.Support M₀.outside (M₀.line M₀.marker) where
  enter := M₀.extend.map (j.carrier.read R j.bump.Y M₀.width (j.markTime L))
  exit := M₀.extend.map (j.carrier.recover _ z)
  forward := M₀.k.canopy.reads (j.carrier.pane_clear M₀.k.boot _ _ _).reads
  back := M₀.k.canopy.recover z
  ret := by
    rw [← M₀.extend.map_comp]
    exact (M₀.k.cove.fuzzy _ _ (j.carrier.recover_ret _ z)).trans (M₀.extend.map_id _)

end Map

variable (C)

theorem outfit (j : Job R M n b I Φ) (L : ℝ≥0) (h : j.Backing C) : Arms C j L := by
  obtain ⟨m⟩ := j.chart C L h
  obtain ⟨z⟩ := h (.inl rfl) m.k.boot m.range
  exact (m.passage m.marker (m.padded z)).arms

section

variable (j : Job R M n b I (.ordinary R))

omit [Fintype I] [LinearOrder I] in
lemma cert [Fintype I] [LinearOrder I] (j : Job R M n b I (.ordinary R))
    {B} (hk : B = j.bump.Y ∨ B = j.bump.Z)
    (p : Germ.Boot C b.bump B j.bump.unary) {h s m l}
    (r : Germ.Range (-j.g) j.g j.bump.c h s m l) :
    Nonempty (Germ.Cert p j.bump.baton (iheft () h) s m l) := by
  obtain ⟨U,k,l⟩ := j.bump.offers rfl
  have a : ∀ i, U (B i) := by
    rcases hk with rfl|rfl
    · exact fun i => (k i).1
    · exact fun i => (k i).2
  have d := l.deliver (j.bump.light rfl) a j.bump.hc r
  rw [Germ.delivered_eq] at d
  exact d j.carrier.fixed C p _ rfl

lemma backing : j.Backing C :=
  fun hk p _ _ _ _ r =>
    let ⟨z⟩ := j.cert C hk p r
    ⟨z.ticket⟩

theorem tailoring (L : ℝ≥0) : Arms C j L := by
  obtain ⟨m⟩ := j.chart C L (j.backing C)
  obtain ⟨z⟩ := j.cert C (.inl rfl) m.k.boot m.range
  exact (m.passage (m.wire z) (m.exactWire z)).arms

end

end BSD.P4.Factor.Job

end OAI.NumberTheory.BirchSwinnertonDyer
