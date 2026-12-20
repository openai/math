module

public import OAI.NumberTheory.BSD.C08.Mixed.API
public import OAI.NumberTheory.BSD.C08.Mixed.Numeric
public import OAI.NumberTheory.BSD.C12.Recipe.API
import OAI.NumberTheory.BSD.C08.Pose.Tensor
import OAI.NumberTheory.BSD.C08.Recover.Tensor
import OAI.NumberTheory.BSD.C08.Ext.SyncTensor
import OAI.NumberTheory.BSD.C12.Diag.Core
import OAI.NumberTheory.BSD.C08.Ext.Shadow
import OAI.NumberTheory.BSD.C03.Form.Maps
import OAI.NumberTheory.BSD.C08.Pose.Price
import OAI.NumberTheory.BSD.C03.Form.ShiftPrice
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore

noncomputable section

namespace OAI.NumberTheory.BSD.C08.Mixed

open ShaFiniteness Stage Obj MeasureTheory HeckeWeil.AR AC
open scoped Corr
open AC.Bundle (Pose)

variable {I : Type} {G : PhaseGroup} {D : Deck G} (s : D.Screen I)

namespace SlotEnv

variable {pr : Set Nat.Primes} {A : AC} [A.Tensor] {V : PlaceEnv A pr}
variable {R : Rot V G} (e : SlotEnv I R)

def lens : Lens G where
  μ := e.μ
  ρ := e.ρ
  K := closure (e.B.band.zone G)
  s := e.ρ * e.profile.mass
  D := e.bag.mass
  M := e.ρ * e.profile.comass
  hK := (e.B.band.isBounded_zone G).isCompact_closure
  integrable := by
    intro f hf
    exact (hf.continuousOn.integrableOn_compact e.profile.compact).integrable_of_ae_notMem_eq_zero
      (((LayerLaw.haar G).ae_project e.profile).mono fun _ hz h =>
        (h (subset_tsupport e.profile hz.ne')).elim)
  s_eq := by simp [μ]
  M_eq := congrArg _ (LayerLaw.comass_haar e.profile).symm

end SlotEnv

/-- Horizontal representation. `val` is actual; `base` the neutral
presentation on the same fiber. -/
structure Wire (H : s.B.Bundle) where
  val : I → D.A.Bundle
  base (i) : D.A.RawForm (val i).fiber
  neutral i : (base i).bundle.Neutral
  link : s.tr.Link val H

namespace Wire

variable {s} {H K H₁ K₁ : s.B.Bundle} (w : Wire s H)

abbrev N (i) := (w.base i).bundle

def Links (v : Wire s K) (g : H ⟶ᵦ K) : Prop :=
  ∃ F : ∀ i, (w.N i).fiber.Corr (v.N i).fiber,
    (∀ i, (w.N i ×ᵦ v.N i).Clear (F i).cut) ∧
    w.link.RecGraph v.link F g

def relink (a : H ≅ᵦ H₁) : Wire s H₁ :=
  { w with link := w.link.relink a }

theorem Links.relink {w : Wire s H} {v : Wire s K} {f : H ⟶ᵦ K} {g : H₁ ⟶ᵦ K₁}
    (hf : w.Links v f) (a : H ≅ᵦ H₁) (b : K ≅ᵦ K₁) (h : b.hom ∘ᵦ f = g ∘ᵦ a.hom) :
    (w.relink a).Links (v.relink b) g := by
  obtain ⟨F, hc, hr⟩ := hf
  exact ⟨F, hc, hr.relink a b h⟩

theorem syncBase : D.SyncBase s.rate .ver w.N where
  neutral := w.neutral
  bound _ := s.rate.of_tendsto w.link.tendsto_rank

theorem sync : D.SyncPose s.rate .ver (fun i _ => Pose.full (w.N i)) :=
  w.syncBase.full

section
variable {X : s.B.G.Obj}

theorem clear (r : s.Rep .hor X) (i) : (r.pose i 1).IsClear :=
  ⟨r.sync.lo.clear rfl i 1, r.sync.hi.clear rfl i 1⟩

def ofRep (r : s.Rep .hor X) : Wire s (r.bundle 1) where
  val i := r.val i 1
  base i := r.base i 1
  neutral i := (clear r i).neutral
  link := r.link 1

theorem links_ofRep {Y : s.B.G.Obj} {r : s.Rep .hor X} {t : s.Rep .hor Y}
    {g : r.bundle 1 ⟶ᵦ t.bundle 1} (h : r.Good t g.fiber) :
    (ofRep r).Links (ofRep t) g := by
  obtain ⟨c, hc⟩ := h.witness
  exact ⟨fun i => c i 1, fun i =>
    ((clear (r.prod t) i).pre (c i 1)).mp (hc.sync.sync.clear rfl i 1), hc.recovers 1⟩

end

variable {b : I → ℝ}

def ofMark (H : s.B.Bundle) (x : (s.decor .hor b).Mark H.fiber) (h : x.form = H.form) :
    Wire s H :=
  (ofRep x.rep).relink ((x.rep.bundle 1).transportFormIso _ (.refl _)
    ((Form.transport_refl _).trans h))

theorem links_ofMark
    {x : (s.decor .hor b).Mark H.fiber} {y : (s.decor .hor b).Mark K.fiber}
    (hx : x.form = H.form) (hy : y.form = K.form)
    (g : H ⟶ᵦ K) (hg : x.Allows y g.fiber) :
    (ofMark H x hx).Links (ofMark K y hy) g :=
  (links_ofRep (g := (hg.rep_good.integral_bundle 1).lift) hg.rep_good).relink _ _
    (Bundle.Hom.ext_fiber rfl)

end Wire

variable {pr : Set Nat.Primes} {V : PlaceEnv D.A pr} {R : Rot V G} (e : SlotEnv I R)

/-- Vertical tensor horizontal. Use the full pose on the neutral
horizontal presentation. Lifts use associativity on the ambient. -/
structure Weave where
  X : ZSeq I G → s.B.Bundle
  X' : s.B.Bundle
  H : s.B.Bundle
  t : Tile s e X X'
  w : Wire s H

namespace Weave
variable {s e}

abbrev mk' {X X' H} (t : Tile s e X X') (w : Wire s H) : Weave s e := ⟨_, _, _, t, w⟩

variable (a : Weave s e)

abbrev ref (z) := a.X z ⊗ᵦ a.H
abbrev slot := a.X' ⊗ᵦ a.H

abbrev val (i) (z) := a.t.val i z ⊗ᵦ a.w.val i
abbrev val' (i) := a.t.B' i ⊗ᵦ a.w.val i

abbrev link (z : ZSeq I G) : s.tr.Link (fun i => a.val i (z i)) (a.ref z) :=
  (a.t.link z).tens a.w.link

abbrev link' : s.tr.Link a.val' a.slot :=
  a.t.link'.tens a.w.link

abbrev pose (i) (z) := (a.t.pose i z).tens (Pose.full (a.w.N i))
abbrev pose' (i) := (a.t.pose' i).tens (Pose.full (a.w.N i))

abbrev ℓ (i) := (AC.Bundle.Iso.refl (e.bagAt i ⊗ᵦ a.t.C i)).tensExtend (a.w.N i)

/-- Compatible pointwise cuts: sync/lift using the neutral pose;
regularity using the actual bundles. -/
structure Cuts where
  U (i) (z) : (a.val i z).Cut
  U' (i) : (a.val' i).Cut
  sync : D.SyncPre s.rate .ver a.pose U
  lift (i) : e.x.LiftCut e.B e.K (e.wc i) (a.ℓ i) (a.pose i 1) (a.pose' i) (U i 1) (U' i)
  good (i) (z) : (a.val i z).Good (U i z)
  good' (i) : (a.val' i).Good (U' i)

/-- Cut witnesses. -/
def Hits (k : ∀ z, (a.ref z).Cut) (k' : a.slot.Cut) : Prop :=
  ∃ c : a.Cuts,
    (∀ z, (a.link z).Recover (fun i => c.U i (z i)) (k z)) ∧ a.link'.Recover c.U' k'

/-- Arrow witnesses. -/
def Links (b : Weave s e) (f : ∀ z, a.ref z ⟶ᵦ b.ref z) (f' : a.slot ⟶ᵦ b.slot) : Prop :=
  ∃ (F : ∀ i z, (a.val i z).fiber.Corr (b.val i z).fiber)
    (F' : ∀ i, (a.val' i).fiber.Corr (b.val' i).fiber),
    D.SyncCorr s.rate .ver a.pose b.pose F ∧
    (∀ i, e.x.LiftCorr e.B e.K (e.wc i)
      (a.ℓ i) (a.pose i 1) (a.pose' i) (b.ℓ i) (b.pose i 1) (b.pose' i) (F i 1) (F' i)) ∧
    (∀ z, (a.link z).RecGraph (b.link z) (fun i => F i (z i)) (f z)) ∧
    a.link'.RecGraph b.link' F' f'

theorem sync : D.SyncPose s.rate .ver a.pose :=
  a.t.sync.tens a.w.sync

variable [R.Rich] [InduceAPI] [CoreAPI]

theorem lift (i) :
    e.x.LiftPos e.B e.K (e.wc i) (a.ℓ i) (a.pose i 1) (a.pose' i) :=
  (a.t.lift i).tens (a.w.neutral i)

theorem links_zero (b : Weave s e) : a.Links b (fun _ => 0) 0 :=
  ⟨fun _ _ => 0, fun _ => 0, a.sync.corr_zero b.sync, fun i => (a.lift i).corr_zero (b.lift i),
    fun _ => (a.link _).recGraph_zero (b.link _), a.link'.recGraph_zero b.link'⟩

section

variable {a} {b c : Weave s e} {f : ∀ z, a.ref z ⟶ᵦ b.ref z} {f' : a.slot ⟶ᵦ b.slot}

theorem Links.ker (h : a.Links b f f') (hs : ∀ z, (f z).IsStrict) (hs' : f'.IsStrict) :
    a.Hits (fun z => (f z).fiber.ker) f'.fiber.ker := by
  obtain ⟨F, F', hy, hl, hr, hr'⟩ := h
  have r (z) := (hr z).ker (hs z)
  have r' := hr'.ker hs'
  exact ⟨⟨fun i z => (F i z).ker, fun i => (F' i).ker, hy.ker a.sync b.sync,
    fun i => (hl i).ker (a.lift i) (b.lift i), fun i z => (r (.const z)).all i, r'.all⟩, r, r'⟩

theorem Links.add {g : ∀ z, a.ref z ⟶ᵦ b.ref z} {g' : a.slot ⟶ᵦ b.slot}
    (hf : a.Links b f f') (hg : a.Links b g g') :
    a.Links b (fun z => f z + g z) (f' + g') := by
  obtain ⟨F, F', hs, hl, hr, hr'⟩ := hf
  obtain ⟨G, G', gs, gl, gr, gr'⟩ := hg
  exact ⟨fun i z => F i z + G i z, fun i => F' i + G' i,
    hs.add gs a.sync b.sync,
    fun i => (hl i).add (gl i) (a.lift i) (b.lift i),
    fun z => (hr z).add (gr z), hr'.add gr'⟩

theorem Links.trans {g : ∀ z, b.ref z ⟶ᵦ c.ref z} {g' : b.slot ⟶ᵦ c.slot}
    (hf : a.Links b f f') (hg : b.Links c g g') :
    a.Links c (fun z => g z ∘ᵦ f z) (g' ∘ᵦ f') := by
  obtain ⟨F, F', hs, hl, hr, hr'⟩ := hf
  obtain ⟨G, G', gs, gl, gr, gr'⟩ := hg
  exact ⟨fun i z => F i z ;;ₒ G i z, fun i => F' i ;;ₒ G' i,
    hs.trans gs a.sync b.sync c.sync,
    fun i => (hl i).trans (gl i) (a.lift i) (b.lift i) (c.lift i),
    fun z => (hr z).trans (gr z), hr'.trans gr'⟩

theorem Links.sum {ι} (S : Finset ι) (f : ι → ∀ z, a.ref z ⟶ᵦ b.ref z)
    (f' : ι → a.slot ⟶ᵦ b.slot)
    (h : ∀ i ∈ S, a.Links b (f i) (f' i)) :
    a.Links b (fun z => ∑ i ∈ S, f i z) (∑ i ∈ S, f' i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact a.links_zero b
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

variable {X Y : ZSeq I G → s.B.Bundle} {X' Y' H K : s.B.Bundle}
variable {t : Tile s e X X'} {u : Tile s e Y Y'}
variable {f : ∀ z, X z ⟶ᵦ Y z} {f' : X' ⟶ᵦ Y'} {g : H ⟶ᵦ K}

theorem links_tensRight (hf : t.Links u f f') (w : Wire s H) :
    (mk' t w).Links (mk' u w) (fun z => f z ⊗ₕᵦ H.id) (f' ⊗ₕᵦ H.id) := by
  obtain ⟨F, F', hs, hl, hr, hr'⟩ := hf
  exact ⟨fun i z => (F i z).tensRight _, fun i => (F' i).tensRight _,
    hs.tensRight t.sync u.sync w.sync,
    fun i => (hl i).tensRight (t.lift i) (u.lift i) (w.neutral i),
    fun z => (hr z).tensRight w.link, hr'.tensRight w.link⟩

variable {w : Wire s H} {v : Wire s K}

theorem links_tensLeft (t : Tile s e X X') (hg : w.Links v g) :
    (mk' t w).Links (mk' t v) (fun z => (X z).id ⊗ₕᵦ g) (X'.id ⊗ₕᵦ g) := by
  obtain ⟨F, hc, hr⟩ := hg
  have hs := Deck.SyncCorr.full_of_clear w.syncBase v.syncBase hc
  exact ⟨fun i _ => (F i).tensLeft _, fun i => (F i).tensLeft _,
    hs.tensLeft w.sync v.sync t.sync,
    fun i => (t.lift i).tensLeft (hc i) (w.neutral i) (v.neutral i),
    fun z => hr.tensLeft (t.link z), hr.tensLeft t.link'⟩

theorem links_tens (hf : t.Links u f f') (hg : w.Links v g) :
    (mk' t w).Links (mk' u v) (fun z => f z ⊗ₕᵦ g) (f' ⊗ₕᵦ g) := by
  simpa only [Bundle.Hom.tens_comp_tens, Bundle.Hom.comp_id, Bundle.Hom.id_comp]
    using (links_tensRight hf w).trans (links_tensLeft u hg)

end Weave
end OAI.NumberTheory.BSD.C08.Mixed

namespace OAI.NumberTheory.BSD.C08.Mixed
open ShaFiniteness Stage Obj MeasureTheory HeckeWeil.AR AC

section

variable {G : PhaseGroup} {D : Deck G}

theorem loLen {C X : D.A.Bundle} (p : C.Pose X) (Y : D.A.Bundle) :
    len (p.tens (.full Y)).lo = len p.lo * Y.rank := by
  rw [p.tens_lo, Bundle.Pose.full_lo, Cut.cross_bot, Cut.len_tens]
  rfl

theorem prePrice {C X : D.A.Bundle} (p : C.Pose X) (Y : D.A.Bundle)
    {U : (X ⊗ᵦ Y).Cut} (h : (X ⊗ᵦ Y).Good U) :
    (C ⊗ᵦ Y).price ((p.tens (.full Y)).pre U) =
      C.price p.lo * Y.rank + len p.lo * Y.mass + (X ⊗ᵦ Y).price U := by
  rw [Bundle.Pose.price_pre _ h, p.tens_lo, Bundle.Pose.full_lo, Cut.cross_bot,
    C.price_tens_top Y p.good_lo]

theorem untwist (X Y : D.A.Bundle) (t : ℝ) {U : (X ⊗ᵦ Y).Cut}
    (h : (D.v.tw t X ⊗ᵦ Y).Good U) :
    (X ⊗ᵦ Y).Good U ∧ (X ⊗ᵦ Y).price U = (D.v.tw t X ⊗ᵦ Y).price U - len U * t := by
  have e := BarePlace.IsMonoidal.form_tw_tens (v := D.v.toBarePlace) t X Y
  rw [← Bundle.form_good, ← e, Bundle.form_good, BarePlace.good_tw] at h
  refine ⟨h, ?_⟩
  rw [← Bundle.form_price (D.v.tw t X ⊗ᵦ Y), ← e, Bundle.form_price,
    BarePlace.price_tw _ _ _ h, D.v_n, one_mul, mul_comm, add_sub_cancel_right]

end

variable {I : Type} {G : PhaseGroup} {pr : Set Nat.Primes}
variable {D : Deck G} {V : PlaceEnv D.A pr} {R : Rot V G}
variable {s : D.Screen I} {e : SlotEnv I R}

namespace Weave
variable {a : Weave s e} (c : a.Cuts) (i : I)

/-! Retied ambients; preimages defeq before/after retie. -/

abbrev C (a : Weave s e) (i) :=
  a.t.C i ⊗ᵦ a.w.val i

abbrev C' (a : Weave s e) (i) :=
  (e.bagAt i ⊗ᵦ a.t.C i) ⊗ᵦ a.w.val i

namespace Cuts
abbrev pre (z : Z G) : (C a i).Cut := (a.pose i z).pre (c.U i z)
abbrev pre' : (C' a i).Cut := (a.pose' i).pre (c.U' i)

theorem good_pre (z : Z G) : (C a i).Good (c.pre i z) :=
  (((a.t.pose i z).tens (.full (a.w.val i))).good_pre (c.U i z)).mpr
    (untwist _ _ _ (c.good i z)).1

theorem good_pre' : (C' a i).Good (c.pre' i) :=
  (((a.t.pose' i).tens (.full (a.w.val i))).good_pre (c.U' i)).mpr (c.good' i)

/-- Grading estimate on preimages. -/
theorem bound_pre [InduceAPI] [R.Rich] (hs : D.Split R)
    (φ : Z G → ℝ) (hc : Continuous φ)
    (hb : ∀ z ∈ e.lens.K, (C a i).price (c.pre i z) ≤ φ z) :
    (C' a i).price (c.pre' i) ≤ len (c.pre i 1) * (e.bagAt i).mass + e.lens.sum φ := by
  let d : (a.t.C i ⊗ᵦ a.w.N i).Retie := ⟨(C a i).obj, (C a i).link, (C a i).free⟩
  let l : (e.bagAt i ⊗ᵦ C a i) ≅ᵦ C' a i :=
    (Bundle.Iso.refl (e.bagAt i ⊗ᵦ a.t.C i)).tensExtend (a.w.val i)
  have hl := (c.lift i).liftBase
  rw [← WithBot.coe_le_coe, ← (c.good_pre' i).deg_eq]
  rw [show c.pre' i = l.fiber.hom.map _ from hl.eq.symm, l.deg_map]
  refine hl.law.retie hl.code d φ hc.continuousOn ?_ _
  intro z hz
  have eq := c.sync.sync.tr_base i z
  rw [show Facet.ver.label z = z by rfl] at eq
  rw [hs.tr, eq]
  change (C a i).deg (c.pre i z) ≤ _
  rw [(c.good_pre i z).deg_eq]
  exact_mod_cast hb z hz

variable [InduceAPI] [R.Rich]

theorem bound (hs : D.Split R) :
    e.lens.Bound (len (c.U i 1))
      (fun z => (a.val i z).price (c.U i z)) ((a.val' i).price (c.U' i)) := by
  have law := (c.lift i).liftBase.law
  have hr : (e.bagAt i).rank = e.lens.s := law.bag_rank _
  have hm : (e.bagAt i).mass = e.lens.D + e.c i * e.lens.M := by
    have h := law.bag_mass e.w (e.wc i)
    rw [show e.wc i - e.w = e.c i by simp [SlotEnv.wc]] at h
    exact h
  refine e.lens.untwist (e.c i)
    ((a.t.C i).price (a.t.pose i 1).lo * (a.w.val i).rank)
    (len (a.t.pose i 1).lo * (a.w.val i).mass)
    (len (a.t.pose i 1).lo * (a.w.val i).rank)
    (pre := fun z => (C a i).price (c.pre i z))
    (pre' := (C' a i).price (c.pre' i)) ?_ ?_ ?_
  · intro φ hc hb
    have h := c.bound_pre i hs φ hc hb
    rw [show len (c.pre i 1) = _ from
      ((a.t.pose i 1).tens (.full (a.w.val i))).len_pre _, loLen, hm] at h
    exact h
  · intro z
    obtain ⟨hg, h⟩ := untwist (a.t.B i z) (a.w.val i) _ (c.good i z)
    refine (prePrice (a.t.pose i z) _ hg).trans ?_
    rw [h, c.sync.len_eq a.sync i z, a.t.sync.lo.len_eq i z, a.t.sync.lo.price_eq i z,
      show Facet.ver.label z = z by rfl]
    ring
  · refine (prePrice (a.t.pose' i) _ (c.good' i)).trans ?_
    rw [(a.t.lift i).lo.len, (a.t.lift i).lo.price, hr, hm,
      show e.x.x.rho * (e.K.profile e.B).comass = e.lens.M by rfl]
    ring

end Cuts

variable [InduceAPI] [R.Rich]

theorem Hits.bound (hs : D.Split R)
    {k : ∀ z, (a.ref z).Cut} {k' : a.slot.Cut}
    (h : a.Hits k k') {T : Z G → ℝ}
    (hc : Continuous T) (he : ∀ z, (a.ref z).price (k z) = T (z.lim s.u)) :
    a.slot.price k' ≤ len (k 1) * e.lens.D + e.lens.sum T := by
  obtain ⟨b, h, h'⟩ := h
  exact e.lens.limit (fun i => b.bound i hs) hc
    (s.tr.limit.tendsto_len_one (h 1).rel) (fun z => by rw [← he]; exact (h z).tendsto)
    h'.tendsto

end Weave
end OAI.NumberTheory.BSD.C08.Mixed

namespace OAI.NumberTheory.BSD.C08.Mixed

open ShaFiniteness Stage Obj HeckeWeil.AR
open RankCircuits.EC (Geo)
open C12 AG MeasureTheory

variable {E : Geo} {x y : Axis}

@[expose] public section

def coeff : Bool → ℝ
| true => 2
| false => -2

def row (x y : Axis) : Bool → MarkRow
| true => x.row + y.row
| false => x.row - y.row

variable {A : AC} [A.Tensor]

abbrev kernelLine (b : Bool)
    (F : BLex (widthChart E {x}) A) (H : BLex (widthChart E {y}) A) :=
  (F.box ({x} ∪ {y}) H).eval (-(2 • FMat.outer (row x y b)))

abbrev polar (F : BLex (widthChart E {x}) A) (H : BLex (widthChart E {y}) A) :=
  (F.box ({x} ∪ {y}) H).pair x.row y.row

/-- Formula for rank and mass of mixed width, to be supplied by score API. -/
structure Prices (F : BLex (widthChart E {x}) A) (H : BLex (widthChart E {y}) A) : Prop where
  rank (b) : (kernelLine b F H).rank = F.base.rank
  mass (b) :
    (kernelLine b F H).mass =
      Lens.price (coeff b) 1 0 (H.pair y.row y.row) F.base.rank F.base.mass
        (F.pair x.row x.row) (polar F H)
  rank_zero : F.base.rank = (F.eval 0).rank
  mass_zero : F.base.mass = (F.eval 0).mass

end

variable {I : Type} {G : PhaseGroup} {pr : Set Nat.Primes}
variable {D : Deck G} {V : PlaceEnv D.A pr} {R : Rot V G}
variable {s : D.Screen I} {e : SlotEnv I R}
variable [R.Rich]
variable [InduceAPI] [CoreAPI]

theorem by_cert {a b : Weave s e} (hs : D.Split R)
    {f : ∀ z, a.ref z ⟶ᵦ b.ref z} {g : a.slot ⟶ᵦ b.slot}
    (h : a.Links b f g)
    {X : ZSeq I G → s.B.Bundle} {X' : s.B.Bundle}
    (hf : ∀ z, Recipe.Cert (X z) (f z)) (hg : Recipe.Cert X' g)
    {T : Z G → ℝ} (hc : Continuous T)
    (he : ∀ z, (X z).mass = T (z.lim s.u)) :
    X'.mass ≤ (X 1).rank * e.lens.D + e.lens.sum T := by
  rw [← hg.price, ← (hf 1).length]
  exact (h.ker (fun z => (hf z).strict) hg.strict).bound hs hc
    (fun z => (hf z).price.trans (he z))

namespace Test
variable {F : ZSeq I G → BLex (widthChart E {x}) s.B}
variable {J : BLex (widthChart E {x}) s.B} {H : s.Full (widthChart E {y}) .hor}
variable {p : Z G → ℝ} (t : Test s e E x y F J H p)
include t

omit [CoreAPI] in
theorem rank_bag : e.bag.rank = e.lens.s := by
  obtain ⟨i⟩ : Nonempty I := Filter.nonempty_of_neBot s.u
  exact ((e.x.good.induce e.x.full).bag (t.src.lift i).bagGood).bag_rank _

variable [s.Orbits .hor] [RecipeAPI]

theorem kernel_bound (b : Bool)
    {T : Z G → ℝ} (hc : Continuous T)
    (he : ∀ z, (kernelLine b (F z) (H.eval 1)).mass = T (z.lim s.u)) :
    (kernelLine b J (H.eval 1)).mass ≤
      (kernelLine b (F 1) (H.eval 1)).rank * e.lens.D + e.lens.sum T := by
  obtain ⟨B, C, d, d', n, k, g, hB, hC, hk, hg, hcert⟩ :=
    RecipeAPI.mixed s.k (s.decor .hor H.b) x y t.ne t.color t.x_div t.y_div
      (row x y b) (by cases b <;> simp [row])
      (H.eval 1) t.horizontal.exact t.horizontal.linear (H.lift.obj _) (H.lift.obj _)
      (H.eval_obj_form 1 _).symm (H.eval_obj_form 1 _).symm
      (fun _ _ => H.lift.map_allows _ _ _)
  refine by_cert
    (a := .mk' t.src (Wire.ofMark B d hB)) (b := .mk' t.dst (Wire.ofMark C d' hC))
    t.split ?_ (fun z => hcert _ (t.line z).exact (t.line z).linear)
    (hcert _ t.exact t.linear) hc he
  exact Weave.Links.sum _ _ _ fun i _ => Weave.links_tens (t.links _ (hk i))
    (Wire.links_ofMark hB hC (g i) (hg i))

variable (hF : ∀ z, Prices (F z) (H.eval 1)) (hJ : Prices J (H.eval 1))

include hF hJ

theorem one_sign (b : Bool) :
    coeff b * e.lens.sum p ≤ coeff b * (e.lens.s * polar J (H.eval 1)) := by
  have hp := t.continuous
  have h := t.kernel_bound b
    (T := fun z => Lens.price (coeff b) 1 0 ((H.eval 1).pair y.row y.row)
      1 0 z.freq (p z))
    (by unfold Lens.price; fun_prop)
    (fun z => by rw [(hF z).mass, (t.line z).rank, (t.line z).mass,
      t.self_ref, polar, t.mixed_ref])
  rw [(hF _).rank, (t.line _).rank, hJ.mass, hJ.rank_zero, hJ.mass_zero,
    t.rank, t.mass, t.rank_bag] at h
  exact e.lens.compare hp zero_lt_one (t.rank_bag ▸ t.self_slot) h

/-- Comparison conclusion from prices. -/
public theorem mixed :
    e.bag.rank * polar J (H.eval 1) = e.ρ * ∫ z, p z ∂e.μ := by
  rw [t.rank_bag]
  exact le_antisymm
    ((mul_le_mul_iff_right₀ zero_lt_two).mp (by
      change _ ≤ 2 * e.lens.sum p
      simpa only [coeff, neg_mul, neg_le_neg_iff] using t.one_sign hF hJ false))
    ((mul_le_mul_iff_right₀ zero_lt_two).mp (t.one_sign hF hJ true))

end Test
end OAI.NumberTheory.BSD.C08.Mixed
