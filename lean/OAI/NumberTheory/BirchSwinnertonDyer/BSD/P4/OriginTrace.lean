module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TCell.OriginAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RelaxedStrict

/-!
# Representatives compatible over all windows

Start with the integral representative at the origin of each cell,
identified with the raw projective (then dressed at will). Push along any
glass and step into a singleton cover. The step is unique, so these
representatives are compatible under further steps. Finally, at a point of
an arbitrary window, use the step into the singleton window there (spot).
Keeping the representative at spot as witness also gives the support
conditions on all the identifications.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log Skip
variable {C : Context} {g : Glass C.R} {W V : WX C}

/-! ## Integral representative at the origin -/

namespace TCell.Good
variable {a : TCell} {s : Set ℝ} (h : a.Good C s)

abbrev home : (WX.basis h.block).Box := Origin.box a h.block

lemma home_addr : h.home.addr () = a :=
  Origin.addr a h.block h.fits

lemma home_sound : h.home.Sound :=
  h.sound (WX.covers_basis h.block) h.home_addr


structure Witness where
  v : (WX.basis h.block).vp
  eq : v.raw () = a.raw C s
  rep : RepBy h.home.sec v

noncomputable opaque witness : Witness h := Classical.choice (by
  have hr := h.ready
  rw [ready_eq] at hr
  have p : Origin.Can a C s (a.raw C s) := by
    rw [raw_eq]; exact (Origin.projective a C s).property
  obtain ⟨v,e,⟨r⟩⟩ := p.realises hr h.fits h.block
  exact ⟨v,e,⟨r⟩⟩)

end TCell.Good
namespace Dress.Valid

variable {X : Dress C} (h : X.Valid)

private lemma eqToSupport {R : Type} [Ring R] {S : Subring R} {x y : Raw R}
    (hy : y.over S) (e : x = y) :
    (eqToHom e).over S ∧ (eqToHom e.symm).over S := by
  subst x; exact ⟨hy.id,hy.id⟩

/-- Basis change from the witness to the dressed raw. -/
abbrev u : h.good.witness.v.raw () ≅ X.raw :=
  eqToIso h.good.witness.eq ≪≫ X.basis.iso h.basis.toValid


private abbrev subring :=
  (Glaze.integral C.R).live ((WX.basis h.block).support ())

lemma u_over : h.u.hom.over (subring h) ∧ h.u.inv.over (subring h) := by
  unfold subring
  rw [WX.support_basis]
  have k := eqToSupport h.good.over h.good.witness.eq
  exact ⟨k.1.comp h.basis.hom,h.basis.inv.comp k.2⟩

abbrev homeVP :=
  h.good.witness.v.rename (fun _ => X.raw) (fun _ => h.u) (fun _ => h.u_over)

abbrev homeIso : h.good.witness.v ≅ h.homeVP :=
  h.good.witness.v.renameIso _ _ _

def homeRep : RepBy h.good.home.sec h.homeVP :=
  h.good.witness.rep.post h.homeIso


/-- Identification with dressed raw, after the glass. -/
def probe (g : Glass C.R) : Skip h.good.home.sec ((reps _).obj (X.rawG g)) :=
  h.homeRep.skip ≫ₛ repSkip (VP.eval () ⋙ g.push) (𝟙 _)

lemma probe_more (k : g.Over) :
    h.probe (g.trans k) = h.probe g ≫ₛ repSkip k.push (𝟙 _) := by
  unfold probe
  rw [Skip.assoc, repSkip_seq_id]
  rfl

lemma probe_formula :
    h.probe g =
    h.good.witness.rep.skip ≫ₛ repSkip (VP.eval () ⋙ g.push) (g.push.map h.u.hom) := by
  rw [probe, homeRep, RepBy.skip_post, Skip.assoc, repSkip_left, Category.comp_id]
  rfl

lemma probe_basis :
    h.probe g =
    h.good.valid.probe g ≫ₛ here ((reps _).map (g.push.map X.basis.hom)) := by
  rw [probe_formula, probe_formula, Skip.assoc, repSkip_right]
  congr 1
  exact (repSkip_inj _).mpr ((congrArg g.push.map
    (congrArg (· ≫ X.basis.hom) (Category.comp_id (eqToHom h.good.witness.eq)).symm)).trans
      (g.push.map_comp ..))

end Dress.Valid

/-! ## Representative in a singleton window -/

namespace WX.Box.SeesG

variable {x : W.Box} {y : V.Box} {i : W.α} {j : V.α} {X : Dress C}
variable (h : x.SeesG g i X) (one : Subsingleton W.α)

include h one in
lemma covers : W.Covers X.support i := ⟨one,h.subset⟩

abbrev fromStep := (h.covers one).basis.step

lemma fromMatch : (h.fromStep one).MatchBox h.valid.good.home x :=
  (h.fromStep one).matchBox_of_addr i one
    (h.valid.good.home_addr.trans h.addr.symm)

/-- The way from the integral origin to the current point. -/
def bridge : Skip h.valid.good.home.sec (x.secG g) :=
  h.valid.good.home.skip (.clear _) g ≫ₛ
    (h.fromStep one).skip (h.valid.good.home_sound.blank.push g) h.blank (h.fromMatch one)

lemma tight_bridge : (h.bridge one).Tight :=
  (tight_skip ..).seq (Step.tight_skip ..)

abbrev fromFunctor := g.pushVP _ ⋙ (h.fromStep one).pullG g

lemma bridge_base : (h.bridge one).base = Obj.change (h.fromFunctor one) :=
  (Obj.change_comp ..).symm

lemma bridge_step (one' : Subsingleton V.α) (s : W.Step V) (hy : y.SeesG g j X)
    (e : s.MatchBox x y) :
    h.bridge one ≫ₛ s.skip h.blank hy.blank e = hy.bridge one' := by
  unfold bridge
  erw [Skip.assoc, Step.skip_trans]
  exact congrArg (_ ≫ₛ ·) (Step.skip_congr _
    (((hy.covers one').basis).step_eq _ rfl).symm)


lemma bridge_more (k : g.Over) :
    h.bridge one ≫ₛ x.skip g k = (h.more k).bridge one := by
  erw [bridge, Skip.assoc, Step.skip_more, ← Skip.assoc, skip_trans]
  rfl


abbrev seedVP := (h.fromFunctor one).obj h.valid.homeVP

def fromIso := (h.bridge one).overIso (h.bridge_base one) (h.tight_bridge one)

lemma fromIso_skip :
    Skip.mk _ (h.fromIso one).hom = h.bridge one :=
  (h.bridge one).mk_over (h.bridge_base one)

/-- The representative inherited from the origin. -/
def seed : RepBy (x.secG g) (h.seedVP one) :=
  (h.valid.homeRep.change (h.fromFunctor one)).pre (h.fromIso one).symm

lemma bridge_seed :
    h.bridge one ≫ₛ (h.seed one).skip =
    h.valid.homeRep.skip ≫ₛ repSkip (h.fromFunctor one) (𝟙 _) := by
  rw [← fromIso_skip]
  exact h.valid.homeRep.push_skip _ _

/-- Identification at a singleton point. -/
def gleam : Skip (x.secG g) ((reps _).obj (X.rawG g)) :=
  (h.seed one).skip ≫ₛ repSkip (VP.eval i) (𝟙 _)

lemma gleam_base : (h.gleam one).base = W.test g i :=
  Functor.id_comp _

lemma bridge_gleam :
    h.bridge one ≫ₛ h.gleam one = h.valid.probe g := by
  rw [gleam,reassoc (h.bridge_seed one), repSkip_seq_id]
  rfl


lemma gleam_more (k : g.Over) :
    x.skip g k ≫ₛ (h.more k).gleam one =
      h.gleam one ≫ₛ repSkip k.push (𝟙 _) := by
  apply (h.tight_bridge one).cancel
  · rw [seq_base,seq_base,gleam_base,gleam_base,repSkip_base]
    exact W.more_test g k i
  erw [reassoc' (h.bridge_more one k),reassoc' (h.bridge_gleam one),bridge_gleam]
  exact h.valid.probe_more k

lemma gleam_basis :
    h.gleam one =
      h.defaultBasis.gleam one ≫ₛ here ((reps _).map (g.push.map X.basis.hom)) := by
  apply (h.tight_bridge one).cancel
  · rw [seq_base,gleam_base,gleam_base]
    exact (Functor.comp_id _).symm
  rw [bridge_gleam, Dress.Valid.probe_basis]
  exact (reassoc' (h.defaultBasis.bridge_gleam one) _).symm


lemma gleam_step (one' : Subsingleton V.α) (s : W.Step V) (hy : y.SeesG g j X)
    (e : s.MatchBox x y) :
    s.skip h.blank hy.blank e ≫ₛ hy.gleam one' = h.gleam one := by
  apply (h.tight_bridge one).cancel
  · rw [seq_base,gleam_base,gleam_base]
    exact (s.obsG_test g j).trans (congrArg _ (one.elim _ _))
  rw [reassoc' (h.bridge_step one one' s hy e),bridge_gleam,bridge_gleam]


/-! ## At points of arbitrary windows -/

include h in
lemma spot :
    ((W.spotStep i).box x).SeesG g () X := by
  have c := (W.covers_spot i).mono h.subset
  exact (h.valid.sees X c ((((W.spotStep i).match_box x).addr ()).symm.trans h.addr)).push g

abbrev intoSpot :=
  (W.spotStep i).secIso h.blank h.spot.blank ((W.spotStep i).match_box x)

/-- Witness backing up the representation over the singleton window at this point. -/
def back := (h.spot.seed (W.covers_spot i).one).pre h.intoSpot

/-- The identification at this point. -/
def beam : Skip (x.secG g) ((reps _).obj (X.rawG g)) :=
  (W.spotStep i).skip h.blank h.spot.blank ((W.spotStep i).match_box x) ≫ₛ
    h.spot.gleam (W.covers_spot i).one

lemma beam_base : h.beam.base = W.test g i := by
  rw [beam,seq_base,gleam_base]
  exact (W.spotStep i).obsG_test g ()

lemma beam_back :
    h.beam = h.back.ray ((W.spotStep i).pullG g) ≫ₛ repSkip (VP.eval ()) (𝟙 _) := by
  rw [beam,gleam,← Skip.assoc]
  rfl

lemma tight_beam : h.beam.Tight := by
  rw [beam_back]
  exact (h.back.ray_tight ..).seq (repSkip_tight _ (𝟙 _))

lemma beam_more (k : g.Over) :
    x.skip g k ≫ₛ (h.more k).beam = h.beam ≫ₛ repSkip k.push (𝟙 _) := by
  unfold beam
  erw [Skip.assoc,← h.spot.gleam_more]
  exact reassoc ((W.spotStep i).skip_more k _ _ _).symm _


lemma beam_basis :
    h.beam =
      h.defaultBasis.beam ≫ₛ here ((reps _).map (g.push.map X.basis.hom)) := by
  rw [beam,gleam_basis,← Skip.assoc]
  rfl

/-- Any step out to a singleton window factors through the step to the spot.
Thus its identification there also induces ours. -/
lemma gleam_eq_beam (one' : Subsingleton V.α) (s : W.Step V)
    (hx : x.SeesG g (s.r j) X) (hy : y.SeesG g j X)
    (e : s.MatchBox x y) :
    s.skip hx.blank hy.blank e ≫ₛ hy.gleam one' = hx.beam := by
  let t := (s.extendsAt j).spot.step
  have st : (W.spotStep (s.r j)).trans t = s :=
    Step.ext_at _ j _ rfl
  have et := t.matchBox_of_addr j one' (hx.spot.addr.trans hy.addr.symm)
  rw [beam, ← hx.spot.gleam_step _ one' t hy et, ← Skip.assoc, Step.skip_trans]
  exact congrArg (· ≫ₛ hy.gleam one') (Step.skip_congr _ st.symm)

lemma beam_step (s : W.Step V) (hx : x.SeesG g (s.r j) X) (hy : y.SeesG g j X)
    (e : s.MatchBox x y) :
    s.skip hx.blank hy.blank e ≫ₛ hy.beam = hx.beam := by
  rw [beam,← Skip.assoc, Step.skip_trans]
  exact gleam_eq_beam (V.covers_spot j).one (s.trans (V.spotStep j)) hx hy.spot
    (e.trans ((V.spotStep j).match_box y))

end WX.Box.SeesG

namespace SightSpec

/-! ## A check on representatives

Suppose a ray to a representative factors through an intermediate
ray, e.g. using coefficients with a controlled support. Then the
operations just have the obvious descriptions from those in the
intermediate coefficients. -/

section
universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
variable [Preadditive P] [Preadditive Q] [Preadditive R]
variable (F : P ⥤ Q) (G : Q ⥤ R) [F.Additive] [G.Additive]
variable (H : P ⥤ R) [H.Additive]
variable {X Y : Obj P} {x y : Q}

private lemma via_send
    {r : RepBy ((Obj.change H).obj X) (G.obj x)}
    {s : RepBy ((Obj.change H).obj Y) (G.obj y)}
    (a : RepBy ((Obj.change F).obj X) x) (b : RepBy ((Obj.change F).obj Y) y)
    (ea : r.ray _ = a.ray F ≫ₛ repSkip G (𝟙 _))
    (eb : s.ray _ = b.ray F ≫ₛ repSkip G (𝟙 _)) (f : X ⟶ Y) :
    r.send s ((Obj.change H).map f) = G.map (a.send b ((Obj.change F).map f)) := by
  have h := (a.rel_iff_ray F).mp (a.rel_send b ((Obj.change F).map f))
  apply RepBy.Rel.send
  rw [r.rel_iff_ray,ea,eb,reassoc h, Skip.assoc, repSkip_square_id]


private lemma via_cmp
    {r : RepBy ((Obj.change H).obj X) (G.obj x)}
    {s : RepBy ((Obj.change H).obj X) (G.obj y)}
    (a : RepBy ((Obj.change F).obj X) x) (b : RepBy ((Obj.change F).obj X) y)
    (ea : r.ray _ = a.ray F ≫ₛ repSkip G (𝟙 _))
    (eb : s.ray _ = b.ray F ≫ₛ repSkip G (𝟙 _)) :
    r.cmp s = G.mapIso (a.cmp b) := by
  apply Iso.ext
  have h := via_send _ _ _ _ _ ea eb (𝟙 _)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h
  exact h
end


/-! ## Packaging -/

private def data (C : Context) : Data C where
  rep h := ⟨h.beam.overIso h.beam_base h.tight_beam⟩

variable {x y : W.Box} {i : W.α} {X Y : Dress C}

private lemma ray_eq (h : x.SeesG g i X) : (data C).ray h = h.beam :=
  h.beam.mk_over h.beam_base

private lemma support (hx : x.SeesG g i X) (hy : y.SeesG g i Y)
    (f : x.secG g ⟶ y.secG g) :
    (((data C).rep hx).send ((data C).rep hy) ((W.test g i).map f)).over
      (g.live (W.support i)) := by
  have e := via_send ((W.spotStep i).pullG g) (VP.eval ()) (VP.eval i)
    (r := (data C).rep hx) (s := (data C).rep hy)
    hx.back hy.back ((ray_eq hx).trans hx.beam_back) ((ray_eq hy).trans hy.beam_back) f
  erw [e]
  exact (hx.back.send ..).over ()

private lemma scale (hx : x.SeesG g i X) {v : W.vpG g} (r : RepBy (x.secG g) v) :
    let t := (r.change (VP.eval i)).cmp ((data C).rep hx)
    t.hom.over (g.live (W.support i)) ∧ t.inv.over (g.live (W.support i)) := by
  let F := (W.spotStep i).pullG g
  have a : (r.change (VP.eval i)).ray _ = (r.change F).ray F ≫ₛ repSkip (VP.eval ()) (𝟙 _) := by
    erw [RepBy.ray_change,RepBy.ray_change,Skip.assoc,repSkip_seq_id]
    rfl
  have e := via_cmp F (VP.eval ()) (VP.eval i)
    (r := r.change (VP.eval i)) (s := (data C).rep hx)
    (r.change F) hx.back a ((ray_eq hx).trans hx.beam_back)
  erw [e]
  let b := (r.change F).cmp hx.back
  exact ⟨b.hom.over (),b.inv.over ()⟩


private lemma valid (C : Context) : (data C).Valid where
  step s _ _ _ _ hx hy e := by rw [ray_eq,ray_eq]; exact hx.beam_step s hy e
  more k _ _ _ hx := by rw [ray_eq,ray_eq]; exact hx.beam_more k
  basis hx := by rw [ray_eq,ray_eq]; exact hx.beam_basis
  support := support
  scale := scale

/-- Existence of a coherent system of representatives over all windows. -/
public theorem origin_trace (C : Context) : ∃ d : Data C, d.Valid :=
  ⟨_,valid C⟩

end SightSpec
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
