module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Eyelets
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.ShiftAntenna
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Shroud
public import OAI.NumberTheory.Langlands.Stern
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Strap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Winch.Truck
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cover.Twine
import OAI.NumberTheory.Langlands.DG.Pointwise
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aye
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Pennant

/-!
# Strap activation

Match the ribbons. Thread pins through antenna. Construct the strap
on cells. Compare.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    {H : Flight z w b g}

variable {F : Face} {L : Layout S} {A : Dock z F L} {B : Dock w F L}
    {η : Enh A.D B.D}

variable {N : Layout S}
    {D : Dock z F N} {E : Dock w F N} {θ : Enh D.D E.D}

variable {σ : Type} {d : σ → ℕ}
    {a : Aperture z F d} {a' : Aperture w F d}
    (s : Strap z g F L N)
    (W : Wake H A B η) (T : Wake H D E θ)
    (r : Antenna H a a')

abbrev Wake.plant (v) := W.bud v (tUnit _) (tUnit _) H.helm.unit
abbrev Antenna.blank (v) := r.box W v (tUnit _) (tUnit _) H.helm.unit

namespace Oar

variable (o : Oar z F L N)

abbrev lightBud := T.plant (o.v.enlarge o.roles)

theorem wing (k : Wind L N) (v : z.Y F L) (t) :
    (r.blank T (o.label k v) t).Wing ((r.shift T o).blank W v t)
      (a.tongue k o v t)
      (a'.tongue k (o.shadow T) (W.echo v) t) := by
  let p := W.plant v
  let q := o.lightBud T
  let n := T.plant (o.label k v)
  have h := p.unpack q n (fun _ => (tRUnit _).symm) (fun _ => (tRUnit _).symm)
    H.helm.unit.runit.inv
  exact (((h.wl r.stamp).trans
    (Folio.Wing.symm (r.stamp.assoc p.box q.box))).wr (r.reel t)).trans
    ((r.stamp.mul p.box).assoc q.box (r.reel t))

end Oar
namespace Strap

abbrev TakeIn (v t) := (s.inlet T r).Certified W v t
abbrev GiveOut (v t) := r.Answers T (s.word W T v) t

section Wings

variable [CertLaw]

private theorem trivial_pass {X X'} {Q Q'} {p : Palm H.helm Q Q'}
    {c e : Cover g X X'} (hc : H.Cert p c) (he : H.Cert p e) :
    c.pass e (x.Ws.F.map (aid _)) = y.Ws.F.map (aid _) := by
  rw [hc.unique he, AF.map_aid, AF.map_aid, Cover.pass_aid]

theorem pass_slip (v t) {c e}
    (hc : s.GiveOut W T r v t c) (he : s.TakeIn W T r v t e) :
    c.pass e (s.left.slip a v t) = (s.right T).slip a' (W.echo v) t := by
  cases s with
  | lay | boost => exact trivial_pass (H := H) (p := (r.blank W v t).wire) hc he
  | insert k o =>
    have h := (o.wing W T r k v t).hom.fire
    change r.Certified T (o.label k v) t c at hc
    exact Flight.Cert.pass hc he h (shows_web _ hc.left he.left) (shows_web _ hc.right he.right)

end Wings

section Tandem

variable {X Y : x.Spool} {X' Y' : y.Spool}
    {p : Palm H.helm X.1 X'.1} {q : Palm H.helm Y.1 Y'.1}
    {c : Cover g X X'} {c' : Cover g Y Y'}

@[instance_reducible] def wave (c : Cover g X X') :
    Cover g (s.left.rush.obj X) ((s.right T).rush.obj X') :=
  match s with
  | .boost .. => c
  | .lay _ k | .insert _ _ k => k.zip c

theorem wind : s.left.wind = (s.right T).wind := by cases s <;> rfl

theorem pass_push (c : Cover g X X') (c' : Cover g Y Y') (f : x.Ws.arr X Y) :
    (s.wave T c).pass (s.wave T c') (s.left.push.map f) =
      (s.right T).push.map (c.pass c' f) := by
  cases s with
  | boost => rfl
  | lay _ k | insert _ _ k => exact c.pass_wl c' k f

theorem pass_rush (c : Cover g X X') (c' : Cover g Y Y') (f : x.Ws.arr X Y) :
    (s.wave T c).pass (s.wave T c') (s.left.rush.map f) =
      (s.right T).rush.map (c.pass c' f) := by
  have m : g.Moves (U.std s.left.wind.ν) (V.std (s.right T).wind.ν) := by
    rw [s.wind T]; exact H.carries (fun _ => (s.right T).wind.ν)
  exact (s.pass_push T c c' (x.Ws.stored.move _ f)).trans
    (congrArg (s.right T).push.map (c.pass_move c' m f))

variable [CertLaw]

theorem pass_switched (c : Cover g X X') (e : Cover g Y Y') :
    ((s.extend T c).zip e).pass (s.wave T (c.zip e)) (s.left.switched X Y) =
      (s.right T).switched X' Y' := by
  cases s with
  | boost k =>
    change (c.zip e).pass (c.zip e) ((Winch.boost (z := z) (F := F) k).switched X Y) =
      ((Winch.boost (z := w) (F := F) k).switched X' Y')
    rw [Winch.switched_boost, Winch.switched_boost, Cover.pass_aid]
  | lay _ k | insert _ _ k => exact Cover.pass_swab H c k e

theorem pass_pin (v t) (c : Cover g X X') {e j}
    (he : s.GiveOut W T r v t e) (hj : s.TakeIn W T r v t j) :
    ((s.extend T c).zip e).pass (s.wave T (c.zip j)) (s.left.pin a v X t) =
      (s.right T).pin a' (W.echo v) X' t := by
  unfold Winch.pin
  rw [Cover.pass_seq _ ((s.extend T c).zip j),
    Cover.pass_wl, s.pass_slip W T r v t he hj, s.pass_switched]

variable {u v : z.Y F L}
    {f : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩}
    {f' : w.Arrow F L ⟨W.echo u, X'⟩ ⟨W.echo v, Y'⟩}
variable [Fintype σ] [Rollout.Tools] [S.Pulls]
    (o : a.Opens D) (o' : a'.Opens E)
    (i : (s.left.inlet a).Opens A) (i' : ((s.right T).inlet a').Opens B)
include o o' i i'

theorem pass_turn (cp : H.Cert p c) (cq : H.Cert q c') (t : W.Trades p q f f')
    (m) (hu : a.Sees (s.left.word u) m) (hv : a.Sees (s.left.word v) m) {e e'}
    (he : s.GiveOut W T r u m e) (he' : s.GiveOut W T r v m e') :
    ((s.extend T c).zip e).pass ((s.extend T c').zip e') (a.stroke 1 (s.left.turn f) m) =
      a'.stroke 1 ((s.right T).turn f') m := by
  have l := (s.left.sees a u m).mpr hu
  have l' := (s.left.sees a v m).mpr hv
  let n := s.inlet T r
  obtain ⟨j, hj⟩ := n.exists_cert W i i' l
  obtain ⟨j', hj'⟩ := n.exists_cert W i i' l'
  have h := n.pass_stroke W i i' (bay_one L) cp cq t l l' hj hj'
  have a₁ := Winch.fits i o l
  have a₂ := Winch.fits i o l'
  have b₁ := Winch.fits i' o' ((n.sees W _ _).mp l)
  have b₂ := Winch.fits i' o' ((n.sees W _ _).mp l')
  apply (b₂.pin_iso Y').cancel_right.mp
  rw [b₁.pin_turn b₂, ← s.pass_pin W T r v m c' he' hj', ← Cover.pass_seq,
    a₁.pin_turn a₂, Cover.pass_seq _ (s.wave T (c.zip j)), s.pass_pin W T r u m c he hj,
    s.pass_rush, h]

variable [Db.Law] [WakeLaw] [InkLaw] [PrismLaw] [PricingAPI] [U.CI] [V.CI] [AntennaLaw]

include r in
theorem jump_turn (cp : H.Cert p c) (cq : H.Cert q c') (t : W.Trades p q f f') :
    θ.h.map (D.send (s.left.turn f)) ≫ s.jump W T v c' =
      s.jump W T u c ≫ E.send ((s.right T).turn f') :=
  r.send_span T (r.tune T o o' (bay_one N))
    (o.inked T.left.ready (bay_one N)) (o'.inked T.right.ready (bay_one N))
    (f := s.left.turn f) (f' := (s.right T).turn f')
    (s.word W T u) (s.word W T v) _ _
    (fun m hu hv _ _ he he' => s.pass_turn W T r o o' i i' cp cq t m hu hv he he')

end Tandem

section Buckle

variable {X Y : x.Spool} {X' Y' : y.Spool}
    {p : Palm H.helm X.1 X'.1} {q : Palm H.helm Y.1 Y'.1}
    {c : Cover g X X'} {c' : Cover g Y Y'}

abbrev atop (_W : Wake H A B η) (_T : Wake H D E θ) (s : Strap z g F L N) :=
  θ.comp (s.left.send A D)
abbrev below (_W : Wake H A B η) (T : Wake H D E θ) (s : Strap z g F L N) :=
  ((s.right T).send B E).comp η

def front (v) (c : Cover g X X') :
    (s.atop W T).ob (A.cell v X) ⟶ (s.right T).load E (W.echo v) X' :=
  θ.h.map (s.left.line A D v X) ≫ s.jump W T v c

def back (v) (c : Cover g X X') :
    (s.below W T).ob (A.cell v X) ⟶ (s.right T).load E (W.echo v) X' :=
  ((s.right T).send B E).h.map (W.start v c) ≫ (s.right T).line B E (W.echo v) X'

def Buckle (v X)
    (k : (s.atop W T).ob (A.cell v X) ≅ (s.below W T).ob (A.cell v X)) : Prop :=
  ∀ {X'} (c : Cover g X X'), k.hom ≫ s.back W T v c = s.front W T v c

theorem delta (c : Cover g X X') (e : Cover g X Y') :
    (s.extend T c).pass (s.extend T e) (aid _) =
      (s.right T).append (c.pass e (aid _)) := by
  cases s with
  | boost => rfl
  | lay _ k | insert _ _ k =>
    have h := c.pass_wr e k (aid _)
    rw [Active.wr_aid] at h
    exact h

theorem delta_take (c : Cover g X X') (e : Cover g X Y') :
    (s.extend T c).pass (s.extend T e) (aid _) =
      (s.right T).take (c.pass e (aid _)) := by
  have h : g.Moves (U.std (s.right T).wind.ν) (V.std (s.right T).wind.ν) :=
    H.carries (fun _ => (s.right T).wind.ν)
  rw [delta, Winch.take, ← Cover.pass_move _ _ h, Stored.move_aid]

variable [Db.Law] [WakeLaw] [S.Pulls] [U.CI] [V.CI]

theorem jump_iso (v) (c : Cover g X X') :
    IsIso (s.jump W T v c) := by
  cases s <;> exact T.iso _ _

variable (l : s.left.Tight A D) (rgt : (s.right T).Tight B E)

include l in
theorem front_iso (v) (c : Cover g X X') : IsIso (s.front W T v c) := by
  have := l.iso v X
  have := s.jump_iso W T v c
  unfold front
  infer_instance

include rgt in
theorem back_iso (v) (c : Cover g X X') : IsIso (s.back W T v c) := by
  have := W.iso v c
  have := rgt.iso (W.echo v) X'
  unfold back
  infer_instance

variable [InkLaw] [PrismLaw] [PricingAPI] [Rollout.Tools]

abbrev extCost (v) (c : Cover g X X') (e : Cover g X Y') :=
  E.cost ((s.right T).word (W.echo v)) (s.extend T c) (s.extend T e)

theorem front_cost (v) (c : Cover g X X') (e : Cover g X Y') :
    s.front W T v e = s.front W T v c ≫ s.extCost W T v c e := by
  have h : s.jump W T v e = s.jump W T v c ≫ s.extCost W T v c e := by
    cases s <;> exact T.buys _ _ _
  rw [front, front, h, Category.assoc]

include rgt

theorem back_cost (v) (c : Cover g X X') (e : Cover g X Y') :
    s.back W T v e = s.back W T v c ≫ s.extCost W T v c e := by
  rw [back, back, W.buys v c e, Functor.map_comp, Category.assoc, Dock.cost,
    rgt.takes _ ((c.free_pass e).mono bot_le), ← s.delta_take, Category.assoc]

include l

theorem buckle (v X) : ∃ k, s.Buckle W T v X k := by
  obtain ⟨X', ⟨c⟩⟩ := H.k.exists_cover X
  have := s.front_iso W T l v c
  have := s.back_iso W T rgt v c
  refine ⟨asIso (s.front W T v c) ≪≫ (asIso (s.back W T v c)).symm, ?_⟩
  intro Y' e
  rw [s.front_cost W T v c e, s.back_cost W T rgt v c e,
    Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id_assoc]

variable [AntennaLaw] [CertLaw] [Fintype σ]
    (o : a.Opens D) (o' : a'.Opens E)
    (i : (s.left.inlet a).Opens A) (i' : ((s.right T).inlet a').Opens B)
include o o' i i' r

theorem natural {u v} {k k'}
    (h : s.Buckle W T u X k) (h' : s.Buckle W T v Y k')
    (f : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩) :
    (s.atop W T).h.map (A.send f) ≫ k'.hom =
      k.hom ≫ (s.below W T).h.map (A.send f) := by
  obtain ⟨X', c, p, cp⟩ := H.exists_cross X
  obtain ⟨Y', c', q, cq⟩ := H.exists_cross Y
  obtain ⟨f', hf⟩ := W.issues X' Y' p q f
  let e := E.send ((s.right T).turn f')
  have front' : (s.atop W T).h.map (A.send f) ≫ s.front W T v c' =
      s.front W T u c ≫ e := by
    unfold atop front
    rw [DGCat.Obj.comp_h_map, ← Category.assoc, ← θ.h.map_comp,
      l.turns f, θ.h.map_comp, Category.assoc, s.jump_turn W T r o o' i i' cp cq hf,
      ← Category.assoc]
  have back' : (s.below W T).h.map (A.send f) ≫ s.back W T v c' =
      s.back W T u c ≫ e := by
    unfold below back
    rw [DGCat.Obj.comp_h_map, ← Category.assoc, ← Functor.map_comp,
      W.trades cp cq hf, Functor.map_comp, Category.assoc, rgt.turns, ← Category.assoc]
  have := s.back_iso W T rgt v c'
  apply preIso (s.back W T v c')
  rw [Category.assoc, h' c', front', ← h c, Category.assoc, ← back', Category.assoc]

end Buckle

variable (l : s.left.Tight A D) (rgt : (s.right T).Tight B E)

def Joint (j : s.atop W T ≅ s.below W T) : Prop :=
  ∀ (v) {X X'} (c : Cover g X X'),
    atV j.hom (A.cell v X) ≫ s.back W T v c = s.front W T v c

include l rgt

theorem ready_of_joint (j : s.atop W T ≅ s.below W T) (h : s.Joint W T j) :
    s.Ready W T := by
  apply Classical.epsilon_spec
  have fits : (Brand.sig j).Fits (θ.comp (s.left.send A D)) (((s.right T).send B E).comp η) :=
    ⟨j, rfl⟩
  have e : fits.iso = j := Brand.injective fits.sig_iso
  refine ⟨_, l, rgt, fits, ?_⟩
  rw [e]
  exact h

theorem ready_zero (z : s.left.weight = 0) : s.Ready W T := by
  have a X : Limits.IsZero ((s.atop W T).ob X) :=
    θ.h.map_isZero (l.zero z X)
  have b X : Limits.IsZero ((s.below W T).ob X) :=
    rgt.zero ((s.weight T).symm.trans z) _
  have : IsIso (0 : s.atop W T ⟶ s.below W T) :=
    isIso_of_atV _ fun X => ⟨0, (a X).eq_of_src .., (b X).eq_of_src ..⟩
  exact s.ready_of_joint W T l rgt (asIso 0) fun v _ _ _ => (a _).eq_of_src ..

theorem running (pos : 0 < s.left.weight) :
    (∃ d, A.Runs (E.price ∘ s.left.forward) d (DMap.mk (s.atop W T))) ∧
    (∃ d, A.Runs (E.price ∘ s.left.forward) d (DMap.mk (s.below W T))) := by
  obtain ⟨_, h⟩ := W.runs
  obtain ⟨_, k⟩ := T.runs
  unfold atop below
  rw [DMap.mk_comp, DMap.mk_comp]
  refine ⟨⟨_, fun _ hz => (l.shows pos hz).trans (k (s.left.safe hz))⟩, ?_⟩
  rw [s.weight T] at pos
  rw [s.forward T]
  exact ⟨_, fun _ hz => (h hz).trans (rgt.shows pos hz)⟩

variable [Db.Law] [WakeLaw] [S.Pulls] [U.CI] [V.CI]
variable [InkLaw] [PrismLaw] [PricingAPI] [Rollout.Tools]
variable [AntennaLaw] [CertLaw] [SealLaw]

include r in
theorem linking [Fintype σ]
    (o : a.Opens D) (o' : a'.Opens E)
    (i : (s.left.inlet a).Opens A) (i' : ((s.right T).inlet a').Opens B) :
    s.Ready W T := by
  rcases s.left.weight_nonneg.eq_or_lt with z | pos
  · exact s.ready_zero W T l rgt z.symm
  obtain ⟨⟨_, a⟩, _, b⟩ := s.running W T l rgt pos
  choose k h using s.buckle W T l rgt
  obtain ⟨j, e⟩ := W.left.compare (fun _ hz =>
    (T.right.ready.complete E.mode (s.left.safe hz)).mono (l.clear.le.trans T.le))
    a b k (fun f => s.natural W T r l rgt o o' i i' (h _ _) (h _ _) f)
  refine s.ready_of_joint W T l rgt j ?_
  intro v X X' c
  rw [e]
  exact h v X c

omit l rgt

theorem banded [WinchLaw] (h : s.Clear W T) : s.Ready W T := by
  obtain ⟨le, le', _, _, _, _, _, ⟨r⟩, o, o', i, i'⟩ := h
  exact s.linking W T r
    (Winch.clear W.left T.left le o i).tight
    (Winch.clear W.right T.right le' o' i').tight o o' i i'

end Strap

omit [Serre.Available] in
theorem strapped [Db.Law] [WakeLaw] [InkLaw] [PrismLaw] [PricingAPI] [Rollout.Tools]
    [AntennaLaw] [CertLaw] [SealLaw] [WinchLaw] : StrapLaw where
  holds := Strap.banded _ _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
