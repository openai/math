module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Antenna
import OAI.NumberTheory.Langlands.Stern

/-!
# Antenna compatibility for the stroke and key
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

variable {σ : Type} {d : σ → ℕ}
    {a : Aperture z F d} {a' : Aperture w F d}
    (r : Antenna H a a') (W : Wake H A B η) {m : S.Move}

namespace Antenna

variable {X Y : x.Spool} {X' Y' : y.Spool}
    {p : Palm H.helm X.1 X'.1} {q : Palm H.helm Y.1 Y'.1}
    {c : Cover g X X'} {c' : Cover g Y Y'}

theorem key (v) (p : Palm H.helm X.1 X'.1) (t) :
    (p.zip (r.page W v t)).Rel (r.box W v X X' p t).wire
      (fun i => (a.key ⟨v, X⟩ t i).hom)
      (fun j => (a'.key ⟨W.echo v, X'⟩ t j).hom) :=
  (W.bud v X X' p).gain r.stamp (r.reel t)

variable {u v : z.Y F L}
    {f : z.Arrow F L ⟨u, X⟩ ⟨v, Y⟩}
    {f' : w.Arrow F L ⟨W.echo u, X'⟩ ⟨W.echo v, Y'⟩}

theorem raw_stroke (h : W.Trades p q f f') (t) :
    (p.zip (r.page W u t)).Rel (q.zip (r.page W v t))
      (a.rawStroke f t) (a'.rawStroke f' t) :=
  (r.key W u p t).seq
    ((((Bud.Trades.tape h).wl r.stamp).wr (r.reel t)).fire.seq
      ((r.key W v q t).back (.of_forall fun _ => IsoA.inv_hom _)
        (.of_forall fun _ => IsoA.hom_inv _)))

theorem raw_tick (v) {t t' : Line ℚ d} (k : t ⟶ t') :
    (r.page W v t).Rel (r.page W v t')
      (a.rawTick v k) (a'.rawTick (W.echo v) k) :=
  ((r.tick k).wl (r.stamp.mul (W.bud v (tUnit _) (tUnit _) H.helm.unit).box)).fire

variable [Fintype σ] [CertLaw]
    (o : a.Opens A) (o' : a'.Opens B)
include o o'
open Aperture

theorem pass_tick (v) (c : Cover g X X') {t t' : Line ℚ d} (k : t ⟶ t')
    (ht : a.Sees v t) (ht' : a.Sees v t')
    {e e'} (l : r.Certified W v t e) (l' : r.Certified W v t' e') :
    (c.zip e).pass (c.zip e') (x.Ws.F.map (X ◁ₐ a.tick v k)) =
      y.Ws.F.map (X' ◁ₐ a'.tick (W.echo v) k) := by
  have h := Flight.Cert.pass l l' (r.raw_tick W v k)
    (a.shows_tick v o.passive k (fits_live o ht) (fits_live o ht'))
    (a'.shows_tick _ o'.passive k (fits_live o' ((r.sees W v t).mp ht))
      (fits_live o' ((r.sees W v t').mp ht')))
  rw [← x.Ws.A.wl_passive, ← y.Ws.A.wl_passive, Cover.pass_wl, h]

theorem pass_stroke [S.Pulls] (hm : Bay L m)
    (cp : H.Cert p c) (cq : H.Cert q c') (h : W.Trades p q f f')
    {t} (hu : a.Sees u t) (hv : a.Sees v t)
    {e e'} (l : r.Certified W u t e) (l' : r.Certified W v t e') :
    (c.zip e).pass (c'.zip e') (a.stroke m f t) = a'.stroke m f' t := by
  have k : g.Moves (U.std m) (V.std m) := H.carries (fun _ => m)
  apply y.Ws.stored.move_injective (V.std m)
  dsimp only
  rw [← Cover.pass_move _ _ k]
  exact (cp.zip l).pass (cq.zip l') (r.raw_stroke W h t)
    (a.receipt hm f (fits_live o hu) (fits_live o hv))
    (a'.receipt hm f' (fits_live o' ((r.sees W _ _).mp hu))
      (fits_live o' ((r.sees W _ _).mp hv)))

omit o o'
theorem glints [Db.Law] (i : a.Inked A m) (i' : a'.Inked B m)
    {t} (ht : a.Sees v t)
    {k : g.pour.ob ((a.snapshot A m t).obj (A.cell v X)) ⟶
        (a'.snapshot B m t).obj (B.cell (W.echo v) X')}
    (cp : H.Cert p c) {e} (l : r.Certified W v t e)
    (hk : g.pour.h.map (a.ink A m v X t) ≫ k =
        (c.zip e).step.hom ≫ a'.ink B m (W.echo v) X' t) :
    H.Glints (a.pupil A m ⟨v, X⟩ t) (a'.pupil B m ⟨W.echo v, X'⟩ t)
      (r.box W v X X' p t).wire k := by
  have q : H.Glints (a.faceSpot A m ⟨v, X⟩ t) (a'.faceSpot B m ⟨W.echo v, X'⟩ t)
      (p.zip (r.page W v t)) k := ⟨_, cp.zip l, hk⟩
  have ht' := (r.sees W v t).mp ht
  obtain ⟨j, z⟩ := H.exists_glints (r.box W v X X' p t).wire
    (i.pupil_clear ⟨v, X⟩ t ht) (i'.pupil_clear ⟨_, X'⟩ t ht')
  have h := q.match_spot z (i.pupil_gain _ _ ht) (i'.pupil_gain _ _ ht')
    (r.key W v p t) (i.face_clear _ _ ht)
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  rwa [← h]

end Antenna
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
