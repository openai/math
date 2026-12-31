module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture.Tracks
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Jog.Jaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Robe

/-!
# Latch print and web
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S} {A : Dock z F L}

variable {N : Layout S} {D : Dock z F N}

namespace Brine

variable {p q : Batch z.M.N} (d : Latch z.M p q) (X Y : x.Spool)

open Classical in
def web : Mor X Y :=
  coil X Y (a := z.M.value p) (b := z.M.value q)
    (fun i => Function.invFun ((x.B i).F.map) (d.hom.fire i))

variable {X Y}

theorem shows_web (l : X.1 = z.M.value p) (r : Y.1 = z.M.value q) :
    Shows (x.Ws.F.map (web d X Y)) d.hom.fire := by
  apply (shows_coil l r _).congr
  exact .of_forall fun i => Function.invFun_eq (d.tame i (Bench.Zone.passive _)).fire

theorem web_seq (l : X.1 = z.M.value p) (r : Y.1 = z.M.value q) (i : d.Inverts U) :
    x.Ws.F.map (web d X Y) ≫ₐ x.Ws.F.map (web d.symm Y X) = aid _ := by
  apply ((shows_web d l r).seq (shows_web d.symm r l)).eq (shows_aid l)
  filter_upwards [i.hom_inv] with j e
  erw [← Tape.fire_seq, ← Tape.fire_id p j]
  exact congrArg (z.M.fire j) e

theorem web_iso (l : X.1 = z.M.value p) (r : Y.1 = z.M.value q) (i : d.Inverts U) :
    (x.Ws.F.map (web d X Y)).IsIso :=
  ⟨_, web_seq d l r i, web_seq d.symm r l i.symm⟩

end Brine

namespace Aperture

variable {σ : Type} {d : σ → ℕ}
    (a : Aperture z F d) (k : Wind L N) (o : Oar z F L N)
    (v : z.Y F L) (t : Line ℚ d)

open Latch

/-- Exact latch spellings of the jog's tongue (on unit spectator). -/
@[instance_reducible] def tongue :
    Latch z.M (a.box (o.label k v) (tUnit _) t)
      ((a.shift o.v).box v (tUnit _) t) :=
  let m := unpack (M := z.M) (z.grain v (tUnit _)) (z.grain o.v (tUnit _))
    (z.grain (o.label k v) (tUnit _)) (fun _ => (tRUnit _).symm)
  (((m.wl a.stamp).trans (rib (Rib.assoc _ _ _)).symm).wr _).trans (rib (Rib.assoc _ _ _))

theorem inverts : (a.tongue k o v t).Inverts U := by
  refine Inverts.trans (Inverts.wr (Inverts.trans (Inverts.wl ?_ _)
    (rib_inverts _).symm) _) (rib_inverts _)
  exact unpack_inverts _ _ _ _ ((o.free v).mono fun _ => deg_union)

/-- The comparison of pages (active spelling). -/
def gusset : Mor (a.page (o.label k v) t) ((a.shift o.v).page v t) :=
  web (a.tongue k o v t) _ _

abbrev webbing := x.Ws.F.map (a.gusset k o v t)

structure Straddles : Prop where
  in_page : (a.shift o.v).Fits v t
  out_page : a.Fits (o.label k v) t

namespace Straddles

variable {a k o v t} (h : a.Straddles k o v t)
include h

theorem iso : (a.webbing k o v t).IsIso :=
  web_iso _ h.out_page h.in_page (a.inverts k o v t)

theorem shows : Shows (a.webbing k o v t)
    (a := a.rawPage (o.label k v) t) (b := (a.shift o.v).rawPage v t)
    (fun i => Jog.link z.M i (a.stamp i) (a.reel.packet t i)
      (deg (o.v.w i)) (deg (v.w i)) (deg ((o.label k v).w i))) :=
  shows_web (a.tongue k o v t) h.out_page h.in_page

theorem tick (in_pass : (a.shift o.v).Passive) (out_pass : a.Passive)
    {t'} (h' : a.Straddles k o v t') (f : t ⟶ t') :
    a.webbing k o v t ≫ₐ x.Ws.F.map ((a.shift o.v).tick v f) =
      x.Ws.F.map (a.tick (o.label k v) f) ≫ₐ a.webbing k o v t' :=
  (h.shows.seq (shows_tick _ _ in_pass f h.in_page h'.in_page)).eq
    ((shows_tick _ _ out_pass f h.out_page h'.out_page).seq h'.shows)
    (.of_forall fun i => Jog.undo_ray z.M i (a.stamp i) ((a.reel.map f).val i ()) _ _ _ _)

theorem turn [Rollout.Tools] [S.Pulls] {u X Y} (h' : a.Straddles k o u t)
    (f : z.Arrow F L ⟨v, X⟩ ⟨u, Y⟩) (P) :
    a.stroke 1 (o.row k P f) t ≫ₐ x.Ws.A.wl (Y ⊗ₒ P) (a.webbing k o u t) =
      x.Ws.A.wl (X ⊗ₒ P) (a.webbing k o v t) ≫ₐ
        (a.shift o.v).stroke 1 (Wind.lay P (k.drift f)) t := by
  apply ((a.full (o.row k P f) h.out_page h'.out_page).seq (h'.shows.wl rfl)).eq
    ((h.shows.wl rfl).seq ((a.shift o.v).full (Wind.lay P (k.drift f)) h.in_page h'.in_page))
  filter_upwards [o.free v, o.free u] with i e e'
  exact Jog.link_turn z.M i (a.stamp i) (a.reel.packet t i)
    (deg_union e) (deg_union e') (f := (Wind.lay P (k.drift f)).atYear i)
    (g := (o.row k P f).atYear i)
    (Jog.repack_like z.M i ((k.drift f).atYear i) (P.1 i)
      (deg_union e) (deg_union e'))

end Straddles
end Aperture
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
