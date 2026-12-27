module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Picket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Chord.Slip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Swing

/-!
# Hanging a page measurement at a leg

Transfer a τ=2 coefficient-operation square to an actual finite page
reading (`Picket`). Uses the two restriction squares in a window:
one to cut down to the leg, one to enlarge the nominal pole, both
ending at the same slip.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
open _root_.CategoryTheory CategoryTheory Module Common P4 WX P2 SharedCat Log Rect
open scoped _root_.Matrix ComplexConjugate

namespace Hang
open scoped ObjLinear

variable {C : Context} {W : WX C} (H : W.Header) (i : W.α)
variable (p : Nat.Primes)
local notation "B" => H.bead i
local notation "P" => Rect.Packet.step (Bead.scene B) (Bead.slab B)
local notation "G" => Glass.towerPlus C.R p

abbrev tray (V : Primary) (ps) := W.shelf ps (W.voice V H.x H.s.hi)

section
variable {ps : List (Cut W.T)} {V : Primary} {t : W.T} {a : Rect.Caps}
variable (r : ((tray H V ps).box t).SeesG (Glass.towerPlus C.R p) i (post (H.bead i) V a))
include r

lemma cuts : ps = [] := by
  have e := congrArg TCell.ps r.addr
  change ((ps.map (W.stamp i).cut : List _) : Multiset _) = uniformCuts (B).scene at e
  rw [uniformCuts_single] at e
  simpa using e

lemma stamp : W.stamp i t = (Backdrop.nominal C).rect + (P).pole a :=
  congrArg TCell.d r.addr

lemma swell [Subsingleton W.α] (ha : 0 ≤ a) : H.d ≤ t := by
  apply le_iff_stamp.mpr
  intro j
  rw [Subsingleton.elim j i, stamp H i p r, Header.d, stamp_base]
  change (Backdrop.nominal C).rect ≤ _
  refine le_add_of_nonneg_right ?_
  rw [← (P).pole_zero]
  exact (P).pole_mono ha

lemma packet :
    ((tray H V (H.cuts 2)).box t).SeesG G i ((B).slip V 2 a) where
  blank := H.blank G (H.D V 2)
  valid := (B).slip_valid V 2 a
  subset := r.subset
  addr := by
    have eq := congrArg TCell.w r.addr
    refine TCell.ext eq ?_ (stamp H i p r)
    change ({(W.stamp i).cut (H.cut 2)} : Multiset _) = (P).cuts 2
    rw [(B).cuts_slab, Header.cut, stamp_beadCut]
end

abbrev slot (V ps) := (tray H V ps).slotF p

abbrev clip (V) : slot H p V [] ⟶ slot H p V (H.cuts 2) :=
  QSlot.res _ _ _ (fun _ h => (List.not_mem_nil h).elim)

variable {V X : Primary}
variable {t : W.T} {a : Rect.Caps}

abbrev above (V) (a) (t) :=
  ((tray H V []).box t).SeesG G i (post B V a)

abbrev below (V) (a) (t) :=
  ((tray H V (H.cuts 2)).box t).SeesG G i ((B).slip V 2 a)

lemma chop (r : above H i p V a t) (k : below H i p V a t) :
    r.send k ((Γmap (clip H p V)).app t) =
      ((post B V a).res ((B).slip V 2 a)).finite p := by
  have d : ((tray H V []).box t).Refines ((tray H V (H.cuts 2)).box t) :=
    .of_subset rfl le_rfl (fun _ h => (List.not_mem_nil h).elim)
  exact (congrArg (r.send k) ((d.sendsG G).hom_eq_res_same).symm).trans (r.send_resG k d)

lemma square (r : above H i p V a t) (s : above H i p X a t)
    (k : below H i p V a t) (l : below H i p X a t)
    (f : slot H p V [] ⟶ slot H p X [])
    (g : slot H p V (H.cuts 2) ⟶ slot H p X (H.cuts 2))
    (sq : f ≫ clip H p X = clip H p V ≫ g) :
    r.send s ((Γmap f).app t) ≫ ((post B X a).res ((B).slip X 2 a)).finite p =
      ((post B V a).res ((B).slip V 2 a)).finite p ≫ k.send l ((Γmap g).app t) := by
  have e := congrArg Γmap sq
  rw [Γmap_comp, Γmap_comp] at e
  rw [← chop H i p s l, ← chop H i p r k]
  exact (r.send_comp s l ..).symm.trans
    ((congrArg (r.send l) (NatTrans.congr_app e t)).trans (r.send_comp k l ..))

lemma solid (V) : (tray H V (H.cuts 2)).Solid :=
  W.beadTray_solid H.b.light H.x H.s (H.D V 2).1 2 (H.loose _)

lemma inner (V) : ((tray H V (H.cuts 2)).box H.d).SeesG G i ((B).dressD V 2) :=
  (W.beadBox_captures H.b.light H.x H.s (H.D V 2).1 2 (H.loose G)).sees i

abbrev hat (g : slot H p V (H.cuts 2) ⟶ slot H p X (H.cuts 2)) :
    ((B).D V 2).finite p ⟶ ((B).D X 2).finite p :=
  (VP.eval i).map (H.record G (H.D V 2) (H.D X 2) g)

lemma brim (g : slot H p V (H.cuts 2) ⟶ slot H p X (H.cuts 2)) :
    hat H i p g = (inner H i p V).send (inner H i p X) ((Γmap g).app H.d) := by
  have cal U := W.beadBox_calibrated H.b.light H.x H.s (H.D U 2).1 2 (H.loose G)
  have e := (cal V).rel (cal X) i (RepBy.rel_send _ _ ((Γmap g).app H.d))
  exact (Category.comp_id _).symm.trans (e.trans (Category.id_comp _))

abbrev widen (b : Bead C) (V a) :=
  ((b.dressD V 2).res (b.slip V 2 a)).finite p

abbrev carve (b : Bead C) (V a) :=
  ((post b V a).res (b.slip V 2 a)).finite p

lemma lift (k : below H i p V a t) (e : H.d ≤ t) :
    (inner H i p V).send k ((Γ (slot H p V (H.cuts 2))).map (homOfLE e)) =
      widen p B V a :=
  (inner H i p V).send_raise k e

lemma wide (k : below H i p V a t) (l : below H i p X a t)
    (e : H.d ≤ t) (g : slot H p V (H.cuts 2) ⟶ slot H p X (H.cuts 2)) :
    hat H i p g ≫ widen p B X a = widen p B V a ≫ k.send l ((Γmap g).app t) := by
  rw [brim, ← lift H i p l e, ← lift H i p k e]
  have n := (Γmap g).naturality (homOfLE e)
  exact ((inner H i p V).send_comp (inner H i p X) l ..).symm.trans
    ((congrArg ((inner H i p V).send l) n.symm).trans ((inner H i p V).send_comp k l ..))

lemma index (b : Bead C) (V) (ha : 0 ≤ a) :
    (b.bill V 2 a).toFinite p ≫ widen p b V a = carve p b V a :=
  let F := Log.Raw.baseChange (C.R.af p)
  (F.map_comp ..).symm.trans (congrArg F.map (b.bill_toll V 2 ha))

lemma splice {𝒞 : Type*} [Category* 𝒞] {S T U J K L : 𝒞}
    (z : S ⟶ J) (j : S ⟶ T) (j' : J ⟶ K) (g : T ⟶ K) (m : U ⟶ L)
    {u : T ⟶ U} {u' : K ⟶ L} {d : S ⟶ U} {d' : J ⟶ L} (iso : IsIso u')
    (h : j ≫ u = d) (h' : j' ≫ u' = d') (b : g ≫ u' = u ≫ m)
    (c : z ≫ d' = d ≫ m) : z ≫ j' = j ≫ g := by
  rw [← cancel_mono u', Category.assoc, Category.assoc, h', b, c, ← h, Category.assoc]

lemma hang [Subsingleton W.α] (ha : 0 ≤ a) {ps : List (Cut W.T)}
    {key : ∀ j, WOp ((tray H V []).w j) ((tray H X []).w j)}
    (h : W.ZeroKeys key)
    (r : ((tray H V ps).box t).SeesG G i (post B V a))
    (s : ((tray H X ps).box t).SeesG G i (post B X a))
    {hv : (tray H V ps).Solid} {hx : (tray H X ps).Solid}
    (f : slot H p V ps ⟶ slot H p X ps)
    (g : slot H p V (H.cuts 2) ⟶ slot H p X (H.cuts 2))
    (hf : hv.TraceF hx f (h.tip ps p))
    (hg : (solid H V).TraceF (solid H X) g (h.tip (H.cuts 2) p)) :
    r.send s ((Γmap f).app t) ≫ ((B).bill X 2 a).toFinite p = ((B).bill V 2 a).toFinite p ≫ hat H i p g := by
  obtain rfl := cuts H i p r
  have k := packet H i p r
  have l := packet H i p s
  have : IsIso (widen p B X a) := by
    have := (B).toll_iso X 2 ha
    exact (Log.Raw.baseChange (C.R.af p)).map_isIso ((B).toll X 2 a)
  exact splice (r.send s _) (((B).bill V 2 a).toFinite p) (((B).bill X 2 a).toFinite p) (hat H i p g)
    (k.send l ((Γmap g).app t)) this (index p _ _ ha) (index p _ _ ha)
    (wide H i p k l (swell H i p r ha) g)
    (square H i p r s k l f g (h.restrict hv hx hf hg (by simp)))

end Hang
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
