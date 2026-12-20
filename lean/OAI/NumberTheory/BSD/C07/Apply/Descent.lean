module

public import OAI.NumberTheory.BSD.C04.RF.Stage
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.Cat.Link
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Arrow
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.C07.Spin.Visitor
public import OAI.NumberTheory.BSD.C04.Packet.Sys
public import OAI.NumberTheory.BSD.C04.RF.Map
import OAI.NumberTheory.BSD.Cat.LinkCoherence
import OAI.NumberTheory.BSD.C07.Spin.Action
import OAI.NumberTheory.BSD.Cat.Sq
import OAI.NumberTheory.BSD.Cat.LinkCut

noncomputable section

namespace OAI.NumberTheory.BSD.C07.Apply
open ShaFiniteness Stage Obj Function AC

section Lift

variable {A : AC} [A.Tensor] [A.RFExact] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
  {X Y : (rfStage V).Obj} {D : Stage}
  {F : AddFun A.G D} [F.Exact] [F.Faithful]
  {x y : RV → D.Obj}
  {l : ∀ i, F.Link (X.rf.obj i).fiber (x i)}
  {m : ∀ i, F.Link (Y.rf.obj i).fiber (y i)}

public theorem lift [SlotAPI] (f : ∀ i, x i ⟶ₒ y i)
    (comm : ∀ {i j} (e : REdge pr i j),
      f j ∘ₒ (l i).map (l j) (X.rf.map e).fiber =
        (m i).map (m j) (Y.rf.map e).fiber ∘ₒ f i)
    (tape : ∀ w, ∃ t : X.rf.tape w ⟶ᵦ Y.rf.tape w,
      (l _).relHom (m _) t.fiber (f (.tape w))) :
    ∃ g : X ⟶ₒ Y, ∀ i, (l i).relHom (m i) (g.rf.app i).fiber (f i) := by
  choose t ht using tape
  have natTape p {a b} (h : a ≤ b) :
      t b ∘ᵦ X.rf.trad p h = Y.rf.trad p h ∘ᵦ t a := by
    refine Bundle.Hom.ext_fiber ?_
    exact (((ht _).comp ((l _).rel_map _ _)).eq_iff
      (((m _).rel_map _ _).comp (ht _))).mp (comm (.rad none ⟨p,h⟩))
  let T : X.rf.tapeRad ⟶ᴰ Y.rf.tapeRad := .ofRad t natTape
  have preserves B w :
      (t w).fiber.map (X.rf.eval B w).fiber.ker ≤ (Y.rf.eval B w).fiber.ker := by
    rw [← (ht w).map_le_iff (((l _).rel_map (l _) _).ker) (((m _).rel_map (m _) _).ker)]
    exact (Sq.mk (comm (.eval B w))).flip.map_ker_le
  obtain ⟨g, hg⟩ := X.rfFull.extend_tape Y.rfPre T
    (fun B => Filter.Eventually.of_forall (preserves B))
  refine ⟨ofRFHom _ _ g, fun i => ?_⟩
  rw [rf_ofRFHom]
  change (l i).map (m i) (g.app i).fiber = f i
  have both {i j} (e : REdge pr i j) :
      (l j).map (m j) (g.app j).fiber ∘ₒ (l i).map (l j) (X.rf.map e).fiber =
        (m i).map (m j) (Y.rf.map e).fiber ∘ₒ (l i).map (m i) (g.app i).fiber := by
    rw [← AddFun.Link.map_comp, ← AddFun.Link.map_comp]
    exact congrArg _ (congrArg Bundle.Hom.fiber (g.natural e))
  have eqTape w :
      (l _).map (m _) (g.app (.tape w)).fiber = f (.tape w) := by
    change (l _).map (m _) (g.tapeRad.app w).fiber = _
    rw [hg]
    exact (ht w).eq
  rcases i with ⟨_ | B, w⟩
  · exact eqTape _
  let b := max w B.m
  have eq : (l _).map (m _) (g.app (.slot B b)).fiber = f (.slot B b) := by
    have surj : Surjective ((l _).map (l _) (X.rf.map (.eval B b)).fiber) :=
      (l _).map_surjective _ (X.rfPre.eval_fiber_surjective (le_max_right ..))
    apply (Hom.cancel_right surj).mp
    rw [both, comm, eqTape]
  obtain ⟨p⟩ := V.exists_prime
  let e : REdge pr (.slot B w) (.slot B b) := .rad _ ⟨p, le_max_left ..⟩
  have inj : Injective ((m _).map (m _) (Y.rf.map e).fiber) :=
    (m _).map_injective _ (Y.rfPre.sharp B p _).bijective.1
  apply (Hom.cancel_left inj).mp
  rw [← both, ← comm, eq]

end Lift

open Spin
open RankCircuits.EC (Geo)

/-! ## Links taking one more step -/

section

variable {C D E : Stage} {F : AddFun C D} (H : AddFun D E)
variable {X Y : C.Obj} {X' Y' : D.Obj}

/-- Start with a link over F. Complete it to the root link over HF. -/
@[expose] public def rail (l : F.Link X X') :
    H.Link X' ((H.comp F).obj X) :=
  ((H.comp F).root X).factor l

public theorem rail_comp (l : F.Link X X') :
    (rail H l).comp l = (H.comp F).root X :=
  AddFun.Link.factor_comp ..

variable {l : F.Link X X'} {m : F.Link Y Y'}

public theorem rail_hom {f f'} (h : l.relHom m f f') :
    (rail H l).relHom (rail H m) f' ((H.comp F).map f) := by
  have := h.trans ((rail H l).rel_map (rail H m) f')
  rw [rail_comp, rail_comp] at this
  exact this.eq.symm.trans ((H.comp F).root_rel_map f).eq

public theorem rail_cut [H.RExact] {W W'} (h : l.relCut W W') :
    (rail H l).relCut W' ((H.comp F).cut W) := by
  have := h.trans ((rail H l).rel_cut W')
  rw [rail_comp] at this
  exact this.eq.symm.trans ((H.comp F).root_rel_cut W).eq

public theorem rail_iso :
    (rail H l).iso = H.mapIso l.iso.symm := by
  rw [H.mapIso_symm]
  rfl

end

private lemma rail_bundle {S T : AC} {D : Stage} {F : AC.Map S T} (H : AddFun T.G D)
    {X Y : S.Bundle} {X' Y' : T.Bundle}
    (l : F.Link X X') (m : F.Link Y Y') (f : F.bundle X ⟶ᵦ F.bundle Y) :
    ∃ g : X' ⟶ᵦ Y', (rail H l.fiber).relHom (rail H m.fiber) g.fiber (H.map f.fiber) := by
  refine ⟨m.iso.hom ∘ᵦ f ∘ᵦ l.iso.symm.hom, (AddFun.Link.relHom_iff _ _).mpr ?_⟩
  rw [rail_iso, rail_iso]
  change H.map m.fiber.iso.symm.hom ∘ₒ H.map (m.fiber.iso.hom ∘ₒ f.fiber ∘ₒ l.fiber.iso.symm.hom) =
    H.map f.fiber ∘ₒ H.map l.fiber.iso.symm.hom
  rw [← H.map_comp, ← H.map_comp, ← Hom.assoc, Iso.symm_hom_comp, Hom.id_comp]

variable [RFClosed] {S T U : ArithSys} {V : Visit S T U} {E : Geo}

/-- The new Voice gives the desired generic actions at all vertices. -/
public structure Sings (m : Motion V.g)
    {X : ℚ → (S.R E).Obj} {X' : ℚ → (T.R E).Obj}
    (p : Set ℚ) (l : ∀ d, V.map.DLink (X d).rf (X' d).rf)
    (v : GVoice X) (v' : Voice X') : Prop where
  good : V.Good E m
  source : v.Valid E (S.kRF E) x p
  rel (i) {d d' s} (hd : d ∈ p) (hd' : d' ∈ p) (hs : s ∈ marks E (x.w (d'-d))) :
    (rail V.inc.F.G ((l d).app i).fiber).relHom (rail V.inc.F.G ((l d').app i).fiber)
      ((rfG _ i).map (v'.op d d' s)) ((m.run p (v.push (rfG _ i))).op d d' s)

variable {X Y : ℚ → (S.R E).Obj} {X' Y' : ℚ → (T.R E).Obj}
variable {p q : Set ℚ} {m : Motion V.g}
variable {v : GVoice X} {w : GVoice Y} {v' : Voice X'} {w' : Voice Y'}
variable {l : ∀ d, V.map.DLink (X d).rf (X' d).rf}
variable {k : ∀ d, V.map.DLink (Y d).rf (Y' d).rf}

public lemma vertex (hv : v.Valid E (S.kRF E) x p) (i) :
    (v.push (rfG _ i)).Valid E S.k.G.toScalars x p :=
  hv.push (S.k.linear_rfG _ _)

private lemma edge {i j} (e : REdge (goodPrimes E) i j) :
    (v.push (rfG _ i)).Intertwines (v.push (rfG _ j)) E x p
      (fun d => ((X d).rf.map e).fiber) where
  voice := by
    intro d _ d' _ s _
    exact congrArg Bundle.Hom.fiber ((v.op d d' s).rf.natural e).symm
  gate A d _ :=
    ⟨congrArg Bundle.Hom.fiber ((v.gate A d).rf.natural e).symm⟩

private lemma exists_arrow [SlotAPI] (hm : V.Good E m)
    (hv : v.Valid E (S.kRF E) x p)
    {d d' s} (hd : d ∈ p) (hd' : d' ∈ p) (hs : s ∈ marks E (x.w (d'-d))) :
    ∃ f : X' d ⟶ₒ X' d', ∀ i,
      (rail V.inc.F.G ((l d).app i).fiber).relHom (rail V.inc.F.G ((l d').app i).fiber)
        ((rfG _ i).map f) ((m.run p (v.push (rfG _ i))).op d d' s) := by
  have := V.inc.F.G.faithful_of_vol
  refine lift _ ?_ ?_
  · intro i j e
    rw [(rail_hom _ ((l d).arrow e).fiber).eq, (rail_hom _ ((l d').arrow e).fiber).eq]
    exact ((hm.valid.natural (vertex hv i) (vertex hv j) le_rfl (edge e)).voice hd hd' hs).symm
  · intro w
    obtain ⟨t,ht⟩ := hm.integral _ (fun d => (X d).rfPre.tape_neutral w)
      (vertex hv (.tape w))
      (fun _ _ _ _ _ _ => ⟨_,rfl⟩) (fun _ _ _ => ⟨_,rfl⟩) d hd d' hd' s hs
    rw [← ht]
    exact rail_bundle ..

public lemma exists_sings [SlotAPI] (hm : V.Good E m)
    (hv : v.Valid E (S.kRF E) x p) :
    ∃ v', Sings m p l v v' := by
  choose! op hop using fun d d' s hd hd' hs =>
    exists_arrow (d := d) (d' := d') (s := s) (l := l) hm hv hd hd' hs
  exact ⟨⟨op⟩,hm,hv,fun i _ _ _ hd hd' hs => hop _ _ _ hd hd' hs i⟩

namespace Sings

variable (h : Sings m p l v v')
include h

public theorem valid [MarkAPI] : v'.Valid E (T.kRF E) x p := by
  have := V.inc.F.G.faithful_of_vol
  let i := RV.tape 1
  apply Voice.Valid.of_push _ (T.k.linear_rfG _ i)
  apply Voice.Valid.of_push _ V.inc.linear.G
  have inter : ((v'.push (rfG _ i)).push V.inc.F.G).Intertwines
      (m.run p (v.push (rfG _ i))) E x p
      (fun d => (rail V.inc.F.G ((l d).app i).fiber).iso.hom) := by
    intro d hd d' hd' s hs
    exact (h.rel _ hd hd' hs).sq.w
  exact (h.good.valid.maps (vertex h.source i)).voice.of_intertwines inter.inv
    (fun _ _ => Iso.bijective _)

public theorem respects (i)
    {f : ∀ d, (rfG _ i).obj (X d) ⟶ₒ (rfG _ i).obj (X d)}
    {f' : ∀ d, (rfG _ i).obj (X' d) ⟶ₒ (rfG _ i).obj (X' d)}
    (rel : ∀ d ∈ p, ((l d).app i).fiber.relHom ((l d).app i).fiber (f d) (f' d))
    (hf : (v.push (rfG _ i)).Intertwines (v.push (rfG _ i)) E x p f) :
    (v'.push (rfG _ i)).Intertwines (v'.push (rfG _ i)) E x p f' := by
  have := V.inc.F.G.faithful_of_vol
  intro d hd d' hd' s hs
  have hh := h.rel i hd hd' hs
  exact (((rail_hom _ (rel d' hd')).comp hh).eq_iff (hh.comp (rail_hom _ (rel d hd)))).mp
    ((h.good.valid.natural (vertex h.source i) (vertex h.source i) le_rfl hf).voice hd hd' hs)

public theorem shift (hw : Sings m q k w w')
    {r : ℚ} {f : ∀ d, X d ⟶ₒ Y (d+r)} {f' : ∀ d, X' d ⟶ₒ Y' (d+r)}
    (hpq : ∀ d ∈ p, d+r ∈ q)
    (rel : ∀ d ∈ p, (l d).relHom (k (d+r)) (f d).rf (f' d).rf)
    (hf : v.Intertwines (w.shift r) E x p f) :
    v'.Intertwines (w'.shift r) E x p f' := by
  have := V.inc.F.G.faithful_of_vol
  let i := RV.tape 1
  intro d hd d' hd' s hs
  apply (rfG _ i).injective_map
  rw [AddFun.map_comp, AddFun.map_comp]
  have hs' : s ∈ marks E (x.w (d'+r-(d+r))) := by rwa [add_sub_add_right_eq_sub]
  exact (((rail_hom _ (rel d' hd' i).fiber).comp (h.rel i hd hd' hs)).eq_iff
    ((hw.rel i (hpq _ hd) (hpq _ hd') hs').comp (rail_hom _ (rel d hd i).fiber))).mp
    ((h.good.valid.natural_shift (vertex h.source i) (vertex hw.source i) hpq
      (hf.push _)).voice hd hd' hs)

end Sings

/-- Vertex image of a gated duet. -/
private def push {Z : ℚ → ℚ → (S.R E).Obj} (u : GDuet Z) (i) :
    GDuet (fun d e => (rfG _ i).obj (Z d e)) where
  toDuet := u.toDuet.push (rfG _ i)
  gate A d e := (rfG _ i).map (u.gate A d e)

public theorem concurrent [MarkAPI] {n : Motion V.g}
    {Z : ℚ → ℚ → (S.R E).Obj} {Z' : ℚ → ℚ → (T.R E).Obj}
    {L : ∀ d e, V.map.DLink (Z d e).rf (Z' d e).rf}
    (hc : m.Concurrent n E S.k.G.toScalars U.k.G.toScalars)
    {u : GDuet Z} {u' : Duet Z'}
    (hu : u.toDuet.Valid E (S.kRF E) x x p q)
    (ha : ∀ e ∈ q, Sings m p (L · e) (u.va e) (u'.a e))
    (hb : ∀ d ∈ p, Sings n q (L d) (u.vb d) (u'.b d)) :
    u'.Valid E (T.kRF E) x x p q := by
  have := V.inc.F.G.faithful_of_vol
  let i := RV.tape 1
  have hv : (push u i).Valid E S.k.G.toScalars x x p q :=
    .mk' hu.pne hu.qne (fun e he => vertex (ha e he).source i)
      (fun d hd => vertex (hb d hd).source i) (hu.push (S.k.linear_rfG _ i)).comm
  refine ⟨hu.pne,hu.qne,fun he => (ha _ he).valid,fun hd => (hb _ hd).valid,?_⟩
  intro d d' e e' s t hd hd' he he' hs ht
  apply (rfG _ i).injective_map
  rw [AddFun.map_comp, AddFun.map_comp]
  exact ((((ha _ he').rel i hd hd' hs).comp ((hb _ hd).rel i he he' ht)).eq_iff
    (((hb _ hd').rel i he he' ht).comp ((ha _ he).rel i hd hd' hs))).mp
    ((hc hv).duet.comm hd hd' he he' hs ht)

/-! ## Applying naturality to packets -/

omit [RFClosed] in
public lemma sq_eq {C : Stage} {S T S' T' : C.Obj} {l : S ⟶ₒ S'} {r : T ⟶ₒ T'}
    {a b : S ⟶ₒ T} {a' b' : S' ⟶ₒ T'}
    (hr : Injective r) (ha : Sq l r a a') (hb : Sq l r b b') (h : a' = b') :
    a = b :=
  (Hom.cancel_left hr).mp (by rw [ha.w,h,hb.w])

omit [RFClosed] in
public lemma valid_sub {C : Stage} {K : C.Scalars Kalg} {i : Axis}
    {X Y : ℚ → C.Obj} {v : GVoice X} {w : GVoice Y}
    (hv : v.Valid E K i p)
    (hw : w.toVoice.Valid E K i q)
    (hq : q ⊆ p)
    {f} (hf : w.Intertwines v E i q f) (inj : ∀ d ∈ q, Injective (f d)) :
    w.Valid E K i q where
  voice := hw
  idem A d hd := sq_eq (inj _ hd)
    ((hf.gate A hd).horiz (hf.gate A hd)) (hf.gate A hd) (hv.idem A (hq hd))
  comm A B d hd := sq_eq (inj _ hd)
    ((hf.gate B hd).horiz (hf.gate A hd))
    ((hf.gate A hd).horiz (hf.gate B hd)) (hv.comm A B (hq hd))
  gate A := by
    intro d hd d' hd' s hs
    exact sq_eq (inj _ hd') ((hf.voice.sq hd hd' hs).horiz (hf.gate A hd'))
      ((hf.gate A hd).horiz (hf.voice.sq hd hd' hs)) (hv.gate A (hq hd) (hq hd') hs)

omit [RFClosed] in
private lemma tail {C D : Stage} {K : C.Scalars Kalg} {L : D.Scalars Kalg}
    {F : AddFun C D} [F.LExact] [F.RExact] {m : Motion F}
    (hm : m.Valid E K L)
    {X : ℚ → C.Obj} {v : GVoice X} (hv : v.Valid E K x p)
    {W : ∀ d, (X d).Cut}
    (ht : v.toVoice.HasTail E K x p W)
    (hg : ∀ A, ∀ d ∈ p, (v.gate A d).map (W d) ≤ W d)
    {d d' s} (hd : d ∈ p) (le : d ≤ d') (hs : s ∈ marks E (x.w (d'-d))) :
    ((m.run p v).op d d' s).map (F.cut (W d)) ≤ F.cut (W d') := by
  obtain ⟨q,hq,hbot,w,hw,hi⟩ := ht
  by_cases h : d ∈ q
  swap; · rw [hbot _ hd h, F.cut_bot, Hom.map_bot]; exact bot_le
  classical
  let u : GVoice (fun d => (W d).sub) :=
    ⟨w, fun A d => if hd : d ∈ p then (v.gate A d).subMap _ _ (hg A d hd) else 0⟩
  have hf : u.Intertwines v E x q (fun d => (W d).incl) :=
    ⟨hi, fun _ _ hd => by simp only [u, dite_eq_left (hq hd)]; exact ⟨rfl⟩⟩
  have hn := hm.natural (valid_sub hv hw hq hf (fun _ _ => Cut.incl_injective _)) hv hq hf
  have := (hn.voice.sq h (hw.upper le h) hs).map_range_le
  rwa [← F.cut_range, ← F.cut_range, Cut.range_incl, Cut.range_incl] at this

public theorem Sings.tail_map (h : Sings m p l v v') (i)
    {W : ∀ d, ((rfG _ i).obj (X d)).Cut}
    {W' : ∀ d, ((rfG _ i).obj (X' d)).Cut}
    (ht : (v.push (rfG _ i)).toVoice.HasTail E S.k.G.toScalars x p W)
    (hg : ∀ A, ∀ d ∈ p, ((rfG _ i).map (v.gate A d)).map (W d) ≤ W d)
    (rel : ∀ d ∈ p, ((l d).app i).fiber.relCut (W d) (W' d))
    {d d' s} (hd : d ∈ p) (le : d ≤ d') (hs : s ∈ marks E (x.w (d'-d))) :
    ((rfG _ i).map (v'.op d d' s)).map (W' d) ≤ W' d' := by
  have := V.inc.F.G.faithful_of_vol
  have : V.g.LExact := inferInstanceAs ((V.inc.F.G.comp V.map.G).LExact)
  have : V.g.RExact := inferInstanceAs ((V.inc.F.G.comp V.map.G).RExact)
  have hd' := h.source.voice.upper le hd
  exact ((h.rel i hd hd' hs).map_le_iff (rail_cut _ (rel d hd)) (rail_cut _ (rel d' hd'))).mp
    (tail h.good.valid (vertex h.source i) ht hg hd le hs)

end OAI.NumberTheory.BSD.C07.Apply
