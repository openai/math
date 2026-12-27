module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Scope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.ToLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.UnitStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Score

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

namespace Berth

universe b
variable {ι κ : Type*} [Finite ι] [LinearOrder ι] [Finite κ] [LinearOrder κ]
variable {T U : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {P Q : Type*} [Category.{b} P] [Category.{b} Q] [Preadditive P] [Preadditive Q]
variable {X X' : Sh ι T (Obj P)} {Y Y' : Sh κ U (Obj Q)}
variable {x x' : P} {F : P ⥤ Q} [F.Additive] {τ : TMap T U}
variable (S : Txn (Obj.change F) τ X Y) (S' : Txn (Obj.change F) τ X' Y')
variable {a a' : T} {l l' : U} (r : RepAt X a x) (r' : RepAt X' a' x')

def along (e : τ a = l) : RepAt Y l (F.obj x) :=
  e ▸ r.viaTxn S

lemma empty (e : τ a = l) :
    S.repIsoTo e r (along S r e) = Iso.refl _ := by
  subst l
  simp [along]

lemma at_inc (e : τ a = l) (e' : τ a' = l')
    (r' : RepAt X a' x') (u : a ≤ a') (w : l ≤ l') :
    (along S r e).send (along S r' e') ((Γ Y).map (homOfLE w)) =
      F.map (r.send r' ((Γ X).map (homOfLE u))) := by
  subst l l'
  exact S.viaTxn_send S _ _ (S.naturality u)

lemma at_rel (e : τ a = l) (e' : τ a' = l') {d j}
    {f : Sat X X' d} {g : Sat Y Y' j} (h : S.Rel S' f g)
    (u : a + d ≤ a') (w : l + j ≤ l') :
    (along S r e).send (along S' r' e') (g.Γ.app _ _ w) =
      F.map (r.send r' (f.Γ.app _ _ u)) := by
  subst l l'
  exact S.viaTxn_send S' _ _ (h.comm _ _ u)

lemma at_nat (e : τ a = l) (r' : RepAt X' a x')
    {f : X ⟶ X'} {g : Y ⟶ Y'} (h : S.NatRel S' f g) :
    (along S r e).send (along S' r' e) ((Γmap g).app _) =
      F.map (r.send r' ((Γmap f).app _)) := by
  subst l
  exact S.viaTxn_send S' _ _ (h _)

lemma move (e : τ a = l) {y} (s : RepAt Y l y) :
    (S.repIsoTo e r s).hom = (along S r e).send s (𝟙 _) := by
  subst l
  rw [Txn.repIsoTo_rfl,Txn.repIso_cmp]
  rfl

end Berth

variable (h u)

abbrev mic (p : I × Cab k) : (h.wx u).Step h.solo :=
  (h.wx u).spotStep p

lemma mic_word (p w) : (h.mic u p).word w = fun _ => w p :=
  funext fun _ => congrFun (WX.Step.refl_word w) p

abbrev ground (p : I × Cab k) (n : NT u s) : ScaleD s :=
  ((h.tm u n).eval p).twist

lemma ground_eq (p n) :
    (h.mic u p).tm (h.tm u n) = h.seat (h.ground u p n) := by
  erw [(h.wx u).spotStep_tm p]
  exact LegTwist.ext_eval (fun _ => rfl)

lemma ground_step (r : J → I) (hr : Lin v (u ∘ r)) (p n) :
    h.ground v p (reindexNT s r hr n) = h.ground u (row r p) n :=
  rfl

lemma ground_mono (p) {n m} (l : n ≤ m) : h.ground u p n ≤ h.ground u p m :=
  ((LegTwist.evalHom _ p).monotone' ((h.tm u).monotone l)).1

variable {h u}

abbrev Token.read {w n} (x : h.Token u w [] n) (p : I × Cab k) :
    Read h.openLock (w p) (h.ground u p n) :=
  ⟨_,Berth.along ((h.mic u p).txnToG (.clear _) x.valid (h.mic_word ..)) x.rep (h.ground_eq ..)⟩

lemma Token.read_inc {w n m} (x : h.Token u w [] n) (y : h.Token u w [] m)
    (l : n ≤ m) (p : I × Cab k) :
    (x.read p).map (y.read p) (.up _ _ (h.ground_mono _ _ l)) = (x.inc y l).raw p := by
  rw [Read.map,Licence.eval_up]
  exact congrArg (VP.eval ()).map (Berth.at_inc
    ((h.mic u p).txnToG (.clear _) x.valid (h.mic_word ..))
    x.rep (h.ground_eq ..) (h.ground_eq ..)
    y.rep ((h.tm u).monotone l) _)

lemma Token.read_cmp {w n} (x : h.Token u w [] n)
    (r : J → I) (hr : Lin v (u ∘ r)) (p : J × Cab k) :
    (x.read (row r p)).map ((x.pull r hr).read p) (.up _ _ le_rfl) =
      (x.cmp r hr).hom.raw p := by
  let s := h.step r hr
  let q := h.mic v p
  let b := h.mic u (row r p)
  let t := q.txnToG (.clear _) (x.pull r hr).valid (h.mic_word ..)
  let m := b.txnToG (.clear _) x.valid (h.mic_word ..)
  have e := Txn.repIsoTo_trans (s.txnToG (.clear _) x.valid (h.step_word ..)) t (ρ := b.tm) m
    (s.same_txnToG_trans (.clear _) q x.valid (x.pull r hr).valid (h.step_word ..) (h.mic_word ..))
    (h.step_tm ..) (h.ground_eq ..) (h.ground_eq u (row r p) n)
    x.rep (x.pull r hr).rep (Berth.along t (x.pull r hr).rep (h.ground_eq ..))
  rw [Berth.empty, Iso.refl_hom, Category.comp_id] at e
  erw [Read.map, Licence.eval_up, (Γ (h.openLock.book _)).map_id (h.seat (h.ground u (row r p) n))]
  exact congrArg (VP.eval ()).map
    (e.trans (Berth.move m x.rep (h.ground_eq u (row r p) n)
      ((x.pull r hr).read p).rep)).symm

variable (h u)
abbrev heartD (p : I × Cab k) :=
  h.ground u p (reference C.R u s)

lemma heart_low (p : I × Cab k) : h.heartD u p ≤ h.pointRef :=
  ((LegTwist.evalHom _ p).monotone' (h.heart_le u)).1

lemma heart_map (p : I × Cab k) :
    ((h.heart u).read p).map h.centerRead (.up _ _ (h.heart_low u p)) =
      (h.entry u).raw p := by
  let s := h.mic u p
  let T := s.txnToG (.clear _) (h.heart u).valid (h.mic_word ..)
  let a := h.ground_eq u p (reference C.R u _)
  let r := (h.heart u).rep
  let b := s.tm_base
  have e := T.repIsoTo_nat a b (h.heart_le u)
    (h.seat.monotone' (h.heart_low u p)) r (Berth.along T r a)
    ((h.wx u).unitRep (.clear _)) (h.solo.unitRep (.clear _))
  have m : (T.repIsoTo b ((h.wx u).unitRep _) (h.solo.unitRep _)).hom = 𝟙 _ := by
    have z := WX.rel_unit_txn T (s.pt_unit _) b.le
    exact (T.rel_repIsoTo ..).unique z
  rw [m,Category.comp_id,Berth.empty,Iso.refl_hom,Category.id_comp] at e
  rw [Read.map,Licence.eval_up]
  exact congrArg (VP.eval ()).map e.symm

structure Hatch (h : C.Covers G s) (u : I → ℝ) where
  gate : Gate (h.wx u).b ↥s
  wf : gate.WF

variable {h u}

namespace Hatch

variable (k' : h.Hatch u)
variable (p : I × Cab k) {w w' : I × Cab k → Wrd ↥s}

abbrev ps := k'.gate.cuts (h.wx u).dial

abbrev lock : h.Lock where
  gate := (h.wx u).spotGate p k'.gate
  wf := k'.wf.reindex ..

lemma key : (k'.lock p).key = k'.gate.key p :=
  Gate.key_reindex ..

lemma parallel (q : I × Cab k) : (k'.lock p).key.Parallel (k'.lock q).key := by
  rw [key,key]
  cases k'.gate <;> constructor

lemma cuts : k'.ps.map (h.mic u p).tm.cut = (k'.lock p).ps := by
  rw [mic,WX.spotStep_tm]
  exact ((h.wx u).spotGate_cuts ..).symm

lemma mic_match (w : I × Cab k → Wrd ↥s) :
    (h.mic u p).MatchTray ⟨w,k'.ps⟩ ⟨fun _ => w p,(k'.lock p).ps⟩ :=
  ⟨h.mic_word ..,(k'.cuts p).symm ▸ .refl _⟩

variable {n m : NT u s}

abbrev visit (x : h.Token u w k'.ps n) :=
  (h.mic u p).slotTxnG x.blank (WX.Tray.Solid.blank ((k'.lock p).slot _)) (k'.mic_match p w)

abbrev see (x : h.Token u w k'.ps n) : Read (k'.lock p) (w p) (h.ground u p n) :=
  ⟨_,Berth.along (k'.visit p x) x.rep (h.ground_eq ..)⟩

lemma hole (x : h.Token u w [] n) (y : h.Token u w k'.ps n) :
    (x.read p).hole (k'.see p y) = (x.proj y).raw p :=
  congrArg (VP.eval ()).map (Berth.at_nat
    ((h.mic u p).txnToG (.clear _) x.valid (h.mic_word ..))
    (k'.visit p y) x.rep (h.ground_eq ..) y.rep
    ((h.mic u p).slotTxnG_π y.blank _ (k'.mic_match p w)))

variable {d : (h.wx u).T} {f : ∀ p, WOp (w p) (w' p)}
variable (hf : (h.wx u).station.Has k'.ps d f)
  (sg : ∀ p, (f p).Single (k'.gate.key p))
  (l : h.tm u n + d ≤ h.tm u m)

def op (hf : (h.wx u).station.Has k'.ps d f)
    (sg : ∀ p, (f p).Single (k'.gate.key p))
    (l : h.tm u n + d ≤ h.tm u m) :
    Signal (k'.lock p) (w p) (h.ground u p n) (w' p) (h.ground u p m) where
  op := f p
  fee := (h.wx u).spotT p d
  sg := k'.key p ▸ sg p
  has := (h.wx u).has_spot_gate p (Budget.light_basic _) k'.wf hf
  paid := by
    erw [← h.ground_eq,← h.ground_eq]
    rw [mic, WX.spotStep_tm]
    exact ((h.wx u).spotT p).add _ _ ▸ ((h.wx u).spotT p).monotone l

lemma fly (x : h.Token u w k'.ps n) (y : h.Token u w' k'.ps m) :
    (k'.see p x).map (k'.see p y) (k'.op p hf sg l) = (x.fly y f l).raw p := by
  let a := k'.op p hf sg l
  have ma : (h.mic u p).Matches k'.ps (k'.lock p).ps f (fun _ => a.op) :=
    WX.Step.Matches.of_gate k'.wf (k'.lock p).wf sg (fun _ => a.sg)
      (fun _ => by
        change (k'.gate.key p).zone.reaxis (Function.Embedding.refl _) = (k'.lock p).key.zone
        rw [k'.key]
        cases k'.gate.key p <;> rfl) (by intros; rfl)
  have fee : a.fee ≤ (h.mic u p).tm.lin d := by rw [mic, WX.spotStep_tm]; exact le_rfl
  exact congrArg (VP.eval ()).map (Berth.at_rel
    (k'.visit p x) (k'.visit p y) x.rep y.rep (h.ground_eq ..) (h.ground_eq ..)
    (ma.rel hf a.has _ _ fee) l a.paid)

lemma same_tip (sw : Still w) (sw' : Still w') (mf : FixedMat f)
    (i : I) (x y : Cab k) :
    (k'.op (i,x) hf sg l).tip = (k'.op (i,y) hf sg l).tip :=
  Tip.eq.mpr ⟨sw.shape i x y,sw'.shape i x y,mf i x y⟩

end Hatch

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
