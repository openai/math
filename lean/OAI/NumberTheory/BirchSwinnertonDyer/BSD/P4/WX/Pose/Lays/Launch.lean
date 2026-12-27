module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Anchor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Listen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpMatch

/-!
# Coherence along steps and production of moves
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays

open P2 SharedCat Ribbon

variable {C : Context} {W V : WX C}
variable {p q : W.Pose} {p' q' : V.Pose}
variable {X Y : W.α → Ribbon}
variable (hx : p.Lays X) (hy : q.Lays Y)

section
variable (s : W.Step V) [Nonempty V.α]
variable (hx' : p'.Lays (X ∘ s.r)) (hy' : q'.Lays (Y ∘ s.r))

include hx hx' in
lemma step_root : s.e p.root = p'.root :=
  (hx.step s).toFits.root_unique hx'.toFits

include hx hx' in
lemma step_edge (j : V.α) : p.edge Y (s.r j) = p'.edge (Y ∘ s.r) j := by
  simp [Pose.edge,← hx.step_root s hx']

lemma step_charge : s.tm.lin (hx.charge hy) = hx'.charge hy' := by
  rw [charge,charge,s.tm_pole,hy.step_root s hy']
  refine congrArg _ (Ctrl.ext (funext fun j => ?_))
  simp [ticket_apply,hx.step_edge s hx']

include hx hx' in
lemma step_gate (j) :
    ((hy.gate p).key (s.r j)).reaxis s.e = (hy'.gate p').key j := by
  by_cases e : p.root = q.root
  · rw [hy.gate_same _ e,hy'.gate_same _ (by rw [← hx.step_root s hx',e,hy.step_root s hy'])]
    rfl
  have e' : p'.root ≠ q'.root := by
    rw [← hx.step_root s hx',← hy.step_root s hy']
    exact s.e.injective.ne e
  rw [gate,gate,(hy.edge p).gate_move e,(hy'.edge p').gate_move e']
  simp [hx.step_edge s hx',hx.step_root s hx',hy.step_root s hy']

include hx hy hx' hy' in
lemma step_go_mat (j) (l : Nat.Primes) (g : V.I → GQ) :
    (p.go q X Y (s.r j)).mat l (g ∘ s.e) =
      (p'.go q' (X ∘ s.r) (Y ∘ s.r) j).mat l g := by
  rw [go,go,Spoke.mat_go,Spoke.mat_go,Function.comp_apply,Function.comp_apply,
    hy.step_root s hy',hx.step_root s hx']
  rfl

variable [Nonempty W.α]

lemma rel_go (hs : ∀ i, (X i).Switch (Y i))
    (m : s.MatchTray hx.box.toTray hx'.box.toTray)
    (n : s.MatchTray hy.box.toTray hy'.box.toTray) :
    (SheetTx s hx hx' m).Rel (SheetTx s hy hy' n)
      (hx.goSat hy (fun i => (hs i).star))
      (hx'.goSat hy' (fun _ => (hs _).star)) := by
  have h := (Step.Matches.of_works (hx.go_works hy hs)
    (hx'.go_works hy' (fun _ => hs _))
    (hx.step_gate hy s hx' hy')
    (fun _ _ _ _ => heq_of_eq (hx.step_go_mat hy s hx' hy' ..).symm)).restrict
      (W.station.restr (hx.gate_cuts_sub _ hy (hs Classical.ofNonempty).star))
      (V.station.restr (hx'.gate_cuts_sub Classical.ofNonempty hy' (hs _).star))
  have t : s.MatchTray ⟨hx.box.w,hy.box.ps⟩ ⟨hx'.box.w,hy'.box.ps⟩ := ⟨m.w,n.ps⟩
  exact (h.rel (hx.go_has hy hs) (hx'.go_has hy' (fun _ => hs _))
    t n (hx.step_charge hy s hx' hy').ge).prepend
    (s.natRel_res hx.records.valid.blank hx'.records.valid.blank m _ _ t _ _)

end

private lemma rel_sendWord (s : W.Step V) {A B : W.Tray} {A' B' : V.Tray}
    (a : A.Blank) (b : B.Blank) (a' : A'.Blank) (b' : B'.Blank)
    (m : s.MatchTray A A') (n : s.MatchTray B B')
    (w : A.w = B.w) (w' : A'.w = B'.w) (r r') :
    (s.slotTxnG a a' m).NatRel (s.slotTxnG b b' n)
      (sendWord w (QSlot.res _ _ _ r))
      (sendWord w' (QSlot.res _ _ _ r')) := by
  obtain ⟨_,_⟩ := B
  obtain ⟨_,_⟩ := B'
  cases w
  cases w'
  exact s.natRel_res a a' m b b' n r r'

lemma rel_resSat (s : W.Step V)
    {X' Y' : V.α → Ribbon} {hx' : p'.Lays X'} {hy' : q'.Lays Y'}
    (m : s.MatchTray hx.box.toTray hx'.box.toTray)
    (n : s.MatchTray hy.box.toTray hy'.box.toTray) (le le' w w') :
    (SheetTx s hx hx' m).Rel (SheetTx s hy hy' n)
      (hx.resSat hy le w) (hx'.resSat hy' le' w') :=
  (rel_sendWord s _ _ _ _ m n w w' _ _).ofNat

lemma kit_go [Nonempty W.α] (hs : ∀ i, (X i).Switch (Y i)) :
    Kit hx hy (fun i => .switch (X i) (Y i)) (hx.goSat hy fun i => (hs i).star) :=
  ⟨hx.funded_switch hy (fun i => (hs i).star), hx.paid_go hy hs⟩

lemma produce_go [Nonempty W.α] (hs : ∀ i, (X i).Switch (Y i)) :
    Produces hx hy (fun i => .switch (X i) (Y i)) (hx.goSat hy fun i => (hs i).star)
      (fun i => signal (X i) (Y i) (identity _ _)) := by
  refine (hx.kit_go hy hs).produce (fun i => (hs i).star) ?_
  intro i _ _ _ _ e _ _ x y _ _
  exact ⟨_,_,x.kit_go y (fun _ => hs i),hx.rel_go hy e.step x y hs,
    fun _ h {_ _} _ lt => h.column_go (hs i) lt⟩

section
variable [Nonempty W.α] (v : W.Plc) (h : ∀ i, (X i).Reset (Y i) (v i))

abbrev resetStem :=
  hx.resSat hy (fun i => (h i).star.le) (hx.w_eq hy (fun i => (h i).word))

lemma kit_reset : Kit hx hy (fun i => .reset (X i) (Y i) (v i)) (hx.resetStem hy v h) :=
  ⟨hx.funded_reset hy v, hx.paid_reset hy h⟩

lemma produce_reset :
    Produces hx hy (fun i => .reset (X i) (Y i) (v i)) (hx.resetStem hy v h)
      (fun i => signal (X i) (Y i) (identity _ _)) := by
  refine (hx.kit_reset hy v h).produce (fun i => (h i).star.le) ?_
  intro i V _ _ _ e _ _ x y a b
  cases x.same_canon y a b (fun _ => (h i).star)
  let v' := Places.const V.b.u (v i)
  exact ⟨_,_,x.kit_reset y v' (fun _ => h i),
    fun m n => hx.rel_resSat hy e.step m n _ _ _ _,
    fun _ g {_ _} _ lt => g.column_reset v' (fun _ => h i) (h i).star.le (x.w_eq y (fun _ => (h i).word)) lt rfl⟩

end

section

variable {x y : W.α → Wrd Unit}
variable (tx : p.Lays (fun i => (X i).tag (x i)))
variable (ty : p.Lays (fun i => (X i).tag (y i)))
variable {f : ∀ i, Matrix (y i).ι (x i).ι ℤ}

lemma kit_unary : Kit tx ty (fun _ => .free) (tx.unarySat ty f) := by
  refine ⟨W.funded_free, fun {a b} pay => .nonneg _ ?_⟩
  rw [sub_zero]
  exact ty.gain_self pay

lemma produce_unary
    (hf : ∀ i, Wrd.Unary (x i) (y i) (f i))
    (loc : W.station.Works .glob 0 (p.unary f)) :
    Produces tx ty (fun _ => .free) (tx.unarySat ty f)
      (fun i => color ((X i).tag (x i)) ((X i).tag (y i)) (f i)) := by
  refine (tx.kit_unary ty).produce (fun _ => le_rfl) ?_
  intro i V _ _ _ e q _ x' y' a b
  cases x'.same_canon y' a b (fun _ => rfl)
  have u := (hf i).ctrl V.b.u
  refine ⟨_,_,x'.kit_unary y' (f := fun _ => f i), ?_, fun _ g {_ _} _ lt => g.column_unary u lt⟩
  intro m n
  have wp : V.station.Works .glob 0 (q.unary (x := fun _ => x i) (y := fun _ => y i) (fun _ => f i)) :=
    u.works (Log.Budget.light_finite _) _
  have z := Step.Matches.of_works (s := e.step) loc wp (fun _ => rfl) (fun _ _ _ _ => HEq.rfl)
  exact (z.restrict
    (W.station.restr (List.nil_subset _))
    (V.station.restr (List.nil_subset _))).rel
    (tx.has_of_glob loc.has) (x'.has_of_glob wp.has) m n (by simp)

end

section Bare
open _root_.CategoryTheory CategoryTheory

private lemma erased {I : Type} (a b : I) (w : Spoke) (z : a = b → w = 0)
    (x : Wrd Unit) (h : x.reaxis (fun _ => a) = x.reaxis (fun _ => b)) :
    w.charge x = 0 ∧ ∀ p (g : I → GQ), x.coeff.act p (g b / g a) = 1 := by
  induction x with
  | base => exact ⟨rfl,fun _ _ => rfl⟩
  | ins v i c =>
    have e : a = b := congrArg Prod.fst (WW.atom_inj h).2
    simp [e,z e]
    exact fun p => (v.coeff.act p).map_one
  | mul x y i j =>
    rw [WW.reaxis_mul, WW.reaxis_mul] at h
    obtain ⟨s,t⟩ := WW.prod_inj h
    refine ⟨by rw [Spoke.charge_mul,(i s).1,(j t).1,add_zero],fun p g => ?_⟩
    exact ((congrArg₂ (Matrix.kroneckerMap (· * ·)) ((i s).2 p g) ((j t).2 p g))).trans
      Matrix.one_kronecker_one

private lemma erased₂ {I : Type} (a b : I) (w : Spoke) (z : a = b → w = 0)
    (x y : Wrd Unit) (h : x.reaxis (fun _ => a) = y.reaxis (fun _ => b)) :
    w.charge x = 0 ∧ ∀ (p : Nat.Primes) g, ((w.go a b x y).op.mat p g) ≍
      (1 : Matrix x.ι x.ι ℤ_[p]) := by
  have t := congrArg (WW.reaxis (fun _ => ())) h
  rw [WW.reaxis_reaxis,WW.reaxis_reaxis] at t
  obtain rfl : x = y := x.reaxis_id.symm.trans (t.trans y.reaxis_id)
  obtain ⟨e,t⟩ := erased a b w z x h
  refine ⟨e, fun p g => heq_of_eq ?_⟩
  rw [Spoke.mat_go,t,align_self,Matrix.castInt_one,Matrix.one_mul]

private lemma via_identity {x y : W.α → Wrd W.I} {d k} {f : ∀ i, WOp (x i) (y i)}
    (e : x = y) (h : W.station.Works k d f) (ed : d = 0)
    (hm : ∀ i (p : Nat.Primes) g, (f i).mat p g ≍ (1 : Matrix (x i).ι (x i).ι ℤ_[p]))
    {qs} (s : W.station.Slot qs y)
    (sub : W.station.Restr (k.cuts W.dial) qs) {A} (i : A ⟶ W.limb x qs) :
    (W.realize qs d f).prepend i ≍ Sat.ofNat (sendWord e i) := by
  subst y d
  have a := h.has.src
  have m : W.station.eval (k.cuts W.dial) 0 f = Sat.id _ :=
    (h.has.eval_eq h.single h.wf a.id (by simp) (fun i p g _ => eq_of_heq (hm i p g))).trans a.eval_id
  apply heq_of_eq
  have z : W.realize qs 0 f = Sat.id _ :=
    (h.has.eval_descend s s sub).symm.trans
      ((congrArg (fun t => Sat.descend t (s.restr sub) (s.restr sub)) m).trans (Sat.descend_id _))
  rw [z]
  rfl

lemma charge_zero (w : hx.box.w = hy.box.w) : hx.charge hy = 0 := by
  have : hx.ticket hy = 0 := Ctrl.ext (funext fun i =>
    (erased₂ _ _ _ (hy.edge_zero i) (X i).coeff (Y i).coeff (congrFun w i)).1)
  rw [charge,this,map_zero]

lemma bare_heq [Nonempty W.α] (w : hx.box.w = hy.box.w)
    (hs : ∀ i, (X i).Switch (Y i)) :
    hx.goSat hy (fun i => (hs i).star) ≍ hx.resSat hy (fun i => (hs i).star) w :=
  via_identity w (hx.go_works hy hs) (hx.charge_zero hy w)
    (fun i => (erased₂ _ _ _ (hy.edge_zero i) (X i).coeff (Y i).coeff (congrFun w i)).2)
    hy.solid
    (W.station.restr (hx.gate_cuts_sub _ hy (hs Classical.ofNonempty).star))
    (hx.first hy (fun i => (hs i).star))

variable {hx hy}

lemma Sail.heq {d d'} {f : Sat hx.sys hy.sys d} {g : Sat hx.sys hy.sys d'} {r t}
    (h : hx.Sail hy r t f) (e : d = d') (u : f ≍ g) :
    hx.Sail hy r t g := by subst d'; exact eq_of_heq u ▸ h

end Bare
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays
