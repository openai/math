module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Heel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.RelThrough
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat BSD.Bound
open Real QSlot Time LegTwist
open scoped Cut

/-!
# The returning test

For an incoming voyage the transfer is in the other direction
(`helm`: from y to x). We need it monic and also need to lift
sections through it, at a price.
-/

/-! ## Tools for lifted and zero price tests -/

section
variable {I T A : Type*} [Finite I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] [Category* A] [Abelian A]
    {X : Deck T (Chart I ⥤ A)} {ps qs : List (Cut T)} {d : T}
    {p q : Cut T} {Y Z : Sh I T A}

/-- The price increase on bare sections, dropped to the slot. -/
abbrev paidDrop (X : Deck T (Chart I ⥤ A)) (ps) (p : Cut T) (d) :=
  Probe.rhs (X.drop (Press.nil (ps:=ps)))
    (le_add_of_nonneg_right (a:=d) p.property)

/-- Mono detection on sections. -/
abbrev Peek (X : Deck T (Chart I ⥤ A)) (e : Press ps qs) (d) :=
  Mono (send (X.drop e) d)

def Carries (r : Y ⟶ X.slot ps) {d e : T} (l : d ≤ e) : Prop :=
  ∃ f, f ≫ send r e = Probe.rhs (X.drop .nil) l

/-- It factors on sections. -/
def Liftable (r : Y ⟶ X.slot ps) (p : Cut T) (d : T) : Prop :=
  Carries r (le_add_of_nonneg_right (a:=d) p.property)

def Drowned (X : Deck T (Chart I ⥤ A)) (ps : List (Cut T)) (p : Cut T) (d : T) : Prop :=
  paidDrop X ps p d = 0

lemma paidDrop_chain (e : Press ps qs) :
    paidDrop X ps p d ≫ send (X.drop e) _ = paidDrop X qs p d := by
  rw [paidDrop,Probe.rhs,Category.assoc,send_naturality,send_comp_assoc,X.chain]

variable {r : Y ⟶ X.slot ps} {s : Z ⟶ X.slot ps}

lemma Liftable.raise (h : Liftable r p d) (l : p ≤ q) : Liftable r q d := by
  obtain ⟨f,h⟩ := h
  refine ⟨f ≫ (Γ Y).map (homOfLE (add_le_add le_rfl l)), ?_⟩
  rw [Category.assoc,send_naturality,← Category.assoc,h,
    Probe.rhs,Category.assoc,← Functor.map_comp]
  rfl

lemma Liftable.after (h : Liftable r p d)
    {u : Y ⟶ Z} (e : u ≫ s = r) :
    Liftable s p d :=
  let ⟨f,h⟩ := h
  ⟨f ≫ send u _, by rw [Category.assoc,send_comp,e,h]⟩

lemma Liftable.before (h : Liftable r p d)
    {u : Z ⟶ Y} (e : u ≫ r = s) (iso : IsIso u) :
    Liftable s p d :=
  h.after (u:=inv u) (by rw [← e, IsIso.inv_hom_id_assoc])

lemma Liftable.drown (h : Liftable r p d)
    {e : Press ps qs} (z : r ≫ X.drop e = 0) :
    Drowned X qs p d := by
  obtain ⟨f,h⟩ := h
  rw [Drowned,← paidDrop_chain e,paidDrop,← h,Category.assoc,send_comp,z,send,Γmap_zero]
  exact comp_zero

lemma Drowned.detect (h : Drowned X qs p d)
    {e : Press ps qs} (det : Peek X e (d+p.val)) :
    Drowned X ps p d := by
  let : Mono (send (X.drop e) _) := det
  rw [Drowned,← cancel_mono (send (X.drop e) _),paidDrop_chain,zero_comp]
  exact h

end

section
variable {I T A : Type*} [Finite I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] [Category* A] [Abelian A]
    {X Y : Deck T (Chart I ⥤ A)} {ps qs : List (Cut T)} {d d' : T}
    {r : Y.slot ps ⟶ X.slot ps} {e : Press ps qs}
    {s : X.slot qs ⟶ Y.slot qs}

lemma Peek.mono (det : Peek Y e d)
    (rt : skim e r ≫ s = 𝟙 _) :
    Mono (send r d) := by
  refine @mono_of_mono _ _ _ _ _ _ (send (X.drop e ≫ s) d) ?_
  rw [send_comp,← skim_drop_assoc,rt,Category.comp_id]
  exact det

lemma Peek.factor (det : Peek X e d')
    (lt : s ≫ skim e r = 𝟙 _) (l : d ≤ d')
    {f : (Γ (X.slot [])).obj d ⟶ (Γ (Y.slot ps)).obj d'}
    (fol : f ≫ send (Y.drop e) d' =
      send (X.drop .nil ≫ s) d ≫ (Γ _).map (homOfLE l)) :
    Carries r l := by
  refine ⟨f,?_⟩
  unfold Probe.rhs
  let : Mono (send (X.drop e) _) := det
  rw [← cancel_mono (send (X.drop e) _),
    Category.assoc,send_comp, ← skim_drop, ← send_comp,
    ← Category.assoc,fol,Category.assoc,Category.assoc,
    send_naturality,send_naturality,send_comp_assoc,send_comp_assoc,
    Category.assoc,lt,Category.comp_id,X.chain]

end

/-! ### Reading off annihilation and inversion -/

section
variable {I T A : Type*} [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] [Category* A] [Abelian A]
    {X Y : Deck T (Chart I ⥤ A)} {ps : List (Cut T)} {p : Cut T}

lemma drop_inj {U : Sh I T A}
    {f g : Sat (X.slot ps) U p.val}
    (e : f.prepend (X.drop .nil) = g.prepend (X.drop .nil)) : f = g :=
  Sat.ext fun a b l => (cancel_epi ((X.drop .nil).app a)).mp
    (congrArg (fun z => z.app a b l) e)

lemma of_bare (f : Sat (X.slot []) (Y.slot ps) p.val) :
    ∃ g : Sat (X.slot ps) (Y.slot ps) p.val, g.prepend (X.drop .nil) = f :=
  ⟨(X.quot .nil).descSat f (fun _ _ _ _ hp => (Y.killed hp).comp_zero f ..),
    Sat.ext ((X.quot .nil).fac_descSat f _)⟩

variable [Finite I] [LinearOrder I] {R : Type} [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] [IsDirectedOrder R] {t : RayData I R T}
    [HasFilteredColimitsOfSize.{0,0} A] [AB5OfSize.{0,0} A]
    [HasColimitsOfShape (Cut R) A]
    (bare : t.IsSheaf (X.slot [])) (hx : t.IsSheaf (X.slot ps))

include bare hx

lemma Drowned.kill (h : ∀ d, Drowned X ps p d) :
    Killed (X.slot ps) p := by
  have z : pay p (𝟙 (X.slot ps)) = 0 := by
    apply drop_inj
    rw [pay_prepend,Category.comp_id,Sat.zero_prepend]
    refine Sat.ext_Γ_high bare hx (.of_forall fun d => ?_)
    rw [send_pay, Sat.Γ_zero]
    exact h d
  rw [pay_id] at z
  exact fun d => congrArg (fun f => f.app _ d (sub_add_cancel d p.val).le) z

lemma Liftable.invert (hy : t.IsSheaf (Y.slot ps)) {r : Y.slot ps ⟶ X.slot ps}
    (mono : ∀ d, Mono (send r d)) (h : ∀ d, Liftable r p d) :
    ∃ f : Sat (X.slot ps) (Y.slot ps) p.val, f.InvertedBy (Sat.ofNat r) := by
  have n : Probe.Net (fun _ : Unit => r) :=
    fun d => ⟨Unit,inferInstance,id,fun _ _ _ z => (cancel_mono (send r d)).mp (z ())⟩
  obtain ⟨f,hf⟩ := n.assemble (p:=p) (w:=fun _ => X.drop .nil) bare hy (fun _ => hx)
    (.of_forall fun d => let ⟨f,e⟩ := h d; ⟨f,fun _ => e⟩)
  obtain ⟨g,rfl⟩ := of_bare (X:=X) (p:=p) f
  have eq : g.append r = pay p (𝟙 _) := by
    apply drop_inj
    rw [pay_prepend,Category.comp_id,← Sat.prepend_append]
    exact hf ()
  have rev : g.prepend r = pay p (𝟙 _) := n.ext hy hy
    (fun _ => by rw [Sat.prepend_append,eq,pay_prepend,pay_append]; simp)
  refine ⟨g,(p.property.trans (add_zero _).ge),?_,?_⟩
  · rw [Sat.comp_ofNat_right,eq,pay_id]; rfl
  · rw [Sat.ofNat_comp_left,rev,pay_id]; rfl

end

/-!
## Both directions at exact level

The outgoing transfer is unique by probes, giving cutoff
compatibility. An incoming piece can be made outgoing at a higher
cutoff, where path identities apply. Cancel the increases on
the joint slot.
-/

namespace Voyage
variable {C : Context} {W : WX C} {v : Voyage W}
  {a b c : Tide W.b.u} {z} {F : v.Focus z}

namespace Out
variable (o : v.Out)

/-- The outgoing transfer. -/
@[no_expose] def tx (a b) : (sky W (v.X a)).slot v.rim ⟶ v.target b :=
  (o.transfer a b).choose

lemma prescribe (l : b ≤ c) (h : F.Good a c) :
    o.tx a b ≫ v.tap b z c = (sky W _).drop .more ≫ h.signal :=
  (o.transfer a b).choose_spec ⟨_,l,_,_,h⟩

lemma restrict (h : F.Good a b) :
    skim .more (o.tx a b) = h.signal := by
  rw [skim_eq,← o.prescribe le_rfl h,tap,rise_id,Category.id_comp]

lemma tx_rise (l : b ≤ c) (a) :
    o.tx a b ≫ v.rise v.y b c v.rim = o.tx a c := by
  refine (o.net a c).ext_nat
    (v.flip.pm_target a).toIsSheaf (v.pm_target c).toIsSheaf (fun r => ?_)
  rw [probes,o.prescribe r.le r.good,← o.prescribe (l.trans r.le) r.good]
  rw [tap,Category.assoc,← Category.assoc (v.rise _ _ _ _),v.rise_comp _ l r.le]

lemma rise_tx (l : c ≤ a) (b) :
    v.rise v.x c a v.rim ≫ o.tx a b = o.tx c b := by
  refine (o.net a b).ext_nat
    (v.flip.pm_target c).toIsSheaf (v.pm_target b).toIsSheaf (fun r => ?_)
  rw [Category.assoc,probes,o.prescribe r.le r.good,
    o.prescribe r.le (r.good.widen l le_rfl)]
  rw [← Category.assoc,v.rise_drop,Category.assoc,r.good.depart l (r.good.widen l le_rfl)]

lemma joint_rise (l : b ≤ c) (h : F.Good a c) :
    skim .more (o.tx a b) ≫ v.rise v.y b c (v.joint z) = h.signal := by
  rw [← v.skim_rise (ps:=v.rim) v.y b c .more,← skim_comp,o.tx_rise l,o.restrict h]

end Out

private lemma reverse_aux {D : Type*} [Category D]
    {X Y Z Q : D} (h : X ⟶ Y) (r : Y ⟶ X) {a : X ⟶ Z} {k : Y ⟶ Z} {g : Z ⟶ Q} {b : Y ⟶ Q}
    (ca : ∀ {f f' : X ⟶ X}, f ≫ a = f' ≫ a → f = f')
    (cb : ∀ {f f' : Y ⟶ Y}, f ≫ b = f' ≫ b → f = f')
    (e : r ≫ a = k) (sq : h ≫ b = a ≫ g)
    (loop : h ≫ k = a) (loop' : k ≫ g = b) :
    h ≫ r = 𝟙 X ∧ r ≫ h = 𝟙 Y :=
  ⟨ca (by rw [Category.id_comp,Category.assoc,e,loop]),
   cb (by rw [Category.id_comp,Category.assoc,sq,← Category.assoc,e,loop'])⟩

lemma Focus.Good.reverse (h : F.Good a b) (o : v.flip.Out) :
    h.signal ≫ skim .more (o.tx b a) = 𝟙 _ ∧
    skim .more (o.tx b a) ≫ h.signal = 𝟙 _ := by
  obtain ⟨c,l,k⟩ := h.turn
  obtain ⟨d,m,g⟩ := k.turn
  exact reverse_aux _ _ (F.cancel l) (F.flip.cancel m) (o.joint_rise l k)
    (h.square_turn l m g) (h.loop k l) (k.loop g m)

/-! ## Returning at hard precision -/

abbrev In (v : Voyage W) := v.flip.Out

namespace In
variable (i : v.In) (N : W.α → ℝ)

/-- Hard transfer *back*, from the marked end. -/
abbrev helm (a b) :
    (sea W N (v.Y b)).slot v.rim ⟶ (sea W N (v.X a)).slot v.rim :=
  dusk N (i.tx b a)

include i

lemma detector {w} (hw : W.Valid w) (d) :
    ∀ᶠ k in atTop, Peek (sky W w)
      (Press.more (ps:=v.rim) (p:=edgeCut v.y v.x (buoy k))) d := by
  have e : v.root = v.y := i
  have m : Mark false v.y v.I := e ▸ .pin _
  exact (detector_earth hw v.rooted
    ⟨_,List.mem_cons_self,m⟩ v.ne (by simpa [e] using v.ne.symm) d).elim fun t det =>
      (eventually_ge_atTop t).mono fun k h =>
        mono_pushed W.changeArch _ (det (buoy k) (v.focus (buoy_short k)).forest (h.trans (buoy_mass k)))

lemma right (h : F.Good a b) :
    skim .more (i.helm N a b) ≫ dusk N h.signal = 𝟙 _ := by
  rw [helm,skim_dusk,dusk_comp,(h.reverse i).2,dusk_id]

lemma left (h : F.Good a b) :
    dusk N h.signal ≫ skim .more (i.helm N a b) = 𝟙 _ := by
  rw [helm,skim_dusk,dusk_comp,(h.reverse i).1,dusk_id]

lemma mono_tx (a b d) :
    Mono (send (i.tx b a) d) := by
  obtain ⟨k,h,det⟩ := ((buoy_piece a b).and (i.detector (v.okY b) d)).exists
  exact det.mono (Focus.Good.reverse (F:=v.focus (buoy_short k)) h i).2

lemma mono (a b d) :
    Mono (send (i.helm N a b) d) :=
  mono_pushed (W.changeMist N) _ (i.mono_tx a b d)

lemma factor {d d'} {l : d ≤ d'} {f : v.RX a b N d d'}
    (det : Peek (sea W N (v.X a)) (Press.more (ps:=v.rim) (p:=z)) d')
    {h : F.Good a b} (fol : Follows l f h) :
    Carries (i.helm N a b) l := by
  rw [Follows,Focus.Good.want,← dusk_comp] at fol
  exact det.factor (i.left N h) l (f:=f) fol

lemma via {d d'} {l : d ≤ d'}
    (sol : ∀ᶠ k in atTop, ∃ f : v.RX a b N d d',
      ∀ h : (v.focus (buoy_short k)).Good a b, Follows l f h) :
    Carries (i.helm N a b) l := by
  obtain ⟨k,h,det,f,fol⟩ :=
    ((buoy_piece a b).and ((i.detector (v.okX a) d').and sol)).exists
  exact i.factor N (mono_pushed (W.changeMist N) _ det) (fol h)

lemma helm_x (l : c ≤ a) (b) :
    i.helm N c b ≫ dusk N (v.rise v.x c a v.rim) = i.helm N a b := by
  rw [helm,dusk_comp]
  exact congrArg (dusk N) (i.tx_rise l b)

lemma helm_y (l : c ≤ b) (a) :
    dusk N (v.rise v.y c b v.rim) ≫ i.helm N a b = i.helm N a c := by
  rw [helm,dusk_comp]
  exact congrArg (dusk N) (i.rise_tx l a)

end In
end Voyage

/-! ## The reverse cost test -/

abbrev schedule (C : Context) : Tariff :=
  ⟨_,Comb.one_le_kappa (Voyage.size C)⟩

lemma Tariff.Covers.expLin {t : Tariff} {α : Type} {u : α → ℝ}
    {a N : α → ℝ} {z : Cut (Ctrl u Pole)}
    (h : t.Covers a N z) (ha : Lin u a) (nn : ∀ i, 0 ≤ N i) :
    ExpLin u N := by
  have b : ExpLin u (fun i => (z.val i).width) := (mass z.val).controlled
  apply (ha.neg.exp.mul b).of_le'
  intro i
  rw [abs_of_nonneg (nn i),exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  have m : (_ • Pole.H : Pole).width ≤ (z.val i).width := OrderHomClass.mono mass (h i)
  rw [Pole.width_smul,Pole.width_H,mul_one] at m
  exact le_trans (mul_le_mul
    (le_mul_of_one_le_left (exp_nonneg _) t.one_le)
    (lt_add_one _).le (nn i)
    (mul_nonneg (zero_le_one.trans t.one_le) (exp_nonneg _))) m

namespace Voyage.In
variable {C : Context} {W : WX C} {v : Voyage W} (i : v.In)
    {a b c : Tide W.b.u} {N : W.α → ℝ} {z : Cut W.P}

lemma buy (N : Amount W.b.u) {c : Comb W.b.u} (hc : c.Usable a b)
    (d : W.T) (cash : v.need b (d + (v.yfee 1).val) ≤ c.cash) :
    Liftable (i.helm N.val a b) (v.xfee c b N) d := by
  exact i.via N.val (return_buoy i N hc cash)

/-- At the fee bound, the price increase lifts through the returning
transfer at all sufficiently large target cutoffs. -/
lemma test (nn : ∀ i, 0 ≤ N i) (hz : (schedule C).Covers a N z) (d) :
    ∀ᶠ b in atTop, Liftable (i.helm N a b) (pinCut v.x z) d := by
  let n : Amount W.b.u := ⟨⟨_, hz.expLin a.lin nn⟩,nn⟩
  filter_upwards [v.plentiful (d+(v.yfee 1).val) a] with b cash
  refine (i.buy n (Comb.usable_close ..) d cash).raise
    (OrderHomClass.mono (Lane.pinHom _) (fun j => ?_))
  change ((Comb.close a b _).price _ _).val j • Pole.H ≤ _
  rw [Comb.close_price]
  exact hz j

include i in
lemma drowned (nn : ∀ i, 0 ≤ N i) (hz : (schedule C).Covers a N z) (l : c ≤ a) (d) :
    Drowned (sea W N (v.X a)) [v.I,v.leg v.x l] (pinCut v.x z) d := by
  obtain ⟨b,f⟩ := (i.test nn hz d).exists
  refine (f.after (i.helm_x N l b)).drown (e:=.head) ?_
  rw [← skim_drop,skim_dusk,v.skim_rise,
    wraps_dead (v.wraps_dusk _ l N) ((sea W _ _).killed (by simp)), comp_zero]

/-- If increases on y are free, the liftable-test property holds at the
requested cutoff. -/
lemma raised (nn : ∀ i, 0 ≤ N i) (hz : (schedule C).Covers a N z)
    (u : ∀ c, b ≤ c → IsIso (dusk N (v.rise v.y b c v.rim))) (d) :
    Liftable (i.helm N a b) (pinCut v.x z) d := by
  obtain ⟨c,l,f⟩ := ((eventually_ge_atTop b).and (i.test nn hz d)).exists
  exact f.before (i.helm_y N l a) (u c l)

end Voyage.In

/-! ## Reindexing

Follows also for the transfer itself. The finite probe tests
survive exact change of coefficients.
-/

section
variable {I J T U A B : Type*} [Finite I] [Finite J] [LinearOrder I] [LinearOrder J]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [Category* A] [Category* B] [Abelian A] [Abelian B]
    {ι : Type} {X Y : Sh I T A} {Z : ι → Sh I T A}
    {X' Y' : Sh J U B} {Z' : ι → Sh J U B}
    {m : ∀ i, Y ⟶ Z i} {F : A ⥤ B} {τ : TMap T U} [F.Additive]
    [PreservesFiniteLimits F]

lemma Probe.Net.test (n : Probe.Net m)
    {x : Txn F τ X X'} {y : Txn F τ Y Y'} (z : ∀ i, Txn F τ (Z i) (Z' i))
    (m' : ∀ i, Y' ⟶ Z' i)
    (post : ∀ i, y.NatRel (z i) (m i) (m' i))
    {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : ∀ i, x.NatRel (z i) (f ≫ m i) (f' ≫ m' i)) :
    x.NatRel y f f' := by
  intro d
  rw [← cancel_mono (y.app d).inv, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  obtain ⟨_,_,p,det⟩ := n d
  refine det.map F _ _ (fun j => ?_)
  rw [← cancel_mono ((z (p j)).app d).hom, ← F.map_comp, send_comp]
  simp only [Category.assoc]
  rw [(post _).comm, Iso.inv_hom_id_assoc,send_comp]
  exact (h _).comm d

end

namespace Voyage
variable {C : Context} {W V : WX C} {v : Voyage W}

lemma Out.rel_tx (o : v.Out) (a b)
    (s : W.Step V) (l : V.b.Light) :
    (v.mate s l v.x a).skyTxn.NatRel (v.tgtTxn b s l)
      (o.tx a b) ((o.shift s l).tx (a.shift s) (b.shift s)) := by
  refine (o.net a b).test (Request.txn s l) (Request.later s l)
    (Request.rel_post s l) (fun r => ?_)
  rw [probes, Request.later,o.prescribe r.le r.good,
      (o.shift s l).prescribe (Tide.shift_le s r.le) (r.good.shift s l)]
  exact ((v.mate s l v.x a).rel_drop_sky (r.F.mate ..) .more .more).pasteComp
    (r.good.rel_signal s l)

end Voyage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
