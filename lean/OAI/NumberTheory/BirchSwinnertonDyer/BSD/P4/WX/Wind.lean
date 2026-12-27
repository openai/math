module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gale.GaleAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ample
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Invoice.BillStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Thickness
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Services


@[expose] public section
noncomputable section

/-!
## Paid movement

A `Lane` permits passing from the x leg to the y leg:
the chamber intervals are joined thickly and the target cutoff is high
enough on the seam. We also assume seam restriction (automatic in our
applications, and anyway obtainable via thickness). We prove
on tower slots the row formula with fee. Compare via arithmetic
traces, and cancel a denominator, uniform thanks to Gale transport.
The fee itself is regular on these slots.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log Tray Filter
open scoped ObjLinear

variable {C : Context} {W : WX C}
variable {p : Nat.Primes}

namespace Tray.Solid.TrSat
variable {x y : W.Tray} {hx : x.Solid} {hy : y.Solid}
variable {d : W.T} {e : TipFee W p}
variable {f f' : Sat (x.slotF p) (y.slotF p) d} {g g' : TipSat x y e}

lemma fit (h : hx.TrSat hy f g) : Fit d e :=
  let ⟨_, _, t⟩ := h
  fun i n => Txn.fee_iff.mp (t i n).fee

lemma nsmul (h : hx.TrSat hy f g) (k : ℕ) :
    hx.TrSat hy (k • f) (e := e) (fun i n => k • g i n) := by
  induction k with
  | zero =>
    simp only [zero_smul]
    exact zero hx hy h.fit
  | succ k ih =>
    simp only [succ_nsmul]
    exact ih.add h

lemma eq (h : hx.TrSat hy f g) (h' : hx.TrSat hy f' g') (he : ∀ i n, g i n = g' i n) :
    f = f' :=
  unique h ((funext (fun i => funext (he i)) : g = g') ▸ h')

lemma nsmul_cancel {k : ℕ} (hk : k ≠ 0) (he : k • f = k • f') :
    f = f' := by
  ext i j hij : 1
  have a := congrArg (fun g => g.app i j hij) he
  rw [Sat.nsmul_app, Sat.nsmul_app,
    ← Nat.cast_smul_eq_nsmul ℚ_[p], ← Nat.cast_smul_eq_nsmul ℚ_[p]] at a
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr hk) a

lemma eq_den (h : hx.TrSat hy f g) (h' : hx.TrSat hy f' g') {k : ℕ} (hk : k ≠ 0)
    (he : ∀ i n, k • g i n = k • g' i n) : f = f' :=
  nsmul_cancel hk ((h.nsmul k).eq (h'.nsmul k) he)

lemma cancel_rows {z : W.Tray}
    (hd : 0 ≤ d) (u : y.slotF p ⟶ z.slotF p) (v : x.slotF p ⟶ z.slotF p)
    {k : ℕ} (hk : k ≠ 0)
    (he : f.append (k • u) = (Sat.ofNat (k • v)).relax hd) :
    f.append u = (Sat.ofNat v).relax hd := by
  refine nsmul_cancel hk ?_
  ext i j hij : 1
  have a := congrArg (fun t => t.app i j hij) he
  simpa using a

end Tray.Solid.TrSat

def laneGate (W : WX C) (x y : W.I) (E : Cut Seam) : Gate W.b W.I :=
  .edge y x ⟨Ctrl.const W.b.u E.val, fun _ => E.prop⟩

structure Lane (ps : List (Cut W.T)) (V : Primary) (x y : W.I)
    (X Y : Gale) (E : Cut Seam) (P : Pole) : Prop where
  src : W.Chamber ps x X.a X.b X.τ
  tgt : W.Chamber ps y Y.a Y.b Y.τ
  ne : y ≠ x
  compact : E.val.Compact
  restricted : W.station.Restr ((W.laneGate x y E).cuts W.dial) ps
  pays : Pays V E.val true P
  thick : Gale.Thick Y X E
  forward : Forward E.val Y.c X.c

namespace Lane

variable {ps : List (Cut W.T)} {V : Primary} {x y : W.I}
variable {X Y : Gale} {E : Cut Seam} {P : Pole}
variable (m : Lane ps V x y X Y E P) (r : W.Rear)

include m

lemma wind (s : W.Probe) :
    Gale.Wind V Y X E s.sense y x P (s.cuts W.dial ps) where
  ne := m.ne
  pays := m.pays
  first := m.tgt.killed s
  second := m.src.killed s
  edge := by
    apply (m.restricted s).killed
    rw [Sonde.cuts_gate]
    exact List.mem_cons_self

abbrev source := m.src.ward.mono X.bc
abbrev target := m.tgt.ward.mono Y.bc

abbrev fare (_m : Lane ps V x y X Y E P) : Cut W.T :=
  LegTwist.pinCut y (W.constPin ⟨P, _m.pays.nonneg⟩)

abbrev op (_m : Lane ps V x y X Y E P) (r : W.Rear) (i : W.α) :=
  (WOp.tranSign (.plus V) y x Y.c X.c E true P).onRight (r.bg i)

lemma wf : (W.laneGate x y E).WF :=
  ⟨m.ne, .const _ m.compact⟩

lemma works : W.station.Works (W.laneGate x y E) m.fare.val (m.op r) :=
  r.works (Station.Transport.tranSign (.plus V) y x (fun _ => Y.c) (fun _ => X.c)
    ⟨Ctrl.const W.b.u E.val, fun _ => E.prop⟩ true
    _ m.wf (fun _ => m.forward) (fun _ => m.pays)
    (W.voice_ok V y Y.c m.tgt.toHolster.light)
    (W.voice_ok V x X.c m.src.toHolster.light))

lemma has : W.station.Has ps m.fare.val (m.op r) :=
  (m.works r).has.res (m.src.orderly (m.works r).src) (m.src.orderly (m.works r).tgt) m.restricted

/-- Lane transport satisfies (paid) row law. -/
lemma row_paid {p : Nat.Primes} (l : Module.Dual ℚ_[p] (V.dR p)) :
    (W.evalG (.towerPlus _ p) ps m.fare.val (m.op r)).append
      ((m.target.jetRear r V p).row l) =
    (Sat.ofNat ((m.source.jetRear r V p).row l)).relax m.fare.prop := by
  obtain ⟨n, ⟨_, hx⟩, _, hy⟩ :=
    ((Vapor.eventually_repRow V X.a X.b X.τ X.c l).and
      (Vapor.eventually_repRow V Y.a Y.b Y.τ Y.c l)).exists
  let d := p.val ^ n
  have ht := m.target.waft m.tgt p r V (d • l) _ hy
  have hs := m.source.waft m.src p r V (d • l) _ hx
  obtain ⟨k, w⟩ := (Gale.thickWindRows V m.compact m.forward m.thick (d • l)).exists
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Columns.row_smul, Nat.cast_smul_eq_nsmul] at ht hs
  have t := (tr_evalG (hx := (m.has r).src) (m.has r)).append ht
  have u := hs.ofNat.relax m.fare.prop
    (fun i n => (m.wind (probe% W p i n)).nonneg (r.bg i)) t.fit
  refine Solid.TrSat.cancel_rows (x := W.shelf ps _) (y := W.shelf ps _) (z := W.shelf ps _)
    _ _ _ (show d ≠ 0 from pow_ne_zero _ p.prop.ne_zero) ?_
  exact t.eq_den u (pow_ne_zero k p.prop.ne_zero)
    (fun i n => w (m.wind (probe% W p i n)) hy hx _)

lemma fee_regular {p : Nat.Primes} {w} (hw : W.Valid w) :
    QSlot.Reg (W.stage (.towerPlus _ p) ps w) m.fare := by
  have h := WX.fee_inv hw (m.tgt.orderly.restrG m.tgt.restricts hw (.rat _))
    ⟨_, m.pays.nonneg⟩ m.pays.pin
  have g := (W.shelf ps w).inverted_castSat _ (.rat _) (Glass.ratTowerPlus _ p) h.invertedBy
  rw [Tray.castSat_relax, Tray.castSat_id] at g
  have i := g.isInvertible
  intro z
  have k := i.app_eq (sub_add_cancel z m.fare.val)
  exact @IsIso.mono_of_iso _ _ _ _ _ k

end Lane
end BSD.P4.WX

/-!
## Comparing horizontal movements

Now suppose we have a paid movement realized with edge matrix formula
on any regular seam (at a prime p). We still assign the same row formula:
on singleton plots we can enlarge this seam to a thick constant one,
take a higher cutoff, compare via matrix accuracy, and cancel a pin fee.
-/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log Tray
open scoped ObjLinear

variable {C : Context} {W : WX C} {ps : List (Cut W.T)} (p : Nat.Primes)
local notation "tg" => Glass.towerPlus C.R p

lemma tower_compare {x y : W.α → Wrd W.I}
    {k : Gate W.b W.I} (wf : k.WF) (r : W.station.Restr (k.cuts W.dial) ps)
    {d : W.T} {f g : ∀ i, WOp (x i) (y i)}
    (hf : W.station.Has ps d f) (hg : W.station.Has ps d g)
    (kf : ∀ i j, j ∈ (f i).keys → (k.key i).zone.Fits j)
    (kg : ∀ i j, j ∈ (g i).keys → (k.key i).zone.Fits j)
    (e : ∀ i l, (k.key i).Labels l → (f i).mat p l = (g i).mat p l) :
    W.evalG tg ps d f = W.evalG tg ps d g := by
  refine Solid.TrSat.unique ?_ (tr_evalG (hx := hg.src) (hy := hg.tgt) hg)
  refine .clear (W.rel_evalG _ _ _ _) (fun i n => ?_)
  let s := probe% W p i n
  have a := s.sense.accurate_zone ((WKey.wfAt_zone ..).mpr (wf.key_wfAt s.i s.p))
    (ps := s.cuts W.dial ps) (by rw [WKey.scuts_zone, ← s.cuts_gate k W.dial]; exact r s)
  refine (hf.shows s (kf i)).rel_eval a (hg.cost i) (hg.admits s).heard (kg i) ?_
  intro l hl
  change (f i).testMat p n l = (g i).testMat p n l
  rw [WOp.testMat, e i l (((k.key i).labels_zone _).mp hl)]
  rfl

private lemma transfer_paid
    {T D : Type*} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    [Category* D] [Abelian D] {F G G' B : T ⥤ D}
    {d : T} (hd : 0 ≤ d) (q : Cut T)
    (f : Sat F G d) (g : Sat F G' q.val)
    (c : G ⟶ G') (l : F ⟶ B) (r : G ⟶ B) (r' : G' ⟶ B)
    (cut : c ≫ r' = r)
    (cmp : (f.append c).relax (le_add_of_nonneg_right q.prop) =
      g.relax (le_add_of_nonneg_left hd))
    (row : g.append r' = (Sat.ofNat l).relax q.prop)
    (reg : QSlot.Reg B q) :
    f.append r = (Sat.ofNat l).relax hd := by
  refine Sat.relax_injective reg (le_add_of_nonneg_right q.prop) le_rfl ?_
  rw [← cut]
  ext i j h
  have a := congrArg (fun t => t.app i j h) cmp
  rw [Sat.relax_app, Sat.relax_app, Sat.append_app] at a
  rw [Sat.relax_app, Sat.append_app, NatTrans.comp_app, ← Category.assoc, a]
  have ij : i + q.val ≤ j := (add_le_add_right (le_add_of_nonneg_left hd) _).trans h
  exact congrArg (fun t => t.app i j ij) row

variable {V : Primary} {x y : W.I}

lemma Lane.by_comparison {X Y : Gale} {E : Cut Seam} {P : Pole}
    (m : Lane ps V x y X Y E P) {c : ℝ} (le : c ≤ Y.c) (h : W.Ward ps y c)
    {k : Gate W.b W.I} (wf : k.WF)
    (r : W.station.Restr (k.cuts W.dial) ps)
    (ke : ∀ i, (k.key i).zone.Fits (.edge y x E))
    {d : W.T} (hd : 0 ≤ d)
    {f : ∀ i, WOp (W.voice V x X.c i) (W.voice V y c i)} (hf : W.station.Has ps d f)
    (keys : ∀ i, (f i).Single (k.key i))
    (mat : ∀ i g, (k.key i).Labels g → (f i).mat p g = V.obj.act p (g y / g x))
    (l : Module.Dual ℚ_[p] (V.dR p)) :
    (W.evalG tg ps d f).append ((h.jet V p).row l) =
      (Sat.ofNat ((m.source.jet V p).row l)).relax hd := by
  refine transfer_paid hd m.fare _ _ _ _ _ _ (h.solo_cutoff V p le l)
    ?_ (m.row_paid .solo l) (m.fee_regular W.one_ok)
  have cut := ascend_works V y h.toHolster.light le
  have hc := cut.has.qslot (h.orderly cut.src) (h.orderly cut.tgt)
  have z := m.has .solo
  have add : d + 0 ≤ d + m.fare.val := add_le_add le_rfl m.fare.prop
  have fc (i) : ((f i).comp (WOp.cutoff (.plus V) y c Y.c)).Single (k.key i) :=
    (keys i).comp (by simp [WOp.Single])
  have fit i := (fc i).fits (WZone.fits_zone _)
  have mz (i) : (m.op .solo i).Single (.edge y x E) :=
    (m.works .solo).single i
  have cost := le_add_of_nonneg_left (b := d) hd (a := m.fare.val)
  have e := tower_compare p wf r ((hf.comp hc).relax add) (z.relax cost)
    fit (fun i => (mz i).fits (ke i)) (by
      intro i g hg
      rw [WOp.mat_comp, WOp.mat_cutoff, Matrix.one_mul, mat _ _ hg]
      exact (WOp.mat_tranSign (.plus V) y Y.c X.c p g x E true P).symm)
  erw [← evalG_relax tg (hf.comp hc) add, ← evalG_relax tg z cost,
    ← evalG_comp tg hf hc] at e
  refine Eq.trans ?_ e
  ext i j hh : 1
  rw [Sat.relax_app, Sat.relax_app]
  exact (Sat.comp_app (y := j) _ _ _ (by simp)).symm

variable [Subsingleton W.α]

lemma enlarge_thick (e : Cut W.S) (wf : (Gate.edge y x e).WF)
    (a b c d : ℝ) (m n : ℕ) :
    ∃ E : Cut Seam, E.val.Compact ∧ Leg.Thick E.val a b c d m n ∧
      ∀ i, e.atIndex i ≤ E := by
  obtain ⟨E, h, t⟩ := Leg.exists_thick a b c d m n
  cases isEmpty_or_nonempty W.α with
  | inl h' => exact ⟨E, h, t, isEmptyElim⟩
  | inr h' =>
    let i := Classical.choice h'
    have g : (e.atIndex i).val.Compact := wf.2.compact i
    refine ⟨E + e.atIndex i, h.add g, t.mono (le_add_of_nonneg_right (e.atIndex i).prop)
      le_rfl le_rfl le_rfl le_rfl, ?_⟩
    intro j
    rw [Subsingleton.elim j i]
    change _ ≤ E.val + _
    exact le_add_of_nonneg_left E.prop

/-- From transport matrix formula on any imposed seam:
paid row law by comparison with lane. -/
lemma Ward.tailwind {c d : ℝ} (h : W.Ward ps x c) (k : W.Ward ps y d)
    (e : Cut W.S) (wf : (Gate.edge y x e).WF)
    (r : W.station.Restr ((Gate.edge y x e).cuts W.dial) ps)
    (v : W.T) (hv : 0 ≤ v)
    (f : ∀ i, WOp (W.voice V x c i) (W.voice V y d i)) (hf : W.station.Has ps v f)
    (keys : ∀ i, (f i).Single ((Gate.edge y x e).key i))
    (mat : ∀ i g, ((Gate.edge y x e).key i).Labels g →
      (f i).mat p g = V.obj.act p (g y / g x))
    (l : Module.Dual ℚ_[p] (V.dR p)) :
    (W.evalG tg ps v f).append ((k.jet V p).row l) =
      (Sat.ofNat ((h.jet V p).row l)).relax hv := by
  obtain ⟨a, τ, hx⟩ := h.chamber
  obtain ⟨b, υ, hy⟩ := k.chamber
  obtain ⟨E, hE, t, u⟩ := enlarge_thick e wf b d a c υ τ
  obtain ⟨d', le, g⟩ := exists_forward hE d c
  obtain ⟨P, hP⟩ := exists_pays V hE true
  have w i : ((Gate.edge y x e).key i).zone ≤ (WKey.edge y x E).zone :=
    WZone.Under.edge (u i)
  have m : Lane ps V x y ⟨a, c, τ, c, hx.le, le_rfl⟩ ⟨b, d, υ, d', hy.le, le⟩ E P := by
    refine ⟨hx, hy, wf.1, hE, Station.Restr.trans ?_ r, hP, t, g⟩
    intro s
    rw [Sonde.cuts_gate, Sonde.cuts_gate]
    have rr := s.sense.restr_zone (w s.i)
    rw [WKey.scuts_zone, WKey.scuts_zone] at rr
    exact rr
  exact m.by_comparison p le k wf r (fun i => WZone.fits_of_le (w i)) hv hf keys mat l

end BSD.P4.WX

/-!
## Invoice approval on bounded plots

We check the proposed movement (settled by a paid comparison)
against jet rows. Warehousing is on tagged legs in forest slots.
The movement has to be an isomorphism: detect with one prime, and
use a return movement.
-/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log Tray
open scoped ObjLinear

private lemma pre_as_comp {T D : Type*} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    [Category* D] {F G H : T ⥤ D} {d : T}
    (f : F ⟶ G) (g : Sat G H d) :
    g.prepend f = ((Sat.ofNat f).comp g).relax (zero_add d).le := by
  ext i j h : 1
  rw [Sat.relax_app, Sat.comp_app (y := i) _ _ (by simp) h]
  simp

variable {C : Context} {W : WX C} {ps : List (Cut W.T)}

private lemma cast_pre (x y z : W.Tray) (t : Glass C.R) (k : t.Over)
    {d} (g : Sat (y.slotG t) (z.slotG t) d) (f : x.slotG t ⟶ y.slotG t) :
    x.castSat z t k (g.prepend f) = (y.castSat z t k g).prepend (x.castHom y t k f) := by
  rw [pre_as_comp, castSat_relax, castSat_comp x y, pre_as_comp, ofNat_castHom]

namespace Invoice

variable {V : Primary} {x y : W.I} {c d : ℝ}
variable (j : W.Invoice ps V x y c d) (r : W.Rear)

local notation "rat" => Glass.rat C.R

abbrev more (p : Nat.Primes) := (W.shelf ps (r.voice V x c)).castHom
  (W.shelf ps (r.voice V y d)) rat (Glass.ratTowerPlus _ p) (j.move r)

/-- Paid equation right on the original slot, at AQ. -/
lemma charges (h : W.Orderly ps) :
    ((W.evalG rat ps 0 (j.raise r)).relax j.nonneg).prepend (j.move r) =
      W.evalG rat ps j.fee (j.op r) := by
  have a := j.works_op r
  have b := j.works_raise r
  have t := j.restricts.1
  rw [← evalG_descend rat b.has (h b.src) (h b.tgt) t, ← Sat.descend_relax,
    ← evalG_descend rat a.has (h a.src) (h a.tgt) t]
  exact j.paid r

variable (p : Nat.Primes)
local notation "k" => Glass.ratTowerPlus C.R p
local notation "tg" => Glass.towerPlus C.R p

lemma pays_more (h : W.Orderly ps) :
    ((W.evalG tg ps 0 (j.raise r)).relax j.nonneg).prepend (j.more r p) =
      W.evalG tg ps j.fee (j.op r) := by
  change ((_ : Sat (W.stage ((rat).trans k) _ _) _ _).relax _).prepend _ = _
  erw [← cast_evalG rat k, ← cast_evalG rat k, ← castSat_relax, ← cast_pre]
  exact congrArg _ (j.charges r h)

private lemma rewrite_row {T D : Type*} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    [Category* D] [Abelian D] {F G G' B : T ⥤ D}
    (q : Cut T) (j : F ⟶ G) (g : Sat F G' q.val)
    (a : Sat G G' 0) (l : F ⟶ B) (r : G ⟶ B) (r' : G' ⟶ B)
    (cut : a.nat ≫ r' = r)
    (cmp : (a.relax q.prop).prepend j = g)
    (row : g.append r' = (Sat.ofNat l).relax q.prop)
    (reg : QSlot.Reg B q) :
    j ≫ r = l := by
  rw [← cut]
  rw [← cmp] at row
  rw [← Sat.nat_ofNat (j ≫ _), ← Sat.nat_ofNat l]
  refine congrArg Sat.nat (Sat.relax_injective reg q.prop (zero_add _).ge ?_)
  refine Eq.trans ?_ row
  ext i j h : 1
  simp
  rw [← r'.naturality, ← Category.assoc (a.app i i _), a.post]

/-- Invoice settlement satisfies exact row law at F. -/
lemma more_row (hx : W.Ward ps x c) (hy : W.Ward ps y d)
    (l : Module.Dual ℚ_[p] (V.dR p)) :
    j.more r p ≫ (hy.jetRear r V p).row l = (hx.jetRear r V p).row l := by
  obtain ⟨a, b, ac, bd, m, n, u, v, t⟩ := j.binds
  have lane : Lane ps V x y ⟨a, c, m, c, ac, le_rfl⟩ ⟨b, d, n, j.top, bd, j.le_top⟩ j.E j.P :=
    ⟨⟨hx.toHolster, ac, W.station.restr_of_le (by simpa only [List.mem_singleton, forall_eq])⟩,
      ⟨hy.toHolster, bd, W.station.restr_of_le (by simpa only [List.mem_singleton, forall_eq])⟩,
      j.distinct.symm, j.compact, j.restricts.1, j.pays, t, j.forward⟩
  exact rewrite_row lane.fare _ _ _ _ _ _
    (hy.rear_cutoff V p r j.le_top (r.ascend_works y V hy.toHolster.light j.le_top) l)
    (j.pays_more r p hx.orderly) (lane.row_paid r l)
    (lane.fee_regular r.valid)

open Filter in
lemma castHom_inj {x y : W.Tray} (hx : x.BlankG rat) (hy : y.BlankG rat) :
    Function.Injective (x.castHom y rat k) := by
  have : ((k).pushVP W).Faithful :=
    (k).map.faithful_vp _ (C.R.af_injective p)
  have : (reps _ ⋙ (k).change W).Faithful :=
    Functor.Faithful.of_iso (Obj.changeReps ((k).pushVP W)).symm
  intro f f' e
  apply hx.pm.toIsSheaf.ext_high hy.pm.toIsSheaf
  filter_upwards [hx.pm.repr_high, hy.pm.repr_high] with d a b
  apply injective_map_represented (F := (k).change W) a b
  rw [← cancel_mono ((y.moreSlot rat k).app d).hom,
    x.rel_castHom y rat k f d, x.rel_castHom y rat k f' d, e]

include p in
lemma inverse (i : W.Invoice ps V y x d c) (hb : W.b.Bounded) :
    j.move r ≫ i.move r = 𝟙 _ := by
  have hx := j.fromTag.ward hb
  have hy := j.toTag.ward hb
  have u := hx.orderly.blank (r.voice_ok V x c hb.light) rat
  refine castHom_inj p u u ?_
  rw [castHom_comp _ (W.shelf ps (r.voice V y d)), castHom_id]
  change j.more r p ≫ i.more r p = _
  refine (hx.jetRear r V p).row_ext (fun l => ?_)
  rw [Category.assoc, i.more_row r p hy hx, j.more_row r p hx hy, Category.id_comp]

lemma iso (hb : W.b.Bounded) : IsIso (j.move r) := by
  obtain ⟨i⟩ := Invoice.nonempty j.toTag j.fromTag j.distinct.symm V
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  exact ⟨i.move r, j.inverse r p i hb, i.inverse r p j hb⟩

end Invoice
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
