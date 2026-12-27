module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.EffectiveAvail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.PtZone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CastStage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray.Solid.FiLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OperationPt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.RelThrough

/-!
# Operations determined by probes

Consistent operations on probe slots lift to Fi. Once an operation
on F has such a lift, its probe trace determines it (`TraceF.unique`).
This lets us check operations on jet coordinates at the probes.
-/

@[expose] public section
noncomputable section

/-!
## Probe testing for paid operations
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX.Tray

open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context} {W : WX C} {x y z : W.Tray} {p : Nat.Primes}

abbrev TipFee (W : WX C) (p : Nat.Primes) :=
  ∀ i n, STw (probe% W p i n).p W.I

abbrev TipSat (x y : W.Tray) {p} (e : TipFee W p) :=
  ∀ i n, Sat (x.probeSlot (probe% W p i n)) (y.probeSlot (probe% W p i n)) (e i n)

namespace Solid

variable {hx : x.Solid} {hy : y.Solid} {hz : z.Solid}
section
variable {d d' : W.T} {e e' : TipFee W p}
variable {f : Sat (x.slotF p) (y.slotF p) d} {g : TipSat x y e}

/-- Through the integral tower, the paid operation f
corresponds to the system g of operations on probes.
Note g can have lower fee: the actual comparison
makes up any difference by paying. -/
def TrSat (hx : x.Solid) (hy : y.Solid) (f : Sat (x.slotF p) (y.slotF p) d)
    (g : TipSat x y e) : Prop :=
  ∃ a : Sat (x.slotFi p) (y.slotFi p) d,
    (x.exitFi p).Rel (y.exitFi p) a f ∧
    ∀ i n, (hx.testFi p i n).Rel (hy.testFi p i n) a (g i n)

namespace TrSat

lemma unique {f' : Sat (x.slotF p) (y.slotF p) d}
    (h : hx.TrSat hy f g) (h' : hx.TrSat hy f' g) : f = f' := by
  obtain ⟨a, r, t⟩ := h
  obtain ⟨b, s, u⟩ := h'
  obtain rfl := hx.testFi_sat_ext hy (f := a) (f' := b)
    (fun i n => ⟨_, _, t i n, u i n⟩)
  apply Sat.ext_Γ_high (hx.blank.more (Glass.towerPlus _ p)).pm.toIsSheaf
    (hy.blank.more (Glass.towerPlus _ p)).pm.toIsSheaf
  refine Filter.Eventually.of_forall fun i =>
    (cancel_epi ((x.exitFi p).app i).hom).mp
      ((r.comm _ _ le_rfl).symm.trans (s.comm _ _ le_rfl))

lemma add {f' : Sat (x.slotF p) (y.slotF p) d} {g' : TipSat x y e}
    (h : hx.TrSat hy f g) (h' : hx.TrSat hy f' g') :
    hx.TrSat hy (f + f') (e := e) (fun i n => g i n + g' i n) := by
  obtain ⟨a, r, t⟩ := h
  obtain ⟨b, s, u⟩ := h'
  exact ⟨_, r.add s, fun i n => (t i n).add (u i n)⟩

lemma comp {f' : Sat (y.slotF p) (z.slotF p) d'} {g' : TipSat y z e'}
    (h : hx.TrSat hy f g) (h' : hy.TrSat hz f' g') :
    hx.TrSat hz (f.comp f') (e := fun i n => e i n + e' i n)
      (fun i n => (g i n).comp (g' i n)) := by
  obtain ⟨a, r, t⟩ := h
  obtain ⟨b, s, u⟩ := h'
  exact ⟨_, r.comp s, fun i n => (t i n).comp (u i n)⟩

def Fit (d : W.T) (e : TipFee W p) : Prop :=
  ∀ i n, e i n ≤ ((probe% W p i n).tw W.dial).lin d

lemma zero (hx : x.Solid) (hy : y.Solid) (h : Fit d e) :
    hx.TrSat hy (p := p) (d := d) 0 (e := e) (fun _ _ => 0) :=
  ⟨0, .zero _ _ (.eq _ d), fun i n => .zero _ _ (Txn.fee_iff.mpr (h i n))⟩

lemma relax (h : hx.TrSat hy f g) (hd : d ≤ d') (he : ∀ i n, e i n ≤ e' i n)
    (q : Fit d' e') :
    hx.TrSat hy (f.relax hd) (e := e') (fun i n => (g i n).relax (he i n)) := by
  obtain ⟨a, r, t⟩ := h
  exact ⟨_, r.relax hd hd (.eq _ d'), fun i n =>
    (t i n).relax hd (he i n) (Txn.fee_iff.mpr (q i n))⟩

lemma append {f' : y.slotF p ⟶ z.slotF p} {g' : Tip y z p}
    (h : hx.TrSat hy f g) (h' : hy.TraceF hz f' g') :
    hx.TrSat hz (f.append f') (e := e) (fun i n => (g i n).append (g' i n)) := by
  obtain ⟨a, r, t⟩ := h
  obtain ⟨b, s, u⟩ := h'
  exact ⟨_, r.append s, fun i n => (t i n).append (u i n)⟩

lemma prepend {f' : z.slotF p ⟶ x.slotF p} {g' : Tip z x p}
    (h : hx.TrSat hy f g) (h' : hz.TraceF hx f' g') :
    hz.TrSat hy (f.prepend f') (e := e) (fun i n => (g i n).prepend (g' i n)) := by
  obtain ⟨a, r, t⟩ := h
  obtain ⟨b, s, u⟩ := h'
  exact ⟨_, r.prepend s, fun i n => (t i n).prepend (u i n)⟩

lemma nat {f : Sat (x.slotF p) (y.slotF p) 0}
    {g : TipSat x y (p := p) (fun _ _ => 0)}
    (h : hx.TrSat hy f g) :
    hx.TraceF hy f.nat (fun i n => (g i n).nat) := by
  obtain ⟨a, r, t⟩ := h
  exact ⟨_, r.nat, fun i n => (t i n).nat⟩

end TrSat
end

namespace TraceF

variable {f f' : x.slotF p ⟶ y.slotF p} {g g' : Tip x y p}

lemma ofNat (h : hx.TraceF hy f g) :
    hx.TrSat hy (Sat.ofNat f) (e := fun _ _ => 0)
      (fun i n => .ofNat (g i n)) := by
  obtain ⟨a, r, t⟩ := h
  exact ⟨_, r.ofNat, fun i n => (t i n).ofNat⟩

lemma unique (h : hx.TraceF hy f g) (h' : hx.TraceF hy f' g) : f = f' :=
  by simpa only [Sat.nat_ofNat] using congrArg Sat.nat (h.ofNat.unique h'.ofNat)

lemma eq (h : hx.TraceF hy f g) (h' : hx.TraceF hy f' g')
    (e : ∀ i n, g i n = g' i n) : f = f' := by
  cases show g = g' by ext i n : 2; exact e ..
  exact h.unique h'

lemma comp {f' : y.slotF p ⟶ z.slotF p} {g' : Tip y z p}
    (h : hx.TraceF hy f g) (h' : hy.TraceF hz f' g') :
    hx.TraceF hz (f ≫ f') (fun i n => g i n ≫ g' i n) := by
  obtain ⟨a, r, t⟩ := h
  obtain ⟨b, s, u⟩ := h'
  exact ⟨_, r.pasteComp s, fun i n => (t i n).pasteComp (u i n)⟩

lemma id (hx : x.Solid) :
    hx.TraceF hx (p := p) (𝟙 _) (fun _ _ => 𝟙 _) := by
  refine ⟨𝟙 _, ?_, fun i n => ?_⟩ <;>
    rw [← Txn.rel_ofNat, Sat.ofNat_id, Sat.ofNat_id] <;> exact .id _

section
variable {I D : Type*} [AddCommGroup I] [Preorder I] [IsOrderedAddMonoid I]
  [Category* D] [Preadditive D] {F G : I ⥤ D}

private lemma nat_zero : (0 : Sat F G 0).nat = 0 := rfl

private lemma nat_add (f g : Sat F G 0) : (f + g).nat = f.nat + g.nat := rfl

end

lemma zero (hx : x.Solid) (hy : y.Solid) :
    hx.TraceF hy (p := p) 0 (fun _ _ => 0) := by
  simpa only [nat_zero] using (TrSat.zero hx hy (p := p) (d := 0)
    (e := fun _ _ => 0) (fun i n => Txn.fee_iff.mp (.zero _))).nat

lemma add (h : hx.TraceF hy f g) (h' : hx.TraceF hy f' g') :
    hx.TraceF hy (f + f') (fun i n => g i n + g' i n) := by
  simpa only [nat_add, Sat.nat_ofNat] using (h.ofNat.add h'.ofNat).nat

lemma sum {ι : Type*} {f : ι → (x.slotF p ⟶ y.slotF p)} {g : ι → Tip x y p}
    (s : Finset ι) (h : ∀ i, hx.TraceF hy (f i) (g i)) :
    hx.TraceF hy (∑ i ∈ s, f i) (fun i n => ∑ j ∈ s, g j i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero ..
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i) ih

lemma nsmul (h : hx.TraceF hy f g) (k : ℕ) :
    hx.TraceF hy (k • f) (fun i n => k • g i n) := by
  induction k with
  | zero =>
    simp only [zero_smul]
    exact zero ..
  | succ _ ih =>
    simp only [succ_nsmul]
    exact ih.add h

lemma congr (h : hx.TraceF hy f g) (e : ∀ i n, g i n = g' i n) :
    hx.TraceF hy f g' :=
  (show g = g' from funext fun _ => funext fun _ => e ..) ▸ h

end TraceF

lemma Consistent.exists {g : Tip x y p} (h : hx.Consistent hy g) :
    ∃ f, hx.TraceF hy f g := by
  obtain ⟨a, r⟩ := h.lift
  exact ⟨_, _, x.rel_out y p a, r⟩

end Solid
end BSD.P4.WX.Tray

/-!
## Traces of paid operations coming from the integral lattice
-/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context} {W : WX C} {p : Nat.Primes} {d : W.T}

namespace Tray.Solid

lemma TrSat.clear {x y : W.Tray} {hx : x.Solid} {hy : y.Solid}
    {e : TipFee W p} {f : Sat (x.slotF p) (y.slotF p) d} {g : TipSat x y e}
    {a : Sat x.slot y.slot d}
    (h : (x.pushSlot (.towerPlus _ p)).Rel (y.pushSlot (.towerPlus _ p)) a f)
    (t : ∀ i n, (hx.test (probe% W p i n)).Rel (hy.test _) a (g i n)) :
    hx.TrSat hy f g :=
  let k := x.rel_pushSat y (.towerIntPlus _ p) a
  ⟨_, k.through (x.same_exitFi p) (y.same_exitFi p) h,
      fun i n => k.through (hx.testFi_clear ..) (hy.testFi_clear ..) (t i n)⟩

end Tray.Solid

open Tray

variable {x y : W.α → Wrd W.I} {ps : List (Cut W.T)}
variable {f : ∀ i, WOp (x i) (y i)}

abbrev opTipFee (W : WX C) (p : Nat.Primes)
    {x y : W.α → Wrd W.I} (f : ∀ i, WOp (x i) (y i)) : TipFee W p :=
  fun i n => STw.ofTT (probe% W p i n).p (f i).cost

abbrev opTip (W : WX C) (p : Nat.Primes)
    {x y : W.α → Wrd W.I} (ps : List (Cut W.T)) (f : ∀ i, WOp (x i) (y i)) :
    TipSat (W.shelf ps x) (W.shelf ps y) (W.opTipFee p f) :=
  fun i n => (f i).eval (probe% W p i n).sense ((probe% W p i n).cuts W.dial ps)

/-- Evaluating an operation held by the station. -/
lemma tr_evalG {hx : (W.shelf ps x).Solid} {hy : (W.shelf ps y).Solid}
    (hf : W.station.Has ps d f) :
    hx.TrSat hy (W.evalG (.towerPlus _ p) ps d f) (W.opTip p ps f) :=
  .clear (W.rel_evalG _ _ _ _) (fun i n => hf.rel (probe% W p i n))

lemma opTip_le (hf : W.station.Has ps 0 f) (p) (i n) :
    W.opTipFee p f i n ≤ 0 :=
  (Txn.fee_iff.mp (hf.rel (probe% W p i n)).fee).trans
    (map_zero _).le

abbrev opNatTip (hf : W.station.Has ps 0 f) (p) :
    Tip (W.shelf ps x) (W.shelf ps y) p :=
  fun i n => ((W.opTip p ps f i n).relax (opTip_le hf p i n)).nat

lemma tr_evalG0 {hx : (W.shelf ps x).Solid} {hy : (W.shelf ps y).Solid}
    (hf : W.station.Has ps 0 f) :
    hx.TraceF hy (W.evalG0 (.towerPlus _ p) ps f) (opNatTip hf p) := by
  have h := (tr_evalG (hx := hx) (hy := hy) hf).relax le_rfl (e' := fun _ _ => 0)
    (opTip_le hf p) (fun _ _ => Txn.fee_iff.mp (.zero _))
  rw [Sat.relax_refl] at h
  exact h.nat

lemma Tray.Solid.TraceF.clear {x y : W.Tray} {hx : x.Solid} {hy : y.Solid}
    {f : x.slotF p ⟶ y.slotF p} {g : Tip x y p}
    {a : x.slot ⟶ y.slot}
    (h : (x.pushSlot (.towerPlus _ p)).NatRel (y.pushSlot (.towerPlus _ p)) a f)
    (t : ∀ i n, (hx.test (probe% W p i n)).NatRel (hy.test _) a (g i n)) :
    hx.TraceF hy f g := by
  have k := (Solid.TrSat.clear (hx := hx) (hy := hy) (e := fun _ _ => 0)
    (g := fun i n => .ofNat (g i n)) h.ofNat (fun i n => (t i n).ofNat)).nat
  simpa only [Sat.nat_ofNat] using k

variable {qs : List (Cut W.T)}

lemma Tray.Solid.TraceF.push {x y : W.Tray} {hx : x.Solid} {hy : y.Solid}
    (a : x.slot ⟶ y.slot) {g : Tip x y p}
    (t : ∀ i n, (hx.test (probe% W p i n)).NatRel (hy.test _) a (g i n)) :
    hx.TraceF hy (x.pushHom y (.towerPlus _ p) a) g :=
  .clear (x.rel_pushHom y _ a) t

lemma resPush (hy : (W.shelf qs x).Solid) (r : W.station.Restr ps qs)
    (g : Glass C.R) : QSlot.Restr (W.XG g x) ps qs :=
  castRestr (.clear _) g (hy.restr r)

lemma pushHom_res (hy : (W.shelf qs x).Solid) (r : W.station.Restr ps qs)
    (g : Glass C.R) :
    (W.shelf ps x).pushHom (W.shelf qs x) g (hy.res r) =
    QSlot.res _ _ _ (resPush hy r g) :=
  castMap_res (.clear _) g (hy.restr r)

lemma tr_res (hx : (W.shelf ps x).Solid) (hy : (W.shelf qs x).Solid)
    (r : W.station.Restr ps qs) :
    hx.TraceF hy (p := p)
      (QSlot.res _ _ _ (resPush hy r (.towerPlus _ p)))
      (fun i n => (probe% W p i n).sense.res _ (r (probe% W p i n))) := by
  rw [← pushHom_res hy r]
  exact .push (hx := hx) (hy := hy) (hy.res (ps := ps) r) (fun i n => hx.natRel_res hy r _)

end BSD.P4.WX

/-!
## Lifting insertion operations to the integral tower

The effective column need not exist as a map over all primes:
test directly over the chosen prime.
-/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Tray WOp

variable {C : Context} {W : WX C}
variable {x y : W.α → Wrd W.I} {ps qs : List (Cut W.T)}

/-- This global WOp may be used at each probe at zero fee. -/
def ZeroKeys (W : WX C) {x y : W.α → Wrd W.I}
    (f : ∀ i, WOp (x i) (y i)) : Prop :=
  ∀ s : W.Probe, Keyed s.p .glob 0 (f s.i)

namespace ZeroKeys

variable {f : ∀ i, WOp (x i) (y i)}
variable (hf : W.ZeroKeys f)
variable (hx : (W.shelf ps x).Solid) (hy : (W.shelf ps y).Solid)

abbrev slot (ps : List (Cut W.T)) (s : W.Probe) :=
  (hf s).act s.sense (s.cuts W.dial ps)

include hx hy in
lemma red (s : W.Probe) {m} (hm : m ≤ s.n) :
    (hx.redSlot s hm).Rel (hy.redSlot s hm)
      (hf.slot ps s) (hf.slot ps (s.power m)) := by
  refine Txn.rel_pt (.id _) (hy.scan.pmSense (s.power m)).toIsWeak
    (hx.scan.pmSense s).spannedHigh (hy.scan.pmSense s).spannedHigh (fun v => ?_)
  let k := hf s
  refine le_of_eq (Pt.eq_of_le ?_ (by simp)).symm
  exact s.sense.pt_eval_red_le hm (hx.regSense s)
    (hx.red_descends s hm) (hy.red_descends s hm)
    (r := .glob) (by simp) (by simp) (by simp)
    (k.avail.ready _) (k.avail.ready _)
    (k.single.fits (by simp)) (k.single.fits (by simp))
    (fun _ _ => rfl) k.cost k.cost le_rfl v

abbrev tip (ps : List (Cut W.T)) (p) :
    Tip (W.shelf ps x) (W.shelf ps y) p :=
  fun i n => (hf.slot ps (probe% W p i n)).nat

/-- Compatibility through reductions, via the Pt comparison. -/
lemma consistent (p) : hx.Consistent hy (hf.tip ps p) :=
  fun i _ n hm => (hf.red hx hy (probe% W p i n) hm).nat

lemma lift_exists (p) : ∃ f, hx.TraceFi hy f (hf.tip ps p) :=
  (hf.consistent hx hy p).lift

noncomputable def lift (hx : (W.shelf ps x).Solid) (hy : (W.shelf ps y).Solid)
    (p) : (W.shelf ps x).slotFi p ⟶ (W.shelf ps y).slotFi p :=
  (hf.lift_exists hx hy p).choose

lemma trace_lift (p) : hx.TraceFi hy (hf.lift hx hy p) (hf.tip ps p) :=
  (hf.lift_exists hx hy p).choose_spec

lemma res (r : W.station.Restr ps qs) (s : W.Probe) :
    (hf.slot ps s).nat ≫ s.sense.res _ (r s) =
    s.sense.res _ (r s) ≫ (hf.slot qs s).nat := by
  unfold slot Sense.res
  rw [← Keyed.qslot, ← Keyed.qslot, Sat.nat_qslot, Sat.nat_qslot]
  rw [← cancel_epi (QSlot.π _ _), QSlot.π_map_assoc, QSlot.π_res_assoc,
    QSlot.π_res, QSlot.π_map]

open QSlot in
lemma restrict {hx' : (W.shelf qs x).Solid} {hy' : (W.shelf qs y).Solid}
    {p a b} (ha : hx.TraceF hy a (hf.tip ps p))
    (hb : hx'.TraceF hy' b (hf.tip qs p)) (r : W.station.Restr ps qs) :
    a ≫ QSlot.res _ _ _ (resPush hy' r (.towerPlus _ p)) =
    QSlot.res _ _ _ (resPush hx' r (.towerPlus _ p)) ≫ b :=
  (ha.comp (tr_res hy hy' r)).eq ((tr_res hx hx' r).comp hb)
    (fun _ _ => hf.res r _)

end ZeroKeys

/-- Applies to effective column β. -/
lemma eff_keys (W : WX C) (V : Primary) (x : W.I) (c : ℝ) (a : V.obj.ι) :
    W.ZeroKeys (fun _ => (WAtom.effective V x c a).op) := by
  intro s
  exact ⟨by simp, WOp.effective_avail V x c a, by simp⟩

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
