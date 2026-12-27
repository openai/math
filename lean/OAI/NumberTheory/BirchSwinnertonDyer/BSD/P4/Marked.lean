module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Execute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FullMotion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Launch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Segment.Exact

/-!
# Marked removal formula

On a band, with equal lengths, arbitrary caps, paying the fee,
the component of removal is given by some solution through the
same zigzag with a root marker added throughout.

At sufficiently high caps, the unmarked solution induces a marked
solution by passing to quotients: it carries the mark kernel into
the mark kernel by naturality with removal lower down (decrease
both caps by the mark length, preserving payment). The induced
map gives the actual band component by high-cap reading.

Thus raise away from the marker to sufficiently high caps. Solutions
there indeed give solutions here: these away increases are invertible
on the marked slots (including in checking the last lock).

No uniqueness of marked solution required.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Limits

namespace Zig

private lemma pullThrough {D : Type*} [Category* D] {x y x' y' : D}
    {h : Zig x y} {k : Zig x' y'} {a : x ⟶ x'} {b : y ⟶ y'}
    {f g} (sq : f ≫ b = a ≫ g) (hg : k.Through g)
    (gate : IsIso h.gate) (gate' : IsIso k.gate)
    (G : h.Gate ⟶ k.Gate) (M : h.Mid ⟶ k.Mid) (L : h.Lock ⟶ k.Lock)
    (iso : IsIso L) (e : h.enter ≫ G = a ≫ k.enter)
    (v : h.gate ≫ G = M ≫ k.gate)
    (u : h.lock ≫ L = M ≫ k.lock)
    (c : h.check ≫ L = b ≫ k.check) :
    h.Through f := by
  obtain ⟨t,te,tl⟩ := hg
  let s := h.enter ≫ inv h.gate
  have se : s ≫ h.gate = h.enter := by simp [s]
  clear_value s
  have st : s ≫ M = a ≫ t := by
    rw [← cancel_mono k.gate, Category.assoc, Category.assoc, te,← v,
      ← Category.assoc,se,e]
  refine ⟨s,se,?_⟩
  rw [← cancel_mono L, Category.assoc, Category.assoc, u,c,
    ← Category.assoc, st, Category.assoc, tl, ← Category.assoc, ← sq, Category.assoc]

end Zig

namespace WX

variable {C : Context} {W : WX C}

attribute [local instance_reducible] QSlot
attribute [local irreducible] Γ

/-! ### The marked quotient at high caps -/

namespace WireBox

variable (x : W.WireBox) (v : W.Plc)

private lemma fillsER (a t) : (x.boxE a).Fills (x.boxR v a t) := .addCut ..

private lemma fillsR (t) {a b} (ab : a ≤ b) :
    (x.boxR v a t).Fills (x.boxR v b t) :=
  .inc (t := x.base.toTray.cut (x.mark v t)) (x.refinesR v t ab).d

private abbrev charge (t : W.Depth) := v.single (max t 0)

private lemma pos (t : W.Depth) : 0 ≤ charge v t := by simp [charge]

private lemma tailE (a t) : (x.boxE (a - charge v t)).Fills (x.boxE a) :=
  .inc (x.refinesE (sub_le_self a (pos v t))).d

private lemma segment (a t) :
    (x.boxE (a - charge v t)).Segment (x.boxE a) (x.boxR v a t) := by
  have e : x.boxE (a - charge v t) = (x.boxE a).shift (-(x.mark v t).val) :=
    Box.ext rfl rfl (by
      rw [Box.shift_d, boxE_d, boxE_d,map_sub,← add_sub_assoc,← sub_eq_add_neg]; rfl)
  rw [e]
  exact .insert _ _ (.refl _) (.refl _) (.refl _)

variable {x}

private lemma Valid.tail_ses (h : x.Valid) (a t) (high : x.High (a - charge v t)) :
    IsSES (x.tailE v a t).hom (x.fillsER v a t).hom :=
  (x.segment v a t).ses (h.soundE high) (h.blankE ..) (h.blankR ..)

end WireBox


/-! ### Passing to quotient -/

namespace Needle.Fired
variable {n : W.Needle} {x y u v r s : W.Box}

private lemma reduce (lo : n.Fired u v) (hi : n.Fired x y) (mark : n.Pass r s)
    (a : u.Fills x) (b : v.Fills y) (p : x.Fills r) (q : y.Fills s)
    (left : IsSES a.hom p.hom) (right : IsSES b.hom q.hom)
    (gate : IsIso mark.zig.gate) :
    ∃ f, mark.zig.Through f ∧ p.hom ≫ f = hi.hom ≫ q.hom := by
  have t : a.hom ≫ hi.hom ≫ q.hom = 0 := by
    rw [← Category.assoc, ← lo.naturality hi a b, Category.assoc, right.zero, comp_zero]
  have eq := left.g_desc _ t
  exact ⟨_,(hi.sq mark p q).descend hi.through eq.symm left.epi gate,eq⟩

end Needle.Fired


/-! ### Pulling back from higher caps -/

namespace Needle.Pass

variable {n : W.Needle} {x y x' y' : W.Box}

open Box.Fills

private lemma pull (h : n.Pass x y) (k : n.Pass x' y')
    (a : x.Fills x') (b : y.Fills y')
    {f g} (sq : f ≫ b.hom = a.hom ≫ g) (hg : k.zig.Through g)
    (gate : IsIso h.zig.gate) (gate' : IsIso k.zig.gate)
    (iso : IsIso (n.fills_lock b).hom) :
    h.zig.Through f := by
  have G := n.fills_gate a b
  have M := n.fills_mid a b
  have L := n.fills_lock b
  exact Zig.pullThrough sq hg gate gate' G.hom M.hom L.hom iso
    ((h.toGate.hom_comp G).trans (a.hom_comp k.toGate).symm)
    ((h.midGate.hom_comp G).trans (M.hom_comp k.midGate).symm)
    ((h.midLock.hom_comp L).trans (M.hom_comp k.midLock).symm)
    ((h.toLock.hom_comp L).trans (b.hom_comp k.toLock).symm)

end Needle.Pass


private lemma Box.Fills.iso_away {x y : W.Box} (f : x.Fills y)
    (r : x.Refines y) (tray : x.toTray = y.toTray) (h : x.Blank)
    {v : W.Plc} {i : W.I} {t} (mem : W.pin i v t ∈ x.ps)
    (d : W.Cap) (zero : v.get d = 0) (eq : y.d - x.d = W.pole i d) :
    IsIso f.hom :=
  r.iso_tray tray (h.iso_away mem d zero r.d eq)

namespace WireBox

variable (x : W.WireBox) (v : W.Plc)

private lemma iso_lock (n : W.Needle) (t) {a b} (ab : a ≤ b)
    (e : v.get a = v.get b) (h : (n.lock (x.boxR v a t)).Blank) :
    IsIso (n.fills_lock (x.fillsR v t ab)).hom := by
  have r : (n.lock (x.boxR v a t)).Refines (n.lock (x.boxR v b t)) := by
    exact ((x.refinesR v t ab).shift _).cut _
  have tray (c) : (n.lock (x.boxR v c t)).toTray =
      (x.base.toTray.cut (x.mark v t)).cut n.Z := rfl
  apply Box.Fills.iso_away _ r ((tray _).trans (tray _).symm) h (v := v) (i := x.root) (t := t)
    (List.mem_cons_of_mem _ List.mem_cons_self) (b-a) (by simp [e])
  change (x.base.d + W.pole x.root b + n.P.val) - (x.base.d + W.pole x.root a + n.P.val) = _
  rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, map_sub]

variable {x} {y : W.WireBox}
variable {X Y : W.α → TreeWire C}
variable {hx : x.Records X} {hy : y.Records Y}
variable {v} {a b a' b' : W.Cap} {k l k' l' : W.Depth}

private lemma pullR
    {ha' : v.get a' = -k} {hb' : v.get b' = -k'}
    {m : Records.Actions X Y v}
    {g : x.secR v a' (l-k) ⟶ y.secR v b' (l'-k')}
    (rg : hx.OnR hy v l l' ha' hb' m g)
    (ia : a ≤ a') (ib : b ≤ b')
    (ha : v.get a = -k) (hb : v.get b = -k') :
    ∃ f, f ≫ (y.fillsR v _ ib).hom = (x.fillsR v _ ia).hom ≫ g ∧
      hx.OnR hy v l l' ha hb m f := by
  have α := x.refinesR v (l-k) ia
  have β := y.refinesR v (l'-k') ib
  have : IsIso β.hom := hy.valid.isoR v _ ib (hb.trans hb'.symm)
  let f := α.hom ≫ g ≫ inv β.hom
  have sq : f ≫ β.hom = α.hom ≫ g := by simp [f]
  clear_value f
  refine ⟨f, sq, (Records.onR_increase ia ib ?_).mpr rg⟩
  rw [y.refinesR_hom v _ ib, x.refinesR_hom v _ ia] at sq
  exact sq

end WireBox


namespace BranchPose

variable {p q : W.Pose} {X Y : W.α → Ribbon} {b : W.α → Branch}
variable {hx : p.Lays X} {hy : q.Lays Y}
variable (h : W.BranchPose hx hy b)

open WireBox

variable [Nonempty W.α]
variable (v : W.Plc) {a c : W.Cap} {k l k' l' : W.Depth}
variable (pay : a + h.cost ≤ c)
variable (ha : v.get a = -k) (hc : v.get c = -k') (len : l-k = l'-k')

include pay in
omit [Nonempty W.α] in
private lemma pay_sub (d : W.Cap) : (a - d) + h.cost ≤ c - d := by
  simpa only [sub_eq_add_neg,add_right_comm a (-d)] using add_le_add_left pay (-d)

include pay ha hc len in
private lemma stop (i) :
    (((b i).removal C (X i) (Y i)).localMap (v i)).Allows (l i) (l' i) :=
  (h.onE_removal (h.pay_sub pay (v.single (l-k)))).allows_start
    (by rw [Places.get_sub,Places.get_single,ha]; abel)
    (by rw [Places.get_sub,Places.get_single,len,hc]; abel) i

private lemma through_high
    (x : hx.wireBox.High (a - charge v (l-k)))
    (y : hy.wireBox.High (c - charge v (l'-k'))) :
    ∃ f, (h.passR v pay len).zig.Through f ∧
      hx.records.OnR hy.records v l l' ha hc
        (fun i => ((b i).removal C (X i) (Y i)).localMap (v i)) f := by
  have pay' : (a - charge v (l-k)) + h.cost ≤ c - charge v (l'-k') := by
    rw [len]; exact h.pay_sub pay _
  obtain ⟨f,hf,sq⟩ := (h.fired pay').reduce (h.fired pay) (h.passR v pay len)
    (hx.wireBox.tailE v a (l-k)) (hy.wireBox.tailE v c (l'-k'))
    (hx.wireBox.fillsER ..) (hy.wireBox.fillsER ..)
    (hx.records.valid.tail_ses v _ _ x) (hy.records.valid.tail_ses v _ _ y)
    (h.gateR v pay len)
  refine ⟨f,hf,(h.onE_removal pay).readR ha hc (h.stop v pay ha hc len) ?_ ?_ ?_ sq⟩
  · exact le_trans x (Ctrl.deg_mono (sub_le_self _ (pos v _)))
  · exact le_trans y (Ctrl.deg_mono (sub_le_self _ (pos v _)))
  · refine le_trans x (Ctrl.deg_mono ?_)
    rw [charge,cap_sub_mark v ha]
    exact v.set_mono le_rfl (neg_le_neg le_sup_left)

private lemma through_lower {a' c' : W.Cap}
    (pay' : a' + h.cost ≤ c')
    (ia : a ≤ a') (ic : c ≤ c') (ea : v.get a = v.get a') (ec : v.get c = v.get c')
    (x : hx.wireBox.High (a' - charge v (l-k)))
    (y : hy.wireBox.High (c' - charge v (l'-k'))) :
    ∃ f, (h.passR v pay len).zig.Through f ∧
      hx.records.OnR hy.records v l l' ha hc
        (fun i => ((b i).removal C (X i) (Y i)).localMap (v i)) f := by
  obtain ⟨g,hg,rg⟩ := h.through_high v pay'
    (ea.symm.trans ha) (ec.symm.trans hc) len x y
  have α := hx.wireBox.fillsR v (l-k) ia
  have β := hy.wireBox.fillsR v (l'-k') ic
  obtain ⟨f,sq,rf⟩ := pullR rg ia ic ha hc
  have Z := hy.blank₂ (q.sprig_pin v (l'-k')) h.sprig_Z h.leaf_ne
  exact ⟨f, (h.passR v pay len).pull (h.passR v pay' len) α β sq hg
    (h.gateR v pay len) (h.gateR v pay' len) (hy.wireBox.iso_lock v _ _ ic ec Z),
    rf⟩


/-- The marked formula for removal. -/
lemma through_removal :
    ∃ f, (h.passR v pay len).zig.Through f ∧
      hx.records.OnR hy.records v l l' ha hc
        (fun i => ((b i).removal C (X i) (Y i)).localMap (v i)) f := by
  -- First raise the input away; adjust output to pay, then raise
  -- output further away if necessary.
  let d := charge v (l-k)
  let e := charge v (l'-k')
  let a' := v.spare.bump a (hx.wireBox.ceil + d.deg)
  let c₁ := c ⊔ (a' + h.cost)
  let c' := v.spare.bump c₁ (hy.wireBox.ceil + e.deg)
  have ea : v.get a = v.get a' := (v.get_spare_bump ..).symm
  have ec : v.get c = v.get c' := by
    rw [show v.get c' = v.get c₁ from v.get_spare_bump ..]
    unfold c₁
    rw [Places.get_sup,Places.get_add,← ea,← Places.get_add,sup_eq_left.mpr (v.get_mono pay)]
  apply h.through_lower v pay ha hc len (le_trans le_sup_right (v.spare.le_bump _ _))
    (v.spare.le_bump _ _) (le_trans le_sup_left (v.spare.le_bump _ _)) ea ec
  · rw [High, Ctrl.deg_sub, le_sub_iff_add_le]
    exact v.spare.high_bump _ _
  · rw [High, Ctrl.deg_sub, le_sub_iff_add_le]
    exact v.spare.high_bump _ _

end BranchPose
end WX

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
