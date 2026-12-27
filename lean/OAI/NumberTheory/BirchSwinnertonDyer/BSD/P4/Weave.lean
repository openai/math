module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Execute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Launch

/-!
# Two removals

In the removal square (b horizontally, c vertically), keep the
zigzags for b. Fire c not only at both endpoints but also on each
of the three intermediates (gate, middle, lock). Each such problem is
just like c on the right: payment, cover, denominator slide and the
two omissions persist, and the regularity tests remain forests.
Compatibility of c with ordinary restrictions now shows that c
intertwines the two zigzags, hence commutes with b too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory LegTwist

namespace WX

variable {C : Context} {W : WX C}

namespace Needle

lemma weave {x y z w : W.Box} {n n' m m' : W.Needle}
    (xy : n.Fired x y) (zw : n'.Fired z w)
    (xz : m.Fired x z) (yw : m'.Fired y w)
    (hor : n = n') (ver : m = m')
    (gate : m'.Fired (n'.gate x y) (n'.gate z w))
    (mid : m'.Fired (n'.mid x y) (n'.mid z w))
    (lock : m'.Fired (n'.lock y) (n'.lock w)) :
    xy.hom ≫ yw.hom = xz.hom ≫ zw.hom := by
  subst n m
  exact Zig.Sq.comm
    ⟨gate.hom, mid.hom, lock.hom,
      (xz.naturality gate xy.toGate zw.toGate).symm,
      (mid.naturality gate xy.midGate zw.midGate).symm,
      (mid.naturality lock xy.midLock zw.midLock).symm,
      (yw.naturality lock xy.toLock zw.toLock).symm⟩
    xy.through zw.through zw.monic zw.mono

end Needle


variable {p q r s : W.Pose} {X Y Z S : W.α → Ribbon} {b c : W.α → Branch}
variable {hx : p.Lays X} {hy : q.Lays Y} {hz : r.Lays Z} {hs : s.Lays S}
variable [Nonempty W.α]

namespace BranchPose

section
variable (h : W.BranchPose hx hy b)

/-- Changing between input and output twists doesn't affect spectator leaves. -/
lemma outside (u v : W.Cap) {i} (hub : i ≠ q.root) (leaf : i ≠ h.leaf) :
    i ∉ ((hx.wireBox.boxE u).d - (hy.wireBox.boxE v).d).live 0 := by
  have e : hx.base i = hy.base i := by
    refine Ctrl.ext (funext fun a => ?_)
    rw [Sample.base_apply,Sample.base_apply]
    exact (h.fits a).base_away _ (by rw [← h.leaf_eq]; exact (W.k a).injective.ne leaf)
  change i ∉ ((hx.twist + W.pole p.root u) - (hy.twist + W.pole q.root v)).live 0
  rw [h.root]
  simp [notMem_live,Sample.twist,pole_apply,hub,e]

lemma leaf_eq_of (k : W.BranchPose hz hs b) : h.leaf = k.leaf :=
  let a : W.α := Classical.ofNonempty
  (W.k a).injective (by rw [h.leaf_eq,k.leaf_eq])

end

section Square
variable (xy : W.BranchPose hx hy b) (xz : W.BranchPose hx hz c)
  (ys : W.BranchPose hy hs c) (zs : W.BranchPose hz hs b)
include xy xz ys zs

omit [Nonempty W.α] in
lemma square (a) : Branch.Square (b a) (c a) (X a) (Y a) (Z a) (S a) :=
  ⟨xy.fits a,xz.fits a,ys.fits a,zs.fits a⟩


omit [Nonempty W.α] in
lemma cost_square : xy.cost = zs.cost :=
  Ctrl.ext (funext fun a => by
    rw [cost_apply,cost_apply,Branch.costPole, (square xy xz ys zs a).cost])

lemma bill_square : xy.bill = zs.bill := by
  ext : 1
  rw [bill_val,bill_val,cost_square xy xz ys zs,ys.root]

omit [Nonempty W.α] in
lemma needle_square : xy.needle = zs.needle :=
  xy.needle_eq zs (fun a => (square xy xz ys zs a).matchLeaf)

lemma weave {x y z w : W.Cap}
    (top : x + xy.cost ≤ y) (left : x + xz.cost ≤ z)
    (right : y + ys.cost ≤ w) (bot : z + zs.cost ≤ w) :
    (xy.fired_impl top).hom ≫ (ys.fired_impl right).hom =
      (xz.fired_impl left).hom ≫ (zs.fired_impl bot).hom := by
  have rdy := ys.ready right
  have ne : ys.leaf ≠ zs.leaf :=
    fun e => xy.fresh ((e.trans (zs.leaf_eq_of xy)) ▸ ys.leaf_mem)
  have hk : ys.leaf ≠ zs.hook :=
    fun e => zs.hook_mem.elim (fun f => ys.leaf_ne (e.trans f)) (fun m => ys.fresh (e ▸ m))
  have hp : ys.leaf ∉ zs.needle.P.val.live 0 :=
    fun t => (live_pair _ _ _ t).elim ne hk
  have mid0 := rdy.reset _ _
    (xy.outside x y (by rw [ys.root]; exact ys.leaf_ne) (by rw [xy.leaf_eq_of zs]; exact ne))
    (zs.outside z w ys.leaf_ne ne)
    (by rw [← bill_square xz xy zs ys]; exact (xz.ready left).paid)

  have mid := mid0.shift hp hp (by rw [add_right_comm]; exact add_le_add_left mid0.paid _)
  apply Needle.weave _ _ _ _ (needle_square xy xz ys zs) (needle_square xz xy zs ys)
  · have gate := mid.cut (p := zs.needle.F) (fun t => (live_pair _ _ _ t).elim ne hk)
    exact gate.fired
      (hs.blank₂ zs.sprig_F ys.sprig_F ne)
      (hs.blank₂ zs.sprig_F ys.sprig_Z ne)
      (hs.blank₂ zs.sprig_F ys.sprig_bill zs.leaf_ne.symm)
  · exact mid.fired ys.blank_F_impl ys.blank_Z_impl (hs.blank₁ ys.sprig_bill)
  · have lock0 := rdy.shift hp hp (by rw [add_right_comm]; exact add_le_add_left rdy.paid _)
    have lock := lock0.cut (p := zs.needle.Z) (fun t => ne (live_unary _ _ t))
    exact lock.fired
      (hs.blank₂ zs.sprig_Z ys.sprig_F ne)
      (hs.blank₂ zs.sprig_Z ys.sprig_Z ne)
      (hs.blank₂ zs.sprig_Z ys.sprig_bill zs.leaf_ne.symm)


omit xy xz ys zs [Nonempty W.α] in
private lemma high (v : W.Plc) (x : W.WireBox) (a : W.Cap) :
    ∃ d, a ≤ d ∧ x.High d :=
  ⟨_, v.le_bump a x.ceil, v.high_bump _ _⟩

/-- Thus equal global composites: take four sufficiently high caps. -/
lemma comm_removal (i) :
    (b i).removal C (X i) (Y i) ≫ (c i).removal C (Y i) (S i) =
      (c i).removal C (X i) (Z i) ≫ (b i).removal C (Z i) (S i) := by
  apply Wide.Hom.ext_E
  intro a
  obtain ⟨x,le,xh⟩ := high xy.place hx.wireBox (Ctrl.const _ a)
  obtain ⟨y,top,yh⟩ := high xy.place hy.wireBox (x + xy.cost)
  obtain ⟨z,left,zh⟩ := high xy.place hz.wireBox (x + xz.cost)
  obtain ⟨w,both,wh⟩ := high xy.place hs.wireBox ((y + ys.cost) ⊔ (z + zs.cost))
  obtain ⟨right,bot⟩ := sup_le_iff.mp both
  have m := (xy.onE_removal top).comp (ys.onE_removal right) yh
  have n := (xz.onE_removal left).comp (zs.onE_removal bot) zh

  have m' := m.congr (fun _ => rfl) (weave xy xz ys zs top left right bot)
  exact ⟨x i, w i, le i, (hx.records.high _).mp xh i, (hs.records.high _).mp wh i,
    m.allows i, n.allows i, (m'.sees i ..).symm.trans (n.sees i ..)⟩

end Square
end BranchPose
end WX

namespace Branch

lemma Square.comm_removal {C : Context} {b c : Branch} {X Y Z S : Ribbon}
    (h : Square b c X Y Z S)
    (hx : X.Valid C) (hy : Y.Valid C) (hz : Z.Valid C) (hs : S.Valid C) :
    b.removal C X Y ≫ c.removal C Y S = c.removal C X Z ≫ b.removal C Z S := by
  obtain ⟨W,i,covers⟩ := hx.block.exists_cover
  have : Nonempty W.α := ⟨i⟩
  have := covers.one
  obtain ⟨_,_,x,y,⟨xy⟩⟩ := covers.branchPose hx hy h.xy
  obtain ⟨_,_,z,s,⟨zs⟩⟩ := (covers.mono (h.xz.live _)).branchPose hz hs h.zw
  obtain ⟨xz⟩ := x.branchPose z (fun _ => h.xz) i
  obtain ⟨ys⟩ := y.branchPose s (fun _ => h.yw) i
  exact xy.comm_removal xz ys zs i

end Branch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
