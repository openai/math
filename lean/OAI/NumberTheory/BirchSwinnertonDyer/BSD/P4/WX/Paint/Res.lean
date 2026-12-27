module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint.Compose
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.StackHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Listen

/-!
# Paint: slots, restrictions, and cancellation
-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint
open _root_.CategoryTheory CategoryTheory Limits SharedCat QSlot P2 Limb

variable {C : Context} {W V : WX C}
variable {P Q R : Type*} [Category.{0} P] [Category.{0} Q] [Category.{0} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]

lemma high_projection (p : W.Paint P) {x : W.Tray} (hx : x.Blank) :
    ∀ᶠ t in W.rays.high, IsSplitEpi ((Γmap (π (p.pa x.w) x.ps)).app t) := by
  filter_upwards [(p.regular hx).epi_high (p.isPMat hx.valid).conc_high,
    (p.trayPM hx).repr_high] with t ht r
  exact Obj.splitEpi r _

private lemma descent {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {D : Type*} [Category* D] [Preadditive D] [HasCokernels D] {X : T ⥤ D}
    {d ps qs} (f : Sat (QSlot X ps) (QSlot X ps) d)
    (i : Restr X ps qs) :
    (f.descend i i).prepend (π _ qs) =
      (f.prepend (π _ ps)).append (res _ _ _ i) := by
  refine Sat.ext fun _ _ _ => ?_
  rw [Sat.prepend_app,← π_res _ _ _ i,NatTrans.comp_app,Category.assoc,Sat.res_descend,
    Sat.append_app,Sat.prepend_app,Category.assoc]

namespace Along

variable {p : W.Paint P} {q : V.Paint Q} {s : W.Step V} {F : P ⥤ Q} [F.Additive]
variable (h : p.Along q s F)

variable {x x' : W.Tray} {y y' : V.Tray}
    (hx : x.Blank) (hy : y.Blank) (e : s.MatchTray x y)

lemma rel_of_π {hx' : x'.Blank} {hy' : y'.Blank} {e' : s.MatchTray x' y'}
    {d d'} {f : Sat (p.tray x) (p.tray x') d} {g : Sat (q.tray y) (q.tray y') d'}
    (r : (h.model hx.valid e.w).Rel (h.txn hx' hy' e')
      (f.prepend (π _ x.ps)) (g.prepend (π _ y.ps))) :
    (h.txn hx hy e).Rel (h.txn hx' hy' e') f g :=
  Txn.rel_cancel_π s.rays (q.trayPM hy').toIsWeak
    (p.isPMat hx.valid).conc_high (p.regular hx) (h.natRel_π hx hy e) r

lemma natRel_res {ps qs}
    (hx' : Tray.Blank (W := W) ⟨x.w,ps⟩)
    (hy' : Tray.Blank (W := V) ⟨y.w,qs⟩)
    (e' : s.MatchTray ⟨x.w,ps⟩ ⟨y.w,qs⟩)
    (i : Restr (p.pa x.w) x.ps ps)
    (j : Restr (q.pa y.w) y.ps qs) :
    (h.txn hx hy e).NatRel (h.txn hx' hy' e') (res _ _ _ i) (res _ _ _ j) :=
  Txn.natRel_res_high s.rays (q.trayPM hy').toIsWeak
    (p.isPMat hx.valid).conc_high (p.regular hx)
    (h.natRel_π hx hy e) (h.natRel_π hx' hy' e') i j

lemma rel_descend {d d' ps qs}
    {f : Sat (p.tray x) (p.tray x) d} {g : Sat (q.tray y) (q.tray y) d'}
    (r : (h.txn hx hy e).Rel (h.txn hx hy e) f g)
    (hx' : Tray.Blank (W := W) ⟨x.w,ps⟩)
    (hy' : Tray.Blank (W := V) ⟨y.w,qs⟩)
    (e' : s.MatchTray ⟨x.w,ps⟩ ⟨y.w,qs⟩)
    (i : Restr (p.pa x.w) x.ps ps)
    (j : Restr (q.pa y.w) y.ps qs) :
    (h.txn hx' hy' e').Rel (h.txn hx' hy' e') (f.descend i i) (g.descend j j) := by
  apply h.rel_of_π
  rw [descent,descent]
  exact (r.prepend (h.natRel_π hx hy e)).append (h.natRel_res hx hy e hx' hy' e' i j)

end Along

namespace Pair

variable {L M : W.Limb} {K : BiAdd P Q R}
variable {p : L.wx.Paint P} {q : M.wx.Paint Q} {r : W.Paint R}
variable (h : Pair L M p q r K)

variable {x x' : L.wx.Tray} {y y' : M.wx.Tray} {z z' : W.Tray}
variable (w : QWeft L M (.clear _) x y z)

lemma rel_of_π {w' : QWeft L M (.clear _) x' y' z'}
    {a b c}
    {i : Sat (p.tray x) (p.tray x') a}
    {j : Sat (q.tray y) (q.tray y') b}
    {k : Sat (r.tray z) (r.tray z') c}
    (f : (h.model w.toWeft).Rel (h.stack w')
      (i.prepend (π _ x.ps)) (j.prepend (π _ y.ps)) (k.prepend (π _ z.ps))) :
    (h.stack w).Rel (h.stack w') i j k :=
  f.of_prepend (L.raysLeft M) (L.raysRight M) (r.trayPM w'.final_blank).toIsWeak
    (h.natRel_π w) (p.high_projection w.left_blank) (q.high_projection w.right_blank)

private lemma through {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {D : Type*} [Category* D] {X Y Z : T ⥤ D}
    (a : X ⟶ Y) (b : Y ⟶ Z) :
    (Sat.ofNat b).prepend a = Sat.ofNat (a ≫ b) := by
  refine Sat.ext fun _ _ _ => ?_
  rw [Sat.prepend_app,Sat.ofNat_app,Sat.ofNat_app,NatTrans.comp_app,Category.assoc]

lemma natRel_res {ps qs rs} (w' : QWeft L M (.clear _) ⟨x.w,ps⟩ ⟨y.w,qs⟩ ⟨z.w,rs⟩)
    (e : w.toWeft = w'.toWeft)
    (i : Restr (p.pa x.w) x.ps ps)
    (j : Restr (q.pa y.w) y.ps qs)
    (k : Restr (r.pa z.w) z.ps rs) :
    (h.stack w).NatRel (h.stack w') (res _ _ _ i) (res _ _ _ j) (res _ _ _ k) := by
  apply Stack.rel_ofNat.mp
  apply h.rel_of_π w
  rw [through,through,through,π_res,π_res,π_res,e]
  exact (h.natRel_π w').ofNat

lemma rel_descend {a b c ps qs rs}
    {f : Sat (p.tray x) (p.tray x) a}
    {g : Sat (q.tray y) (q.tray y) b}
    {l : Sat (r.tray z) (r.tray z) c}
    (rel : (h.stack w).Rel (h.stack w) f g l)
    (w' : QWeft L M (.clear _) ⟨x.w,ps⟩ ⟨y.w,qs⟩ ⟨z.w,rs⟩)
    (e : w.toWeft = w'.toWeft)
    (i : Restr (p.pa x.w) x.ps ps)
    (j : Restr (q.pa y.w) y.ps qs)
    (k : Restr (r.pa z.w) z.ps rs) :
    (h.stack w').Rel (h.stack w') (f.descend i i) (g.descend j j) (l.descend k k) := by
  apply h.rel_of_π
  rw [descent,descent,descent,← e]
  exact (rel.prepend (h.natRel_π w)).append (h.natRel_res w w' e i j k)

end Pair
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint
