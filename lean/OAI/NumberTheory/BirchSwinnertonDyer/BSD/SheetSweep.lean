module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Air
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SheetMaps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Swing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.OddBreeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plays
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.More
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.StepFee

/-!
# Sweeping sheets

We show that wind on unary sections takes sheets to sheets (read in
archimedean coordinates). This ultimately reduces to:
* Wind acting in η coordinates, so commuting with displayed operations.
* The unary comparison of ordinary wires to sensors being wind-equivariant.
* For dropping cutoff: Plays=0 in the gap means the action factors through a smaller
  section, paying for rollback through the modification.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4
open _root_.CategoryTheory CategoryTheory P2 P3 P3.Odd SharedCat Log

namespace Sense

variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p Unit)

variable (w : Wrd Unit) {d D D' : Pole}

private def breezeAir (f : R.OSat S.dir d) :
    S.Air (STw.path p d) where
  act x := S.wind x f
  sq x k hk i := S.wind_eta x f k hk i


lemma wind_row (f : R.OSat S.dir d) {ps}
    (h : S.HearBand ps ()) (i : w.ι) :
    ((S.wind w f).qslot ps).append (S.prismR ps w () i) =
      ((S.wind 1 f).qslot ps).prepend (S.prismR ps w () i) := by
  rw [← Sat.Sq.ofNat_iff, prismR,WOp.still,Sat.ofNat_nat]
  have ready := (WOp.rowAt_avail (unary_axes w) i 0).ready S
  exact ((S.breezeAir f).glide_single ready (by simp) (by simp)
    (WOp.single_rowAt _ _ _ _) h).flip.relax _ |>.flip

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.STw.can_path (p : Nat.Primes) (h : D + d ≤ D') :
    STw.path p D + STw.path p d ≤ STw.path p D' := by
  rw [← map_add]; exact (STw.path p).monotone' h

abbrev play {X Y : Sh Unit (STw p Unit) (Obj S.P)}
    (u : Sat X Y (STw.path p d)) (h : D+d ≤ D') :
    S.screen X D ⟶ S.screen Y D' :=
  S.apply.map (u.Γ.app _ _ (STw.can_path p h))

lemma play_square {X X' Y Y' : Sh Unit (STw p Unit) (Obj S.P)}
    {u : Sat X Y (STw.path p d)} {v : Sat X' Y' (STw.path p d)}
    {x : X ⟶ X'} {y : Y ⟶ Y'}
    (sq : u.append y = v.prepend x) (h : D+d ≤ D') :
    S.play u h ≫ (S.screenF D').map y = (S.screenF D).map x ≫ S.play v h := by
  replace sq := congrArg (fun a => a.Γ.app _ _ (STw.can_path p h)) sq
  rw [Sat.Γ_prepend,Sat.Γ_append, Sat.prepend_app, Sat.append_app] at sq
  simp only [play,screenF,← Functor.map_comp]
  rw [sq]

lemma play_qslot {X Y : Sh Unit (STw p Unit) (Obj S.P)}
    (u : Sat X Y (STw.path p d)) (h : D+d ≤ D') (ps) :
    S.play u h ≫ (S.screenF D').map (QSlot.π Y ps) =
      (S.screenF D).map (QSlot.π X ps) ≫ S.play (u.qslot ps) h :=
  S.play_square (Sat.ext fun a b _ => (Sat.π_qslot u ps a b _).symm) h

variable {s t s' t' : ℝ} {z : Cut (STw p Unit)}
variable (f : R.OSat S.dir d)

attribute [local instance_reducible] TMap.ofHom

lemma reader_wind (h : STw.Files p (AP s t) D z)
    (h' : STw.Files p (AP s' t') D' z) (k : D+d ≤ D') :
    S.reader w s t D z ≫ S.beam _ (f.onPane (AP s t) (AP s' t')) =
    S.play ((S.wind w f).qslot [z]) k ≫ S.reader w s' t' D' z := by
  apply S.reader_square w h h' _ _ (S.play ((S.wind 1 f).qslot [z]) k)
  · rw [lit,lit, ← watch_map_assoc,Category.assoc,play,
      ← Functor.map_comp, ← Functor.map_comp,
      (S.wind_breeze f).onPane_flash h h' (by simp [AP]) k]
    rfl
  · exact fun i => S.play_square (S.wind_row w f (S.hearBand h) i) k

lemma slide_wind (h : STw.Files p (AP s t) D z)
    (h' : STw.Files p (AP s' t') D' z) (k : D+d ≤ D') :
    S.slide w s t D z ≫ S.beam _ (f.onPane (AP s t) (AP s' t')) =
    S.play (S.wind w f) k ≫ S.slide w s' t' D' z := by
  rw [slide, Category.assoc, S.reader_wind w f h h' k, slide, screenπ_map,
    screenπ_map, ← Category.assoc, ← S.play_qslot, Category.assoc]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Loads.pay (h : D.Loads s) (h' : D'.Loads s')
    (k : D+d ≤ D') : d.PaysArch s s' := by
  intro x hx
  let y : PlaceOver (.infinite ()) := ⟨x,hx⟩
  change d y.lab ≤ _
  have l := k y.lab
  rw [Pole.add_apply,h y,h' y] at l
  linarith

lemma roll_wind (h : D.Loads s) (h' : D'.Loads s') (k : D+d ≤ D')
    (l : d.PaysArch t t') :
    S.roll w D s t ≫ S.beam _ (f.onPane (AP s t) (AP s' t')) =
    S.play (S.wind w f) k ≫ S.roll w D' s' t' := by
  apply S.roll_extend h h'
  intro a b ht ht' e z ha hb
  refine ⟨_, ?_, S.slide_wind w f ha hb k⟩
  have ks := h.pay h' k
  have short : d.CanSwing s t s' t' := ⟨ks,l⟩
  have long : d.CanSwing s a s' b := ⟨ks,ks.of_le (by linarith)⟩
  have bin := R.binary_sWire S.dir
  rw [beam_comp,beam_comp, Sat.move_onPane bin bin f
      (Pane.canMove_band _ le_rfl ht) short.move,
    Sat.onPane_move bin f long.move (Pane.canMove_band _ le_rfl ht')]

end Sense
namespace Sense

/-! ## Paying for rollback -/

open Limits

variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p Unit)

variable {d D D' : Pole}

/-- Pay for a factorization in a twist using vanishing in a slot. -/
lemma play_factor (x y : Wrd Unit)
    (F : Sat (S.X x) (S.X x) (STw.path p d))
    (z : Cut (STw p Unit)) (i : S.X y ⟶ S.X x)
    (r : Sat (S.X x) (S.X y) z.val)
    (ri : r.append i = (Sat.id _).relax z.2)
    (zero : F.qslot [z] = 0) (k : D+d ≤ D') :
    imageSubobject (S.play F k) ≤ imageSubobject ((S.screenF D').map i) := by
  let E := STw.path p D'
  let b := QSlot.π (S.X x) [z]
  let B := (S.screenF D').map b
  let A := S.apply.map ((Γ (S.X x)).go (sub_le_self E z.2))
  have ex : ExactPair A B := ((S.reg x z).exact_sections E).map S.apply
  have sq : S.play F k ≫ B = 0 := by
    unfold B b
    rw [S.play_qslot,zero]
    simp [play]
  have hz : E-z.val+z.val ≤ E := (sub_add_cancel ..).le
  have fact : S.apply.map (r.Γ.app _ _ hz) ≫ (S.screenF D').map i = A := by
    simp only [screenF,A,← Functor.map_comp]
    rw [← Sat.append_app, ← Sat.Γ_append, ri,Sat.Γ_relax,Sat.relax_app,
      Sat.Γ_id, Sat.id_app]
    rfl
  apply le_trans (Subobject.image_le_kernel_iff.mpr sq)
  rw [show kernelSubobject B = imageSubobject A from
        (ex.sc.exact_iff_image_eq_kernel.mp ex.exact).symm,
    ← fact,Subobject.image_comp]
  exact Subobject.push_le_image ..

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.append_eq {T C : Type*} [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] [Category* C]
    {F G H : T ⥤ C} {e : T} (r : Sat F G e) (i : G ⟶ H) :
    r.append i = (r.comp (Sat.ofNat i)).relax (add_zero _).le := by
  refine Sat.ext fun x y h => ?_
  rw [Sat.append_app,Sat.relax_app,Sat.comp_app _ _ h (add_zero y).le]
  simp

variable (P : Primary) {a a' : ℝ}

/-- Playing zero on the gap gives image through lowering. -/
lemma play_cutoff (lo : P.obj.DRWeights 0 1) (f : R.OSat S.dir d) (ha' : 0 < a') (h : a' ≤ a)
    (gap : (R.ops S.dir).Plays (PGood p) f.motion ⟨(a',a),h⟩ 0)
    (k : D+d ≤ D') :
    imageSubobject (S.play (S.wind (singleW P a) f) k) ≤
      imageSubobject ((S.screenF D').map
        (S.chordX (singleW P a') (singleW P a) (Coeff.Hom.matrix (𝟙 P.obj)))) := by
  let x := singleW P a
  let y := singleW P a'
  have c := Real.log_le_log ha' h
  let z := STw.logCut p c
  let w : WOp x y := WOp.rollFee (.plus P) () (Real.log a') (Real.log a) 1
  have hr : w.Heard S [] :=
    ⟨(WOp.rollFee_avail () (n := 1) (a := .plus P) (c := Real.log a') (d := Real.log a)
      lo (.inl ⟨c,rfl⟩)).ready S,by simp [w]⟩
  have fee : STw.ofTT p w.cost ≤ z.val := by
    simp [w,z,STw.logCut]
  let r := (w.eval S []).relax fee
  refine S.play_factor x y _ z _ r ?_ ?_ k
  · have caption : S.Says (WKey.InArch ∅) r (w.mat p) :=
      (Says.eval hr (by simp [w])).relax _
    have txt := S.chordX_writes (S.rings_cutoff P ha' h)
    rw [append_eq]
    refine ((caption.comp txt.ink).relax _).eq (Says.id.relax _)
      (S.accurate_arch (fun _ t => nomatch t)) ?_
    intro g _
    simp [w]
  · apply S.wind_plays_zero
    simpa [Real.exp_log ha',Real.exp_log (ha'.trans_le h)]

end Sense
end BSD.P4

namespace BSD.P2.Realization
open _root_.CategoryTheory CategoryTheory Limits P3 P3.Odd P4 Log SharedCat

variable (R : Realization) [R.World]
    (x : ℝ) (P : Primary) {b b' : Backdrop} {a a' s t s' t' : ℝ}
    (p : Nat.Primes) (n : ℕ)
    {d : Pole} (f : R.OSat (realAxis x) d)

@[reassoc]
lemma write_swing
    (hd : b.atDepth s + d ≤ b'.atDepth s') (ht : d.PaysArch t t') :
    R.write x P p n b a s t ≫ (R.eye p n).map (R.swing x P.obj.ι s t s' t' f) =
    (R.booth x p n).play ((R.booth x p n).wind (Sense.singleW P a) f) hd ≫
      R.write x P p n b' a s' t' :=
  (R.booth x p n).roll_wind (Sense.singleW P a) f
    (b.loads s) (b'.loads s') hd ht

lemma swing_sheet_core (lo : P.obj.DRWeights 0 1)
    (ha : 0 < a) (ha' : 0 < a')
    (hd : b.atDepth s + d ≤ b'.atDepth s')
    (ht : d.PaysArch t t')
    (gap : ∀ h : a' < a, (R.ops (realAxis x)).Plays (PGood p) f.motion ⟨(a',a), h.le⟩ 0) :
    (R.sheet x P b a s t p n).push ((R.eye p n).map (R.swing x P.obj.ι s t s' t' f)) ≤
    R.sheet x P b' a' s' t' p n := by
  rw [R.sheet_post, ← Subobject.image_comp,R.write_swing _ _ _ _ _ hd ht,Subobject.image_comp]
  rcases le_or_gt a a' with h|h
  · apply le_trans _ (R.sheet_cutoff_core _ _ _ _ ha h)
    rw [R.sheet_post]; exact Subobject.push_le_image ..
  · rw [R.sheet_post]
    have le := (R.booth x p n).play_cutoff P lo f ha' h.le (gap h) hd
    change _ ≤ imageSubobject (R.thread x P p n P (𝟙 P.obj) b' a' a s') at le
    apply le_trans (Subobject.push_mono _ le)
    have rings := (R.booth x p n).rings_cutoff P ha' h.le
    rw [← Subobject.image_comp,R.write_thread _ _ _ _ _ _ rings]
    simp [strand]

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
