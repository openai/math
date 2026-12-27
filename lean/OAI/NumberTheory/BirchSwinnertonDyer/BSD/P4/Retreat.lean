module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Theorem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Stair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchEval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin


@[expose] public section
noncomputable section

/-!
## Amplifying the division estimate to a multiple leg step

Suppose, on an exact arch slot, at precision M, p factors through q by sliding,
and at precision N, t kills. If already at precision M+N, q+t kills, then
at precision M+N also p+t kills. This follows on high sections by the product
weight estimate on (p−f q) t, for a lift f.

As a consequence, if n·q kills exactly, and p slides at M as above, then
(2n)·p kills at n·M. Thus doubling a division rate uniformly handles all
positive multiples of an elementary leg cut.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX
open _root_.CategoryTheory CategoryTheory P2 SharedCat QSlot

variable {C : Context} {W : WX C}

namespace Bulk

open Filter P3.Vol

variable {M N : W.α → ℝ}

section Matrix
variable {a b c d : W.arch.Cat}

private lemma zero_iff (f : a ⟶ b) :
    (W.mist M).map f = 0 ↔
      ScaledWeight W.arch.u W.arch.T (-M) (fun i => (W.arch.eval i).map f) :=
  (W.arch.atPrec M).toPrec_zero rfl f

private lemma base (f : a ⟶ b) : (W.mist 0).map f = 0 := by
  rw [zero_iff, neg_zero]
  exact W.arch.wt_eval f

private lemma composite (f : a ⟶ c) (t : c ⟶ d)
    (hf : (W.mist M).map f = 0) (ht : (W.mist N).map t = 0) :
    (W.mist (M+N)).map (f ≫ t) = 0 := by
  rw [zero_iff] at *
  rw [neg_add]
  simp only [Functor.map_comp]
  exact hf.comp ht

private lemma improve (p : a ⟶ c) (q : b ⟶ c) (t : c ⟶ d)
    (h : ∃ f, (W.mist M).map p = f ≫ (W.mist M).map q)
    (ht : (W.mist N).map t = 0)
    (hqt : (W.mist (M+N)).map (q ≫ t) = 0) :
    (W.mist (M+N)).map (p ≫ t) = 0 := by
  obtain ⟨f,h⟩ := h
  have : (W.mist M).Full := Arch.instFullCatExactToPrec _
  obtain ⟨f,rfl⟩ := (W.mist M).map_surjective f
  rw [← Functor.map_comp, ← sub_eq_zero, ← Functor.map_sub] at h
  have g := composite _ _ h ht
  rwa [Preadditive.sub_comp, Functor.map_sub, Category.assoc,
    Functor.map_comp _ f, hqt, Limits.comp_zero, sub_zero] at g

end Matrix

section Sections
variable {X : W.ArchSh} {p q t : Cut W.T}
  {x y z : W.T} {a b c : W.arch.Cat}

private abbrev down (X : W.ArchSh) (M) := (W.shMist M).obj X
private abbrev killed (X : W.ArchSh) (M) := Killed (down X M)

private abbrev post (r : RepAt X x a) (s : RepAt X y b) (h : x ≤ y) : a ⟶ b :=
  r.send s ((Γ X).map (homOfLE h))

private lemma seq (r : RepAt X x a) (s : RepAt X y b) (u : RepAt X z c)
    (h : x ≤ y) (k : y ≤ z) :
    post r s h ≫ post s u k = post r u (h.trans k) := by
  unfold post
  rw [← RepBy.send_comp, ← Functor.map_comp]
  rfl

private lemma reduce (r : RepAt X x a) (s : RepAt X y b) (h : x ≤ y) :
    (W.mist M).map (post r s h) =
      (r.viaPush (W.mist M)).send (s.viaPush (W.mist M))
        ((Γ (down X M)).map (homOfLE h)) :=
  (Txn.viaTxn_send _ _ r s (Txn.naturality _ h)).symm

private lemma post_zero (k : killed X M p)
    (r : RepAt X x a) (s : RepAt X y b) (h : x ≤ y) (h' : x + p.val ≤ y) :
    (W.mist M).map (post r s h) = 0 := by
  have g : Killed (Γ (down X M)) p := k.map _
  rw [reduce, g.eq_zero _ h', RepBy.send_zero]

private lemma factor (h : Sat.Slides (down X M) (p.val - q.val) q)
    (r : RepAt X x a) (s : RepAt X y b) (u : RepAt X z c)
    (xy : x + (p.val - q.val) ≤ y)
    (yz : y + q.val = z) (xy' : x ≤ z) (yy : y ≤ z) :
    ∃ f, (W.mist M).map (post r u xy') = f ≫ (W.mist M).map (post s u yy) := by
  subst z
  have g : Sat.Slides (Γ (down X M)) (p.val - q.val) q := h.map _
  refine ⟨(r.viaPush (W.mist M)).send (s.viaPush (W.mist M)) (g.sat.app x y xy), ?_⟩
  rw [reduce, reduce, ← RepBy.send_comp]
  exact congrArg _ (g.refines x y xy).eq.symm

private def has (X : W.ArchSh) (x) := ∃ a, Nonempty (RepAt X x a)

private lemma often (hx : IsPMat W.rays X) : ∀ᶠ x in W.rays.high, has X x := by
  filter_upwards [hx.repr_high] with x ⟨a,⟨g⟩⟩ using ⟨a, ⟨⟨g.symm⟩⟩⟩

private lemma detect (hx : IsPMat W.rays X)
    (h : ∀ᶠ x in W.rays.high,
      ∀ {a b} (r : RepAt X x a) (s : RepAt X (x + p.val) b),
      (W.mist M).map (post r s (le_add_of_nonneg_right p.property)) = 0) :
    killed X M p := by
  have g : (Sat.id (down X M)).relax p.property = 0 := by
    have d := (W.pm_shMist M hx).toIsSheaf
    refine Sat.ext_Γ_high d d ?_
    filter_upwards [often hx, (W.rays.high_shift p.val).eventually (often hx), h]
      with x ⟨a,⟨r⟩⟩ ⟨b,⟨s⟩⟩ e
    rw [Sat.Γ_zero]
    have e := e r s
    rw [reduce, ← RepBy.send_zero, RepBy.send_inj] at e
    exact e
  intro x
  exact congrArg (fun f => Sat.app f _ _ (sub_add_cancel x p.val).le) g

private lemma step (hx : IsPMat W.rays X)
    (h : Sat.Slides (down X M) (p.val - q.val) q) (ht : killed X N t)
    (hq : killed X (M+N) (q+t)) :
    killed X (M+N) (p+t) := by
  apply detect hx
  filter_upwards [
    (W.rays.high_shift (p.val-q.val)).eventually (often hx),
    (W.rays.high_shift p.val).eventually (often hx)]
    with x ⟨b,⟨s⟩⟩ ⟨c,⟨u⟩⟩ a d r v
  have xp : x ≤ x+p.val := le_add_of_nonneg_right p.property
  have xq : x+(p.val-q.val)+q.val = x+p.val := by rw [add_assoc,sub_add_cancel]
  have yq : x+(p.val-q.val) ≤ x+p.val := by
    exact (le_add_of_nonneg_right q.property).trans xq.le
  have t' : x+p.val+t.val = x+(p+t).val := add_assoc ..
  have zt := (le_add_of_nonneg_right t.property).trans t'.le
  rw [← seq r u v xp zt]
  refine improve _ _ _ (factor h r s u le_rfl xq xp yq)
    (post_zero ht _ _ zt t'.le) ?_
  rw [seq]
  exact post_zero hq _ _ _ ((add_assoc _ q.val t.val).symm.trans
    ((congrArg (· + t.val) xq).trans t')).le

private lemma ramp (hx : IsPMat W.rays X)
    (h : Sat.Slides (down X M) (p.val - q.val) q) {n : ℕ}
    (hq : ∀ L, killed X L (n • q)) {m j k : ℕ}
    (hle : n+k ≤ m+j) :
    killed X (k • M) (m • p + j • q) := by
  induction m generalizing j k with
  | zero =>
    rw [zero_nsmul, zero_add]
    exact (hq _).mono (show n • q.val ≤ j • q.val from
      nsmul_le_nsmul_left q.property (by omega))
  | succ m ih =>
    cases k with
    | zero =>
      rw [zero_nsmul]
      exact detect hx (.of_forall fun _ _ _ _ _ => base _)
    | succ k =>
      rw [succ_nsmul', succ_nsmul', add_assoc]
      refine step hx h (ih (by omega)) ?_
      rw [add_left_comm, ← succ_nsmul', ← succ_nsmul']
      exact ih (by omega)

end Sections

lemma amplify {X : W.ArchSh} (hx : IsPMat W.rays X)
    {p q : Cut W.T} (h : Sat.Slides ((W.shMist M).obj X) (p.val - q.val) q) {n : ℕ}
    (hq : ∀ L, Killed ((W.shMist L).obj X) (n • q)) :
    Killed ((W.shMist (n • M)).obj X) ((2*n) • p) := by
  have k := ramp hx h hq (m := 2*n) (j := 0) (k := n) (by omega)
  rwa [zero_nsmul, add_zero] at k

end Bulk
end BSD.P4.WX

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.WX

open P2 SharedCat QSlot _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound LegTwist

variable {C : Context} (W : WX C)

variable {W} (N : W.α → ℝ)

/-! ## Paying for a leg -/

/-- `W.Retreat N a b`: cut a quantitatively divides cut b at N.
Both cuts regular on bare words, for cancellation. -/
structure Retreat (W : WX C) (N : W.α → ℝ) (a b : Cut W.T) : Prop where
  slides {w} : W.Valid w → Sat.Slides (W.XPrec N w) (b.val - a.val) a
  regL {w} : W.Valid w → Reg (W.XPrec N w) a
  regR {w} : W.Valid w → Reg (W.XPrec N w) b

theorem retreat (light : W.b.Light)
    (x : W.I) {q r} (hq : Lin W.b.u q) (hr : Lin W.b.u r) (le : q ≤ r)
    (l : Cut W.L) (hl : ∀ i, l.val i = Leg.band (q i) (r i))
    {N : W.α → ℝ} (nn : ∀ i, 0 ≤ N i)
    (p : Cut W.P) (hp : ∀ i, (C.divideRate * Real.exp (r i) * N i) • Pole.H ≤ p.val i) :
    W.Retreat N (legCut x l) (pinCut x p) := by
  refine ⟨?_, fun hw => reg_legPrec N hw _ _, fun hw => reg_pinPrec N hw _ _⟩
  intro w hw
  apply Sat.Slides.of_killed (reg_legPrec N hw x l)
  have k := Context.killed_leg light hw x hq hr le l hl nn p hp
  let v : W.Tray := ⟨w,[legCut x l]⟩
  exact k.of_iso ((v.isQuot_prec N).iso (π_isQuotient _ _))

namespace Retreat

variable {N} {a b : Cut W.T} (h : W.Retreat N a b)
include h

lemma add {a' b'} (h' : W.Retreat N a' b') : W.Retreat N (a+a') (b+b') := by
  refine ⟨fun hw => ?_, fun hw => (h.regL hw).add (h'.regL hw),
    fun hw => (h.regR hw).add (h'.regR hw)⟩
  rw [show (b+b').val - (a+a').val = (b.val-a.val)+(b'.val-a'.val) by
    change _+_ - (_+_) = _; abel]
  exact (h.slides hw).add (h'.slides hw)

omit h in
lemma zero (W : WX C) (N) : W.Retreat N 0 0 :=
  ⟨fun _ => .nonneg _ (sub_nonneg.mpr le_rfl) _, fun _ => reg_zero _, fun _ => reg_zero _⟩

lemma nsmul (n : ℕ) : W.Retreat N (n • a) (n • b) := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul]; exact zero ..
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

lemma slot (v : W.Tray) (hw : W.Valid v.w) :
    Sat.Slides (v.slotPrec N) (b.val - a.val) a :=
  (h.slides hw).quot (v.isQuot_prec N)

lemma killed (v : W.Tray) (hw : W.Valid v.w)
    (ha : Killed (v.slotPrec N) a) :
    Killed (v.slotPrec N) b :=
  (h.slot v hw).transfer_killed ha

lemma unitSlot (v : W.Tray) (hw : W.Valid v.w)
    (hb : ∀ z, IsIso (inc (v.slotG (.rat _)) b z)) (z) :
    IsIso (inc (v.slotPrec N) a z) :=
  (h.slot v hw).iso_inc
    (fun i => Sat.iso_inc_push (Sat.iso_inc_push (hb i) W.changeArch) (W.changeMist N)) z

lemma invertSlot {v u : W.Tray} (hv : W.Valid v.w) (hu : W.Valid u.w)
    (hb : ∀ z, IsIso (inc (v.slotG (.rat _)) b z))
    (hb' : ∀ z, IsIso (inc (u.slotG (.rat _)) b z))
    {d e} {f : Sat (v.slotG (.rat _)) (u.slotG (.rat _)) d}
    {g : Sat (u.slotG (.rat _)) (v.slotG (.rat _)) e}
    (hf : f.InvertedBy g) (ha : d + e = a.val)
    {z t} (ht : z + d = t) : IsIso ((paidSat N f).app z t ht.le) :=
  (paid_inv N hf).iso_at ha (h.unitSlot v hv hb) (h.unitSlot u hu hb') ht

section

variable {x y : W.α → Wrd W.I} (hx : W.Valid x) (hy : W.Valid y)
include hx hy

lemma replace {d e} {f : Sat (W.XPrec N x) (W.XPrec N y) d}
    {g : Sat (W.XPrec N y) (W.XPrec N x) e}
    (hf : f.InvertedBy g) (ha : d + e = a.val) {z} (hb : d + z = b.val) :
    ∃ k : Sat (W.XPrec N y) (W.XPrec N x) z, f.InvertedBy k ∧ k.Refines g a := by
  have hz : z = e + (b.val - a.val) := by rw [← ha, ← hb]; abel
  subst z
  exact ⟨_, hf.slide (h.slides hx) (hb.symm ▸ b.property) (h.regL hx) (h.regL hy),
    (h.slides hx).slide_refines _⟩

lemma invert {f : Sat (W.XQ x) (W.XQ y) 0} {g : Sat (W.XQ y) (W.XQ x) a.val}
    (hf : f.InvertedBy g) :
    ∃ k : Sat (W.XPrec N y) (W.XPrec N x) b.val,
      (paidSat N f).InvertedBy k ∧ k.Refines (paidSat N g) a :=
  h.replace hx hy (paid_inv N hf) (zero_add _) (zero_add _)

end

end Retreat

/-! ## In bulk -/


/-- Amplification at n times the precision. -/
lemma Retreat.amplify {N} {a b : Cut W.T} (h : W.Retreat N a b)
    (ha : ∀ {w}, W.Valid w → Reg (W.XQ w) a)
    (hb : ∀ {w}, W.Valid w → Reg (W.XQ w) b)
    (n : ℕ) :
    W.Retreat (n • N) (n • a) ((2*n) • b) := by
  refine ⟨?_, fun hw => reg_prec _ ((ha hw).nsmul _), fun hw => reg_prec _ ((hb hw).nsmul _)⟩
  intro w hw
  apply Sat.Slides.of_killed (reg_prec _ ((ha hw).nsmul _))
  let v : W.Tray := ⟨w,[n • a]⟩
  have hv : v.BlankG (.rat _) :=
    ⟨hw,regular_singleton.mpr ((ha hw).nsmul _)⟩
  have k := Bulk.amplify hv.pmArch (h.slot v hw) (n := n) (fun L =>
    (v.isQuot_prec L).killed List.mem_cons_self)
  exact k.of_iso ((v.isQuot_prec _).iso (π_isQuotient _ _))

end BSD.P4.WX

namespace BSD.P4.Context

def bulkRate (C : Context) := 2 * C.divideRate

lemma one_le_bulkRate (C : Context) : 1 ≤ C.bulkRate :=
  one_le_mul_of_one_le_of_one_le one_le_two C.one_le_divideRate

end BSD.P4.Context

namespace BSD.P4.WX

open P2 SharedCat QSlot _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound LegTwist


variable {C : Context} {W : WX C} (N : W.α → ℝ)

private def part (p : Cut W.P) (n : ℕ) : Cut W.P :=
  ⟨⟨fun i => (n:ℝ)⁻¹ • p.val i,
      p.val.controlled.pole_smul (.const ..)⟩,
    fun i => smul_nonneg (by positivity) (p.property i)⟩

private lemma undoPart (x : W.I) (p : Cut W.P) (n : ℕ) (hn : n ≠ 0) :
    n • (pinCut x (part p n) : Cut W.T) = (pinCut x p : Cut W.T) := by
  apply Subtype.ext
  change n • (plain (Twist.unaryHom x (part p n).val) : W.T) = plain (Twist.unaryHom x p.val)
  rw [← map_nsmul, ← map_nsmul]
  apply congrArg
  apply congrArg
  refine Ctrl.ext (funext fun i => ?_)
  change n • ((n:ℝ)⁻¹ • p.val i) = p.val i
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by exact_mod_cast hn)]

theorem retreat_bulk (light : W.b.Light)
    (x : W.I) {q r} (hq : Lin W.b.u q) (hr : Lin W.b.u r) (le : q ≤ r)
    (l : Cut W.L) (hl : ∀ i, l.val i = Leg.band (q i) (r i))
    {N : W.α → ℝ} (nn : ∀ i, 0 ≤ N i)
    (p : Cut W.P) (hp : ∀ i, (C.bulkRate * Real.exp (r i) * N i) • Pole.H ≤ p.val i)
    (k : ℕ) :
    W.Retreat N (k • (legCut x l : Cut W.T)) (pinCut x p) := by
  by_cases hk : k = 0
  · rw [hk, zero_nsmul]
    exact ⟨fun _ => .nonneg _ (sub_nonneg.mpr (pinCut x p : Cut W.T).property) _,
      fun _ => reg_zero _, fun hw => reg_pinPrec _ hw x p⟩
  let M i := (k:ℝ)⁻¹ * N i
  have mz (i) : 0 ≤ M i := mul_nonneg (by positivity) (nn i)
  have low := retreat light x hq hr le l hl mz (part p (2*k)) (fun i => by
    have h := smul_le_smul_of_nonneg_left (hp i)
      (show (0:ℝ) ≤ (↑(2*k):ℝ)⁻¹ by positivity)
    rw [smul_smul] at h
    refine le_trans (le_of_eq (congrArg (· • Pole.H) ?_)) h
    unfold Context.bulkRate M
    push_cast; rw [mul_inv]; ring)
  have recovers : k • M = N := by
    ext i
    simp [M,mul_inv_cancel_left₀ (show (k:ℝ) ≠ 0 by exact_mod_cast hk)]
  have g := low.amplify (fun hw => reg_legQ hw _ _) (fun hw => W.reg_pin _ hw _ _) k
  rwa [undoPart _ _ _ (by positivity), recovers] at g

/-! ## A cutoff step and its price -/

namespace Stair
variable (s : W.Stair) {N}

/-- Minimal archimedean payment per unit precision in the estimate. -/
def per (i : W.α) := C.bulkRate * Real.exp (s.r i)

lemma per_pos (i) : 0 < s.per i :=
  mul_pos (zero_lt_one.trans_le C.one_le_bulkRate) (Real.exp_pos _)

lemma per_bound : ExpLin W.b.u s.per :=
  (.mul (.const ..) s.lr.exp)

lemma retreat' (n : 0 ≤ N) {p : Cut W.P}
    (hp : ∀ i, (s.per i * N i) • Pole.H ≤ p.val i) (k : ℕ) :
    W.Retreat N (k • s.cut) (pinCut s.x p) :=
  retreat_bulk s.light _ s.lq s.lr s.le s.band s.band_val n p hp k

variable (n : 0 ≤ N) (hN : ExpLin W.b.u N)
include n hN

def toll : Cut W.P :=
  ⟨⟨fun i => (s.per i * N i) • Pole.H,
      (Controlled.const _ Pole.H).pole_smul (s.per_bound.mul hN)⟩,
    fun i => smul_nonneg (mul_nonneg (s.per_pos i).le (n i)) Pole.H_nonneg⟩

abbrev fee : Cut W.T := pinCut s.x (s.toll n hN)

lemma toll_val (i) : (s.toll n hN).val i = (s.per i * N i) • Pole.H := rfl

lemma retreat (k : ℕ) : W.Retreat N (k • s.cut) (s.fee n hN) :=
  s.retreat' n (fun _ => le_rfl) k

end Stair

/-! ## Compatibility with paint

Paint extending the precision realization (for instance a further
softening of the precision) directly inherits retreat, so one
can work on those slots instead.
-/

namespace Paint

variable {P : Type*} [Category.{0} P] [Preadditive P]
variable {N : W.α → ℝ}

/-- Paint factors through hard precision at N, as far as
the bare word sheaves. -/
def Staged (p : W.Paint P) (N : W.α → ℝ) : Prop :=
  ∃ (F : (W.arch.atPrec N).Cat ⥤ P) (_ : F.Additive),
    ∀ w, Nonempty ((Sh.push (Obj.change F)).obj (W.XPrec N w) ≅ p.pa w)


lemma xprec_eq (w) :
    (Sh.push (Obj.change (W.toPrec N))).obj (W.XQ w) = W.XPrec N w :=
  Sh.push_comp_obj (Obj.change_comp W.toArch (W.mist N)) _

lemma staged {p : W.Paint P} (F : (W.arch.atPrec N).Cat ⥤ P) [F.Additive]
    (h : p.Via (.rat _) (W.toPrec N ⋙ F)) : p.Staged N := by
  refine ⟨F, inferInstance, fun w => ⟨eqToIso ?_⟩⟩
  rw [← xprec_eq, ← Sh.push_comp_obj (Obj.change_comp (W.toPrec N) F)]
  exact h.pa w

lemma push_inv {x y : W.α → Wrd W.I} {ps qs} {d e}
    {f : Sat (origin W x ps) (origin W y qs) d}
    {g : Sat (origin W y qs) (origin W x ps) e}
    (p : W.Paint P) (h : f.InvertedBy g) :
    (p.push f).InvertedBy (p.push g) := by
  refine ⟨h.nonneg, ?_, ?_⟩
  · rw [← push_comp, h.left, push_relax, push_id]
  · rw [← push_comp, h.right, push_relax, push_id]

namespace Staged

variable {p : W.Paint P} (s : p.Staged N)
include s

lemma reg {w a} (h : Reg (W.XPrec N w) a) : Reg (p.pa w) a := by
  obtain ⟨F, _, i⟩ := s
  exact (h.push (Obj.change F)).of_iso (i w).some

lemma slides {w a d} (h : Sat.Slides (W.XPrec N w) d a) :
    Sat.Slides (p.pa w) d a := by
  obtain ⟨F, _, i⟩ := s
  exact (h.push (Obj.change F)).of_iso (i w).some

lemma retreat {a b} (h : W.Retreat N a b) {w} (hw : W.Valid w) (ps) :
    Sat.Slides (p.slot w ps) (b.val - a.val) a :=
  (s.slides (h.slides hw)).qslot ps

lemma invert {a b} (h : W.Retreat N a b)
    {x y} (hx : W.Valid x) (hy : W.Valid y)
    {f : Sat (p.pa x) (p.pa y) 0}
    {g : Sat (p.pa y) (p.pa x) a.val}
    (hf : f.InvertedBy g) :
    ∃ k : Sat (p.pa y) (p.pa x) b.val, f.InvertedBy k := by
  have m := s.slides (h.slides hx)
  rw [← add_sub_cancel a.val b.val]
  exact ⟨_, hf.slide m
    (by rw [zero_add, add_sub_cancel]; exact b.property)
    (s.reg (h.regL hx)) (s.reg (h.regL hy))⟩

lemma rise (n : 0 ≤ N) (hN : ExpLin W.b.u N)
    (t : W.Stair) (A : Primary) :
    ∃ k : Sat (p.pa (t.hi A)) (p.pa (t.lo A)) (t.fee n hN).val,
      (p.push (ps := []) (qs := []) (W.station.eval [] 0 (t.rise A))).InvertedBy k :=
  s.invert (t.retreat n hN A.height) (t.valid_lo A) (t.valid_hi A)
    (p.push_inv (ps := []) (qs := []) (t.exchange A).inverted)

end Staged
end Paint
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
