module

import OAI.Analysis.AsymptoticField.MatrixCD

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Gate
public import OAI.Analysis.AsymptoticField.Glue
public import OAI.Analysis.AsymptoticField.Taylor

/-!
# Phase sections, horizontal calculus, and the induced stack structure
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField Set SymbolAlgebra DifferentialLayer

lemma der_const_mul {R : Type} [CommRing R] {F : Der R} {a} (ha : F a = 0) (b) :
    F (a * b) = a * F b := by
  rw [Derivation.leibniz, ha, smul_zero, add_zero, smul_eq_mul]

/-! ## Actual sections of wave carriers -/

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]

section
open Filter Topology

omit [DecidableEq I] in
/-- Common refinement of finitely many chart covers. -/
theorem chartCover {W : Set AsymptoticVector3} {d : I → ℕ → Set AsymptoticVector3}
    (cover : ∀ k, W ⊆ ⋃ n, d k n) (openRep : ∀ k n, OpenRep (d k n)) :
    (W ⊆ ⋃ n : I → ℕ, ⋂ k, d k (n k)) ∧
      ∀ n : I → ℕ, OpenRep (⋂ k, d k (n k)) := by
  classical
  constructor
  · intro x hx
    choose n hn using fun k => mem_iUnion.mp (cover k hx)
    exact mem_iUnion.mpr ⟨n, mem_iInter.mpr hn⟩
  · intro n
    have op (s : Finset I) : OpenRep (⋂ k ∈ s, d k (n k)) := by
      induction s using Finset.induction with
      | empty => simpa using (OpenRep.univ (X := AsymptoticVector3))
      | insert k s hk ih => simpa using (openRep k (n k)).inter ih
    simpa using op Finset.univ

variable {w : World I} {φ : Phase w}

theorem apply_der_sum {K : Type*} (S : Finset K) (D : K → Der w.Sym) (f : w.Sym) :
    (∑ k ∈ S, D k) f = ∑ k ∈ S, D k f :=
  let L : Der w.Sym →+ w.Sym := ⟨⟨(· f), rfl⟩, fun _ _ => rfl⟩
  map_sum L D S

namespace Phase

/-- Chart lifting all angles. -/
structure Chart (φ : Phase w) (D : Set AsymptoticVector3) (a : AsymptoticVector3 → I → 𝓡) : Prop where
  reg : RegularOn a (D ∩ w.W)
  lattice : ∀ x ∈ D ∩ w.W, ∀ k, φ.theta x k - a x k ∈ cInt
  grad : ∀ p ∈ w.S, p.2.1 ∈ D → ∀ k j,
    φ.grad k j (w.here p) = dirDerivWithin univ (asymptoticUnitVec j) (fun x => a x k) p.2.1

theorem OK.charts (h : φ.OK) :
    ∃ D : (I → ℕ) → Set AsymptoticVector3, w.W ⊆ ⋃ n, D n ∧
      ∀ n, OpenRep (D n) ∧ ∃ a, φ.Chart (D n) a := by
  choose d hd hx using h
  obtain ⟨cover, op⟩ := chartCover hd (fun k n => (hx k n).1)
  refine ⟨fun n => ⋂ k, d k (n k), cover, fun n => ⟨op n, ?_⟩⟩
  choose a ha hl hg using fun k => (hx k (n k)).2
  exact ⟨fun x k => a k x, RegularOn.pi (fun k => (ha k).mono fun _ hp =>
      ⟨mem_iInter.mp hp.1 k, hp.2⟩),
    fun _ hp k => hl k _ ⟨mem_iInter.mp hp.1 k, hp.2⟩,
    fun p hp hd k => hg k p hp (mem_iInter.mp hd k)⟩

private theorem OK.local_chart (h : φ.OK) {x} (hx : x ∈ w.W) :
    ∃ D a, x ∈ D ∧ IsOpen D ∧ φ.Chart D a := by
  obtain ⟨d, hd, hc⟩ := h.charts
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hd hx)
  obtain ⟨a, c⟩ := (hc n).2
  exact ⟨_, _, hn, (hc n).1.isOpen, c⟩

variable {D : Set AsymptoticVector3} {a : AsymptoticVector3 → I → 𝓡}

/-- The same value whichever lift we use. -/
theorem Chart.same (c : φ.Chart D a) (hw : w.OK) (f : w.Sym)
    {t} (ht : t ∈ w.U) {x} (hx : x ∈ D ∩ w.W) (b) :
    f (φ.seat b (t, x)) = f (w.here (t, x, a x + b)) := by
  apply (hw.loops f).lattice (hw.reg f).ni ht hx.2
  intro k
  simpa using c.lattice x hx k

theorem OK.grad_eq (h : φ.OK) {p q} (hp : p ∈ w.S) (hq : q ∈ w.S) (he : p.2.1 = q.2.1) (k j) :
    φ.grad k j (w.here p) = φ.grad k j (w.here q) := by
  obtain ⟨D, a, hn, op, c⟩ := h.local_chart hp.2.1
  rw [c.grad _ hp hn, c.grad _ hq (he ▸ hn), he]

namespace OK
variable (h : φ.OK) (hw : w.OK)
include h hw

/-- Even regular jointly in the section shift. -/
theorem joint (f : w.Sym) :
    RegularOn (fun p : Pt I => f (φ.seat p.2.2 (p.1, p.2.1))) w.S := by
  obtain ⟨d, hd, hc⟩ := h.charts
  apply regularOn_of_cover hw.open_S (fun n =>
    OpenRep.univ.prod ((hc n).1.prod OpenRep.univ))
  · intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hd hp.2.1)
    exact mem_iUnion.mpr ⟨n, trivial, hn, trivial⟩
  · intro n
    obtain ⟨a, c⟩ := (hc n).2
    have aux : RegularOn (fun p : Pt I => (p.1, p.2.1, a p.2.1 + p.2.2))
        (w.S ∩ (univ ×ˢ (d n ×ˢ univ))) :=
      RegularOn.id.fst.prod (RegularOn.id.snd.fst.prod
        ((c.reg.comp RegularOn.id.snd.fst
          (fun _ hp => ⟨hp.2.2.1, hp.1.2.1⟩)).add RegularOn.id.snd.snd))
    exact ((hw.reg f).comp aux (fun _ hp => ⟨hp.1.1, hp.1.2.1, trivial⟩)).congr
      fun _ hp => c.same hw f hp.1.1 ⟨hp.2.2.1, hp.1.2.1⟩ _

theorem reg (b) (f : w.Sym) :
    RegularOn (fun p => f (φ.seat b p)) (w.U ×ˢ w.W) :=
  (h.joint hw f).comp (RegularOn.id.fst.prod (RegularOn.id.snd.prod (.const b)))
    fun _ hp => ⟨hp.1, hp.2, trivial⟩

end OK

private theorem Chart.chain (c : φ.Chart D a) (hw : w.OK) (f : w.Sym)
    {p : 𝓡 × AsymptoticVector3} (hp : p.1 ∈ w.U) (hx : p.2 ∈ D ∩ w.W) (ho : IsOpen D) (b) (v) :
    dirDerivWithin univ v (fun q => f (φ.seat b q)) p =
      dirDerivWithin univ (v.1, v.2, dirDerivWithin univ v.2 a p.2)
        (fun q => f (w.here q)) (p.1, p.2, a p.2 + b) := by
  have m := (ho.inter hw.open_W).mem_nhds hx
  have hg := (hw.reg f).regAt (hw.open_S.mem_nhds
    (show (p.1, p.2, a p.2 + b) ∈ w.S from ⟨hp, hx.2, trivial⟩))
  have he : (fun q => f (φ.seat b q)) =ᶠ[𝓝 p]
      ((fun q => f (w.here q)) ∘ (fun q => (q.1, q.2, a q.2 + b))) :=
    Filter.eventually_of_mem (prod_mem_nhds (hw.open_U.mem_nhds hp) m)
      fun _ hq => c.same hw f hq.1 hq.2 b
  rw [dirDerivWithin_congr_near he]
  have id := HasRegularDerivAlongAt.id (x := p) (v := v)
  have ha := ((id.snd.after _ (c.reg.regAt m)).add (.const b)).of_eq (add_zero _)
  exact ((id.fst.prod (id.snd.prod ha)).after _ hg).eqn

theorem d_apply (φ : Phase w) (f : w.Sym) (j) :
    φ.d j f = w.dxLabel j f + ∑ k, φ.grad k j * w.daAngle k f := by
  rw [d, Derivation.add_apply, apply_der_sum]; rfl

namespace OK
variable (h : φ.OK) (hw : w.OK)
include h hw

theorem dt (f : w.Sym) (b) {p} (hp : p ∈ w.U ×ˢ w.W) :
    A.dt f (φ.seat b p) = dirDerivWithin univ (1, 0) (fun q => f (φ.seat b q)) p := by
  obtain ⟨D, a, hn, op, c⟩ := h.local_chart hp.2
  calc
    _ = _ := c.same hw _ hp.1 ⟨hn, hp.2⟩ b
    _ = _ := by
      rw [hw.dt _ (p := (p.1, p.2, a p.2 + b)) ⟨hp.1, hp.2, trivial⟩,
        c.chain hw f hp.1 ⟨hn, hp.2⟩ op]
      simp [dirDerivWithin, et, Prod.mk_zero_zero]

theorem dSeat (f : w.Sym) (j b) {p} (hp : p ∈ w.U ×ˢ w.W) :
    φ.d j f (φ.seat b p) = dirDerivWithin univ (0, asymptoticUnitVec j)
      (fun q => f (φ.seat b q)) p := by
  obtain ⟨D, a, hn, op, c⟩ := h.local_chart hp.2
  let q : Pt I := (p.1, p.2, a p.2 + b)
  have mq : q ∈ w.S := ⟨hp.1, hp.2, trivial⟩
  have e (k) : φ.grad k j (w.here q) = dirDerivWithin univ (asymptoticUnitVec j) a p.2 k := by
    rw [c.grad q mq hn]
    have m := (op.inter hw.open_W).mem_nhds ⟨hn, hp.2⟩
    exact (c.reg.regAt m).cdr.dirDerivWithin_apply k _
  have split : ((0, asymptoticUnitVec j, dirDerivWithin univ (asymptoticUnitVec j) a p.2) : Pt I) =
      ex j + ∑ k, φ.grad k j (w.here q) • ea k := by
    ext k <;> simp [ex, ea, e, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  refine (c.same hw _ hp.1 ⟨hn, hp.2⟩ b).trans ?_
  rw [c.chain hw f hp.1 ⟨hn, hp.2⟩ op]
  change φ.d j f (w.here q) = dirDerivWithin univ
    (0, asymptoticUnitVec j, dirDerivWithin univ (asymptoticUnitVec j) a p.2) _ q
  rw [split, d_apply, A.add_apply, A.sum_apply, hw.dxLabel _ _ mq]
  simp only [A.mul_apply, hw.daAngle _ _ mq, dirDerivWithin, map_add, map_sum, map_smul, smul_eq_mul]

omit h in
theorem seat_ext {f g : w.Sym}
    (e : ∀ b, ∀ p ∈ w.U ×ˢ w.W, f (φ.seat b p) = g (φ.seat b p)) : f = g := by
  apply hw.ext
  rintro ⟨t, x, a⟩ hp
  simpa [seat] using e (-φ.theta x + a) (t, x) ⟨hp.1, hp.2.1⟩

theorem dd (i j) : Function.Commute (φ.d i) (φ.d j) := by
  intro f
  apply seat_ext (φ := φ) hw
  intro b p hp
  have op := (hw.open_U.prod hw.open_W).mem_nhds hp
  have e (k) : (fun q => φ.d k f (φ.seat b q)) =ᶠ[𝓝 p] dirDerivWithin univ (0, asymptoticUnitVec k)
      (fun q => f (φ.seat b q)) :=
    Filter.eventually_of_mem op (fun _ => h.dSeat hw f k b)
  rw [h.dSeat hw _ _ _ hp, h.dSeat hw _ _ _ hp]
  rw [dirDerivWithin_congr_near (e i), dirDerivWithin_congr_near (e j)]
  exact ((h.reg hw b f).regAt op).dirDerivWithin_comm
    (0, asymptoticUnitVec i) (0, asymptoticUnitVec j)

open scoped Matrix.Norms.Elementwise

theorem reg_mat (b) (f : Mat3 w.Sym) :
    RegularOn (fun q => A.mat (φ.seat b q) f) (w.U ×ˢ w.W) :=
  .of_entry (fun i j => h.reg hw b (f i j))

theorem dt_mat (f : Mat3 w.Sym) (b) {p} (hp : p ∈ w.U ×ˢ w.W) :
    A.mat (φ.seat b p) (f.map (A.dt)) =
      dirDerivWithin univ (1, 0) (fun q => A.mat (φ.seat b q) f) p :=
  Matrix.ext fun i j => (h.dt hw (f i j) b hp).trans <|
    ((h.reg_mat hw b f).regAt ((hw.open_U.prod hw.open_W).mem_nhds hp)).cdr.dirDerivWithin_entry i j _

theorem dSeat_mat (f : Mat3 w.Sym) (k b) {p} (hp : p ∈ w.U ×ˢ w.W) :
    A.mat (φ.seat b p) (f.map (φ.d k)) =
      dirDerivWithin univ (0, asymptoticUnitVec k) (fun q => A.mat (φ.seat b q) f) p :=
  Matrix.ext fun i j => (h.dSeat hw (f i j) k b hp).trans <|
    ((h.reg_mat hw b f).regAt ((hw.open_U.prod hw.open_W).mem_nhds hp)).cdr.dirDerivWithin_entry i j _

end OK
end Phase

end

/-! ## Horizontal fields with curved coefficients -/

variable {w : World I} {J : ℕ} {s : Score w J}

open A

/-- Pure label coefficient (may be curved). -/
structure Label {w : World I} (f : w.Sym) : Prop where
  static : Static f
  indep (k : I) : Indep k f

namespace Label

theorem mul {f g : w.Sym} (hf : Label f) (hg : Label g) : Label (f * g) :=
  ⟨hf.static.mul hg.static, fun k => (hf.indep k).mul (hg.indep k)⟩

theorem constant (c : 𝓡) : Label (const c : w.Sym) :=
  ⟨static_const c, fun k => indep_const k c⟩

theorem pref {f : w.Sym} (hf : Label f) (hs : s.OK) (n) : s.stack.pref n f :=
  Score.pref_mono (hs.pref_zero_iff.mpr (fun k _ => hf.indep k)) (Fin.zero_le _)

theorem shift {f : w.Sym} (hf : Label f) (a) : w.shift a f = f := by
  refine A.ext fun p hp => ?_
  rw [w.shift_box _ _ hp]
  rcases p with ⟨t, x, a'⟩
  simpa using eq_of_indep hp (z := a' + w.da * a) (fun k _ => hf.indep k)

end Label

theorem Phase.OK.label {φ : Phase w} (h : φ.OK) (hw : w.OK) (k j) :
    Label (φ.grad k j) where
  static := by
    apply hw.ext
    intro p hp
    rw [hw.initial _ hp]
    exact h.grad_eq (p := (w.start, p.2)) ⟨hw.start, hp.2⟩ hp rfl _ _
  indep l := by
    rw [hw.indep_iff]
    intro p hp t
    exact h.grad_eq (by simpa [ea] using hp) hp (by simp [ea]) _ _

/-- Horizontal derivative with label coefficients. Unlike the flat special
case, these do *not* commute in general. -/
inductive Curved : Der w.Sym → Prop
  | dx (j) : Curved (A.dx j)
  | da (k) : Curved (A.da k)
  | zero : Curved 0
  | add {F G} : Curved F → Curved G → Curved (F + G)
  | smul {F} {f : w.Sym} : Curved F → Label f → Curved (f • F)

namespace Curved
variable {F : Der w.Sym}

theorem dxLabel (j) : Curved (w.dxLabel j) := (.smul (.dx j) (.constant _))

theorem daAngle (k) : Curved (w.daAngle k) := (.smul (.da k) (.constant _))

theorem sum {ι : Type*} {S : Finset ι} {f : ι → Der w.Sym}
    (h : ∀ i ∈ S, Curved (f i)) : Curved (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem on_const (h : Curved F) (c) : F (const c) = 0 := by
  induction h with
  | dx | da => exact deriv_const ..
  | zero => rfl
  | add _ _ h g => simp [h, g]
  | smul _ _ h => simp [h]

theorem commute (h : Curved F) {O : Type*} [FunLike O w.Sym w.Sym]
    [AddMonoidHomClass O w.Sym w.Sym]
    {T : O} (hx : ∀ j, Function.Commute (A.dx j) T) (ha : ∀ i, Function.Commute (A.da i) T)
    (hm : ∀ ⦃a⦄, Label a → ∀ b, T (a * b) = a * T b) :
    Function.Commute F T := by
  intro a
  induction h with
  | dx j => exact hx j a
  | da i => exact ha i a
  | zero => exact (map_zero T).symm
  | add _ _ h g => simp [h, g]
  | smul _ hf h => simp [h, hm hf]

theorem dt (h : Curved F) : Function.Commute F A.dt :=
  h.commute (fun _ => deriv_comm _ _) (fun _ => deriv_comm _ _)
    (fun _ hf => der_const_mul hf.static.dt)

theorem da_comm (h : Curved F) (k) : Function.Commute F (A.da k) :=
  h.commute (fun _ => deriv_comm _ _) (fun _ => deriv_comm _ _) (fun _ hf => (hf.indep k).da_mul)

theorem avg (h : Curved F) (i) : Function.Commute F (A.avg i) :=
  h.commute (fun _ => dx_avg _ _) (fun _ => da_avg _ _) (fun _ hf => (hf.indep i).avg_mul)

theorem anti (h : Curved F) (i) : Function.Commute F (A.anti i) :=
  h.commute (fun _ => dx_anti _ _) (fun _ => da_anti _ _) (fun _ hf => (hf.indep i).anti_mul)

theorem prim (h : Curved F) : Function.Commute F A.prim :=
  h.commute dx_prim da_prim (fun _ hf => hf.static.prim_mul)

theorem start (h : Curved F) : Function.Commute F A.start :=
  h.commute dx_start da_start (fun _ hf _ => by rw [map_mul, hf.static])

theorem indep (h : Curved F) {i} {a} (ha : Indep i a) : Indep i (F a) :=
  (h.avg i a).symm.trans (congrArg F ha)

theorem continuous (h : Curved F) : Continuous F := by
  induction h with
  | dx => exact continuous_dx _
  | da => exact continuous_da _
  | zero => exact continuous_const
  | add _ _ h g => exact h.add g
  | smul _ _ h => exact continuous_const.mul h

theorem real (h : Curved F) (r : 𝓡) (a) : F (r • a) = r • F a :=
  der_const_mul (h.on_const r) a

theorem daAngle_comm (h : Curved F) (k) : Function.Commute F (w.daAngle k) := by
  intro a
  change F (w.da k • A.da k a) = w.da k • A.da k (F a)
  rw [h.real, h.da_comm]

theorem antiAngle (h : Curved F) (k) : Function.Commute F (w.anti k) := by
  intro a
  change F ((w.da k)⁻¹ • A.anti k a) = (w.da k)⁻¹ • A.anti k (F a)
  rw [h.real, h.anti]

theorem shift (h : Curved F) (a) : Function.Commute F (w.shift a) :=
  h.commute (fun _ _ => (w.shift_deriv ..).symm) (fun _ _ => (w.shift_deriv ..).symm)
    (fun _ hf _ => by rw [map_mul, hf.shift])

theorem avgSlot (h : Curved F) (s : Score w J) (i) : Function.Commute F (s.cell i).avg :=
  Score.commute_avg (fun k _ => h.avg k)

theorem gated (h : Curved F) (hs : s.OK) {g} (hg : s.Gated g) : s.Gated (F g) := by
  induction h with
  | dx | da => exact hg.deriv hs _
  | zero => exact s.gated_const 0
  | add _ _ h g => exact h.add g
  | smul _ hf h => exact (hf.pref hs 0).2.mul h

theorem pref (h : Curved F) (hs : s.OK) {n g} (hg : s.stack.pref n g) :
    s.stack.pref n (F g) :=
  ⟨fun k hk => h.indep (hg.1 k hk), h.gated hs hg.2⟩

theorem compact (h : Curved F) (hs : s.OK) {g} (hg : s.Seal g) : s.Seal (F g) := by
  induction h with
  | dx | da => exact hg.deriv hs _
  | zero => exact s.seal_zero
  | add _ _ h g => exact h.add g
  | smul _ _ h => exact h.mul _

end Curved

theorem Phase.OK.curved {φ : Phase w} (h : φ.OK) (hw : w.OK) (j) : Curved (φ.d j) :=
  .add (.dxLabel _) (.sum (fun k _ => .smul (.daAngle k) (h.label hw k j)))

namespace Score.OK

variable (hs : s.OK)
include hs

theorem label_wave (k j) : Label (s.wave k j) :=
  (Label.constant _).mul (hs.phase.label hs.world k j)

theorem curved_fast (i j) : Curved (s.fast i j) :=
  .sum (fun k _ => .smul (.daAngle k) (hs.label_wave k j))

theorem curved_full (j) : Curved (s.full j) :=
  .smul (hs.phase.curved hs.world j) (.constant _)

theorem curved_partials (i j) : Curved (s.partials i j) :=
  .smul
    (.add (.dxLabel _) (.sum (fun k _ => .smul (.daAngle k) (hs.phase.label hs.world k j))))
    (.constant _)

theorem shiftHom (i a) : (s.cell i).Hom (s.cell i) (w.shift a) where
  cont := w.continuous_shift _
  d j := ((hs.curved_partials i j).shift a).symm
  b j := ((hs.curved_fast i j).shift a).symm
  dt := w.shift_dt a
  prim := w.shift_prim a
  init := w.shift_start a
  avg := s.shift_avg a i

end Score.OK

/-! ## Stack structure induced by a score -/

namespace Phase

/-- Keep just some angles. -/
def mask (φ : Phase w) (S : Finset I) : Phase w where
  theta x k := if k ∈ S then φ.theta x k else 0
  grad k := if k ∈ S then φ.grad k else 0

theorem mask_d (φ : Phase w) (S j f) :
    (φ.mask S).d j f = w.dxLabel j f + ∑ k ∈ S, φ.grad k j * w.daAngle k f := by
  rw [d_apply]
  simp [mask, ite_apply, ite_mul]

theorem OK.mask {φ : Phase w} (h : φ.OK) (S) : (φ.mask S).OK := by
  intro k
  by_cases hk : k ∈ S
  · simpa only [Phase.mask, hk, ite_true, Lift] using h k
  · refine ⟨fun _ => univ, fun _ _ => mem_iUnion.mpr ⟨0, trivial⟩,
      fun _ => ⟨.univ, fun _ => 0, .const _, ?_, ?_⟩⟩
    · simp [Phase.mask, hk]
    · simp [Phase.mask, hk, dirDerivWithin_const]

end Phase

theorem daAngle_indep {f : w.Sym} {k} (hf : Indep k f) :
    w.daAngle k f = 0 := by simp [World.daAngle, hf.da]

namespace Score

variable (s)

theorem full_phase (j f) : s.full j f = s.diag j • s.phase.d j f := rfl

theorem fast_apply (i j f) :
    s.fast i j f = ∑ k ∈ s.angles i, s.wave k j * w.daAngle k f := by
  rw [fast, apply_der_sum]
  rfl

theorem partials_apply (i j f) :
    s.partials i j f = (s.ell i.castSucc * s.diag j) •
      (w.dxLabel j f + ∑ k with s.slot k ≤ i, s.phase.grad k j * w.daAngle k f) := by
  rw [partials, Derivation.smul_apply, Derivation.add_apply, apply_der_sum]
  rfl

/-- Phase through a node. -/
def through (n : Fin (J + 2)) : Phase w :=
  s.phase.mask {k | (s.slot k).castSucc < n}

theorem partials_through (i j f) :
    s.partials i j f = (s.ell i.castSucc * s.diag j) • (s.through i.succ).d j f := by
  rw [partials_apply, through, Phase.mask_d]
  simp

theorem partials_sub_fast (i j f) :
    s.partials i j f - s.fast i j f = (s.ell i.castSucc * s.diag j) •
      (w.dxLabel j f + ∑ k with s.slot k < i, s.phase.grad k j * w.daAngle k f) := by
  rw [partials_apply, fast_apply, angles, sub_eq_iff_eq_add]
  rw [smul_add, smul_add, add_assoc]
  congr 1
  simp only [Finset.sum_filter, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy (s.slot k) i with h | h|h
  · simp [h, h.ne, h.le]
  · simp [wave, h]
  · simp [h.not_gt, h.ne', h.not_ge]

theorem partials_sub_fast_through (i j f) :
    s.partials i j f - s.fast i j f =
      (s.ell i.castSucc * s.diag j) • (s.through i.castSucc).d j f := by
  rw [partials_sub_fast, through, Phase.mask_d]
  simp

variable {s} {i : Fin (J + 1)} {n : Fin (J + 2)} {f : w.Sym}

theorem Early.through (hf : s.Early n f) (j) :
    (s.through n).d j f = s.phase.d j f := by
  rw [Score.through, Phase.mask_d, Phase.d_apply, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split
  · rfl
  · rename_i hk
    rw [daAngle_indep (hf k (not_lt.mp hk)), mul_zero]

theorem Early.partials (hf : s.Early i.succ f) (j) :
    s.partials i j f = s.ell i.castSucc • s.full j f := by
  rw [partials_through, hf.through, full_phase, mul_smul]

theorem Early.zero_full (hf : s.Early 0 f) (j) :
    s.full j f = s.diag j • w.dxLabel j f := by
  rw [full_phase, ← hf.through, Score.through, Phase.mask_d]
  simp

theorem fast_slow (hf : (s.cell i).slow f) (j) : s.fast i j f = 0 := by
  rw [fast_apply]
  exact Finset.sum_eq_zero fun k hk => by
    rw [daAngle_indep (slow_iff.mp hf k (mem_angles.mp hk)), mul_zero]

theorem slow_label (hf : Label f) : (s.cell i).slow f :=
  slow_iff.mpr fun k _ => hf.indep k

namespace OK

variable (hs : s.OK)
include hs

theorem through (n) : (s.through n).OK := hs.phase.mask _

theorem partials_comm (i j k) : Function.Commute (s.partials i j) (s.partials i k) := by
  intro f
  have h := hs.through i.succ
  simp only [partials_through, (h.curved hs.world _).real, h.dd hs.world j k f]
  exact smul_comm ..

theorem full_comm (j k) : Function.Commute (s.full j) (s.full k) := by
  intro f
  simp only [full_phase, (hs.phase.curved hs.world _).real, hs.phase.dd hs.world j k f]
  exact smul_comm ..

theorem fast_comm (i j i' j') : Function.Commute (s.fast i j) (s.fast i' j') := by
  intro f
  rw [fast_apply s i', map_sum, fast_apply s i']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.leibniz, fast_slow (slow_label (hs.label_wave k j')),
    smul_zero, add_zero, smul_eq_mul, (hs.curved_fast i j).daAngle_comm]

theorem laws (i) : (s.cell i).Laws where
  avg_one := slow_label (.constant 1)
  avg_mul_avg x y := by rw [mul_comm, avg_mul (s.slow_avg ..), mul_comm]
  dd := hs.partials_comm i
  bb j k := hs.fast_comm i j i k
  d_avg j := (hs.curved_partials i j).avgSlot s i
  b_avg _ _ := fast_slow (s.slow_avg ..) _
  avg_b j f := ((hs.curved_fast i j).avgSlot s i f).symm.trans
    (fast_slow (s.slow_avg ..) _)
  dt_prim := dt_prim
  prim_dt := prim_dt
  dt_d _ := (hs.curved_partials ..).dt.symm
  dt_b _ := (hs.curved_fast ..).dt.symm
  dt_avg := commute_avg (fun k _ => dt_avg k)
  prim_d _ := (hs.curved_partials ..).prim.symm
  prim_b _ := (hs.curved_fast ..).prim.symm
  prim_avg := commute_avg (fun k _ => prim_avg k)

theorem indep_inv (i k) : (s.cell i).Inv1 (Indep k) where
  zero := indep_zero _
  one := indep_one _
  add _ _ := Indep.add
  neg _ := Indep.neg
  mul _ _ := Indep.mul
  rat _ _ hf := (indep_const _ _).mul hf
  closed := isClosed_indep _
  d _ _ hf := (hs.curved_partials ..).indep hf
  b _ _ hf := (hs.curved_fast ..).indep hf
  dt _ hf := hf.deriv _
  prim _ hf := hf.prim
  init _ hf := hf.start
  avg _ hf := avg_induction (fun k _ _ hg => hg.avg k) hf

theorem pref_inv (hi : n ≤ i.succ) : (s.cell i).Inv1 (s.stack.pref n) where
  zero := s.pref_const n 0
  one := s.pref_const n 1
  add _ _ := pref_add
  neg _ := pref_neg
  mul _ _ := pref_mul
  rat _ _ hf := pref_mul (s.pref_const _ _) hf
  closed := isClosed_pref
  d _ _ hf := (hs.curved_partials ..).pref hs hf
  b _ _ hf := (hs.curved_fast ..).pref hs hf
  dt _ hf := hs.pref_deriv hf _
  prim _ hf := hs.pref_prim hf
  init _ hf := hs.pref_start hf
  avg _ hf := hs.pref_avgSlot hf hi

theorem ideal (i) : (s.cell i).Ideal s.Seal where
  zero := s.seal_zero
  add _ _ := Seal.add
  neg _ := Seal.neg
  mul _ _ _ hg := hg.mul _
  mul_right _ _ hf := by rw [mul_comm]; exact hf.mul _
  rat _ _ hf := hf.mul _
  closed := isClosed_seal
  d _ _ hf := (hs.curved_partials ..).compact hs hf
  b _ _ hf := (hs.curved_fast ..).compact hs hf
  dt _ hf := hf.deriv hs _
  prim _ hf := hf.prim hs
  init _ hf := hf.start hs
  avg _ hf := hf.avgSlot hs _

theorem constant (c) : s.stack.Const (const c) where
  pref := (Label.constant c).pref hs
  dx k := (hs.curved_full k).on_const c
  dt := deriv_const ..

theorem stackLaws : s.stack.Structure where
  laws := hs.laws
  dt _ := rfl
  init _ := rfl
  prim _ := rfl
  d _ k _ hf := hf.1.partials k
  shorter _ _ := pref_step
  pref _ := hs.pref_inv le_rfl
  left _ := hs.pref_inv (Nat.le_succ _)
  core := hs.ideal
  ell _ := hs.constant _
  ei _ := hs.constant _
  inv n := (map_mul const (s.ell n) (s.ell n)⁻¹).symm.trans <| by
    rw [mul_inv_cancel₀ (hs.ell n).ne', map_one]
  xx := hs.full_comm
  tx _ := (hs.curved_full _).dt.symm
  px _ := (hs.curved_full _).prim.symm

end OK
end Score

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
