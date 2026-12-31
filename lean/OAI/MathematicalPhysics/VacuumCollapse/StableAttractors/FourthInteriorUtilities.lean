module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorTheory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorDomain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthBadWedgeHarbor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Interior common tools

Domains and modulation utilities not specific to a particular job.
Extension and smoothing tools are developed separately in Domain;
here we get domain structure and regularity on our working domains,
and do modulation arithmetic (`Table`): multiply a history and add a rate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate

public section
noncomputable section

section
namespace Fourth.I

open Ep (K Weight eps0 χ globalV)

/-! ## Caps and starts -/

section
variable [Epoch]

namespace Job
open scoped Price

lemma nominal_top : nominal.top = 2 := by
  unfold top limit
  rw [ite_eq_right (by decide)]
  norm_num

variable [Ladder]

lemma one_le_limit (j : Job) : 1 ≤ j.limit := by
  unfold limit; split <;> price

lemma two_le_top (j : Job) : 2 ≤ j.top := by
  unfold top; price only [j.one_le_limit]

lemma eps_le_limit (j : Job) : eps0 ≤ j.limit :=
  le_trans (by price) j.one_le_limit

lemma eps_le_top (j : Job) : eps0 ≤ j.top :=
  le_trans (by price) j.two_le_top

lemma cheap (j : Job) : j.Range eps0 := ⟨le_rfl, j.eps_le_limit⟩

variable {j : Job} {x : ℝ}

omit [Ladder] in
lemma Range.le_top (h : j.Range x) : x ≤ j.top := by
  unfold top; price only [h.2]

lemma Range.step (h : j.Range x) : x + χ ≤ j.top := by
  unfold top; price only [h.2]

omit [Ladder] in
lemma Range.le_step (h : j.Range x) : eps0 ≤ x + χ :=
  h.1.trans (le_add_of_nonneg_right (Epoch.tiny_pos _).le)

end Job

namespace Start

variable {j : Job} {γ : ℋ ℝ} {a : Start j}
variable {u v : ℋ j.St}

lemma Ok.add (hu : a.Ok γ u) (hv : a.Ok γ v) : a.Ok γ (u + v) :=
  fun h => (hu h).add (hv h)

lemma Ok.sub (hu : a.Ok γ u) (hv : a.Ok γ v) : a.Ok γ (u - v) :=
  fun h => (hu h).sub (hv h)

lemma Ok.forward (hu : a.Ok γ u) (cap : (zone γ).Cap j.top u) (fw : Forward j γ) :
    a.Ok γ (j.L u) :=
  fun h => fw.past cap (hu h)

lemma always : ({} : Start j).Ok γ u := by rintro ⟨⟩

lemma nominal {a : Start .nominal} {u : ℋ Ep.XState} : a.Ok γ u := by
  intro h
  cases a.ok h

end Start

end

/-! ## Working domains and inclusions -/

lemma at20 : Ev (20 ∈ Ep.levels) := Ep.levEv 20

lemma at50 : Ev (50 ∈ Ep.levels) := Ep.levEv 50

section
variable [Epoch]

def full_domain [Ground] {a γ : ℋ ℝ} (w : Weight γ)
    (ha : Ev (a ∈ Ep.levels)) : Domain γ (full a γ) :=
  ⟨w.nonneg, Ep.workH a, Ground.wedges.toRims.work_safe ha, Ev.all rfl, rfl⟩

def wed_domain [Ground] {a γ : ℋ ℝ} (w : Weight γ)
    (ha : Ev (a ∈ Ep.levels)) : Domain γ (wed a γ) :=
  ⟨w.nonneg, Ep.wedgeH a, Ground.wedges.wedge_safe ha, Ev.all rfl, rfl⟩

lemma full_mono {a b γ : ℋ ℝ} (le : Ev (a ≤ b)) : (full a γ).Sub (full b γ) := by
  intro _ hx
  exact ⟨((Ep.ev_mono_work le).and hx).mono fun h => h.1 h.2, .refl⟩

lemma full50_sub {γ : ℋ ℝ} : (full 20 γ).Sub (full 50 γ) :=
  full_mono (Ev.all (by norm_num))

lemma wedge20 [Ground] {γ : ℋ ℝ} : (wed 20 γ).Sub (full 20 γ) :=
  Ground.wedges.wed_subset at20

lemma state_sub {d e : View K (X 4)} {γ : ℋ ℝ} (h : (d.growth γ).Sub (e.growth γ)) :
    ((Ep.stateV d).growth γ).Sub ((Ep.stateV e).growth γ) :=
  ⟨h, .refl, .refl⟩

lemma wedge20S [Ground] {γ : ℋ ℝ} : (wedS 20 γ).Sub (zone γ) :=
  state_sub wedge20

lemma wed20_sub [Ground] {γ : ℋ ℝ} : (wed 20 γ).Sub (wed 50 γ) :=
  Ground.wedges.wed_mono at20 at50 (Ev.all (by norm_num))

lemma wed20_subS [Ground] {γ : ℋ ℝ} : (wedS 20 γ).Sub (wedS 50 γ) :=
  state_sub wed20_sub

lemma zone_reg [Ground] {γ : ℋ ℝ} (w : Weight γ) {x : ℝ} : (zone γ).bulk.Reg x :=
  (full_domain w at20).reg

lemma past_reg [Ground] {γ : ℋ ℝ} (w : Weight γ) (t : ℋ ℝ) {x : ℝ} :
    (zoneT γ t).bulk.Reg x := ((full_domain w at20).through t).reg

lemma zone.zero : zone 0 = Ep.engineV := fullS.zero 20

end

/-! ## Two consequences of the forward properties -/

lemma constant_modulator (γ : ℋ ℝ) {r : ℋ ℝ} (hr : K.Modt r) :
    Ep.Modulator (γ - γ) (fun _ => r) := by
  constructor
  · simp only [sub_self]
    rw [globalV.zero]
    exact View.Cap.const hr
  · intro t c
    simp only [sub_self]
    exact .zero

variable [Epoch]

namespace Forward

variable {j : Job} {γ : ℋ ℝ}
variable (f : Forward j γ)
variable {u : ℋ j.St}
include f

lemma smul (w : Weight γ) (c : (zone γ).Cap j.top u) {r : ℋ ℝ} (hr : K.Modt r) :
    (zone γ).Null (j.L (r • u) - r • j.L u) :=
  f.modulate w (constant_modulator γ hr) c

lemma cap {x : ℝ} (lo : eps0 ≤ x) (hi : x ≤ j.top) (c : (zone γ).Cap x u) :
    (zone γ).Cap x (j.L u) := by
  obtain ⟨_, b⟩ := c.band j.order
  exact (f.band lo hi b).cap

end Forward

end Fourth.I
end

/-! ## State estimates and prefixes -/

section
namespace Ep.SView

variable {d : SView}
variable [Epoch] {ι : Type} [Fintype ι]
variable {u v w : ℋ (State ι)} {n : ℕ} {x y c : ℝ}

lemma Band.renew (b : d.Band n y c u) (h : d.Cap x u) (r : d.bulk.Reg x) :
    d.Band n x c u :=
  ⟨r.renew h.h b.h.low, b.F, b.M⟩

lemma Bd.renew (b : d.Bd c u) (h : d.Cap x u) (r : d.bulk.Reg x) :
    d.Band 0 x c u :=
  ⟨r.renew_bd h.h b.h, b.F, b.M⟩

lemma Null.symm (h : d.Null (u - v)) : d.Null (v - u) :=
  h.neg.congr (Ev.all (neg_sub ..))

lemma Null.trans (h : d.Null (u - v)) (k : d.Null (v - w)) :
    d.Null (u - w) :=
  (h.add k).congr (Ev.all (sub_add_sub_cancel ..))

lemma Band.of_null (h : d.Band n x c u) (e : d.Null (u - v)) : d.Band n x c v :=
  e.symm.band.of_sub h

lemma Cap.of_null (h : d.Cap x u) (e : d.Null (u - v)) : d.Cap x v :=
  e.symm.cap.of_sub h

lemma null_iff_band (n : ℕ) (x : ℝ) :
    d.Null u ↔ ∀ c, d.Band n x c u :=
  ⟨fun h _ => h.band,
   fun h => ⟨(View.null_iff_band n x).mpr (fun c => (h c).h), fun c => (h c).F, fun c => (h c).M⟩⟩

/-- Nullity by improving any value bound. -/
lemma Null.of_improves (cap : d.Cap x u) (reg : d.bulk.Reg x)
    (step : ∀ a, d.Bd a u → d.Bd (a-1) u) : d.Null u := by
  refine (null_iff_band 0 x).mpr fun c => Bd.renew ?_ cap reg
  obtain ⟨a, b⟩ := cap
  have it (k : ℕ) : d.Bd (a-k) u := by
    induction k with
    | zero => rw [Nat.cast_zero, sub_zero]; exact b.bd
    | succ k ih =>
      rw [Nat.cast_succ, ← sub_sub]
      exact step _ ih
  obtain ⟨k, l⟩ := exists_nat_gt (a-c)
  exact (it k).mono (sub_le_comm.mp l.le)

/-! ### Prefixes -/

variable {e : SView}

lemma prefix_sub (d : SView) (t : ℋ ℝ) : (d.through t).Sub d :=
  ⟨fun _ hy => ⟨hy.1, .refl⟩, fun _ hy => ⟨hy.1, .refl⟩, fun _ hy => ⟨hy.1, .refl⟩⟩

lemma Sub.through (h : d.Sub e) (t : ℋ ℝ) :
    (d.through t).Sub (e.through t) where
  bulk := Fourth.I.through_sub h.bulk
  frame x hy := ⟨⟨(h.frame x hy.1).1, hy.2⟩, (h.frame x hy.1).2⟩
  scale x hy := ⟨⟨(h.scale x hy.1).1, hy.2⟩, (h.scale x hy.1).2⟩

lemma Cap.through (h : d.Cap x u) (t : ℋ ℝ) : (d.through t).Cap x u := h.restrict (d.prefix_sub t)

lemma Null.through (h : d.Null u) (t : ℋ ℝ) : (d.through t).Null u := h.restrict (d.prefix_sub t)

lemma of_all_prefix (h : ∀ t : ℋ ℝ, (d.through t).Null u) : d.Null u where
  h n c x hx := (h (x 0)).h n c x ⟨hx, Ev.all le_rfl⟩
  F c i hi := (h _).F c i ⟨hi, Ev.all le_rfl⟩
  M c i hi := (h _).M c i ⟨hi, Ev.all le_rfl⟩

end Ep.SView
end

/-! ## Modulation arithmetic

`table` is a growth view on three given domains, allowing different domains
and restrictions to be treated at once (also convenient for type inference).
E.g. `Table.cap` is cap preservation on multiplying by a modulator. -/

namespace Fourth.I

open Ep

@[expose] def weightV {E : Type} (time : ℋ (E → ℝ)) (P : (ℋ E) → Prop) (γ : ℋ ℝ) :
    View K E where
  has := P
  w x := Real.exp (γ * time x)

variable [Epoch]

@[expose] def table (P : (ℋ (X 4)) → Prop) (F G : (ℋ ℤ) → Prop) (γ : ℋ ℝ) : SView :=
  ⟨weightV (fun x => x 0) P γ, weightV mark F γ, weightV mark G γ⟩

namespace Table

variable {γ γ' : ℋ ℝ} {ι : Type} [Fintype ι] {x a c : ℝ} {u : ℋ (State ι)}
variable {P : (ℋ (X 4)) → Prop} {F G : (ℋ ℤ) → Prop} {m : ℋ (ℝ → ℝ)}

omit [Epoch] in
private lemma link {E : Type} {t : ℋ (E → ℝ)} {p : (ℋ E) → Prop} :
    (weightV t p γ').SubMul (weightV t p (γ'-γ)) (weightV t p γ) := by
  intro y hy
  refine ⟨hy, hy, Gauge.Dom.refl.congr_right ?_⟩
  change Ev (Real.exp _ * Real.exp _ = Real.exp _)
  evt []
  rw [← Real.exp_add, ← add_mul, sub_add_cancel]

private lemma point {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (ℤ → E)}
    (hf : (weightV mark F γ).Bd c f) (hm : (weightV mark F (γ'-γ)).Bd a (fun i => m (mark i))) :
    (weightV mark F γ').Bd (a + c) (modStream m f) := by
  intro i hi
  refine ((hm i hi).smul (hf i hi)).congr_right ?_
  change Ev ((Real.exp _ * _) * (Real.exp _ * _) = Real.exp _ * _)
  evt []
  rw [Real.rpow_add K.pos, mul_mul_mul_comm, ← Real.exp_add, ← add_mul, sub_add_cancel]

/-- Test a time multiplier at each stamp (the weight stamp for discrete streams). -/
structure Cell (d : SView) (c : ℝ) (m : ℋ (ℝ → ℝ)) : Prop where
  h : d.bulk.Band 0 0 c (fun x => m (x 0))
  f : d.frame.Bd c (fun i => m (mark i))
  g : d.scale.Bd c (fun i => m (mark i))

lemma Cell.band (r : Cell (table P F G (γ'-γ)) a m)
    (b : (table P F G γ).Band 0 x c u) :
    (table P F G γ').Band 0 x (a + c) (modState m u) where
  h := r.h.of_slow.bilin b.h (ContinuousLinearMap.lsmul ℝ ℝ) link
  F := point b.F r.f
  M := point b.M r.g

lemma cell_mod (p : Modulator (γ'-γ) m) :
    ∃ a, Cell (table P F G (γ'-γ)) a m := by
  obtain ⟨a, h⟩ := p.cap
  refine ⟨a, h.restrict (fun _ _ => ⟨trivial, .refl⟩), ?_, ?_⟩
  all_goals
    intro i _
    exact h.bd (X.cons (mark i) 0) trivial

lemma cap (p : Modulator (γ'-γ) m) (b : (table P F G γ).Cap x u) :
    (table P F G γ').Cap x (modState m u) := by
  obtain ⟨_, b⟩ := b
  obtain ⟨a, r⟩ := cell_mod (P := P) (F := F) (G := G) p
  exact (r.band b).cap

lemma null (p : Modulator (γ'-γ) m) (b : (table P F G γ).Null u) :
    (table P F G γ').Null (modState m u) := by
  obtain ⟨a, r⟩ := cell_mod (P := P) (F := F) (G := G) p
  refine (SView.null_iff_band 0 1).mpr fun c =>
    (r.band (c := c-a) b.band).grow (add_sub_cancel ..).le

lemma null_of_cell (r : ∀ a, Cell (table P F G (γ'-γ)) a m)
    (b : (table P F G γ).Cap x u) : (table P F G γ').Null (modState m u) := by
  obtain ⟨a, b⟩ := b
  refine (SView.null_iff_band 0 x).mpr fun c => ((r (c-a)).band b).grow (sub_add_cancel ..).le

omit [Fintype ι]
lemma mod_add (m : ℝ → ℝ) (u v : State ι) :
    modState m (u+v) = modState m u + modState m v :=
  Prod.ext (funext fun _ => smul_add ..)
    (Prod.ext (funext fun _ => smul_add ..) (funext fun _ => smul_add ..))

lemma mod_sub (m : ℝ → ℝ) (u v : State ι) :
    modState m (u-v) = modState m u - modState m v :=
  Prod.ext (funext fun _ => smul_sub ..)
    (Prod.ext (funext fun _ => smul_sub ..) (funext fun _ => smul_sub ..))

lemma sub_mod (m n : ℝ → ℝ) (u : State ι) :
    modState (m-n) u = modState m u - modState n u :=
  Prod.ext (funext fun _ => sub_smul ..)
    (Prod.ext (funext fun _ => sub_smul ..) (funext fun _ => sub_smul ..))

end Table

end Fourth.I

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
