module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRaysBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Canopy.EchoCanopyRow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoGeneric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxStrip

/-!
# Ray palette

Echo geometry, ADS qecho. The local frequency rule is expressed in
terms of *through-point atoms*.

* A permitted ray is encoded by a site and a short row word (and
  ordinary or extended). These carry label charge, additive on products.
* An atom is such a ray through the point in question, carrying an
  exact null covector. The conditions are on conserved quantities;
  e.g. the angular momentum agrees up to errors of price −p.
* An allowed view for a label arises from a finite sum of atoms at
  the point, up to price −p tolerance. At the rim this includes
  forgetting the wall-normal component.
* A hit means that there is an atom of that site here.

Also, validity of echo plans. The extension mode in particular switches
on when the strip near the primary mark has been refined sufficiently.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave

namespace Rays
section
variable [Zoom]

/-- Rotated north pole (unit cylinder angular momentum direction). -/
def axis (q : KS3) : Vec := (Pack.lon q 0 1).1

/-- Equatorial heading. -/
def head (q : KS3) (φ : K) : Vec := (Pack.lon q φ 0).1

end
end Rays

variable [Request] [Design] [Block] [Loom]

namespace Plan

/-- The extension switch test of an active primary color. -/
def Switch (s : Strip) (g : Grid) (c : Tray) (p : ℝ) (i : Clr) : Prop :=
  Price (-p) ((c 0).f i 0 * s.L (g.q 0) / g.u 0)

/-- Admissible choice of extension mode (irrelevant without primary colors). -/
def Mode (P : Plan) : Prop :=
  P.g.u 0 ≠ 0 → ∀ i, (P.c 0).flag i ≠ 0 →
    (P.ext = true ↔ Switch P.s P.g P.c P.p i)

/-- Validity, with common exponent bound k. -/
structure Valid (P : Plan) (k : ℝ) : Prop where
  lower : 10 * Jj ≤ k
  tier : Tier P.p
  heat : ∀ j, P.heat = some j → P.p ≤ j ∧ j ≤ 15
  strip : P.s.OK k
  reg : P.g.Reg k
  grid : P.g.Valid P.c P.p
  fit : P.s.Fit P.g
  mode : P.Mode

/-- Extension mode of an individual site. -/
def useExt (P : Plan) (i : Site) : Bool := P.ext && decide (i = 0)

end Plan

namespace Rays

/-- A ray index. -/
structure Ray where
  i : Site
  w : Word
  ext : Bool

/-- Label charge. -/
def charge (r : Ray) : Phase := Phase.single r.i r.w

/-- Permitted ray. -/
structure Active (P : Plan) (r : Ray) : Prop where
  present : P.g.u r.i ≠ 0
  shot : (P.c r.i).Shot r.w
  extension : r.ext = true → P.ext = true ∧ r.i = 0

def row (P : Plan) (r : Ray) : Pack.RayRow :=
  (P.c r.i).row r.ext r.w

def theta (P : Plan) (r : Ray) : K :=
  P.g.q r.i + P.g.u r.i * (row P r).τ

/-- Incidence test for a given longitude. -/
structure Aim (P : Plan) (x : KESU) (r : Ray) (ξ : Cov) (φ : K) : Prop where
  energy : Price (-P.p) (P.g.u r.i * ξ.1 - (row P r).F φ)
  spin : Price (-P.p) (J x ξ - (row P r).G φ • axis (row P r).r)
  vector : Price (-P.p)
    (P.g.u r.i • H x (theta P r) ξ - (row P r).F φ • head (row P r).r φ)

/-- Through-point atom. -/
structure Atom (P : Plan) (x : KESU) (r : Ray) (ξ : Cov) : Prop where
  active : Active P r
  null : Null x ξ
  sync : Price (-P.p) (D x (theta P r) ξ)
  aim : ∃ φ, Aim P x r ξ φ

def Hit (P : Plan) (x : KESU) (i : Site) : Prop :=
  ∃ r ξ, Atom P x r ξ ∧ r.i = i

/-- Allowed view for the given label. -/
def Allow (P : Plan) (x : KESU) (ν : Phase) (v : View) : Prop :=
  ∃ (ι : Type) (S : Finset ι) (r : ι → Ray) (ξ : ι → Cov),
    (∀ j ∈ S, Atom P x (r j) (ξ j)) ∧
    ν = ∑ j ∈ S, charge (r j) ∧
    Price (-P.p) (v - view P.s.L P.p x (∑ j ∈ S, ξ j))

end Rays

namespace Plan
open Rays

/-- Increasing the heat option (for the spatial frequency allowance in the core). -/
def Warmer (new old : Option ℝ) : Prop :=
  ∀ j, old = some j → ∃ j', new = some j' ∧ j ≤ j'

/-- Plan refinement at a fixed tier. -/
structure Refines (Q P : Plan) : Prop where
  tier : Q.p = P.p
  strip : ∀ t, Price 0 (Q.s.L t / P.s.L t)
  heat : Warmer Q.heat P.heat
  atom {x : KESU} {r : Ray} {ξ : Cov} : Atom P x r ξ → Atom Q x r ξ

@[simp] theorem useExt_true {P : Plan} {i : Site} :
    P.useExt i = true ↔ P.ext = true ∧ i = 0 := by
  simp [useExt]

variable {P Q : Plan} {k k' : ℝ}

theorem Valid.pos (h : P.Valid k) : 0 < P.p :=
  lt_of_lt_of_le (by norm_num) h.tier.1

theorem Valid.mono (h : P.Valid k) (hk : k ≤ k') : P.Valid k' :=
  { h with
    lower := h.lower.trans hk
    strip := h.strip.mono hk
    reg := h.reg.mono hk }

/-! ### A choice of extension mode -/

open Classical in
/-- Canonical choice (false when either mode is valid). -/
def switch (s : Strip) (g : Grid) (c : Tray) (p : ℝ) : Bool :=
  decide (g.u 0 ≠ 0 ∧ ∃ i, (c 0).flag i ≠ 0 ∧ Switch s g c p i)

theorem Switch.of_other {s : Strip} {g : Grid} {c : Tray} {p : ℝ} {i j : Clr}
    (hc : (c 0).Basic true) (hi : (c 0).flag i ≠ 0) (hj : (c 0).flag j ≠ 0)
    (h : Switch s g c p i) : Switch s g c p j := by
  unfold Switch at *
  have h' := (hc.same_scale rfl j i hj hi).mul h
  rwa [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ (hc.f_pos hi 0).ne', zero_add] at h'

theorem mode_switch (hc : P.g.Valid P.c P.p)
    (he : P.ext = switch P.s P.g P.c P.p) : P.Mode := by
  classical
  intro h0 i hi
  rw [he, switch, decide_eq_true_eq]
  constructor
  · rintro ⟨_, j, hj, gj⟩
    exact Switch.of_other (hc.primary h0).basic hj hi gj
  · exact fun g => ⟨h0, i, hi, g⟩

theorem Switch.refine {s t : Strip} {g : Grid} {c : Tray} {p : ℝ} {i : Clr}
    (h : Switch s g c p i)
    (hs : s.L (g.q 0) ≠ 0) (ht : Price 0 (t.L (g.q 0) / s.L (g.q 0))) :
    Switch t g c p i := by
  unfold Switch at *
  have h' := ht.mul h
  rwa [← mul_div_assoc, mul_left_comm, div_mul_cancel₀ _ hs, zero_add] at h'

/-! ### Simple refinement -/

theorem refines_of_eq (hP : P.Valid k) (hQ : Q.Valid k')
    (hg : Q.g = P.g) (hc : Q.c = P.c) (hp : Q.p = P.p)
    (hs : ∀ t, Price 0 (Q.s.L t / P.s.L t))
    (hw : Warmer Q.heat P.heat) : Q.Refines P := by
  refine ⟨hp, hs, hw, ?_⟩
  intro x r ξ a
  have hact : Active Q r := by
    refine ⟨hg.symm ▸ a.active.present, hc.symm ▸ a.active.shot, ?_⟩
    intro he
    obtain ⟨hx, hi⟩ := a.active.extension he
    refine ⟨?_, hi⟩
    have h0 : P.g.u 0 ≠ 0 := hi ▸ a.active.present
    obtain ⟨i, hui⟩ := a.active.shot.2
    have hflag : (P.c 0).flag i ≠ 0 := hi ▸ hui.2.1
    rw [hQ.mode (hg.symm ▸ h0) i (hc.symm ▸ hflag), hg, hc, hp]
    exact ((hP.mode h0 i hflag).mp hx).refine (hP.strip.pos _).ne' (hs _)
  have er : row Q r = row P r := by rw [row,row,hc]
  have et : theta Q r = theta P r := by rw [theta,theta,hg,er]
  refine ⟨hact, a.null, by rw [hp,et]; exact a.sync, ?_⟩
  obtain ⟨φ, ha⟩ := a.aim
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [hp,hg,er]
    exact ha.energy
  · rw [hp,er]
    exact ha.spin
  · rw [hp,hg,et,er]
    exact ha.vector

omit [Request] [Design] [Block] [Loom] in
theorem Warmer.refl (o : Option ℝ) : Warmer o o :=
  fun j hj => ⟨j, hj, le_rfl⟩

omit [Request] [Design] [Block] [Loom] in
theorem Warmer.trans {o₁ o₂ o₃ : Option ℝ} (h : Warmer o₁ o₂) (g : Warmer o₂ o₃) :
    Warmer o₁ o₃ :=
  fun j hj =>
    let ⟨i, hi, hji⟩ := g j hj
    let ⟨i', hi', hii'⟩ := h i hi
    ⟨i', hi', hji.trans hii'⟩

theorem Refines.refl (h : P.Valid k) : P.Refines P :=
  ⟨rfl,
    fun _ => by rw [div_self (h.strip.pos _).ne']; exact .one,
    .refl _, fun a => a⟩

theorem Refines.trans {R : Plan} (h : R.Refines Q) (g : Q.Refines P) (hQ : Q.Valid k) :
    R.Refines P := by
  refine ⟨h.tier.trans g.tier, fun t => ?_, h.heat.trans g.heat, fun a => h.atom (g.atom a)⟩
  have h' := (h.strip t).mul (g.strip t)
  rwa [← mul_div_assoc, div_mul_cancel₀ _ (hQ.strip.pos _).ne', zero_add] at h'

theorem Refines.hit (h : Q.Refines P) {x : KESU} {i : Site} (hi : Hit P x i) : Hit Q x i :=
  let ⟨r, ξ, a, e⟩ := hi
  ⟨r, ξ, h.atom a, e⟩

end Plan

namespace Rays

/-! ### Basic algebra of the palette -/

instance : Inhabited Ray := ⟨⟨0, 0, false⟩⟩

instance : Neg Ray := ⟨fun r => ⟨r.i, -r.w, r.ext⟩⟩

@[simp] theorem neg_i (r : Ray) : (-r).i = r.i := rfl
@[simp] theorem neg_w (r : Ray) : (-r).w = -r.w := rfl
@[simp] theorem neg_ext (r : Ray) : (-r).ext = r.ext := rfl

theorem neg_charge (r : Ray) : charge (-r) = -charge r :=
  Phase.single_neg ..

theorem neg_theta (P : Plan) (r : Ray) : theta P (-r) = theta P r := by
  simp only [theta,row,neg_i,neg_ext,neg_w,Canopy.neg_row_tau]

theorem neg_row_r (P : Plan) (r : Ray) :
    (row P (-r)).r = (row P r).r := rfl

theorem neg_row_F (P : Plan) (r : Ray) (φ : K) :
    (row P (-r)).F φ = -(row P r).F φ := Canopy.neg_row_F ..

theorem neg_row_G (P : Plan) (r : Ray) (φ : K) :
    (row P (-r)).G φ = -(row P r).G φ := Canopy.neg_row_G ..

variable {P : Plan} {x : KESU} {r : Ray} {ξ : Cov}

theorem Active.neg (h : Active P r) : Active P (-r) :=
  ⟨h.present, h.shot.neg, h.extension⟩

theorem Active.charge_ne_zero (h : Active P r) : charge r ≠ 0 := by
  intro e
  have : charge r r.i = 0 := by rw [e]; rfl
  rw [charge, Phase.single_same] at this
  exact h.shot.ne_zero this

omit [Loom] in
private theorem mom_neg' (x : KESU) (θ : K) (ξ : Cov) :
    mom x θ (-ξ) = -mom x θ ξ := by
  simp only [mom, Prod.snd_neg, smul_neg, Prod.fst_neg, mul_neg, neg_smul, neg_add]

theorem Aim.neg {φ : K} (h : Aim P x r ξ φ) : Aim P x (-r) (-ξ) φ := by
  have hh (θ : K) : H x θ (-ξ) = -H x θ ξ := by rw [H, mom_neg']; rfl
  constructor
  · rw [neg_i, neg_row_F, Prod.fst_neg, mul_neg, neg_sub_neg]
    exact h.energy.sub_symm
  · rw [J_neg, neg_row_r, neg_row_G, neg_smul, neg_sub_neg]
    exact h.spin.sub_symm
  · rw [neg_i, neg_row_r, neg_theta, neg_row_F, hh,
        smul_neg, neg_smul, neg_sub_neg]
    exact h.vector.sub_symm

theorem Atom.neg (a : Atom P x r ξ) : Atom P x (-r) (-ξ) := by
  obtain ⟨φ, ha⟩ := a.aim
  refine ⟨a.active.neg, ⟨?_, ?_⟩, ?_, φ, ha.neg⟩
  · rw [Tan, Prod.snd_neg, dotProduct_neg, neg_eq_zero]
    exact a.null.tan
  · rw [Prod.snd_neg, Prod.fst_neg, dotProduct_neg, neg_dotProduct, neg_neg,
        a.null.quad, neg_sq]
  · rw [neg_theta, D, mom_neg']
    exact a.sync.neg

theorem Atom.hit (a : Atom P x r ξ) : Hit P x r.i :=
  ⟨r, ξ, a, rfl⟩

theorem Atom.allow (a : Atom P x r ξ) :
    Allow P x (charge r) (view P.s.L P.p x ξ) :=
  ⟨Unit, {()}, fun _ => r, fun _ => ξ, fun _ _ => a, by simp, by simp⟩

variable {ν μ : Phase} {v v' : View}

namespace Allow

theorem zero : Allow P x 0 0 :=
  ⟨Unit, ∅, fun _ => default, fun _ => 0, by simp, by simp, by simp⟩

theorem offset (h : Allow P x ν v) (e : Price (-P.p) (v' - v)) :
    Allow P x ν v' :=
  let ⟨ι, S, r, ξ, ha, hν, hv⟩ := h
  ⟨ι, S, r, ξ, ha, hν, e.sub_trans hv⟩

theorem of_price (h : Price (-P.p) v) : Allow P x 0 v :=
  zero.offset (by rwa [sub_zero])

theorem add (h : Allow P x ν v) (g : Allow P x μ v') :
    Allow P x (ν + μ) (v + v') := by
  obtain ⟨ι, S, r, ξ, ha, hν, hv⟩ := h
  obtain ⟨ι', S', r', ξ', ha', hμ, hv'⟩ := g
  refine ⟨ι ⊕ ι', S.disjSum S', Sum.elim r r', Sum.elim ξ ξ', ?_, ?_, ?_⟩
  · rintro (i|j) hi
    · exact ha i (by simpa using hi)
    · exact ha' j (by simpa using hi)
  · rw [hν, hμ, Finset.sum_disjSum]
    rfl
  · rw [Finset.sum_disjSum, view_add, add_sub_add_comm]
    exact hv.add hv'

theorem neg (h : Allow P x ν v) : Allow P x (-ν) (-v) := by
  obtain ⟨ι, S, r, ξ, ha, hν, hv⟩ := h
  refine ⟨ι, S, fun j => -r j, fun j => -ξ j, fun j hj => (ha j hj).neg, ?_, ?_⟩
  · simp only [hν, neg_charge, Finset.sum_neg_distrib]
  · rw [Finset.sum_neg_distrib, view_neg, neg_sub_neg]
    exact hv.sub_symm

theorem sub (h : Allow P x ν v) (g : Allow P x μ v') :
    Allow P x (ν - μ) (v - v') := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem sum {ι : Type*} {S : Finset ι} {ν : ι → Phase} {v : ι → View}
    (h : ∀ j ∈ S, Allow P x (ν j) (v j)) :
    Allow P x (∑ j ∈ S, ν j) (∑ j ∈ S, v j) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- `Allow` is generated additively by atoms and low views at zero label. -/
theorem inductionOn {motive : Phase → View → Prop} (h : Allow P x ν v)
    (low : ∀ v, Price (-P.p) v → motive 0 v)
    (one : ∀ r ξ, Atom P x r ξ → motive (charge r) (view P.s.L P.p x ξ))
    (add : ∀ {ν μ v v'}, motive ν v → motive μ v' → motive (ν + μ) (v + v')) :
    motive ν v := by
  classical
  obtain ⟨ι, S, r, ξ, ha, rfl, hv⟩ := h
  have g : motive (∑ j ∈ S, charge (r j)) (view P.s.L P.p x (∑ j ∈ S, ξ j)) := by
    clear hv
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, view_zero]
      exact low _ .zero
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, view_add]
      exact add (one _ _ (ha i (Finset.mem_insert_self ..)))
        (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)))
  simpa only [zero_add, sub_add_cancel] using add (low _ hv) g

theorem short (h : Allow P x ν v) (i : Site) : Short (ν i) := by
  refine inductionOn (motive := fun ν _ => Short (ν i)) h (fun _ _ => Short.zero) ?_
    (fun a b => a.add b)
  intro r ξ a
  rw [charge, Phase.single_apply]
  split
  · exact a.active.shot.1
  · exact Short.zero

theorem hit (h : Allow P x ν v) {i : Site} (hi : ν i ≠ 0) : Hit P x i := by
  by_contra hn
  apply hi
  clear hi
  refine inductionOn (motive := fun ν _ => ν i = 0) h (fun _ _ => rfl)
    (fun r _ a => Phase.single_ne (fun (e : i = r.i) => hn (e.symm ▸ a.hit)) _) ?_
  intro _ _ _ _ a b
  rw [Phase.add_apply, a, b, add_zero]

theorem iff_of_no_hit (hn : ∀ i, ¬ Hit P x i) :
    Allow P x ν v ↔ ν = 0 ∧ Price (-P.p) v := by
  refine ⟨fun h => ?_, ?_⟩
  · refine inductionOn (motive := fun ν v => ν = 0 ∧ Price (-P.p) v) h
      (fun _ hv => ⟨rfl, hv⟩)
      (fun _ _ a => (hn _ a.hit).elim)
      (fun g g' => ⟨?_, g.2.add g'.2⟩)
    rw [g.1, g'.1, add_zero]
  · rintro ⟨rfl, hv⟩
    exact of_price hv

end Allow
end Rays

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
