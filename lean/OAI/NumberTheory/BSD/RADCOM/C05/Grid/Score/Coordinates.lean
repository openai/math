module

public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Plane
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Assemble
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeCap
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock

/-!
# Coordinate configuration: capacities and encoder
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four

variable {k : Kinds}

open scoped Classical

namespace Plane

variable {c : Bool} (p : Plane k c) (e : Scale)

open HMat in
theorem two_det {U : Block} (h : U.PSD) :
    ((HMat.scalar U.a).aug (QMat.scalar U.x) U.b).detP = U.det := by
  rw [detP_aug, detP_scalar, max_eq_left h.a]
  by_cases hz : U.a = 0
  · rw [hz, zero_mul]
    refine le_antisymm h.det ?_
    simp [Block.det, hz, sq_nonneg]
  rw [inv_scalar_of_ne_zero hz, HMat.scalar_eq_smul, smul_quad, one_quad]
  rw [QMat.norm_scalar, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs,
    mul_max_of_nonneg _ _ h.a, mul_zero, mul_sub, mul_inv_cancel_left₀ hz]
  exact max_eq_left h.det

variable [HMat.RegionTheory]

theorem cap_det {U : Block} (h : U.PSD) : p.s.cap ∅ (p.mat U) = U.det := by
  let f : Unit ⊕ Unit → p.axes := Sum.elim (fun _ => ⟨_, p.hi⟩) (fun _ => ⟨_, p.hj⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro (_|_) (_|_) <;> simp [f, p.ne, p.ne.symm]
    · rintro ⟨x, hx⟩
      rcases p.mem.mp hx with rfl|rfl
      · exact ⟨.inl (), rfl⟩
      · exact ⟨.inr (), rfl⟩
  rw [Shape.cap_empty, s, Kinds.I_coord, HMat.relDelta_diagId,
    ← HMat.detP_select _ (Equiv.ofBijective f hf), ← two_det h]
  apply congrArg HMat.detP
  apply HMat.ext
  apply QMat.ext
  rintro (_|_) (_|_) <;>
    simp [f, p.ii, p.jj, p.ij, p.ji, HMat.aug, QMat.one_apply,
      ← Quaternion.coe_mul_eq_smul]

def cap (m : Mask) (U : Block) : ℝ := p.s.cap (p.face e m) (p.enc e U) / e.L ^ 2

theorem pin_raw (A) : p.s.cap (p.face e .pin) A = e.L ^ 2 := by
  rw [← (p.point e).cap_cost (Finset.empty_subset _), p.pin_cost,
    (p.s.face_empty).cap_smul _ e.pos.le, Shape.cap_empty_self]
  simp [p.dim]

theorem cap_pin (U) : p.cap e .pin U = 1 := by
  rw [cap, p.pin_raw, div_self (pow_ne_zero _ e.pos.ne')]

open QMat (unitCol)

theorem curve (U) {m : Mask} (hm : m.free = 1)
    {i j : ℕ} (hi : i ∈ p.axes) (ne : i ≠ j)
    (cost : p.face e m = half e j false) :
    p.cap e m U = max ((p.mat U).diagonal i) 0 := by
  have f := p.isFace e m
  have r : (p.face e m).card + 1 = p.s.dim := by
    rw [p.dim, ← hm, p.card]
  have ann : (p.face e m).cost.mat * unitCol i = 0 := by
    rw [cost, half_cost, QMat.sq_unitRow, HMat.mat_smul, HMat.mat_diagId, QMat.smul_mul]
    apply QMat.ext
    intro x y
    by_cases a : x = i <;> simp [QMat.diagId_mul_apply, QMat.unitCol_apply, a, ne]
  have norm : p.s.I.quad (unitCol i) = 1 := by
    simp [s, HMat.quad_unitCol, HMat.diagonal, QMat.diagId_apply, hi]
  have ref := (p.point e).cap_cost (p.subset e m) 0
  rw [p.pin_raw, p.pin_cost, f.cap_smul _ e.pos.le] at ref
  have formula := f.isCost.capacity_curve (by rwa [f.rank]) (p.real U).rowLE ann
    (by rw [norm]; exact zero_lt_one)
  rw [norm, div_one, HMat.quad_unitCol] at formula
  change p.s.cap _ _ = p.s.cap _ _ * _ at formula
  rw [cap, enc, f.cap_smul _ e.pos.le, formula, ← mul_assoc, ref,
    mul_div_cancel_left₀ _ (pow_ne_zero _ e.pos.ne')]

theorem cap_left (U) : p.cap e .left U = max U.a 0 := by
  rw [p.curve e U (m := .left) rfl p.hi p.ne (Finset.empty_union _),
    HMat.diagonal, p.ii, Quaternion.re_coe]

theorem cap_right (U) : p.cap e .right U = max U.b 0 := by
  rw [p.curve e U (m := .right) rfl p.hj p.ne.symm (Finset.union_empty _),
    HMat.diagonal, p.jj, Quaternion.re_coe]

theorem cap_both {U : Block} (h : U.PSD) : p.cap e .both U = U.det := by
  have emp : p.face e .both = ∅ := Finset.empty_union _
  rw [cap, enc, emp, p.s.face_empty.cap_smul _ e.pos.le, Finset.card_empty, Nat.sub_zero,
    p.dim, p.cap_det h, mul_div_cancel_left₀ _ (pow_ne_zero _ e.pos.ne')]

theorem cap_psd {U : Block} (h : U.PSD) : ∀ m, p.cap e m U = U.factor m
  | (false, false) => p.cap_pin e U
  | (true, false) => (p.cap_left e U).trans (max_eq_left h.a)
  | (false, true) => (p.cap_right e U).trans (max_eq_left h.b)
  | (true, true) => p.cap_both e h

end Plane

public abbrev Layout (k : Kinds) := ∀ c, Plane k c

namespace Layout

variable (P : Layout k)

@[expose] public def axes : Finset ℕ := (P false).axes ∪ (P true).axes

def s : Shape k := (P false).s + (P true).s

theorem dis : Disjoint (P false).axes (P true).axes :=
  (P false).mono.disjoint (P true).mono (by decide)

theorem coord : k.coord P.axes = P.s :=
  k.coord_union P.dis

theorem apart : (P false).s.Apart (P true).s := k.apart_coord P.dis

variable (e : Scale)

def face (m : Label) : Face :=
  (P false).face e m.1 ∪ (P true).face e m.2

theorem anti : Antitone (P.face e) :=
  fun _ _ h => Finset.union_subset_union ((P false).anti e h.1) ((P true).anti e h.2)

theorem isFace (m : Label) : P.s.IsFace (P.face e m) :=
  P.apart.face ((P false).isFace e _) ((P true).isFace e _)

theorem node (m : Label) (h : m.free ≤ 1) : P.s.Node (P.face e m) := by
  refine ⟨P.isFace e m, le_trans (b := (P.face e m).card + m.free) ?_
    (Nat.add_le_add_left h _)⟩
  rw [face, Finset.card_union_of_disjoint (P.apart.disjoint
      ((P false).isFace e _) ((P true).isFace e _)),
    Label.free, add_add_add_comm, Plane.card, Plane.card, s,
    P.apart.dim_add, Plane.dim, Plane.dim]

def enc (u : Duo) : HMat ℕ :=
  (P false).enc e (u false) + (P true).enc e (u true)

theorem valid {rw} {u : Duo} (h : u.In (cond rw ⊤ ⊥)) : P.s.Valid rw (P.enc e u) :=
  ((P false).enc_valid e (h _)).add_add ((P true).enc_valid e (h _))

theorem step {rw} {d : Duo} (h : Duo.Cost (cond rw ⊤ ⊥) d) :
    ∃ w, P.s.Step rw w ∧ P.enc e d = w.wt := by
  obtain ⟨b, r, ht, nn⟩ := h
  obtain ⟨w, hw, eq⟩ := (P b).enc_step e rw r ht nn
  refine ⟨w, hw.mono_fits ?_, ?_⟩
  · cases b
    · exact Shape.fits_add_left ..
    · exact Shape.fits_add_right ..
  · cases b <;> simpa [enc, Duo.cost, Plane.enc_zero] using eq

theorem large (m) {u : Duo} (h : u.Small 1) :
    P.s.Large (P.face e m) (P.face e .P) (P.enc e u) where
  point := P.apart.point ((P false).point e) ((P true).point e)
  subset := P.anti e bot_le
  tle := by
    apply HMat.TLe.of_le
    rw [face, P.apart.cost_union ((P false).isFace e _) ((P true).isFace e _)]
    exact add_le_add ((P false).enc_le e (h _)) ((P true).enc_le e (h _))

theorem mem_color {i} (hi : i ∈ P.axes) : i ∈ (P (k i)).axes := by
  rcases Finset.mem_union.mp hi with h|h
  · rwa [(P false).mono h]
  · rwa [(P true).mono h]

theorem ext_mat {A B} (a : k.Valid P.axes true A) (b : k.Valid P.axes true B)
    (eq : ∀ c i j, i ∈ (P c).axes → j ∈ (P c).axes → A i j = B i j) :
    A = B := by
  apply HMat.ext
  apply QMat.ext
  intro i j
  by_contra ne
  have d := a.sub b
  have dn : (A-B : HMat ℕ) i j ≠ 0 := sub_ne_zero.mpr ne
  exact ne (eq _ i j (P.mem_color (d.on.1 dn))
    (by rw [d.width.color dn]; exact P.mem_color (d.on.2 dn)))

theorem roundtrip {A} (h : k.Valid P.axes true A) :
    P.enc e (fun c => (P c).dec e A) = A := by
  refine P.ext_mat ?_ h ?_
  · rw [← Kinds.valid_coord, P.coord]
    exact P.valid e (fun _ _ => trivial)
  rintro (_|_) i j hi hj <;> simp only [enc, HMat.mat_add, QMat.add_apply]
  · rw [(P false).roundtrip e h.real_entries hi hj, add_eq_left]
    by_contra n
    exact Finset.disjoint_left.mp P.dis hi (((P true).enc_real e _).coord.on.1 n)
  · rw [(P true).roundtrip e h.real_entries hi hj, add_eq_right]
    by_contra n
    exact Finset.disjoint_left.mp P.dis.symm hi (((P false).enc_real e _).coord.on.1 n)

def config : Config := ⟨P.face e, fun _ _ le => .of_subset (P.anti e le)⟩

variable [HMat.RegionTheory]

theorem prod (u m) :
    (e.L ^ 4)⁻¹ * P.s.cap ((P.config e).face m) (P.enc e u) =
      (P false).cap e m.1 (u false) * (P true).cap e m.2 (u true) := by
  simp only [config, s, face, enc, Plane.cap]
  rw [P.apart.cap_union ((P false).isFace e _) ((P true).isFace e _)
    ((P false).enc_real e _) ((P true).enc_real e _)]
  ring

def chart : Chart P.s where
  config := P.config e
  conf := P.isFace e
  low := P.node e
  scale := (e.L ^ 4)⁻¹
  pos := inv_pos.mpr (pow_pos e.pos _)
  enc := P.enc e
  add u v := by
    simp only [enc, Pi.add_apply, Plane.enc_add]
    exact add_add_add_comm ..
  valid := P.valid e
  step := P.step e
  large := P.large e
  cap m u h := by
    rw [P.prod, Plane.cap_psd _ _ (h false).toPSD, Plane.cap_psd _ _ (h true).toPSD]
    rfl
  bound u := by
    simp only [P.prod, Label.A, Label.B, Label.C, Label.H, Plane.cap_pin,
      Plane.cap_left, Plane.cap_right, mul_one, one_mul, le_refl]

public theorem exists_chart :
    ∃ c : Chart (k.coord P.axes), ∀ ⦃A⦄, k.Valid P.axes true A →
      c.enc (fun b => (P b).dec e A) = A := by
  rw [P.coord]
  exact ⟨P.chart e, fun _ h => P.roundtrip e h⟩

end Layout

end OAI.NumberTheory.BSD.RADCOM.C05.Four
