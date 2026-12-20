module

public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Block
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeAdd
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-!
# Encoding one block in a coordinate plane
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four

/-- Positive rational scale. -/
structure Scale where
  L : ℝ
  pos : 0 < L
  mem (S : Subfield ℝ) : L ∈ S

/-- Two axes in one kind. -/
structure Plane (k : Kinds) (c : Bool) where
  i : ℕ
  j : ℕ
  ne : i ≠ j
  ki : k i = c
  kj : k j = c

namespace Plane
open QMat

variable {k : Kinds} {c : Bool} (p : Plane k c)

def axes : Finset ℕ := {p.i, p.j}

theorem mem {t} : t ∈ p.axes ↔ t = p.i ∨ t = p.j := by simp [axes]

theorem hi : p.i ∈ p.axes := p.mem.mpr (.inl rfl)
theorem hj : p.j ∈ p.axes := p.mem.mpr (.inr rfl)

theorem mono : k.Mono c p.axes := by
  intro t ht
  rcases p.mem.mp ht with rfl|rfl
  · exact p.ki
  · exact p.kj

def s : Shape k := k.coord p.axes

theorem dim : p.s.dim = 2 := by simp [s, axes, p.ne]

theorem ray_i : p.s.Ray (unitRow p.i) := .unitRow p.hi
theorem ray_j : p.s.Ray (unitRow p.j) := .unitRow p.hj

theorem ray_add : p.s.Ray (unitRow p.i + unitRow p.j) := by
  have i := p.ray_i.coord
  have j := p.ray_j.coord
  refine (p.mono.rayOn (rw := true) ⟨i.cols.add j.cols, i.entries.add j.entries, ?_⟩).coord
  intro e
  have := congrArg (fun v => v () p.i) e
  simp [unitRow_apply, p.ne] at this

theorem ray_sub : p.s.Ray (unitRow p.i - unitRow p.j) := by
  have i := p.ray_i.coord
  have j := p.ray_j.coord
  refine (p.mono.rayOn (rw := true) ⟨i.cols.sub j.cols, i.entries.sub j.entries, ?_⟩).coord
  intro e
  have := congrArg (fun v => v () p.i) e
  simp [unitRow_apply, p.ne] at this

theorem scalar {rw : Bool} {t : ℝ} (h : t ∈ (cond rw ⊤ ⊥ : Subfield ℝ)) :
    WallDom.scalar rw t := by
  cases rw
  · exact (show t ∈ (Rat.castHom ℝ).fieldRange from (bot_le (α := Subfield ℝ)) h)
  · trivial

def mat (U : Block) : HMat ℕ :=
  U 0 • (unitRow p.i).sq + U 1 • (unitRow p.j).sq +
    U 2 • (unitRow p.i + unitRow p.j).sq

theorem add (U V) : p.mat (U + V) = p.mat U + p.mat V := by
  simp only [mat, Pi.add_apply, add_smul]
  abel

theorem smul (t : ℝ) (U) : p.mat (t • U) = t • p.mat U := by
  simp [mat, smul_add, smul_smul]

theorem zero : p.mat 0 = 0 := by simp [mat]

theorem valid {rw} {U : Block} (h : U.In (cond rw ⊤ ⊥)) : p.s.Valid rw (p.mat U) :=
  (((p.ray_i.sq.ofRat rw).smul (scalar (h _))).add
    ((p.ray_j.sq.ofRat rw).smul (scalar (h _)))).add
    ((p.ray_add.sq.ofRat rw).smul (scalar (h _)))

theorem real (U) : p.s.Valid true (p.mat U) :=
  p.valid fun _ => trivial

theorem ii (U) : p.mat U p.i p.i = U.a := by
  simp [mat, mul_apply_fintype, unitRow_apply, p.ne, Block.a, unitCol_apply,
    ← Quaternion.coe_mul_eq_smul]

theorem jj (U) : p.mat U p.j p.j = U.b := by
  simp [mat, mul_apply_fintype, unitRow_apply, p.ne.symm, Block.b, unitCol_apply,
    ← Quaternion.coe_mul_eq_smul]

theorem ij (U) : p.mat U p.i p.j = U.x := by
  simp [mat, mul_apply_fintype, unitRow_apply, p.ne, p.ne.symm, Block.x, unitCol_apply,
    ← Quaternion.coe_mul_eq_smul]

theorem ji (U) : p.mat U p.j p.i = U.x := by
  simp [mat, mul_apply_fintype, unitRow_apply, p.ne, p.ne.symm, Block.x, unitCol_apply,
    ← Quaternion.coe_mul_eq_smul]

theorem of_ray (d : Ray) : ∃ v, p.s.Ray v ∧ p.mat d.vec = v.sq := by
  cases d with
  | axis i =>
    fin_cases i
    · exact ⟨_, p.ray_i, by simp [mat, Ray.vec]⟩
    · exact ⟨_, p.ray_j, by simp [mat, Ray.vec]⟩
    · exact ⟨_, p.ray_add, by simp [mat, Ray.vec]⟩
  | anti =>
    refine ⟨_, p.ray_sub, ?_⟩
    change (1 - -1 : ℝ) • _ + (1 - -1 : ℝ) • _ + (-1 : ℝ) • _ = _
    simp only [sub_neg_eq_add, add_smul, one_smul, neg_smul]
    apply HMat.ext
    simp only [HMat.mat_add, HMat.mat_neg, HMat.mat_sq, adj_sub, adj_add, QMat.add_mul,
      QMat.mul_add, QMat.sub_mul, QMat.mul_sub]
    abel

theorem step (rw : Bool) (d : Ray) {t : ℝ} (ht : t ∈ (cond rw ⊤ ⊥ : Subfield ℝ))
    (nn : 0 ≤ t) :
    ∃ w, p.s.Step rw w ∧ p.mat (t • d.vec) = w.wt := by
  obtain ⟨v, hv, e⟩ := p.of_ray d
  exact ⟨⟨v, 0, t⟩, ⟨hv, scalar ht, nn⟩, by rw [p.smul, e]; rfl⟩

theorem dis : Disjoint ({p.i} : Finset ℕ) {p.j} := by simp [p.ne]

theorem split : p.s = k.coord {p.i} + k.coord {p.j} := by
  rw [← k.coord_union p.dis]
  simp [s, axes]

theorem reference : p.s.I = (unitRow p.i).sq + (unitRow p.j).sq := by
  rw [p.split, sq_unitRow, sq_unitRow]; rfl

theorem le {U : Block} (h : U.Small 1) : p.mat U ≤ p.s.I := by
  obtain ⟨_, d, e⟩ := Ray.diag_cost (x := U.x) (S := ⊤) trivial
  obtain ⟨v, _, g⟩ := p.of_ray d
  refine le_trans (b := p.mat (U + |U.x| • d.vec)) ?_ ?_
  · rw [p.add, p.smul, g]
    exact le_add_of_nonneg_right (smul_nonneg (abs_nonneg _) v.sq_nonneg)
  rw [e]
  set U' : Block := U + Block.ofEntries |U.x| |U.x| (-U.x)
  rw [mat, U'.coord₀, U'.coord₁, U'.coord₂, p.reference]
  dsimp only [U']
  simp
  exact add_le_add (smul_le_of_le_one_left (sq_nonneg _) (by simpa using h.left))
    (smul_le_of_le_one_left (sq_nonneg _) (by simpa using h.right))

/-! ## Coordinate faces -/

open scoped Classical

variable (e : Scale)

def half (x : ℕ) (b : Bool) : Face :=
  cond b ∅ {⟨unitRow x, 0, e.L⟩}

theorem half_face (k : Kinds) (x : ℕ) (b : Bool) : (k.coord {x}).IsFace (half e x b) := by
  cases b
  · have v : (k.coord {x}).Ray (unitRow x) := .unitRow (by simp)
    exact (Shape.face_empty _).insert (w := ⟨unitRow x, 0, e.L⟩)
      ⟨v, scalar (rw := false) (e.mem _), e.pos.le⟩ e.pos (by simpa using v.ne)
  · exact Shape.face_empty _

theorem half_cost (x : ℕ) : (half e x false).cost = e.L • (unitRow x).sq :=
  Face.cost_singleton _

private theorem half_card (x : ℕ) (b : Bool) : (half e x b).card + b.toNat = 1 := by
  cases b <;> simp [half]

private theorem half_anti (x : ℕ) : Antitone (half e x) := by
  rintro (_|_) (_|_) h <;> try exact le_rfl
  · exact Finset.empty_subset _
  · exact ((by decide : ¬true ≤ false) h).elim

def face (m : Mask) : Face := half e p.i m.1 ∪ half e p.j m.2

theorem anti : Antitone (p.face e) :=
  fun _ _ h => Finset.union_subset_union (half_anti _ _ h.1) (half_anti _ _ h.2)

theorem subset (m : Mask) : p.face e m ⊆ p.face e .pin :=
  p.anti e bot_le

theorem isFace (m : Mask) : p.s.IsFace (p.face e m) := by
  rw [p.split]
  exact (k.apart_coord p.dis).face (half_face ..) (half_face ..)

theorem card (m : Mask) : (p.face e m).card + m.free = 2 := by
  rw [face, Finset.card_union_of_disjoint
    ((k.apart_coord p.dis).disjoint (half_face ..) (half_face ..)), Mask.free,
    add_add_add_comm, half_card, half_card]

theorem point : p.s.Point (p.face e .pin) :=
  ⟨p.isFace e _, (p.card e .pin).trans p.dim.symm⟩

theorem pin_cost : (p.face e .pin).cost = e.L • p.s.I := by
  simp only [face, Mask.pin]
  rw [(k.apart_coord p.dis).cost_union (half_face ..) (half_face ..),
    half_cost, half_cost, p.reference, smul_add]

/-! ## Encoding and decoding -/

def enc (U : Block) : HMat ℕ := e.L • p.mat U

theorem enc_valid {rw} {U : Block} (h : U.In (cond rw ⊤ ⊥)) :
    p.s.Valid rw (p.enc e U) :=
  (p.valid h).smul (scalar (e.mem _))

theorem enc_real (U) : p.s.Valid true (p.enc e U) :=
  p.enc_valid e fun _ => trivial

theorem enc_add (U V) : p.enc e (U + V) = p.enc e U + p.enc e V := by
  simp only [enc, p.add, smul_add]

theorem enc_zero : p.enc e 0 = 0 := by simp [enc, p.zero]

theorem enc_step (rw : Bool) (d : Ray) {t : ℝ} (ht : t ∈ (cond rw ⊤ ⊥ : Subfield ℝ))
    (nn : 0 ≤ t) :
    ∃ w, p.s.Step rw w ∧ p.enc e (t • d.vec) = w.wt := by
  rw [enc, ← p.smul, smul_smul]
  exact p.step rw d (mul_mem (e.mem _) ht) (mul_nonneg e.pos.le nn)

theorem enc_le {U : Block} (h : U.Small 1) : p.enc e U ≤ (p.face e .pin).cost := by
  rw [p.pin_cost]
  exact smul_le_smul_of_nonneg_left (p.le h) e.pos.le

def read (A : HMat ℕ) : Block :=
  Block.ofEntries (A.diagonal p.i) (A.diagonal p.j) (A p.i p.j).re

def dec (A : HMat ℕ) : Block :=
  e.L⁻¹ • p.read A

theorem roundtrip {A : HMat ℕ} (h : A.EntriesIn qReal)
    {i j : ℕ} (hi : i ∈ p.axes) (hj : j ∈ p.axes) :
    p.enc e (p.dec e A) i j = A i j := by
  rw [enc, dec, p.smul, smul_smul, mul_inv_cancel₀ e.pos.ne', one_smul, read]
  obtain ⟨x, hx⟩ := mem_qReal.mp (h p.i p.j)
  rcases p.mem.mp hi with rfl|rfl <;> rcases p.mem.mp hj with rfl|rfl
  · rw [p.ii, Block.of_a, HMat.coe_diagonal]
  · rw [p.ij, Block.of_x, ← hx, Quaternion.re_coe]
  · rw [p.ji, Block.of_x, ← hx, Quaternion.re_coe]
    rw [← A.adj_mat, adj_apply, ← hx]
    simp
  · rw [p.jj, Block.of_b, HMat.coe_diagonal]

end Plane

end OAI.NumberTheory.BSD.RADCOM.C05.Four
