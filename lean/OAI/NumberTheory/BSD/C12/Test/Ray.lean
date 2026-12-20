module
public import OAI.NumberTheory.BSD.C12.Test.Shadow
public import OAI.NumberTheory.BSD.C12.Test.Project
public import OAI.NumberTheory.BSD.C12.Division.Slot

/-!
# Alignment: abstract shadow argument

Given geometric realizations, addition, linking, and a supply of primitive
families, we obtain aligned families.

The argument is based on the rows of the shadow pairing (`Shadow.lean`).
Call a point clean if its self-pairing (by duplication) gives its score.
Our primitive points are clean because of their prescribed real pairings.
Two points with the same label have zero-norm difference, hence the same
row. Close the primitives under addition while maintaining cleanness.
Pairings between sums are determined by those of addends (even if sharing
axes). Their real parts are inner products of corresponding labels; thus
it remains true that points with the same label have the same row. We can
realize every vector in this way. The row as a function of the vector is
additive, and even ℝ-linear by the same zero-norm-difference argument.

Hence we get a quaternionic pairing `h` on the vector space, whose real
part is inner product. Using vertical realizations and rotating both by
the same quaternion we see the pairing is invariant for simultaneous
right action by any such quaternion. Now use the projection lemma to
get trial vectors; realize the actual projected vectors (as rows) using
quaternionic left multiplication by means of linking.

This avoids having to build the full bimodule or identify its dimension.
-/

public noncomputable section
open scoped Quaternion RealInnerProductSpace
open OAI.NumberTheory.BSD.C11

namespace OAI.NumberTheory.BSD.C12

open Division

variable {I : Type}

structure Ray (S : Shadow) (G : PhaseGroup) (u : Ultrafilter I) where
  Fam : Facet → Axis → Type*
  run {f i} : Fam f i → f.Zs I G → S.Pt
  ax {f i} (X : Fam f i) (z) : S.ax (run X z) = i
  plus {f i j} {k : Axis} (X : Fam f i) (Y : Fam f j)
    (hi : i.color = k.color) (hj : j.color = k.color) (hk : k.div = true)
    (h : i ≠ j) (h' : i ≠ k) (h'' : j ≠ k)
    (hx : ∀ z, S.Clean (run X z)) (hy : ∀ z, S.Clean (run Y z)) :
    ∃ Z : Fam f k, ∀ z, S.Clean (run Z z) ∧ S.row (run Z z) =
      S.row (run X z) + S.row (run Y z)
  link {f i} {j : Axis} (X : Fam f i) (q : ℍ) (hq : ‖q‖ = 1)
    (hi : i.color = .M) (hj : j.color = .E) (hd : j.div = true)
    (hx : ∀ z, S.Clean (run X z)) :
    ∃ Y : Fam f j, ∀ z, S.Clean (run Y z) ∧ S.row (run Y z) = q • S.row (run X z)
  turn {i j} (X : Fam .ver i) (Y : Fam .ver j) (h : i ≠ j) (r : Fin 4) :
    ∃ z : ZSeq I G, (z.lim u).mark = qb r ∧
      S.pair (run X z) (run Y z) = S.pair (run X 1) (run Y 1)

variable {S : Shadow} {G : PhaseGroup} {u : Ultrafilter I} {a : ℕ}

namespace Ray

structure Seed (R : Ray S G u) (a : ℕ) where
  pos : 0 < a
  v : Fin (4*a) → Multi a
  span : Submodule.span ℝ (Set.range v) = ⊤
  gen (p : Slot a true) : R.Fam p.f p.i
  score (p : Slot a true) (z) :
    S.score (R.run (gen p) z) = ‖p.vec v (z.lim u)‖^2
  pair (p q : Slot a true) (h : p.i ≠ q.i) (z w) :
    (S.pair (R.run (gen p) z) (R.run (gen q) w)).re =
      ⟪p.vec v (z.lim u), q.vec v (w.lim u)⟫

namespace Seed

variable {R : Ray S G u} (P : R.Seed a)

inductive Atom : S.Pt → Multi a → Prop
  | of (p : Slot a true) (z) :
      Atom (R.run (P.gen p) z) (p.vec P.v (z.lim u))

inductive Label : S.Pt → Multi a → Prop
  | atom {x v} (hx : P.Atom x v) : Label x v
  | add {x y z v w} (hx : Label x v) (hy : Label y w)
      (hz : S.Clean z) (h : S.row z = S.row x + S.row y) : Label z (v+w)

variable {P} {x y : S.Pt} {v w : Multi a}

theorem Atom.score (hx : P.Atom x v) : S.score x = ‖v‖^2 := by
  cases hx; exact P.score ..

theorem Atom.row_re_of_ne (hx : P.Atom x v) (hy : P.Atom y w) (h : S.ax x ≠ S.ax y) :
    (S.row x y).re = ⟪v,w⟫ := by
  rw [S.row_pair h]
  cases hx; cases hy
  rw [R.ax, R.ax] at h
  exact P.pair _ _ h _ _

theorem Atom.fresh (hx : P.Atom x v) (s : Scope) :
    ∃ y, S.ax y ∉ s ∧ P.Atom y v := by
  cases hx with
  | of p z =>
    obtain ⟨i, h, c, d⟩ := exists_fresh_axis .M true s
    let q := { p with i, ci := c, hi := d }
    exact ⟨_, by rw [R.ax]; exact h, Atom.of q z⟩

theorem Atom.row_re (hx : P.Atom x v) (hy : P.Atom y w) :
    (S.row x y).re = ⟪v,w⟫ := by
  obtain ⟨x', h, hx'⟩ := hx.fresh {S.ax x, S.ax y}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  have e : S.row x' = S.row x := by
    apply S.row_eq
    rw [hx.score, hx'.score, hx'.row_re_of_ne hx h.1, real_inner_self_eq_norm_sq]
    ring
  rw [← e]
  exact hx'.row_re_of_ne hy h.2

theorem Label.clean (hx : P.Label x v) : S.Clean x := by
  cases hx with
  | atom hx =>
    rw [Shadow.Clean, hx.row_re hx, hx.score, real_inner_self_eq_norm_sq]
  | add _ _ h _ => exact h

theorem Label.atom_re (hx : P.Label x v) (hy : P.Atom y w) :
    (S.row x y).re = ⟪v,w⟫ := by
  induction hx with
  | atom hx => exact hx.row_re hy
  | add _ _ _ h hx hy =>
    rw [h, Pi.add_apply, Quaternion.re_add, hx, hy, inner_add_left]

theorem Label.row_re (hx : P.Label x v) (hy : P.Label y w) :
    (S.row x y).re = ⟪v,w⟫ := by
  induction hx with
  | atom hx =>
    rw [← S.row_herm, Quaternion.re_star, hy.atom_re hx, real_inner_comm]
  | add _ _ _ h hx hy =>
    rw [h, Pi.add_apply, Quaternion.re_add, hx, hy, inner_add_left]

theorem Label.smul {c : ℝ} (hx : P.Label x (c • v)) (hy : P.Label y v) :
    S.row x = c • S.row y := by
  apply S.row_rad
  rw [← (show (S.row x x).re = _ from hx.clean),
    ← (show (S.row y y).re = _ from hy.clean),
    hx.row_re hx, hy.row_re hy, hx.row_re hy]
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

theorem Label.uniq (hx : P.Label x v) (hy : P.Label y v) : S.row x = S.row y := by
  simpa using Label.smul (x:=x) (c:=1) (by simpa) hy

/-! ## Real span -/

variable (P)

def Build (v : Multi a) : Prop :=
  ∀ (i : Axis), i.color = .M → i.div = true → ∀ f,
    ∃ X : R.Fam f i, ∀ z, P.Label (R.run X z) (v ⬝ᵣ (z.lim u).mark)

theorem freshTwo (c : Color) (k : Axis) :
    ∃ i j : Axis, (i.color = c ∧ i.div = true) ∧ (j.color = c ∧ j.div = true) ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨i, hi, ci, di⟩ := exists_fresh_axis c true {k}
  obtain ⟨j, hj, cj, dj⟩ := exists_fresh_axis c true {i,k}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi hj
  exact ⟨i,j,⟨ci, di⟩, ⟨cj, dj⟩, Ne.symm hj.1, hi, hj.2⟩

theorem build_gen (j : Fin (4*a)) {r : ℝ} (hr : r ≠ 0) : P.Build (r • P.v j) := by
  intro i c d f
  let p : Slot a true := ⟨i, d, c, f, j, r, hr⟩
  refine ⟨P.gen p, fun z => Label.atom ?_⟩
  rw [Multi.smul_rsmul, ← Multi.rsmul_smul]
  exact Atom.of p z

variable {P}

theorem Build.plus (hv : P.Build v) (hw : P.Build w)
    (k : Axis) (c : k.color = .M) (d : k.div = true) (f) :
    ∃ Z : R.Fam f k, ∀ z,
      P.Label (R.run Z z) ((v+w) ⬝ᵣ (z.lim u).mark) ∧
      ∃ x y, P.Label x (v ⬝ᵣ (z.lim u).mark) ∧ P.Label y (w ⬝ᵣ (z.lim u).mark) ∧
        S.row (R.run Z z) = S.row x + S.row y := by
  obtain ⟨i, j, hi, hj, ij, ik, jk⟩ := freshTwo .M k
  obtain ⟨X,hX⟩ := hv i hi.1 hi.2 f
  obtain ⟨Y,hY⟩ := hw j hj.1 hj.2 f
  obtain ⟨Z,hZ⟩ := R.plus X Y (hi.1.trans c.symm) (hj.1.trans c.symm) d ij ik jk
    (fun z => (hX z).clean) (fun z => (hY z).clean)
  refine ⟨Z, fun z => ⟨?_, _, _, hX z, hY z, (hZ z).2⟩⟩
  rw [Multi.add_rsmul]
  exact Label.add (hX z) (hY z) (hZ z).1 (hZ z).2

theorem Build.add (hv : P.Build v) (hw : P.Build w) : P.Build (v+w) := by
  intro k c d f
  obtain ⟨Z,hZ⟩ := hv.plus hw k c d f
  exact ⟨Z, fun z => (hZ z).1⟩

variable (P)

theorem build_zero : P.Build 0 := by
  let j : Fin (4*a) := ⟨0, by have := P.pos; omega⟩
  simpa using (P.build_gen j one_ne_zero).add (P.build_gen j (r := -1) (by norm_num))

theorem build (v : Multi a) : P.Build v := by
  have hv : v ∈ Submodule.span ℝ (Set.range P.v) := P.span.symm ▸ Submodule.mem_top
  suffices ∀ r : ℝ, P.Build (r • v) by simpa using this 1
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,rfl⟩ := hv
    intro r
    by_cases h : r = 0
    · rw [h, zero_smul]; exact P.build_zero
    · exact P.build_gen j h
  | zero => intro r; rw [smul_zero]; exact P.build_zero
  | add x y _ _ hx hy =>
    intro r
    rw [smul_add]
    exact (hx r).add (hy r)
  | smul a x _ hx =>
    intro r
    rw [smul_smul]
    exact hx _

theorem exists_label (v : Multi a) : ∃ x, P.Label x v := by
  obtain ⟨X,hX⟩ := P.build v ⟨.M, true, 0⟩ rfl rfl .ver
  exact ⟨_, by simpa using hX 1⟩

def pt (v : Multi a) : S.Pt := (P.exists_label v).choose

theorem label (v : Multi a) : P.Label (P.pt v) v := (P.exists_label v).choose_spec

theorem row_pt_smul (v : Multi a) (r : ℝ) :
    S.row (P.pt (r • v)) = r • S.row (P.pt v) :=
  (P.label _).smul (P.label _)

theorem row_pt_add (v w : Multi a) :
    S.row (P.pt (v+w)) = S.row (P.pt v) + S.row (P.pt w) := by
  obtain ⟨Z,hZ⟩ := (P.build v).plus (P.build w) ⟨.M, true, 0⟩ rfl rfl .ver
  specialize hZ 1
  simp only [Facet.Zs.lim_one, BSD.Z.mark_one, Multi.rsmul_one] at hZ
  obtain ⟨h, x, y, hx, hy, e⟩ := hZ
  rw [(P.label _).uniq h, e, hx.uniq (P.label v), hy.uniq (P.label w)]

theorem pt_pt (hx : P.Label x v) (hy : P.Label y w) :
    S.row (P.pt v) (P.pt w) = S.row x y := by
  rw [(P.label _).uniq hx, ← S.row_herm, (P.label _).uniq hy, S.row_herm]

/-! ## Vertical rotation -/

theorem rot (v w : Multi a) (r : Fin 4) :
    S.row (P.pt (v ⬝ᵣ qb r)) (P.pt (w ⬝ᵣ qb r)) = S.row (P.pt v) (P.pt w) := by
  obtain ⟨i,j,hi,hj,h,_⟩ := freshTwo .M default
  obtain ⟨X,hX⟩ := P.build v i hi.1 hi.2 .ver
  obtain ⟨Y,hY⟩ := P.build w j hj.1 hj.2 .ver
  obtain ⟨z,hz,e⟩ := R.turn X Y h r
  have ee (z : ZSeq I G) :
      S.row (P.pt (v ⬝ᵣ (z.lim u).mark)) (P.pt (w ⬝ᵣ (z.lim u).mark)) =
        S.pair (R.run X z) (R.run Y z) := by
    rw [P.pt_pt (hX z) (hY z), S.row_pair]
    simpa only [R.ax]
  rw [← hz, ee, e]
  simpa only [Facet.Zs.lim_one, Z.mark_one, Multi.rsmul_one] using (ee 1).symm

def form : ProjectForm a where
  h := LinearMap.mk₂ ℝ (fun v w => S.row (P.pt v) (P.pt w))
    (by intros; rw [P.row_pt_add]; rfl)
    (by intros; rw [P.row_pt_smul]; rfl)
    (by
      intros
      rw [← S.row_herm, P.row_pt_add, Pi.add_apply, star_add, S.row_herm, S.row_herm])
    (by
      intros
      rw [← S.row_herm, P.row_pt_smul, Pi.smul_apply, Quaternion.star_smul, S.row_herm])
  herm _ _ := S.row_herm ..
  rot := P.rot
  re _ _ := (P.label _).row_re (P.label _)

/-! ## Realizing projected rows -/

end Seed

def EBuild (R : Ray S G u) (w : ℍ → S.Pt → ℍ) : Prop :=
  ∀ (i : Axis), i.color = .E → i.div = true → ∀ f,
    ∃ X : R.Fam f i, ∀ z, S.Clean (R.run X z) ∧ S.row (R.run X z) = w (z.lim u).mark

variable {R : Ray S G u}

theorem EBuild.add {v w} (hv : R.EBuild v) (hw : R.EBuild w) : R.EBuild (v+w) := by
  intro k c d f
  obtain ⟨i, j, hi, hj, ij, ik, jk⟩ := Seed.freshTwo .E k
  obtain ⟨X,hX⟩ := hv i hi.1 hi.2 f
  obtain ⟨Y,hY⟩ := hw j hj.1 hj.2 f
  obtain ⟨Z,hZ⟩ := R.plus X Y (hi.1.trans c.symm) (hj.1.trans c.symm) d ij ik jk
    (fun z => (hX z).1) (fun z => (hY z).1)
  refine ⟨Z, fun z => ⟨(hZ z).1, ?_⟩⟩
  rw [(hZ z).2, (hX z).2, (hY z).2]
  rfl

namespace Seed
variable (P : R.Seed a)

theorem eBuild (q : ℍ) (hq : ‖q‖ = 1) (v : Multi a) :
    R.EBuild (fun s => q • S.row (P.pt (v ⬝ᵣ s))) := by
  intro j c d f
  obtain ⟨X,hX⟩ := P.build v ⟨.M, true, 0⟩ rfl rfl f
  obtain ⟨Y,hY⟩ := R.link X q hq rfl c d (fun z => (hX z).clean)
  refine ⟨Y, fun z => ⟨(hY z).1, ?_⟩⟩
  rw [(hY z).2, (hX z).uniq (P.label _)]

def proj (e : ℍ) (v : Multi a) : ℍ → S.Pt → ℍ :=
  ∑ r, fun s => (e * star (qb r)) • S.row (P.pt (v ⬝ᵣ qb r ⬝ᵣ s))

theorem proj_build (e : ℍ) (he : ‖e‖ = 1) (v : Multi a) : R.EBuild (P.proj e v) := by
  have h (r : Fin 4) := P.eBuild (e * star (qb r))
    (by rw [norm_mul, norm_star, qb.norm_eq_one, he, one_mul]) (v ⬝ᵣ qb r)
  rw [proj, Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem proj_eval (e : ℍ) (v : Multi a) (s : ℍ) (y : S.Pt) :
    P.proj e v s y =
      ∑ r, e * star (qb r) * S.row (P.pt (v ⬝ᵣ qb r ⬝ᵣ s)) y := by
  simp only [proj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem proj_pair {e d : ℍ} {v w : Multi a} {s t : ℍ} {x y : S.Pt}
    (hx : S.row x = P.proj e v s)
    (hy : S.row y = P.proj d w t) :
    S.row x y = e *
      (∑ r, ∑ p, star (qb r) * P.form.h (v ⬝ᵣ qb r ⬝ᵣ s) (w ⬝ᵣ qb p ⬝ᵣ t) * qb p) *
      star d := by
  rw [hx, P.proj_eval]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [← S.row_herm, hy, P.proj_eval, star_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [star_mul, S.row_herm, star_star, mul_assoc]
  rfl

end Seed

/-- Families aligned across facets, axes and rotations.
We use weight `qb m` on the left, and the label on the right. -/
structure Aligned (R : Ray S G u) (a : ℕ) where
  gen (i : Axis) (c : i.color = .E) (d : i.div = true) (f : Facet)
      (k : Fin a) (m : Fin 4) : R.Fam f i
  clean (i c d f k m z) : S.Clean (R.run (gen i c d f k m) z)
  row (i c d f k m z) (j c' d' f' k' m' w) :
    S.row (R.run (gen i c d f k m) z) (R.run (gen j c' d' f' k' m') w) =
      if k = k' then qb m * (z.lim u).mark * star (qb m' * (w.lim u).mark)
      else 0

theorem Seed.aligned (P : R.Seed a) : Nonempty (R.Aligned a) := by
  obtain ⟨v,hv⟩ := P.form.project
  choose X hX using (fun i c d f k m => P.proj_build _ (qb.norm_eq_one m) (v k) i c d f)
  refine ⟨X, fun _ _ _ _ _ _ _ => (hX ..).1, ?_⟩
  intro i c d f k m z j c' d' f' k' m' w
  rw [P.proj_pair (hX i c d f k m z).2 (hX j c' d' f' k' m' w).2, hv]
  split
  · simp only [star_mul, mul_assoc]
  · rw [mul_zero, zero_mul]

namespace Aligned
variable (A : R.Aligned a)

theorem score (i c d f k m z) :
    S.score (R.run (A.gen i c d f k m) z) = (z.lim u).freq := by
  rw [← (A.clean i c d f k m z : (S.row _ _).re = _), A.row, ite_eq_left rfl,
    Quaternion.self_mul_star, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self,
    norm_mul, qb.norm_eq_one, one_mul, Z.norm_mark, ← sq, Z.rho_sq]

theorem pair (i c d f k m z) (j c' d' f' k' m' w) (h : i ≠ j) :
    S.pair (R.run (A.gen i c d f k m) z) (R.run (A.gen j c' d' f' k' m') w) =
      if k = k' then qb m * (z.lim u).mark * star (qb m' * (w.lim u).mark)
      else 0 := by
  rw [← S.row_pair, A.row]
  simpa only [R.ax]

end Aligned
end Ray
end OAI.NumberTheory.BSD.C12
