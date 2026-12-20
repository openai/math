module
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Operator

/-!
# Naturality through degree correction

Given stage wall homomorphisms (also allowing extra axes,
shifts, and exact functors), lift them through diagonal freezing.
On the frozen limits the lifts intertwine cheap-wall and hence
correction operators.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C06.Diagonal

open Sheet Sheet.Arr WallDom
local notation "R" => WallDom.rat

variable [UPTheory]

/-- An exact functor equipped with a limiting functor. -/
structure Port (U : Ultrafilter ℕ) (C D : Sheet) [C.Length] [D.Length] where
  F : C.Map D
  G : (Limit U C).Map (Limit U D)
  [total : F.Total]
  [pp : F.PP]
  [limTotal : G.Total]
  lift : Lift U F G

variable {C C' : Sheet} [C.Length] [C'.Length]
  {g : Chart} {p p' : Finset ℕ}
  {W : ℕ → WallRep C ℤ} {W' : ℕ → WallRep C' ℤ}

/-- Two batches with a family of wall homomorphisms. -/
structure Comparison (U : Ultrafilter ℕ) (D : Sheet) [D.Length]
    (B : Batch g p W) (B' : Batch g p' W') where
  l : Port U C D
  r : Port U C' D
  sub : p ⊆ p'
  z : HMat ℕ
  valid : (R p').Valid z
  f : ℕ → HMat ℕ → D.Arr
  hom (i) : ((W i).map l.F).Hom (g.dom p) (((W' i).map r.F).shift z) (f i)

variable {D : Sheet} [D.Length] {U : Ultrafilter ℕ}
  {B : Batch g p W} {B' : Batch g p' W'} (P : Comparison U D B B')
  {X : Widths} {A : HMat ℕ}

attribute [instance] Port.total Port.pp Port.limTotal

def Port.id (U : Ultrafilter ℕ) (C : Sheet) [C.Length] : Port U C C where
  F := C.idMap
  G := (Limit U C).idMap
  lift := ⟨fun h => h, fun _ => rfl, fun _ => rfl⟩

theorem Port.fit (a : Port U C D) {f : ℕ → C.Arr} (hf : UP.FitsArr U f) :
    UP.FitsArr U (fun i => a.F.arr (f i)) := by
  constructor
  · simpa only [Map.src_arr] using a.lift.fits hf.src
  · simpa only [Map.tgt_arr] using a.lift.fits hf.tgt

namespace Comparison

theorem shift : (g.dom p).Shift (g.dom p') P.z :=
  axes_shift (axes_mono false (Finset.union_subset_union_right P.sub))
    (P.valid.mono Finset.subset_union_right)

theorem valid_add (ha : (R p).Valid A) : (R p').Valid (P.z + A) :=
  P.valid.add (ha.mono P.sub)

theorem good (hx : g.Good p X) : g.Good p' (fixed P.z + X) :=
  (Chart.Good.fixed (P.valid.mono Finset.subset_union_right)).add (hx.mono P.sub)

theorem offset (A i) : P.z + g.strip A i = g.strip (P.z + A) i := by
  rw [g.strip_left]
  rfl

theorem on (i) (ha : (g.dom p).Valid A) :
    P.f i A :ₒ P.l.F.ob ((W i).X A) ⟶ P.r.F.ob ((W' i).X (P.z + A)) :=
  (P.hom i).on ha

def LiftHom (i) :=
  ((B.D i).map P.l.F).Hom (g.dom p) (((B'.D i).map P.r.F).shift P.z)

theorem exists_lift (i) :
    ∃ h, P.LiftHom i h ∧ ∀ ⦃A⦄, (g.dom p).Valid A →
      h A ⊚ P.l.F.arr (B.q i A) = P.r.F.arr (B'.q i (P.z + A)) ⊚ P.f i A := by
  have d := B'.frozen i
  have dc := g.closed p'
  have sq := (d.hom.map P.r.F dc (B'.std i).laws.typed d.laws.typed).shift P.shift
  exact (B.frozen i).lift P.l.F ((d.laws.map P.r.F dc).shift P.shift)
    (fun _ hj => ((d.kills hj).map P.r.F).shift P.shift)
    ((P.hom i).trans sq)

def lift (i : ℕ) : HMat ℕ → D.Arr := (P.exists_lift i).choose

theorem lift_hom (i) :
    ((B.D i).map P.l.F).Hom (g.dom p) (((B'.D i).map P.r.F).shift P.z) (P.lift i) :=
  (P.exists_lift i).choose_spec.1

theorem lift_comm (i) (ha : (g.dom p).Valid A) :
    P.lift i A ⊚ P.l.F.arr (B.q i A) = P.r.F.arr (B'.q i (P.z + A)) ⊚ P.f i A :=
  (P.exists_lift i).choose_spec.2 ha

theorem lift_on (i) (ha : (g.dom p).Valid A) :
    P.lift i A :ₒ P.l.F.ob ((B.D i).X A) ⟶ P.r.F.ob ((B'.D i).X (P.z + A)) :=
  (P.lift_hom i).on ha

/-- Limit at narrow widths. -/
def thinMap (A : HMat ℕ) : (Limit U D).Arr :=
  UP.arr U (fun i => P.f i (g.strip A i))

/-- Limit of the lift at good widths. -/
def wide (X : Widths) : (Limit U D).Arr :=
  UP.arr U (fun i => P.lift i (X i))

private theorem thin_on (ha : (R p).Valid A) (i) :
    P.f i (g.strip A i) :ₒ P.l.F.ob ((W i).X (g.strip A i)) ⟶
      P.r.F.ob ((W' i).X (g.strip (P.z + A) i)) := by
  rw [← P.offset]
  exact P.on i (g.strip_valid ha i)

theorem fits (ha : (R p).Valid A) : UP.FitsArr U (fun i => P.f i (g.strip A i)) :=
  .of_on (P.l.lift.fits (B.strip_fit U ha))
    (P.r.lift.fits (B'.strip_fit U (P.valid_add ha))) (.of_forall (P.thin_on ha))

theorem thinMap_on (ha : (R p).Valid A) :
    P.thinMap A :ₒ P.l.G.ob ((narrow U g.l W).X A) ⟶
      P.r.G.ob ((narrow U g.l W').X (P.z + A)) := by
  have h := UP.arr_on (U := U) (.of_forall (P.thin_on ha))
  rw [← P.l.lift.ob (B.strip_fit U ha),
    ← P.r.lift.ob (B'.strip_fit U (P.valid_add ha))] at h
  exact h

variable [FreeUl U]

theorem fits_lift (hx : g.Good p X) : UP.FitsArr U (fun i => P.lift i (X i)) :=
  .of_on (P.l.lift.fits (B.fits U hx)) (P.r.lift.fits (B'.fits U (P.good hx)))
    (.of_forall fun i => P.lift_on i (hx.ok i))

theorem wide_on (hx : g.Good p X) :
    P.wide X :ₒ P.l.G.ob (B.obj U X) ⟶ P.r.G.ob (B'.obj U (fixed P.z + X)) := by
  unfold Batch.obj
  rw [P.l.lift.ob (B.fits U hx), P.r.lift.ob (B'.fits U (P.good hx))]
  exact UP.arr_on (.of_forall fun i => P.lift_on i (hx.ok i))

theorem square (ha : (R p).Valid A) :
    P.wide (g.strip A) ⊚ P.l.G.arr (B.proj U A) =
      P.r.G.arr (B'.proj U (P.z + A)) ⊚ P.thinMap A := by
  have x := B.fits_q U ha
  have y := B'.fits_q U (P.valid_add ha)
  unfold wide Batch.proj thinMap
  rw [P.l.lift.arr x, P.r.lift.arr y,
    ← UP.arr_comp (P.fits_lift (B.scope.strip ha)) (P.l.fit x),
    ← UP.arr_comp (P.r.fit y) (P.fits ha)]
  refine UP.arr_congr (.of_forall fun i => ?_)
  rw [P.lift_comm i (g.strip_valid ha i), P.offset]

open Batch

/-- Naturality of operators with respect to `wide`. -/
structure Match (a : B.Op U) (b : B'.Op U) : Prop where
  deg : a.degree = b.degree
  sq {X : Widths} : g.Good p X →
    P.wide (X + a.degree) ⊚ P.l.G.arr (a.run X) =
      P.r.G.arr (b.run (fixed P.z + X)) ⊚ P.wide X

theorem match_one : P.Match 1 1 where
  deg := rfl
  sq hx := by
    rw [Op.degree_one, Op.run_one hx, Op.run_one (P.good hx), add_zero,
      P.l.G.arr_idT, P.r.G.arr_idT, comp_id (P.wide_on hx).src,
      id_comp (P.wide_on hx).tgt]

namespace Match
variable {P} {a c : B.Op U} {b d : B'.Op U}

omit [FreeUl U] in
private theorem mul_sq_iff (h : P.Match a b) (e : c.degree = d.degree)
    (hx : g.Good p X) :
    (P.wide (X + (a * c).degree) ⊚ P.l.G.arr ((a * c).run X) =
      P.r.G.arr ((b * d).run (fixed P.z + X)) ⊚ P.wide X) ↔
    let j := P.r.G.arr (b.run (fixed P.z + X + d.degree))
    j ⊚ (P.wide (X + c.degree) ⊚ P.l.G.arr (c.run X)) =
      j ⊚ (P.r.G.arr (d.run (fixed P.z + X)) ⊚ P.wide X) := by
  have x := hx.add c.ok
  have y := P.good hx
  have u := c.on hx
  have v := d.on y
  have w := a.on x
  have z := b.on (y.add d.ok)
  dsimp only
  rwₒ [Op.run_mul, Op.run_mul, P.l.G.arr_compT, P.r.G.arr_compT, Op.degree_mul,
    add_comm a.degree, ← add_assoc, ← comp_assoc, h.sq x, ← add_assoc,
    comp_assoc, comp_assoc, e]

omit [FreeUl U] in
theorem mul (h : P.Match a b) (k : P.Match c d) : P.Match (a * c) (b * d) where
  deg := by rw [Op.degree_mul, Op.degree_mul, h.deg, k.deg]
  sq hx := (mul_sq_iff h k.deg hx).mpr (by dsimp only; rw [k.sq hx])

theorem cancel {u : (B'.Op U)ˣ} (h : P.Match a ↑u)
    (m : P.Match (a * c) (u * d)) : P.Match c d := by
  have e := m.deg
  rw [Op.degree_mul, Op.degree_mul, h.deg] at e
  have e := add_left_cancel e
  refine ⟨e, fun {X} hx => ?_⟩
  have hy := (P.good hx).add d.ok
  have s := (mul_sq_iff h e hx).mp (m.sq hx)
  refine (P.r.G.iso_arrT (Op.unit_run u hy)).mono.cancel ?_ ?_ s
  · have w := P.wide_on (hx.add c.ok)
    have b := P.r.G.arr_on ((u : B'.Op U).on hy)
    have l := P.l.G.arr_on (c.on hx)
    rw [← add_assoc, e] at w
    rw [e] at l ⊢
    wt
  · have w := P.wide_on hx
    have b := P.r.G.arr_on ((u : B'.Op U).on hy)
    have r := P.r.G.arr_on (d.on (P.good hx))
    wt

theorem inv {v : (B.Op U)ˣ} {u : (B'.Op U)ˣ} (h : P.Match v u) :
    P.Match (↑v⁻¹) (↑u⁻¹) := by
  apply cancel h
  simpa using P.match_one

end Match

theorem match_wall {v : ℕ → Wall ℤ} (hv : Admitted g p v) :
    P.Match (B.wall U hv) (B'.wall U (hv.mono P.sub)) where
  deg := rfl
  sq {X} hx := by
    have fx := B.fits_wall U hv hx
    have fy := B'.fits_wall U (hv.mono P.sub) (P.good hx)
    unfold wide
    rw [B.run_wall U hv hx, B'.run_wall U (hv.mono P.sub) (P.good hx), degree_wall,
      P.l.lift.arr fx, P.r.lift.arr fy,
      ← UP.arr_comp (P.fits_lift (hx.add hv.good)) (P.l.fit fx),
      ← UP.arr_comp (P.r.fit fy) (P.fits_lift hx)]
    exact UP.arr_congr (.of_forall fun i => (P.lift_hom i).comm (hx.ok i) (hv.step i))

variable [C.Ranked] [C'.Ranked] [WallRayTheory]

theorem match_signed (a : Leg g) (t) : P.Match (B.signed U a t) (B'.signed U a t) := by
  have pos (s : ℚ) (hs : 0 ≤ s) :
      P.Match (B.positive U a s hs) (B'.positive U a s hs) := by
    rw [val_positive, val_positive]
    exact P.match_wall _
  rw [signed, signed, Units.val_mul, Units.val_mul]
  exact (pos _ (posPart_nonneg t)).mul (pos _ (negPart_nonneg t)).inv

theorem match_eval (l H) : P.Match (B.evalList U l H) (B'.evalList U l H) := by
  induction l with
  | nil => exact P.match_one
  | cons a l ih =>
    rw [eval_cons, eval_cons, Units.val_mul, Units.val_mul]
    exact (P.match_signed a _).mul ih

theorem match_correct (H) : P.Match (B.correct U H) (B'.correct U H) :=
  P.match_eval g.program H

end Comparison
end OAI.NumberTheory.BSD.RADCOM.C06.Diagonal
