module
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Operator
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Descend
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ultra
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-!
# Transferring the marker

On the frozen diagonal, rename left marker sections and correct
degrees with cheap-wall operators. Descend to narrow widths.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C06.Diagonal

open Sheet Sheet.Arr WallDom

variable {g : Chart} {p : Finset ℕ} {C : Sheet} {T : Tower} [C.Linear KB]
local notation "R" => WallDom.rat

section Transport

variable {W V : WallRep C ℤ} {f : HMat ℕ → C.Arr} {n : MarkMap T C} {r : Finset ℕ}

/-- Pull back a marker along an isomorphism. -/
def transport (f : HMat ℕ → C.Arr) (n : MarkMap T C) : MarkMap T C :=
  fun H A u => (f (A + H)).inv ⊚ n H A u ⊚ f A

theorem acts_transport [T.BasicLaws] (i : W.Iso (R p) V f)
    (w : W.Typed (R p)) (v : V.Typed (R p)) (h : Acts p r V n) (hr : r ⊆ p) :
    Acts p r W (transport f n) ∧
    (transport f n).Intertwine (R p) (R r).Valid n f := by
  have pc := markClosed_rat false hr
  have t : W.MarkTyped (R p) (R r).Valid (transport f n) := by
    constructor
    intro A H u ha hv hu
    have x := i.on ha
    have y := i.on (pc.valid ha hv)
    have z := h.laws.on ha hv hu
    unfold transport
    wt

  have e : (transport f n).Intertwine (R p) (R r).Valid n f := by
    intro A H u ha hv hu
    have x := i.on ha
    have y := i.on (pc.valid ha hv)
    have z := h.laws.on ha hv hu
    unfold transport
    rwₒ [← comp_assoc, (i.iso (pc.valid ha hv)).comp_inv, id_comp]
  have e' := e.symm pc i t h.laws.typed
  have j := i.symm (rat_closed p) w v
  exact ⟨⟨j.markLaws e' (rat_closed p) pc w t h.laws,
    j.markLinear e' pc.zero t h.linear, j.markCover e' pc t h.cover⟩, e⟩

end Transport

abbrev Chart.left (g : Chart) (H : HMat ℕ) := fixed (H.pull g.P)

omit [C.Linear KB] in
theorem Chart.good_left (g : Chart) (p) {H} (h : (R g.r).Valid H) :
    g.Good p (g.left H) :=
  .fixed ((g.p_valid h).mono Finset.subset_union_left)

namespace Batch.Ink

variable [C.Length] {W : ℕ → WallRep C ℤ} {B : Batch g p W} {m : ℕ → MarkMap T C}
    (I : B.Ink m) (U : Ultrafilter ℕ)
    {X : Widths} {A H K : HMat ℕ} {u v : T.A}

/-- Renamed left marker on stage frozen systems. -/
def raw (i : ℕ) (H A : HMat ℕ) (u : T.A) : C.Arr :=
  I.n i (H.pull g.P) A (T.pull g.P u)

def stamp [UPTheory] (H : HMat ℕ) (X : Widths) (u : T.A) : (Limit U C).Arr :=
  UP.arr U (fun i => I.raw i H (X i) u)

variable [T.BasicLaws]

theorem raw_on (ha : (g.dom p).Valid A) (h : (R g.r).Valid H) (hu : u ∈ T.H H) (i) :
    I.raw i H A u :ₒ (B.D i).X A ⟶ (B.D i).X (A + H.pull g.P) :=
  (I.acts i).laws.on ha (g.p_valid h) (T.pull_mem g.allowed hu)

theorem fits_raw [FreeUl U] (hx : g.Good p X) (h : (R g.r).Valid H) (hu : u ∈ T.H H) :
    UP.FitsArr U (fun i => I.raw i H (X i) u) :=
  .of_on (B.fits U hx) (B.fits U (hx.add (g.good_left p h)))
    (.of_forall fun i => I.raw_on (hx.ok i) h hu i)

variable [UPTheory]

theorem stamp_on (hx : g.Good p X) (h : (R g.r).Valid H) (hu : u ∈ T.H H) :
    I.stamp U H X u :ₒ B.obj U X ⟶ B.obj U (X + g.left H) :=
  UP.arr_on (.of_forall fun i => I.raw_on (hx.ok i) h hu i)

def stampOp (h : (R g.r).Valid H) (hu : u ∈ T.H H) : B.Op U :=
  Op.build (g.left H) (g.good_left p h) (fun X => I.stamp U H X u)
    fun _ hx => I.stamp_on U hx h hu

theorem run_stampOp {h : (R g.r).Valid H} {hu : u ∈ T.H H} (hx : g.Good p X) :
    (I.stampOp U h hu).run X = I.stamp U H X u :=
  Op.run_build hx

theorem degree_stampOp {h : (R g.r).Valid H} {hu : u ∈ T.H H} :
    (I.stampOp U h hu).degree = g.left H := rfl

variable [FreeUl U]

private theorem stamp_central (h : (R g.r).Valid H) (hu : u ∈ T.H H) :
    B.Central U (I.stampOp U h hu) := by
  intro w hw
  apply Op.ext
  · rw [Op.degree_mul, Op.degree_mul, add_comm]
  intro X hx
  have l := hx.add hw.good
  have r := hx.add (g.good_left p h)
  rw [Op.run_mul, Op.run_mul, degree_stampOp, degree_wall,
    B.run_wall U hw hx, B.run_wall U hw r, I.run_stampOp U l, I.run_stampOp U hx]
  unfold stamp
  rw [← UP.arr_comp (I.fits_raw U l h hu) (B.fits_wall U hw hx),
    ← UP.arr_comp (B.fits_wall U hw r) (I.fits_raw U hx h hu)]
  exact UP.arr_congr (.of_forall fun i =>
    (I.acts i).laws.comm (hx.ok i) (g.p_valid h) (T.pull_mem g.allowed hu) (hw.step i))

private theorem stamp_mul (h : (R g.r).Valid H) (k : (R g.r).Valid K)
    (hu : u ∈ T.H H) (hv : v ∈ T.H K) (hw : v * u ∈ T.H (H + K)) :
    I.stampOp U (h.add k) hw = I.stampOp U k hv * I.stampOp U h hu := by
  apply Op.ext
  · rw [Op.degree_mul, degree_stampOp, degree_stampOp, degree_stampOp, add_comm (g.left K)]
    simp only [Chart.left, HMat.add_pull, fixed_add]
  intro X hx
  have l := hx.add (g.good_left p h)
  rw [Op.run_mul, degree_stampOp, I.run_stampOp U hx, I.run_stampOp U hx, I.run_stampOp U l]
  unfold stamp
  rw [← UP.arr_comp (I.fits_raw U l k hv) (I.fits_raw U hx h hu)]
  refine UP.arr_congr (.of_forall fun i => ?_)
  rw [raw, HMat.add_pull, map_mul]
  exact (I.acts i).laws.mul (hx.ok i) (g.p_valid h) (g.p_valid k)
    (T.pull_mem g.allowed hu) (T.pull_mem g.allowed hv)

private theorem stamp_cover {Y : Widths} (hx : g.Good p X)
    (h : (R g.r).Valid H) (e : Y = X + g.left H)
    (step : H.Step) (pen : T.Pencil H u v) (nz : (B.obj U X).full ≠ ⊥) :
    (I.stamp U H Y v).im ⊔ (I.stamp U H Y u).im = (B.obj U (Y + g.left H)).full := by
  subst Y
  have hl := g.good_left p h
  apply UP.arr_cover (B.fits U ((hx.add hl).add hl))
    (I.fits_raw U (hx.add hl) h pen.right) (I.fits_raw U (hx.add hl) h pen.left)
  exact (UP.eventually_full_ne (B.fits U hx) nz).mono fun i hn =>
    (I.acts i).cover (hx.ok i) (g.p_valid h) (step.pull g.allowed) (pen.pull g.allowed) hn

variable [C.Ranked] [WallRayTheory]

/-- Marker at narrow widths in the frozen limit. -/
def inner : MarkMap T (Limit U C) :=
  fun H A u =>
    (B.correct U H).run (g.strip A + g.left H) ⊚ I.stamp U H (g.strip A) u

def op (h : (R g.r).Valid H) (hu : u ∈ T.H H) : B.Op U :=
  B.correct U H * I.stampOp U h hu

private theorem op_degree {h : (R g.r).Valid H} {hu : u ∈ T.H H} :
    (I.op U h hu).degree = fixed H := by
  rw [op, Op.degree_mul, degree_stampOp, B.correct_degree U h, sub_add_cancel]

private theorem read (ha : (R p).Valid A) (h : (R g.r).Valid H) (hu : u ∈ T.H H) :
    I.inner U H A u = (I.op U h hu).run (g.strip A) := by
  rw [op, Op.run_mul, degree_stampOp, I.run_stampOp U (B.scope.strip ha)]
  rfl

private theorem zero (ha : (R p).Valid A) (hu : u ∈ T.H 0) :
    I.inner U 0 A u = I.stamp U 0 (g.strip A) u := by
  rw [I.read U ha (valid_zero ..) hu, op, correct_zero, one_mul, I.run_stampOp U (B.scope.strip ha)]

omit [C.Linear KB] [T.BasicLaws] in
theorem _root_.OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Batch.correct_on (B : Batch g p W) (U : Ultrafilter ℕ) [FreeUl U]
     (ha : (R p).Valid A) (h : (R g.r).Valid H) :
    (B.correct U H).run (g.strip A + g.left H) :ₒ
      B.obj U (g.strip A + g.left H) ⟶ B.obj U (g.strip (A + H)) := by
  have := (B.correct U H).on ((B.scope.strip ha).add (g.good_left p h))
  rw [B.correct_degree U h, add_assoc, add_comm (g.left H), sub_add_cancel,
    ← g.strip_add A H] at this
  exact this

private theorem laws : (narrow U g.l B.D).MarkLaws (R p) (R g.r).Valid (I.inner U) where
  on ha h hu :=
    (B.correct_on U ha h).comp (I.stamp_on U (B.scope.strip ha) h hu)
  one ha := by
    rw [I.zero U ha T.one_mem]
    refine (UP.arr_congr (.of_forall fun i => ?_)).trans (UP.arr_id (B.fits U (B.scope.strip ha)))
    rw [raw, HMat.zero_pull, map_one]
    exact (I.acts i).laws.one (g.strip_valid ha i)
  add {A H u v} ha h hu hv := by
    have hx := B.scope.strip ha
    have x := I.stamp_on U hx h hu
    have y := I.stamp_on U hx h hv
    have z := B.correct_on U ha h
    unfold inner
    rwₒ [← comp_add]
    congr 1
    refine (UP.arr_congr (.of_forall fun i => ?_)).trans
      (UP.arr_add (I.fits_raw U hx h hu) (I.fits_raw U hx h hv))
    rw [raw, map_add]
    exact (I.acts i).laws.add (hx.ok i) (g.p_valid h)
      (T.pull_mem g.allowed hu) (T.pull_mem g.allowed hv)

  mul {A H K u v} ha h k hu hv := by
    have hw : v * u ∈ T.H (H + K) := by rw [mul_comm]; exact T.mul_mem hu hv
    have e : I.op U (h.add k) hw = I.op U k hv * I.op U h hu := by
      have ca : B.correct U (H + K) = B.correct U K * B.correct U H := by
        rw [add_comm, correct_add]
      rw [op, op, op, ca, I.stamp_mul U h k hu hv hw]
      exact (B.commute_correct U (I.stamp_central U k hv) H).symm.mul_mul_mul_comm _ _
    rw [I.read U ha (h.add k) hw, I.read U ha h hu,
      I.read U (ha.add (h.mono B.scope.lower)) k hv, e, Op.run_mul, op_degree, g.strip_add]
  comm {A H u w} ha h hu hw := by
    have hz := hw.mono (Finset.subset_union_right (s₁ := g.l))
    have ad : Admitted g p (fun _ => w) := ⟨fun _ => hz, .fixed hz.wt⟩
    have co : Commute (I.op U h hu) (B.wall U ad) :=
      (B.central_correct U H ad).mul_left (I.stamp_central U h hu ad)
    have e := congrArg (fun a => a.run (g.strip A)) co.eq
    rw [Op.run_mul, Op.run_mul, op_degree, degree_wall, ← g.strip_add A H,
      show stepWidth (fun _ => w) = fixed w.wt from rfl, ← g.strip_add A w.wt,
      B.run_wall U ad (B.scope.strip ha),
      B.run_wall U ad (B.scope.strip (ha.add (h.mono B.scope.lower)))] at e
    rw [I.read U ha h hu, I.read U (ha.step hw) h hu]
    exact e

variable [C.Ab]

theorem acts_inner : Acts p g.r (narrow U g.l B.D) (I.inner U) where
  laws := I.laws U
  linear := by
    intro A ha a
    rw [I.zero U ha (T.scalar_mem a)]
    refine (UP.arr_congr (.of_forall fun i => ?_)).trans
      (UP.arr_sca (B.fits U (B.scope.strip ha)) a)
    rw [raw, HMat.zero_pull, AlgHom.commutes]
    exact (I.acts i).linear (g.strip_valid ha i) a
  cover := by
    intro A H u v ha h step pen nz
    have hx := B.scope.strip ha
    let a := B.correct U H
    have nz' : (B.obj U (g.strip A + a.degree)).full ≠ ⊥ := by
      rw [← (a.on hx).tgt, Ne, ← Ob.rk_eq_zero, ← (B.correct_iso U H hx).rk_eq,
        Ob.rk_eq_zero, (a.on hx).src]
      exact nz
    have e : g.strip (A + H) = g.strip A + a.degree + g.left H := by
      rw [g.strip_add, add_assoc, B.correct_degree U h, sub_add_cancel]
    have c := I.stamp_cover U (hx.add a.ok) h e step pen nz'
    have hs := ha.add (h.mono B.scope.lower)
    have t := B.correct_on U hs h
    have y := (B.scope.strip hs).add (g.good_left p h)
    unfold inner
    rw [im_comp, im_comp, ← map_sup, c, map_full t.src, (B.correct_iso U H y).epi.im, t.tgt]
    rfl

/-- The transferred marker. -/
def transfer : MarkMap T (Limit U C) := transport (B.proj U) (I.inner U)

private theorem pair :
    Acts p g.r (narrow U g.l W) (I.transfer U) ∧
    (I.transfer U).Intertwine (R p) (R g.r).Valid (I.inner U) (B.proj U) :=
  acts_transport (B.iso U) (B.typed U) (B.frozen_typed U) (I.acts_inner U) B.scope.lower

theorem acts_transfer : Acts p g.r (narrow U g.l W) (I.transfer U) := (I.pair U).1

theorem transfer_comm (ha : (R p).Valid A) (h : (R g.r).Valid H) (hu : u ∈ T.H H) :
    B.proj U (A + H) ⊚ I.transfer U H A u =
      (B.correct U H).run (g.strip A + g.left H) ⊚ (I.stamp U H (g.strip A) u ⊚ B.proj U A) :=
  ((I.pair U).2 ha h hu).trans (comp_assoc ..)

end Batch.Ink
end OAI.NumberTheory.BSD.RADCOM.C06.Diagonal
