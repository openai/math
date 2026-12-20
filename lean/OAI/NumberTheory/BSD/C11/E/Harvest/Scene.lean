module
public import OAI.NumberTheory.BSD.C11.E.Harvest.Permit
public import OAI.NumberTheory.BSD.C11.A.Slate.Data
public import OAI.NumberTheory.BSD.C11.E.Grid.Integral
public import OAI.NumberTheory.BSD.C11.D.Display.Degree

/-!
# Ready stages

Internal cut between frame and adaptive walk: bundled stage data and
a warm start (plane + voucher) with budgets and asymptotic calibrations.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Filter Topology
open scoped Matrix

namespace OAI.NumberTheory.BSD.C11.E

open Walk D

variable {C : Stage} [C.Tensor] [C.Full] {T S ι : Type}

/-- Extract the slate data visible on intervals of an individual word. -/
def chart {X : C.Obj} (s : Slate X ι) (w : Word X ι) : HChart w.axis w.obj.Cut :=
  ⟨(s.col w).base, s.e w, s.bLaw w⟩

/-- A stage with auxiliary grid and lines. -/
structure Scene (C : Stage) [C.Tensor] [C.Full] where
  X : C.Obj
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  slate : Slate X ι
  T : Type
  S : Type
  [finT : Fintype T]
  [finS : Fintype S]
  [decT : DecidableEq T]
  [decS : DecidableEq S]
  [neT : Nonempty T]
  grid : PowGrid X ι T S
  lines : Lines T S

attribute [instance] Scene.fin Scene.dec Scene.finT Scene.finS Scene.decT Scene.decS Scene.neT

abbrev DPlane (T : Type) := Matrix T (Fin 2) ℤ

section Null

variable [Fintype T]

def Null (L : Lines T S) (Y : DPlane T) : Prop :=
  ∀ s w, L.q s (Y *ᵥ w) = 0

variable {L : Lines T S} {Y : DPlane T}

lemma Null.mul (h : Null L Y) (A : Matrix (Fin 2) (Fin 2) ℤ) : Null L (Y * A) := by
  intro s w; rw [← Matrix.mulVec_mulVec]; exact h ..

private lemma symmZero {M : Matrix (Fin 2) (Fin 2) ℤ} (h : M.IsSymm)
    (k : ∀ w, w ⬝ᵥ M *ᵥ w = 0) : M = 0 := by
  ext i j
  have a := k (unitZ i + unitZ j)
  have b := k (unitZ i - unitZ j)
  simp [unitZ, Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct] at a b
  rw [h.apply i j] at a b
  simp
  omega

lemma Null.zero (h : Null L Y) (hL : L.Good) (s : S) : Yᵀ * L.slope s * Y = 0 := by
  refine symmZero ?_ ?_
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, (hL s).symm.eq,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  · intro w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    exact h ..

omit [C.Tensor] in
lemma Null.silent [AtlasGap] [Fintype S] {X : C.Obj} (h : Null L Y)
    (hL : L.Good) (g : Display X T S) (w) :
    Voucher.Silent (g.degree L (Y *ᵥ w)) g.blocks where
  split := g.degree_splitsBlocks hL _
  vanishes i := by rw [g.blocks_block, g.degree_d_singleton hL, h]; simp
  nonpos x hx := by
    simpa using g.degree_d_le hL (hi := 0) (fun i => by rw [h]; simp) hx

end Null

namespace Scene

def h (s : Scene C) : HChart s.ι s.X.Cut := chart s.slate (.one ..)

def d (s : Scene C) (Y : DPlane s.T) (w : VecZ) : Degree s.X.Cut :=
  s.grid.one.degree s.lines (Y *ᵥ w)

end Scene

structure Sowing (s : Scene C) where
  m : HPlane s.ι
  Y : DPlane s.T
  B : ℕ
  day : Voucher s.X.Cut

namespace Sowing

variable {s : Scene C}

structure Ready (f : Sowing s) : Prop where
  pos : 0 < f.B
  null : Null s.lines f.Y
  split (x) : (s.h.D.probe x).SplitsBlocks s.grid.one.blocks
  h : f.day.H s.h f.m
  d : f.day.D f.B (s.d f.Y)

def night (f : Sowing s) : Voucher s.X.Cut :=
  f.day.night s.h f.m s.grid.one.blocks

def rise (f : Sowing s) (β : ℝ) : Furrow s.X.Cut :=
  f.day.furrow β s.h f.m

def fall (f : Sowing s) (β : ℝ) : Furrow s.X.Cut :=
  f.night.furrow β s.h f.m

def seed (f : Sowing s) (β : ℝ) (R : ℕ → Pack → Prop) : Seed :=
  ⟨(f.rise β).pack, (f.fall β).pack, R⟩

lemma fall_zero (f : Sowing s) (β) : (f.fall β).pack.ae (fun z => z.2 = 0) := by
  intro z hz
  obtain ⟨i, _, rfl⟩ := hz
  rfl

lemma fall_free (f : Sowing s) (β w) : (f.fall β).pack.d w = 0 :=
  f.day.night_cost _ _ _ _

structure At (f : Sowing s) (t : Furrow s.X.Cut) : Prop where
  h : SoundH t s.h f.m
  d : SoundD t f.B (s.d f.Y)

lemma Ready.rise {f : Sowing s} {β} (g : f.Ready) (a : s.h.Accountable β) (hb : 0 < β) :
    f.At (f.rise β) :=
  ⟨g.h.sound a hb, g.d.sound⟩

variable [AtlasGap]

lemma Ready.fall {f : Sowing s} {β} (g : f.Ready) (a : s.h.Accountable β) (hb : 0 < β)
    (hL : s.lines.Good) :
    f.At (f.fall β) :=
  ⟨(g.h.night g.split).sound a hb,
   (Voucher.d_night (fun w => g.null.silent hL s.grid.one w)).sound⟩

lemma At.centered {f : Sowing s} {t} (h : f.At t) (g : f.Ready)
    (a : s.h.Basic) (hL : s.lines.Good) : t.pack.Centered :=
  Pack.centered_of_av (h.h.centered a) fun w =>
    h.d.centered g.pos w (s.grid.one.degree_closed hL _)
      (g.null.silent hL s.grid.one w).top

end Sowing

section Warm

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
  {s : ∀ n, Scene (C n)}

structure Warm (β α : ℝ) (f : ∀ n, Sowing (s n)) : Prop where
  ready (n) : (f n).Ready
  alpha_pos : 0 < α
  pulse : Pulse β (fun n => (f n).day.capital) (fun n => ((f n).rise β).pack)
  cost (w) : Tendsto (fun n => (f n).day.cost w) atTop (𝓝 0)
  cov (x y) : Tendsto
    (fun n => ((f n).rise β).pack.cov x y - ((f n).fall β).pack.cov x y) atTop (𝓝 0)
  mix (x w : Vec) :
    Tendsto (fun n => (f n).day.av (fun z => z.1.quad x * z.2.quad w))
      atTop (𝓝 (α * (x ⬝ᵥ w)^2))
  gram (x w : Vec) :
    Tendsto (fun n => (f n).day.av (fun z => z.2.quad x * z.2.quad w))
      atTop (𝓝 (α * ((x ⬝ᵥ w)^2 + (x ⬝ᵥ x)*(w ⬝ᵥ w)/2)))

theorem Warm.spark [AtlasGap] {β α} {f : ∀ n, Sowing (s n)} (h : Warm β α f)
    (hb : 0 < β) (a : ∀ n, (s n).h.Accountable β) (hL : ∀ n, (s n).lines.Good)
    {R : ℕ → ℕ → Pack → Prop}
    (valid : ∀ n, ((f n).seed β (R n)).Valid) :
    Spark β α (fun n => (f n).seed β (R n)) where
  valid := valid
  alpha_pos := h.alpha_pos
  mix := h.mix
  gram := h.gram
  day := h.pulse.clean hb (fun n => (f n).day.backed β (s n).h (f n).m)
    (fun n => ((h.ready n).rise (a n) hb).centered (h.ready n) (a n).toBasic (hL n)) h.cost
  night := by
    have night : Pulse β (fun n => (f n).day.capital) (fun n => ((f n).fall β).pack) :=
      h.pulse.transfer (fun _ => rfl) h.cov
    exact night.clean hb (fun n => (f n).night.backed β (s n).h (f n).m)
      (fun n => ((h.ready n).fall (a n) hb (hL n)).centered (h.ready n) (a n).toBasic (hL n))
      (fun w => by simp [Sowing.fall_free])

end Warm
end OAI.NumberTheory.BSD.C11.E

namespace OAI.NumberTheory.BSD.C11.E

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {s : Furrow L} {m : HPlane ι}
  {A A' : HChart ι L} {B : HChart κ M}
  {V V' : HChart (ι ⊕ κ) P} {R : Rect L M P}

structure HChart.Match (A A' : HChart ι L) : Prop where
  degree : A'.D = A.D
  toll (x y) : A'.toll x y = A.toll x y
  law (x) {u v} (e : u ≤ v) (hu : A.D.reg u) (hv : A.D.reg v) :
    A'.bLaw x u v = A.bLaw x u v

lemma HChart.Pair.transfer (h : A.Pair R B V) (t : V.Match V') : A.Pair R B V' where
  grid x y := by rw [t.degree]; exact h.grid ..
  toll_add _ _ _ _ := by rw [t.toll, h.toll_add]
  diamond x u v := by
    rw [t.degree]
    intro e
    rw [t.law x inf_le_left e.inf e.left, t.law x le_sup_right e.right e.sup]
    exact h.diamond x u v e
  cell x y _ _ _ _ hab hcd ha hb hc hd := by
    have g := h.grid x y
    exact (t.law _ (R.corner_le_box hab hcd) (g.reg_corner ha hb hc hd)
        (g.reg_box hb hd)).trans (h.cell x y hab hcd ha hb hc hd)

lemma SoundH.transfer (h : SoundH s A m) (t : A.Match A') : SoundH s A' m := by
  have e x : A'.cellLaw s.toGrading x = A.cellLaw s.toGrading x :=
    funext fun i => t.law x (s.le i) (h.lo i) (h.hi i)
  constructor
  · intro i; rw [t.degree]; exact h.lo i
  · intro i; rw [t.degree]; exact h.hi i
  · intro x y; rw [t.toll, h.e]
  · intro x i; rw [e]; exact h.sq ..
  · intro x; rw [e]; exact h.pays x
  · intro c k; rw [e]; exact h.var_le c k

end OAI.NumberTheory.BSD.C11.E
