module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MarkerJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Trained
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.LineFit

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FitGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Charge

/-!
# Hermite splits on a literal model

On the polynomial pencil: interpolate by a finite matrix. Transfer estimates
allow small losses at finitely many places. We work with a second pencil as
spectator: this will imply preservation of its jets.

`Stroke` records one interpolation; `Arc` the data as orders vary.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets

open BSD.P2 BSD.SharedCat _root_.CategoryTheory CategoryTheory Marker Ori
open Filter Count CountCat
open Real (exp log)

variable {α β : Type}

/-- A table of jet conditions on the polynomial pencil. -/
structure Table (α : Type) where
  point : α → Pencil.line.Point
  depth : α → ℝ

namespace Table

variable (Q : Table α)

def scale (r : ℝ) : Table α := { Q with depth := fun i => Q.depth i * r }

@[simp] theorem scale_one : Q.scale 1 = Q := by simp [scale]

def index (u : Ori) (i : α) : JetIndex := ⟨u.marker.slot, Q.point i⟩

def job [Finite α] (u : Ori) : Job := .family (Q.index u) Q.depth

/-- Finite-index exact vanishing. -/
def Van (n : ℕ) {m : ℕ} (z : Vec m) : Prop :=
  ∀ i, (Pencil.line.taylor (Q.point i) m (Canvas.rows (Q.depth i) n)).mulVec z = 0

end Table

open Pole (H)

/-- Matrix bound factor: allowable shift plus rounding (`B`) and
Archimedean summation loss. -/
def charge (n m : ℕ) (q B : Pole) (v : AbsPlace) : ℝ :=
  exp ((n.factorial : ℝ) * q (.inl v) + B (.inl v) +
    log (m+1 : ℝ) * H (.inl v))

structure StrokeAt (u : Ori) (c : Qbar) (d : ℝ) (I : Table α) (O : Table β)
    (q B : Pole) (F : Level) (n : ℕ) {m : ℕ} (A : Mat m) : Prop where
  mem (j i) : A j i ∈ F.toIntermediateField
  miss (z) : u.Van c (Canvas.rows d n) (z - A.mulVec z)
  hit (z) : O.Van n (A.mulVec z)
  bound (z) (hz : I.Van n z) (v : AbsPlace) (r : ℝ) (hr : 0 ≤ r)
      (h : ∀ i, v.abs (z i) ≤ r) (j) :
    v.abs (A.mulVec z j) ≤ r * charge n m q B v

def Stroke (u : Ori) (c : Qbar) (d : ℝ) (I : Table α) (O : Table β)
    (q : Pole) (F : Level) : Prop :=
  ∃ B, ∀ n m : ℕ, (m : ℝ) = n.factorial * u.aperture →
    ∃ A : Mat m, StrokeAt u c d I O q B F n A

/-- Matrix interpolation along an arc through the given problem
(parameter 1). -/
structure Arc (u : Ori) (c : Qbar) (d : ℝ) (I : Table α) (O : Table β)
    (q D : Pole) : Prop where
  nonneg : 0 ≤ d
  depth : d ≤ u.aperture
  out (i) : 0 ≤ O.depth i
  full (h : d = u.aperture) : D = 0 ∧ ∀ i, O.depth i = 0
  start : 0 ≤ q
  slope : 0 ≤ D
  start_pin : q.IsPin
  slope_pin : D.IsPin
  interpolates : ∀ᶠ F in atTop, ∀ r : ℝ, 0 ≤ r → 0 ≤ u.aperture - (u.aperture-d)*r →
    Stroke u c (u.aperture - (u.aperture-d)*r) I (O.scale r) (q - r • D) F

namespace Arc

/-- Spectator data. -/
structure Fresh (u : Ori) where
  jet : JetIndex
  fit : jet.1.P.Fit
  ne : u.marker.slot ≠ jet.1

instance (u : Ori) : Nonempty (Fresh u) :=
  let a : Marker := { u.marker with tag := u.marker.tag + 1 }
  ⟨⟨⟨a.slot, u.point 0⟩, Pencil.line_fit, fun h => by
    have : u.marker.tag = u.marker.tag+1 := congrArg PencilSlot.tag h
    omega⟩⟩

namespace Fresh
variable {u : Ori} (f : Fresh u)

abbrev program : Program Bool where
  s
    | false => u.marker.slot
    | true => f.jet.1
  inj := by
    rintro (_|_) (_|_) e
    · rfl
    · exact (f.ne e).elim
    · exact (f.ne e.symm).elim
    · rfl
  fit
    | false => Pencil.line_fit
    | true => f.fit

abbrev shape := Canvas.degrees f.program.P f.program.a
abbrev m (n) := f.shape n false
abbrev Mon (n) := Canvas.Box f.program.P f.program.a n
abbrev Coeff (n) := f.Mon n → Qbar
abbrev Vanish (n) := Canvas.Vanish f.program.P (f.shape n)
variable {f} {n : ℕ}

def slice (z : f.Coeff n) (j : f.Mon n) : Vec (f.m n) :=
  fun i => z (Function.update j false i)

def mul (A : Mat (f.m n)) (z : f.Coeff n) : f.Coeff n :=
  fun j => A.mulVec (slice z j) (j false)

theorem slice_mul (A : Mat (f.m n)) (z j) :
    slice (mul A z) j = A.mulVec (slice z j) := by
  funext i
  simp [slice, mul]
  rw [show slice z (Function.update j false i) = slice z j by funext; simp [slice]]

theorem mul_sub (A : Mat (f.m n)) (z y) :
    mul A (z-y) = mul A z - mul A y :=
  funext fun j => congrFun (A.mulVec_sub (slice z j) (slice y j)) _

theorem fresh_mul (A : Mat (f.m n)) {z b r}
    (h : f.Vanish n true b r z) :
    f.Vanish n true b r (mul A z) := by
  rw [Vanish, Canvas.vanish_iff] at h ⊢
  intro j
  have e : (fun i => mul A z (Function.update j true i)) =
      ∑ k, A (j false) k • (fun i => z (Function.update (Function.update j false k) true i)) := by
    funext i
    simp [mul, slice, Matrix.mulVec, dotProduct,
      Function.update_comm (show true ≠ false by decide)]
  rw [e, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, h, smul_zero, Finset.sum_const_zero]

open Topology
variable (f)

theorem eventually_m :
    ∀ᶠ n in atTop, (f.m n : ℝ) = n.factorial * u.aperture := by
  filter_upwards [Canvas.eventually_degrees f.program.P (fun i => (f.program.pos i).le)] with n h
  have e : f.program.P false = Pencil.line := rfl
  have := h false
  rw [e, Pencil.line_deg, Nat.cast_one, div_one] at this
  exact this

theorem log_loss :
    Tendsto (fun n => log ((f.m n : ℝ)+1) / n.factorial) atTop (𝓝 0) := by
  have hf := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (tendsto_atTop_mono Nat.self_le_factorial tendsto_id)
  have hm : Tendsto (fun n => (f.m n : ℝ)+1) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ (hf.atTop_mul_const u.aperture_pos)).congr' (by
      filter_upwards [f.eventually_m] with n hn
      rw [hn]; rfl)
  have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm).mul
    (tendsto_const_nhds (x := u.aperture) |>.add (tendsto_const_nhds (x := 1) |>.div_atTop hf))
  rw [zero_mul] at this
  refine this.congr' ?_
  filter_upwards [f.eventually_m] with n hn
  simp only [Function.comp_apply, id_eq]
  have : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  field_simp
  rw [hn]
  ac_rfl

abbrev scale (w : Factorial) (F : Level) := (f.program.canvas w F).scale Bool

variable {f} {w : Factorial} {F : Level} {p q B : Pole}
  {I : Table α} {O : Table β} {c : Qbar} {d : ℝ}

theorem BB_mul {X : Index} {x : Lists X f.Mon}
    {A : ∀ n, Mat (f.m n)}
    (hA : ∀ᶠ n in w.f, StrokeAt u c d I O q B F n (A n))
    (hx : BB (f.scale w F) F p x)
    (hv : ∀ᶠ n in w.f, ∀ i j, I.Van n (slice (x n i) j)) :
    BB (f.scale w F) F (p+q) (fun n i => mul (A n) (x n i)) where
  mem := by
    filter_upwards [hx.mem, hA] with n h ha
    rintro ⟨i,j⟩
    simp only [mul, Matrix.mulVec, dotProduct, slice]
    exact sum_mem fun k _ => mul_mem (ha.mem ..) (h (i, _))
  point v ε hε := by
    have hf := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp
      (tendsto_atTop_mono Nat.self_le_factorial tendsto_id)
    have h := (tendsto_const_nhds (x := B (.inl v)) |>.div_atTop hf).add
      (f.log_loss.mul_const (H (.inl v)))
    rw [zero_mul, zero_add] at h
    filter_upwards [hx.point v (ε/2) (half_pos hε), hA, hv,
      (h.mono_left w.toFilter_le).eventually (gt_mem_nhds (half_pos hε))] with n hn ha hz h
    rintro ⟨i,j⟩
    refine le_trans (ha.bound _ (hz i j) v _ (Scale.rad_pos ..).le (fun k => hn (i,_)) _) ?_
    rw [charge, Scale.rad, Scale.rad, ← Real.exp_add, Real.exp_le_exp, Pole.add_apply]
    have : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    simp only [Function.comp_apply] at h
    field_simp at h
    rw [show (f.scale w F).k n = n.factorial from rfl]
    linarith
  outside := by
    classical
    obtain ⟨s,hs⟩ := hx.outside
    refine ⟨s ∪ q.finite_baseSupport.toFinset ∪ B.finite_baseSupport.toFinset ∪
      H.finite_baseSupport.toFinset, ?_⟩
    filter_upwards [hs, hA, hv] with n hn ha hz
    rintro ⟨i,j⟩ v h
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, not_or] at h
    obtain ⟨⟨⟨hs',hq⟩,hb⟩,hh⟩ := h
    have off {p : Pole} (h : v.base ∉ p.baseSupport) : p (.inl v) = 0 :=
      not_ne_iff.mp (h ∘ Pole.mem_baseSupport)
    refine le_trans (ha.bound _ (hz i j) v _ zero_le_one (fun k => hn (i,_) v hs') _) ?_
    simp [charge, off hq, off hb, off hh]

lemma arith (f : Fresh u) (i) : (f.program.P i).IsArith :=
  ((Pencil.fit_iff _).mp (f.program.fit i)).radical.isArith

variable (f w F)

abbrev flag (p : Pole) := f.program.jet w F p false
abbrev extra (p : Pole) := f.program.jet w F p true f.jet.2
abbrev fee (p l : Pole) := roomCut (f.program.coords w F) F p (p-l)
abbrev read (p : Pole) := roomRead (f.program.coords w F) F p

variable {f w F}
variable {X : Index} {x : Lists X f.Mon}

theorem in_flag {b} (hp : p.Valid F) (hb : Pencil.line.GoodPoint b F)
    (hx : BB (f.scale w F) F p x) (s : ℝ) :
    In (f.read w F p X x) (f.flag w F p b s) ↔
      ∀ᶠ r in pairs (f.scale w F) X, ∀ j,
        (Pencil.line.taylor b (f.m r.n) (Canvas.rows s r.n)).mulVec (slice (delta x r) j) = 0 := by
  have := f.arith
  refine (Canvas.in_jetScore hp hb hx s).trans ?_
  exact eventually_congr (Eventually.of_forall fun _ => Canvas.vanish_iff ..)

theorem in_extra (hp : p.Valid F) (hb : f.jet.1.P.GoodPoint f.jet.2 F)
    (hx : BB (f.scale w F) F p x) (s : ℝ) :
    In (f.read w F p X x) (f.extra w F p s) ↔
      ∀ᶠ r in pairs (f.scale w F) X,
        f.Vanish r.n true f.jet.2 (Canvas.rows s r.n) (delta x r) := by
  have := f.arith
  exact Canvas.in_jetScore hp hb hx s

def table (f : Fresh u) (w F p) (I : Table α) :=
  ⨅ i, f.flag w F p (I.point i) (I.depth i)

theorem in_table [Finite α] (hp : p.Valid F) (hI : ∀ i, Pencil.line.GoodPoint (I.point i) F)
    (hx : BB (f.scale w F) F p x) :
    In (f.read w F p X x) (f.table w F p I) ↔
      ∀ᶠ r in pairs (f.scale w F) X, ∀ j, I.Van r.n (slice (delta x r) j) := by
  simp_rw [table, in_iInf, in_flag hp (hI _) hx]
  rw [← eventually_all]
  exact eventually_congr (Eventually.of_forall fun _ => forall_comm)

theorem centered [Finite α] (hp : p.Valid F) (hI : ∀ i, Pencil.line.GoodPoint (I.point i) F)
    (hq : q.Valid F) (hq0 : 0 ≤ q)
    (z : (f.program.obj w F p).Test X)
    (hz : In z (f.fee w F p q ⊓ f.table w F p I)) :
    ∃ x, BB (f.scale w F) F (p-q) x ∧ f.read w F p X x = z ∧
      ∀ᶠ n in w.f, ∀ i j, I.Van n (slice (x n i) j) := by
  obtain ⟨x,hx,rfl⟩ := roomRead_surj hp z
  rw [in_inf, in_roomCut hp (hp.sub hq) (sub_le_self p hq0) hx] at hz
  obtain ⟨⟨y,e,hy⟩,hz⟩ := hz
  have hy' := hy.mono (sub_le_self _ hq0)
  rw [(roomRead_eq hp hx hy').mpr e] at hz ⊢
  obtain ⟨g,hg,hg'⟩ := pairs_center ((in_table hp hI hy').mp hz)
  have hu : BB (f.scale w F) F (p-q) (center g y) := hy.sub (hy.reindex g)
  exact ⟨_, hu, ((roomRead_eq hp hy' (hu.mono (sub_le_self _ hq0))).mpr
    (cost_sub_center hg y)).symm, hg'⟩

theorem split [Finite α] [Finite β] {D : Pole}
    (hp : p.Valid F) (hq : q.Valid F) (hq0 : 0 ≤ q) (hD : D.Valid F) (hD0 : 0 ≤ D)
    (hI : ∀ i, Pencil.line.GoodPoint (I.point i) F)
    (hO : ∀ i, Pencil.line.GoodPoint (O.point i) F)
    (hc : Pencil.line.GoodPoint (u.point c) F)
    (hb : f.jet.1.P.GoodPoint f.jet.2 F)
    (S : Stroke u c d I O (q-D) F) (s : ℝ) :
    (f.fee w F p q ⊓ f.table w F p I) ⊓ f.extra w F p s ≤
      f.flag w F p (u.point c) d ⊔
      (f.fee w F p D ⊓ f.table w F p O ⊓ f.extra w F p s) := by
  obtain ⟨B,h⟩ := S
  choose! A' hA' using h
  let A n := A' n (f.m n)
  have hA : ∀ᶠ n in w.f, StrokeAt u c d I O (q-D) B F n (A n) :=
    (f.eventually_m.filter_mono w.toFilter_le).mono (fun n => hA' n _)
  apply le_of_in
  intro X z hz
  rw [in_inf] at hz
  obtain ⟨x,hx,rfl,hv⟩ := centered hp hI hq hq0 z hz.1
  let y : Lists X f.Mon := fun n i => mul (A n) (x n i)
  have hy : BB (f.scale w F) F (p-D) y := by
    rw [show p-D = p-q+(q-D) by abel]
    exact BB_mul hA hx hv
  have hx' := hx.mono (sub_le_self _ hq0)
  have hy' := hy.mono (sub_le_self _ hD0)
  have e (r : Pair X) : delta y r = mul (A _) (delta x r) := (mul_sub ..).symm
  have hAe := (pairs_tendsto (f.scale w F) X).eventually hA
  rw [in_sup]
  refine ⟨f.read w F p X (x-y), f.read w F p X y, ?_, ?_, ?_⟩
  · rw [in_flag hp hc (hx'.sub hy')]
    filter_upwards [hAe] with r hr j
    rw [delta_sub, e]
    have he : ∀ z z' : f.Coeff r.n, slice (z-z') j = slice z j - slice z' j := fun _ _ => rfl
    rw [he, slice_mul]
    exact hr.miss _
  · rw [in_inf, in_inf, in_roomCut hp (hp.sub hD) (sub_le_self p hD0) hy', in_table hp hO hy',
      in_extra hp hb hy']
    refine ⟨⟨⟨y, (roomRead_eq hp hy' hy').mp rfl, hy⟩, ?_⟩, ?_⟩
    · filter_upwards [hAe] with r hr j
      rw [e, slice_mul]
      exact hr.hit _
    · filter_upwards [(in_extra hp hb hx' s).mp hz.2] with r hr
      rw [e]
      exact fresh_mul _ hr
  · rw [read, roomRead_sub hp hx' hy', sub_add_cancel]

end Fresh
end Arc
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets
