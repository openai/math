module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Width
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Position
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Adapt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sec.Taylor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below

/-!
# Auxiliary finite-place data
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open Ops Real

variable {F : Level}

namespace Spot

variable (S : Spot F) {p q : Pole} {x y z : ℝ}

def cell := Cell.place F S.place

def mass := F.mass S.place

lemma mass_pos : 0 < S.mass := F.mass_pos _

@[simp] lemma mass_cell : S.cell.mass = S.mass := rfl

def Touch (p : Pole) (x : ℝ) : Prop :=
  ∀ l ∈ S.cell.set, p l = -x

lemma touch_iff :
    S.Touch p x ↔ ∀ w : AbsPlace, w.res F = S.place → p (.inl w) = -x := by
  simp [Touch,cell,Sum.forall]

lemma touch_H (c : ℝ) : S.Touch (c • Pole.H) 0 :=
  S.touch_iff.mpr fun w hw ↦ by simp [Pole.H_inl,AbsPlace.not_isArch_of_res hw]

lemma touch_growth {b : Qbar} (hb : b ∈ F.toIntermediateField) :
    S.Touch (Pole.growth b) (S.depth b) := by
  refine S.touch_iff.mpr fun w hw ↦ ?_
  have e : w.abs b = S.abs b := by
    let a : F := ⟨b,hb⟩
    change w.abs a = S.w.abs a
    rw [AbsPlace.abs_coe,AbsPlace.abs_coe,hw,S.res]
  simp [Pole.growth_inl,e,depth]

variable {S}

lemma Touch.add (hp : S.Touch p x) (hq : S.Touch q y) : S.Touch (p+q) (x+y) := by
  intro l hl; rw [Pole.add_apply,hp l hl,hq l hl]; abel

lemma Touch.neg (hp : S.Touch p x) : S.Touch (-p) (-x) :=
  fun l hl ↦ by simp [hp l hl]

lemma Touch.smul (hp : S.Touch p x) (c : ℝ) : S.Touch (c • p) (c*x) :=
  fun l hl ↦ by simp [hp l hl]

lemma Touch.sup (hp : S.Touch p x) (hq : S.Touch q x) : S.Touch (p ⊔ q) x :=
  fun l hl ↦ by simp [hp l hl,hq l hl]

lemma Touch.add_H (hp : S.Touch p x) (c : ℝ) : S.Touch (p+c • Pole.H) x := by
  simpa using hp.add (S.touch_H c)

lemma Touch.cut (hp : S.Touch p x) (y : ℝ) :
    S.Touch (p - (y-x) • S.cell.pole) y := by
  intro l hl; simp [hp l hl,hl]; abel

lemma Touch.inf_le_cut (hp : S.Touch p x) (hq : S.Touch q y) :
    p ⊓ q ≤ p - (y-x) • S.cell.pole := by
  rw [Pole.le_iff]
  intro l
  by_cases hl : l ∈ S.cell.set
  · rw [Pole.inf_apply,hq l hl,hp.cut y l hl]
    exact min_le_right _ _
  · simp [hl]

lemma Touch.narrow (hp : S.Touch p x) (hy : y ≤ p.width) :
    ∃ q ≤ p, S.Touch q x ∧ q.width = y := by
  refine ⟨_,?_,hp.add_H (y-p.width),?_⟩
  · exact add_le_of_nonpos_right
      (smul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) Pole.H_nonneg)
  · simp

variable (S)

lemma exists_touch (x y) : ∃ p, S.Touch p x ∧ p.width = y := by
  have h := (S.touch_H 0).cut x
  generalize (0:ℝ) • Pole.H - (x-0) • S.cell.pole = p at h
  exact ⟨_,h.add_H (y-p.width),by simp⟩

end Spot

/-! ## Site -/

structure Site (F : Level) {K : Type} (pens : K → Pencil) where
  S : Spot F
  pt (k : K) : (pens k).Point
  A (k : K) : Adapt S (pens k) (pt k)

section
variable {K : Type} {pens : K → Pencil} (L : Site F pens)

def Site.span (k : K) : ℚ := (L.A k).d * (pens k).deg

lemma Site.span_pos (k) : 0 < L.span k :=
  mul_pos (Nat.cast_pos.mpr (L.A k).pos) (Nat.cast_pos.mpr (pens k).deg_pos)

variable [Finite K]

def Site.u (k : K) := Sec.incl pens k (L.A k).u

def Site.e (k : K) := Sec.incl pens k (L.A k).e

variable [DecidableEq K]

lemma Clean.valid {k : K} {s : (pens k).USec} {n} (hs : Clean F n s) :
    Valid (mark k (n * (pens k).deg)) (Sec.incl pens k s) := by
  simpa using Valid.of (Sec.pure_incl pens k hs.pure) (Sec.entire_incl pens k hs.entire)

lemma Site.valid_u (k) : Valid (mark k (L.span k)) (L.u k) :=
  (L.A k).u_spike.toClean.valid

lemma Site.valid_e (k) : Valid (mark k (L.span k)) (L.e k) :=
  (L.A k).e_spike.toClean.valid

end

namespace Site
variable {K : Type} {pens : K → Pencil} (L : Site F pens)

def Gears (n : K → ℕ) := ∀ k, (L.A k).d ∣ n k

/-- Admissible probe parameters: zero place cost of the ambient pole,
positive clipping height (in breadth units; actual depth scaled by weight)
within reach for full-rank evaluation. -/
structure Admits (p : Pole) (w : Weight) (c : ℝ) : Prop where
  touch : L.S.Touch p 0
  pos : 0 < c
  fits : w.val * c * L.S.mass ≤ p.width

lemma Admits.width_pos {p w c} (h : L.Admits p w c) : 0 < p.width :=
  (mul_pos (mul_pos w.property.1 h.pos) L.S.mass_pos).trans_le h.fits

variable [Fintype K]

/-- The local Taylor value is at least z. -/
def Value (β : Tilt K) (s : Sec pens) (z : ℝ) :=
  L.S.Bound β.dot (fun α ↦ Sec.tay L.pt α s) z

def Peak (β : Tilt K) (s : Sec pens) (z : ℝ) (i : K → ℕ) :=
  L.S.Peak β.dot (fun α ↦ Sec.tay L.pt α s) z i

variable {L} {β : Tilt K} {s t : Sec pens} {z y : ℝ} {i j : K → ℕ}

lemma Peak.value (h : L.Peak β s z i) : L.Value β s z :=
  h.bound

lemma Value.mono (h : L.Value β s z) (hy : y ≤ z) : L.Value β s y :=
  Spot.Bound.mono h hy

lemma Value.mul (h : L.Value β s z) (g : L.Value β t y) :
    L.Value β (s*t) (z+y) := by
  simp only [Value, Sec.tay_mul]
  exact h.conv g (fun _ _ ↦ Sec.mem_cuts) β.dot_add

lemma Peak.mul (h : L.Peak β s z i) (g : L.Peak β t y j) :
    L.Peak β (s*t) (z+y) (i+j) := by
  simp only [Peak, Sec.tay_mul]
  exact h.conv g (fun _ _ ↦ Sec.mem_cuts) β.dot_add

lemma peak_one : L.Peak β 1 0 0 where
  top := by simp [Sec.tay_one]
  strict j h := by
    have hz : Sec.tay L.pt j 1 = 0 := by
      obtain ⟨k,hk⟩ := Function.ne_iff.mp h
      change j k ≠ 0 at hk
      rw [Sec.one_def, Sec.tay_mon]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [PowerSeries.coeff_one,hk])
    simp [hz,exp_pos]

lemma Peak.pow (h : L.Peak β s z i) (n : ℕ) :
    L.Peak β (s^n) (n*z) (n • i) := by
  induction n with
  | zero => simpa using peak_one
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,succ_nsmul]
    exact ih.mul h

lemma Value.pow (h : L.Value β s z) (n : ℕ) :
    L.Value β (s^n) (n*z) := by
  induction n with
  | zero => simpa using peak_one.value
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

lemma Peak.smul (h : L.Peak β s z i) {x} (hx : L.S.abs x = exp (-y)) :
    L.Peak β (x • s) (y+z) i := by
  simp only [Peak, map_smul, smul_eq_mul]
  exact h.times hx

end Site

/-! ## Prolongations -/

variable {K : Type} [Fintype K] {pens : K → Pencil}

/-- Raising a site to all prolongations. -/
structure Tower (L : Site F pens) (F' : Level) where
  ι : Type
  [finite : Fintype ι]
  [ne : Nonempty ι]
  lift : ι → Site F' pens
  pt (i) : (lift i).pt = L.pt
  span (i) : (lift i).span = L.span
  u (i) : (lift i).u = L.u
  e (i) : (lift i).e = L.e
  cover (l) : l ∈ L.S.cell.set ↔ ∃ i, l ∈ (lift i).S.cell.set

attribute [instance] Tower.finite Tower.ne

namespace Tower

def refl (L : Site F pens) : Tower L F where
  ι := Unit
  lift _ := L
  pt _ := rfl
  span _ := rfl
  u _ := rfl
  e _ := rfl
  cover _ := (exists_const _).symm

variable {L : Site F pens} {F' : Level} (T : Tower L F') (i : T.ι)

lemma sub : (T.lift i).S.cell.set ⊆ L.S.cell.set := fun _ h ↦ (T.cover _).mpr ⟨i,h⟩

lemma mass : (T.lift i).S.mass ≤ L.S.mass := by
  have le : (T.lift i).S.cell.pole ≤ L.S.cell.pole := (Pole.le_iff ..).mpr fun l ↦ by
    by_cases h : l ∈ (T.lift i).S.cell.set
    · simp [h,T.sub i h]
    · simp [h]
      exact (Pole.le_iff ..).mp L.S.cell.pole_nonneg l
  simpa using Pole.width_le_width le

lemma touch {p z} (h : L.S.Touch p z) : (T.lift i).S.Touch p z :=
  fun _ hl ↦ h _ (T.sub i hl)

lemma admits {p w c} (h : L.Admits p w c) : (T.lift i).Admits p w c where
  touch := T.touch i h.touch
  pos := h.pos
  fits := (mul_le_mul_of_nonneg_left (T.mass i)
    (mul_pos w.property.1 h.pos).le).trans h.fits

end Tower

section

variable {F' : Level} {S : Spot F} {S' : Spot F'} {P : Pencil} {x : P.Point}
  (h : F ≤ F') (e : S'.w.res F = S.place)

include e in
private lemma eq_abs {a : Qbar} (ha : a ∈ F.toIntermediateField) :
    S'.abs a = S.abs a := by
  let x : F := ⟨a,ha⟩
  change S'.w.abs x = S.w.abs x
  rw [AbsPlace.abs_coe, AbsPlace.abs_coe,e,S.res]

include h in
private lemma Powered.lift {d u v b n j} {s : P.USec}
    (g : Powered F d u v b n s j) : Powered F' d u v b n s j := by
  obtain ⟨q,r,c,a,f,g,t,b,m,l⟩ := g
  exact ⟨q,r,c,a,f,g,t,b,⟨m.pure,m.entire,m.level.mono h⟩,l⟩

include h e in
private lemma Spike.lift (t : Tame S P x) {n s j} (g : Spike S x n s j) :
    Spike S' x n s j :=
  ⟨⟨g.pure,g.entire,g.level.mono h⟩,fun β b b' ↦
    ⟨(eq_abs e (g.here.expansion t _).1).trans (g.peak β b b').top,
      fun i ne ↦ (eq_abs e (g.here.expansion t _).1).trans_lt ((g.peak β b b').strict i ne)⟩⟩

private def SpikeBasis.lift (t : Tame S P x) {d u v b n}
    (g : SpikeBasis S x d u v b n) : SpikeBasis S' x d u v b n :=
  ⟨g.B,g.J,g.inj,fun i ↦ (g.spike i).lift h e t,fun i ↦ (g.powered i).lift h⟩

private def Adapt.lift (a : Adapt S P x) : Adapt S' P x :=
  ⟨a.level.mono h,
    fun m i ↦ ⟨h (a.tame m i).1, (eq_abs e (a.tame m i).1).trans_le (a.tame m i).2⟩,
    _,a.pos,_,_,a.u_spike.lift h e a.tame,a.e_spike.lift h e a.tame,_,
    fun g ↦ (a.basis g).lift h e a.tame⟩

include h in
theorem tower_exists (L : Site F pens) : Nonempty (Tower L F') := by
  let ι := {w : Place F' // Level.below h w = L.S.place}
  have lift (i : ι) : ∃ S' : Spot F', S'.place = i.val ∧ S'.w.res F = L.S.place := by
    obtain ⟨w,hw⟩ := AbsPlace.surjective_res F' i.val
    change w.res F' = _ at hw
    have eq : w.res F = L.S.place := by rw [← w.below_res h,hw,i.property]
    have ne := AbsPlace.not_isArch_of_res eq
    obtain ⟨v,hv⟩ := AbsPlace.finite_of_not_isArch ne F'
    exact ⟨⟨v,w,hv,AbsPlace.nonarch ne,AbsPlace.abs_le_one ne⟩,hv.symm.trans hw,eq⟩
  choose lift hl he using lift
  let : Algebra F F' := (Level.incl h).toAlgebra
  have : Finite ι := inferInstanceAs (Finite {w : Place F' // w.below F = L.S.place})
  have : Nonempty ι := ⟨⟨L.S.w.res F', (L.S.w.below_res h).trans L.S.res⟩⟩
  let := Fintype.ofFinite ι
  refine ⟨⟨ι,fun i ↦ ⟨lift i,L.pt,fun k ↦ (L.A k).lift h (he i)⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩⟩
  rintro (w|l)
  · simp [Spot.cell,hl,ι,AbsPlace.below_res]
  · simp [Spot.cell]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid
