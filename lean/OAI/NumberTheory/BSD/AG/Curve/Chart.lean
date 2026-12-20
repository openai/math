module
public import OAI.NumberTheory.BSD.AG.Curve.Model
public import OAI.NumberTheory.BSD.AG.Air.Basic
public import OAI.NumberTheory.BSD.AG.Space.Affine

/-!
# Two curve charts

Coordinates u,v on the left (Z unit) and right (X unit) charts.
Respectively u,v = X,Y and u,v = Z²/X, ZY/X². The equation on u,v
determines the space on each chart over good bases.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

namespace Model

variable {A B : Type} [CommRing A] [CommRing B] {R : LR}
variable {E : Geo} (m : Model E)

/-- Right chart polynomial after factoring off u. -/
def factor (E : Geo) (a : A) : A := 1 + E.a*a^2 + E.b*a^3

theorem map_factor (E : Geo) (f : A →+* B) (a : A) :
    f (factor E a) = factor E (f a) := by
  simp [factor]

theorem unit_factor (E : Geo) (a : A) [IsLocalRing A] :
    IsUnit a ∨ IsUnit (factor E a) := by
  have : IsUnit (a * (-(E.a*a+E.b*a^2)) + factor E a) := by
    convert isUnit_one (M := A) using 1
    unfold factor
    ring
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add this).imp_left isUnit_of_mul_isUnit_left

/-- Identification of right chart coordinates from a weighted triple. -/
structure Right (z x y a b : A) : Prop where
  unit : IsUnit x
  ux : a*x = z^2
  vx : b*x^2 = z*y

namespace Right

variable {z x y a b z' x' y' : A}

theorem map (h : Right z x y a b) (f : A →+* B) :
    Right (f z) (f x) (f y) (f a) (f b) :=
  ⟨h.unit.map _, by rw [← map_mul, h.ux, map_pow], by simpa using congrArg f h.vx⟩

theorem rescale (h : Right z x y a b) (g : Rescale z x y z' x' y') :
    Right z' x' y' a b := by
  obtain ⟨u, hu, rfl, rfl, rfl⟩ := g.symm
  exact ⟨(hu.pow _).mul h.unit,
    by rw [mul_left_comm, h.ux, mul_pow],
    by linear_combination u^4 * h.vx⟩

theorem unique (h : Right z x y a b) {a' b' : A} (h' : Right z x y a' b') :
    a = a' ∧ b = b' :=
  ⟨h.unit.mul_right_cancel (h.ux.trans h'.ux.symm),
    (h.unit.pow _).mul_right_cancel (h.vx.trans h'.vx.symm)⟩

theorem rhs (h : Right z x y a b) (E : Geo) :
    x^3 * factor E a = x^3 + E.a*x*z^4 + E.b*z^6 := by
  calc
    _ = x^3 + E.a*x*(a*x)^2 + E.b*(a*x)^3 := by unfold factor; ring
    _ = _ := by rw [h.ux, ← pow_mul, ← pow_mul]

theorem square (h : Right z x y a b) (hc : IsCoord E z x y) :
    y^2 = x^3 * factor E a :=
  hc.equation.trans (h.rhs E).symm

theorem curve (h : Right z x y a b) (hc : IsCoord E z x y) :
    b^2 = Air.curve E true a := by
  apply ((h.unit.pow 2).pow 2).mul_right_cancel
  change _ = (a * factor E a) * _
  rw [← mul_pow, h.vx, mul_pow, ← h.ux, h.square hc]
  ring

theorem unit_iff (h : Right z x y a b) : IsUnit a ↔ IsUnit z := by
  rw [← h.unit.mul_right_iff, h.ux, isUnit_pow_iff (by decide : 2 ≠ 0)]

theorem factor_unit_iff (h : Right z x y a b) (hc : IsCoord E z x y) :
    IsUnit (factor E a) ↔ IsUnit y := by
  rw [← (h.unit.pow 3).mul_left_iff, ← h.square hc,
    isUnit_pow_iff (by decide : 2 ≠ 0)]

theorem of_unit (h : Right z x y a b) (hc : IsCoord E z x y) (ha : IsUnit a) :
    z = 1 ∧ a*x = 1 ∧ y = b*x^2 := by
  have hz := hc.unit (h.unit_iff.mp ha)
  rw [h.ux, h.vx, hz, one_mul, one_pow]
  exact ⟨rfl,rfl,rfl⟩

theorem of_nonunit (h : Right z x y a b) (hc : IsCoord E z x y) (ha : ¬IsUnit a) :
    z = -(b*x) ∧ x * factor E a = 1 ∧ y = -x := by
  obtain ⟨-,rfl⟩ := hc.nonunit (mt h.unit_iff.mpr ha)
  refine ⟨h.unit.mul_right_cancel ?_, (h.unit.pow 2).mul_left_cancel ?_, rfl⟩
  · rw [neg_mul, mul_assoc, ← sq, h.vx, mul_neg, neg_neg]
  · rw [← mul_assoc, ← pow_succ, ← h.square hc, neg_sq, mul_one]

theorem inj (h : Right z x y a b) (hc : IsCoord E z x y)
    (h' : Right z' x' y' a b) (hc' : IsCoord E z' x' y') :
    z = z' ∧ x = x' ∧ y = y' := by
  by_cases ha : IsUnit a
  · obtain ⟨rfl,hx,rfl⟩ := h.of_unit hc ha
    obtain ⟨rfl,hx',rfl⟩ := h'.of_unit hc' ha
    rw [ha.mul_left_cancel (hx.trans hx'.symm)]
    exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨rfl,hx,rfl⟩ := h.of_nonunit hc ha
    obtain ⟨rfl,hx',rfl⟩ := h'.of_nonunit hc' ha
    rw [left_inv_eq_right_inv hx ((mul_comm _ _).trans hx')]
    exact ⟨rfl,rfl,rfl⟩

theorem raw [Smooth E A] (h : Right z x y a b)
    (hy : y^2 = x^3 * factor E a) : IsRaw E z x y :=
  ⟨hy.trans (h.rhs E), Or.inr h.unit, fun g => (g ‹_›).elim⟩

theorem exists_raw [Smooth E A] (he : b^2 = Air.curve E true a)
    (hu : IsUnit a ∨ IsUnit (factor E a)) :
    ∃ z x y, Right z x y a b ∧ IsRaw E z x y := by
  change b^2 = a * factor E a at he
  rcases hu with hu|hu
  · let x := a⁻¹ʳ
    have hx : a*x = 1 := Ring.mul_inverse_cancel _ hu
    have h : Right 1 x (b*x^2) a b :=
      ⟨hu.ringInverse, by rw [hx, one_pow], (one_mul _).symm⟩
    refine ⟨_, _, _, h, h.raw ?_⟩
    rw [mul_pow, he]
    linear_combination (x^3 * factor E a) * hx
  · let x := (factor E a)⁻¹ʳ
    have hx : x * factor E a = 1 := Ring.inverse_mul_cancel _ hu
    have h : Right (-(b*x)) x (-x) a b := by
      refine ⟨hu.ringInverse, ?_, by rw [neg_mul_neg, mul_assoc, sq]⟩
      rw [neg_sq, mul_pow, he]
      linear_combination -(a*x)*hx
    refine ⟨_, _, _, h, h.raw ?_⟩
    linear_combination -(x^2) * hx

end Right

variable {S T : Space}

/-- Point in one of the two charts. -/
def In : Bool → m.C R → Prop
  | false, p => IsUnit (m.z p)
  | true, p => IsUnit (m.x p)

theorem open_unit {L : Line S} {s : Val S} (hs : L.Section s) :
    IsOpen {p : Point S | IsUnit (s p.x)} :=
  isOpen_iff_mem_nhds.mpr (fun p hp => (hs p).eventually_unit hp)

/-- The two charts as relative opens. -/
@[implicit_reducible] def chart (S : Space) (r : Bool) : Open (m.over S) :=
  ⟨{p | m.In r p.x.2}, by
    cases r
    · exact open_unit (m.section_zO S)
    · exact open_unit (m.section_xO S)⟩

@[implicit_reducible] def chartY (S : Space) : Open (m.over S) :=
  ⟨_, open_unit (m.section_yO S)⟩

@[implicit_reducible] def chartXY (S : Space) : Open (m.over S) :=
  m.chart S true ⊓ m.chartY S

@[simp] theorem in_false (p : m.C R) : m.In false p ↔ IsUnit (m.z p) := Iff.rfl

@[simp] theorem in_true (p : m.C R) : m.In true p ↔ IsUnit (m.x p) := Iff.rfl

@[simp] theorem mem_chart (p : Point (m.over S)) (r : Bool) :
    p ∈ m.chart S r ↔ m.In r p.x.2 := Iff.rfl

@[simp] theorem mem_chartXY (p : Point (m.over S)) :
    p ∈ m.chartXY S ↔ m.In true p.x.2 ∧ IsUnit (m.y p.x.2) :=
  Iff.rfl

theorem cover (p : m.C R) : m.In false p ∨ m.In true p :=
  (m.coord p).raw.cover

theorem cover_chart (p : Point (m.over S)) : ∃ r, p ∈ m.chart S r := by
  rcases m.cover p.x.2 with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem chart_sup (S : Space) : m.chart S false ⊔ m.chart S true = ⊤ :=
  top_unique (fun p _ => m.cover p.x.2)

def u : Bool → Val m.C
  | false => m.x
  | true => m.z^2 * m.x.inv

def v : Bool → Val m.C
  | false => m.y
  | true => m.z * m.y * (m.x^2).inv

variable {p q : m.C R} {r : Bool}

theorem right (hp : m.In true p) :
    Right (m.z p) (m.x p) (m.y p) (m.u true p) (m.v true p) :=
  ⟨hp, Ring.inverse_mul_cancel_right _ _ hp,
    Ring.inverse_mul_cancel_right _ _ ((m.in_true _).mp hp |>.pow 2)⟩

theorem z_left (hp : m.In false p) : m.z p = 1 := (m.coord p).unit hp

theorem curve (hp : m.In r p) : m.v r p ^ 2 = Air.curve E r (m.u r p) := by
  cases r
  · simpa [u, v, Air.curve, m.z_left hp] using (m.coord p).equation
  · exact (m.right hp).curve (m.coord _)

theorem ext_chart (hp : m.In r p) (hq : m.In r q)
    (hu : m.u r p = m.u r q) (hv : m.v r p = m.v r q) : p = q := by
  cases r
  · exact m.spec.inj ((m.z_left hp).trans (m.z_left hq).symm) hu hv
  · have h := m.right hp
    rw [hu,hv] at h
    obtain ⟨hz,hx,hy⟩ := h.inj (m.coord p) (m.right hq) (m.coord q)
    exact m.spec.inj hz hx hy

theorem overlap (hp : m.In r p) : IsUnit (m.u r p) ↔ m.In (!r) p := by
  cases r
  · rfl
  · exact (m.right hp).unit_iff

theorem factor_unit (hp : m.In true p) :
    IsUnit (factor E (m.u true p)) ↔ IsUnit (m.y p) :=
  (m.right hp).factor_unit_iff (m.coord _)

theorem reg_uv (g : Hom S m.C) (h : ∀ p : Point S, m.In r (g p.x)) :
    Reg (g.val (m.u r)) ∧ Reg (g.val (m.v r)) := by
  have hz := m.pull_z g
  have hx := m.pull_x g
  have hy := m.pull_y g
  cases r
  · have e := m.thetaSpec.of_unit g (fun {R} s => h ⟨R,s⟩)
    rw [e, smul_zero, Line.zero_section_iff] at hx hy
    exact ⟨hx,hy⟩
  · have h₁ := (hz.pow 2).mul (hx.inv h)
    have h₂ := (hz.mul hy).mul ((hx.pow 2).inv (fun p =>
      IsUnit.pow 2 ((m.in_true _).mp (h p))))
    have e (L : Line S) : L + (3 : ℕ) • L + -((2 : ℕ) • ((2 : ℕ) • L)) = 0 := by
      abel
    rw [add_neg_cancel, Line.zero_section_iff] at h₁
    rw [e, Line.zero_section_iff] at h₂
    exact ⟨h₁,h₂⟩

theorem exists_raw {z x y : A} (h : IsRaw E z x y) :
    ∃ g : Hom (Spec A) m.C, ∀ ⦃R : LR⦄ (i : Spec A R),
      Rescale (i z) (i x) (i y) (m.z (g i)) (m.x (g i)) (m.y (g i)) := by
  choose p hp using fun (R : LR) (i : Spec A R) =>
    m.spec.exists_rescale (R := R) (h.map i)
  exact ⟨ofPlot (m.spec.plot_of_rescale z x y hp), hp⟩

private theorem glue {X : Space} (P : ∀ (R : LR), Spec A R → X R → Prop)
    (uniq : ∀ R i p q, P R i p → P R i q → p = q)
    (h : Around A (fun {B} _ f =>
      ∃ g : Hom (Spec B) X, ∀ ⦃R : LR⦄ (i : Spec B R), P R (i.comp f) (g i))) :
    ∃ g : Hom (Spec A) X, ∀ ⦃R : LR⦄ (i : Spec A R), P R i (g i) := by
  have ex (R : LR) (i : Spec A R) : ∃ p, P R i p := by
    obtain ⟨g,hg⟩ := h.local_point R i
    exact ⟨_,hg (R := R) (.id _)⟩
  choose p hp using ex
  have pl : X.plot p := by
    refine X.locality (h.mono ?_)
    rintro B _ f ⟨g,hg⟩
    have : Family.res p f = fun _ i => g i :=
      funext fun R => funext fun i => uniq R _ _ _ (hp _ _) (hg i)
    rw [this]
    exact g.isPlot
  exact ⟨ofPlot pl,hp⟩

theorem exists_chart [Smooth E A] {a b : A} (h : b^2 = Air.curve E r a) :
    ∃ g : Hom (Spec A) m.C, ∀ ⦃R : LR⦄ (i : Spec A R),
      m.In r (g i) ∧ m.u r (g i) = i a ∧ m.v r (g i) = i b := by
  have eqn {B : Type} [CommRing B] (f : A →+* B) :
      f b ^ 2 = Air.curve E r (f a) := by rw [← map_pow, h, Air.map_curve]
  cases r
  · obtain ⟨g,hg⟩ := m.exists_raw (IsCoord.affine h).raw
    refine ⟨g,?_⟩
    intro R i
    have := hg i
    rw [map_one] at this
    have hsm := Smooth.map E i
    obtain ⟨hz,hx,hy⟩ := (m.coord (g i)).eq (IsCoord.affine (eqn i)) this.symm
    exact ⟨(m.in_false _).mpr (by simp [hz]), hx, hy⟩
  · refine glue (fun R i p => m.In true p ∧ m.u true p = i a ∧ m.v true p = i b) ?_ ?_
    · rintro R i p q ⟨hp,hu,hv⟩ ⟨hq,hu',hv'⟩
      exact m.ext_chart hp hq (hu.trans hu'.symm) (hv.trans hv'.symm)
    · have ar : Around A (fun f => IsUnit (f a) ∨ IsUnit (factor E (f a))) := by
        intro R i
        rcases unit_factor E (i a) with hu|hu
        · exact ⟨_,hu,fun _ h => Or.inl h⟩
        · rw [← map_factor] at hu
          exact ⟨_,hu,fun _ h => Or.inr (by rwa [← map_factor])⟩
      refine ar.mono ?_
      intro B _ f hf
      have := Smooth.map E f
      obtain ⟨z,x,y,hr,hraw⟩ := Right.exists_raw (eqn f) hf
      obtain ⟨g,hg⟩ := m.exists_raw hraw
      refine ⟨g,?_⟩
      intro R i
      have hi := (hr.map i).rescale (hg i)
      exact ⟨hi.unit, (m.right hi.unit).unique hi⟩

@[simp] theorem bc_chart (g : Hom S T) (r : Bool) :
    (m.bc g).pre (m.chart T r) = m.chart S r := rfl

theorem ext_in_chart {p q : (m.chart S r).space R} (hb : p.1.1 = q.1.1)
    (hu : m.u r p.1.2 = m.u r q.1.2) (hv : m.v r p.1.2 = m.v r q.1.2) : p = q :=
  Subtype.ext (Prod.ext hb (m.ext_chart p.2 q.2 hu hv))

@[implicit_reducible]
def chartU (S : Space) (r : Bool) : O (m.chart S r).space :=
  ⟨_, (m.reg_uv (r := r) ((Hom.snd _ _).comp (m.chart S r).incl) (fun p => p.x.2)).1⟩

@[implicit_reducible]
def chartV (S : Space) (r : Bool) : O (m.chart S r).space :=
  ⟨_, (m.reg_uv (r := r) ((Hom.snd _ _).comp (m.chart S r).incl) (fun p => p.x.2)).2⟩

@[simp] theorem chartU_val (p : (m.chart S r).space R) :
    (m.chartU S r).val p = m.u r p.1.2 := rfl

@[simp] theorem chartV_val (p : (m.chart S r).space R) :
    (m.chartV S r).val p = m.v r p.1.2 := rfl

theorem curve_chart (S : Space) (r : Bool) :
    (m.chartV S r)^2 = Air.curve E r (m.chartU S r) := by
  apply O.ext
  refine Val.ext _ _ (fun p => ?_)
  rw [← O.eval_apply, ← O.eval_apply]
  rw [map_pow, Air.map_curve]
  exact m.curve p.2

section
variable (A r)
local notation "D" => Open.space (chart m (Spec A) r)

def coeff : Air E A r →ₐ[A] O D where
  __ := Air.eval (algebraMap A (O D)) _ _ (m.curve_chart _ _)
  commutes' a := Air.eval_algebraMap _ _ _ _ a

@[simp] theorem coeff_x : m.coeff A r Air.x = m.chartU (Spec A) r :=
  Air.eval_x _ _ _ (m.curve_chart _ _)

@[simp] theorem coeff_y : m.coeff A r Air.y = m.chartV (Spec A) r :=
  Air.eval_y _ _ _ (m.curve_chart _ _)

def chartSpec : Hom D (Spec (Air E A r)) :=
  toSpec (m.coeff A r).toRingHom

variable {A r}

theorem coeff_val (p : D R) (s : Air E A r) :
    (m.coeff A r s).val p = m.chartSpec A r p s := rfl

@[simp] theorem chartSpec_x (p : D R) :
    m.chartSpec A r p Air.x = m.u r p.1.2 := by rw [← coeff_val, coeff_x]; rfl

@[simp] theorem chartSpec_y (p : D R) :
    m.chartSpec A r p Air.y = m.v r p.1.2 := by rw [← coeff_val, coeff_y]; rfl

@[simp] theorem chartSpec_base (p : D R) (a : A) :
    m.chartSpec A r p (algebraMap A _ a) = p.1.1 a := by
  rw [← coeff_val, AlgHom.commutes]
  rfl

theorem inj_chartSpec : Function.Injective ((m.chartSpec A r).app (R := R)) := by
  intro p q h
  apply m.ext_in_chart
  · apply RingHom.ext
    intro a
    rw [← chartSpec_base, ← chartSpec_base, h]
  · rw [← chartSpec_x, ← chartSpec_x, h]
  · rw [← chartSpec_y, ← chartSpec_y, h]

variable (A r) [Smooth E A]

theorem chart_iso : (m.chartSpec A r).IsIso := by
  have := Smooth.baseChange E A (Air E A r)
  obtain ⟨g,hg⟩ := m.exists_chart (Air.equation (E := E) (A := A) (r := r))
  let f := (m.chart (Spec A) r).lift ((Spec.map (algebraMap A _)).pair g)
    (fun p => (hg p.x).1)
  have hf {R : LR} (i : Spec (Air E A r) R) :
      m.chartSpec A r (f i) = i :=
    Air.hom_ext (fun a => m.chartSpec_base (f i) a)
      ((m.chartSpec_x (f i)).trans (hg i).2.1)
      ((m.chartSpec_y (f i)).trans (hg i).2.2)
  exact ⟨f, Hom.ext _ _ (fun p => m.inj_chartSpec (hf _)), Hom.ext _ _ hf⟩

theorem affine_chart : Affine D :=
  (m.chart_iso A r).isIso_inv.affine

theorem coeff_bijective : Function.Bijective (m.coeff A r) :=
  (m.chart_iso A r).bijective_reg.comp Spec.scalar_bijective

def chartEquiv : Air E A r ≃ₐ[A] O D :=
  AlgEquiv.ofBijective (m.coeff A r) (m.coeff_bijective A r)

@[simp] theorem chartEquiv_apply (s : Air E A r) :
    m.chartEquiv A r s = m.coeff A r s := rfl

end

end Model
end OAI.NumberTheory.BSD.AG.Curve
