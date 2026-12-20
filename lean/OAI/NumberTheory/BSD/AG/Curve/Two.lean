module
public import OAI.NumberTheory.BSD.AG.Curve.Chart
public import OAI.NumberTheory.BSD.AG.Curve.Divisor
import OAI.NumberTheory.BSD.AG.Air.Overlap

/-!
# Two-theta calculation

A direct two-chart calculation via `Air.Overlap`. We prove the global
sections result and the key overlap splitting. The latter will give
acyclicity via Mayer–Vietoris. We also give a one-step descent argument
for that splitting.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

namespace Model

variable {E : Geo} (m : Model E)
@[expose] public section

/-- Intersection of the two charts. -/
abbrev both (S : Space) : Open (m.over S) :=
  m.chart S false ⊓ m.chart S true

section Split
variable {S : Space}

local notation "U" => chart m S false
local notation "V" => chart m S true
local notation "W" => both m S

@[implicit_reducible]
def toLeft : Hom (W).space (U).space := Open.map inf_le_left

@[implicit_reducible]
def toRight : Hom (W).space (V).space := Open.map inf_le_right

/-- Every overlap section is a difference of restrictions. -/
def Split (L : Line (m.over S)) : Prop :=
  ∀ ⦃s⦄, (L.pull (W).incl).Section s →
    ∃ a b, (L.pull (U).incl).Section a ∧ (L.pull (V).incl).Section b ∧
      m.toLeft.val a - m.toRight.val b = s

theorem theta_left : (m.thetaO S).pull (U).incl = 0 :=
  m.thetaSpec.of_unit ((Hom.snd _ _).comp (U).incl) (fun _ p => p.2)

theorem theta_both : (m.thetaO S).pull (W).incl = 0 :=
  m.thetaSpec.of_unit ((Hom.snd _ _).comp (W).incl) (fun _ p => p.2.1)

theorem z_both : (W).incl.val (m.zO S) = 1 :=
  Val.ext _ _ (fun p => m.z_left p.2.1)

theorem z_toRight (b : Val (V).space) :
    m.toRight.val ((V).incl.val (m.zO S) * b) = m.toRight.val b := by
  rw [map_mul]
  change (W).incl.val (m.zO S) * _ = _
  rw [m.z_both, one_mul]

theorem split_add {L : Line (m.over S)} (h : m.Split L) :
    m.Split (L + m.thetaO S) := by
  intro s hs
  rw [Line.add_pull, theta_both, add_zero] at hs
  obtain ⟨a,b,ha,hb,rfl⟩ := h hs
  exact ⟨a, (V).incl.val (m.zO S) * b,
    by rw [Line.add_pull, theta_left, add_zero]; exact ha,
    by rw [Line.add_pull, add_comm]; exact ((m.section_zO S).pull _).mul hb,
    by rw [z_toRight]⟩

/-- Evaluation onto sections on the origin. -/
def EvalSurj (L : Line (m.over S)) : Prop :=
  ∀ ⦃v⦄, (L.pull (m.origin S)).Section v →
    ∃ s, L.Section s ∧ (m.origin S).val s = v

theorem evalSurj_of_unit {L : Line (m.over S)} {s : Val (m.over S)}
    (hs : L.Section s) (hu : ∀ p : Point S, IsUnit (s (m.origin S p.x))) :
    m.EvalSurj L := by
  let u := (m.origin S).val s
  intro v hv
  let f := Hom.fst S m.C
  have he := ((hs.pull _).inv hu).mul hv
  rw [neg_add_cancel] at he
  have hi := hs.mul (he.pull f)
  rw [Line.zero_pull, add_zero] at hi
  refine ⟨_,hi,?_⟩
  change u * (u.inv * v) = v
  have e : u * u.inv = 1 :=
    Val.ext _ _ (fun p => Ring.mul_inverse_cancel _ (hu ⟨_,p⟩))
  rw [← mul_assoc, e, one_mul]

theorem split_of_add {L : Line (m.over S)}
    (hc : (m.thetaO S).Cartier (m.zO S))
    (he : m.EvalSurj (L + m.thetaO S))
    (h : m.Split (L + m.thetaO S)) : m.Split L := by
  intro s hs
  obtain ⟨a,b,ha,hb,rfl⟩ := h (s := s) (by
    rw [Line.add_pull, theta_both, add_zero]; exact hs)
  let f := (V).lift (m.origin S) (by intro p; change IsUnit (m.x (m.o p.R)); simp)
  obtain ⟨t,ht,ht'⟩ := he (hb.pull f)
  obtain ⟨c,hc',ec⟩ := (hc.on_open V).divide (hb.sub (ht.pull (V).incl)) (by
    rintro R ⟨⟨p,q⟩,_⟩ hz
    obtain rfl := (m.z_zero q).mp hz
    exact sub_eq_zero.mpr (congrArg (Val.eval p) ht'.symm))
  have ha' := ha.sub (ht.pull (U).incl)
  rw [Line.add_pull, theta_left, add_zero] at ha'
  rw [Line.add_pull, add_sub_cancel_right] at hc'
  refine ⟨_,_,ha',hc',?_⟩
  rw [← z_toRight, ← ec, map_sub, map_sub]
  exact sub_sub_sub_cancel_right _ _ ((W).incl.val t)

end Split

end

variable {A : Type} [CommRing A] {R : LR}
local notation "U" => chart m (Spec A) false
local notation "V" => chart m (Spec A) true
local notation "W" => both m (Spec A)
local notation "Tw" => (2 : ℕ) • thetaO m (Spec A)
local notation "Xr" => Hom.val (Open.incl V) (xO m (Spec A))
local notation "D" => Air.Overlap E A

open Air.Overlap (left)
local notation "inc" => Air.Overlap.right

theorem sample_right (p : (W).space R) (i : D →+* R)
    (h : m.chartSpec A false (m.toLeft p) = i.comp left) :
    m.chartSpec A true (m.toRight p) = i.comp inc := by
  have ex : i (left Air.x) = m.x p.1.2 :=
    (DFunLike.congr_fun h.symm _).trans (m.chartSpec_x _)
  have ey : i (left Air.y) = m.y p.1.2 :=
    (DFunLike.congr_fun h.symm _).trans (m.chartSpec_y _)
  have ef (a : A) : i (algebraMap A D a) = p.1.1 a :=
    (congrArg i (Air.Overlap.left_algebraMap a).symm).trans
      ((DFunLike.congr_fun h.symm _).trans (m.chartSpec_base _ a))
  have eu : i Air.Overlap.u * m.x p.1.2 = 1 := by
    have : (Air.Overlap.u : D) * left Air.x = 1 := Air.Overlap.X.inv_mul
    rw [← ex, ← map_mul, this, map_one]
  have hr : Right (m.z p.1.2) (m.x p.1.2) (m.y p.1.2)
      (i Air.Overlap.u) (i Air.Overlap.v) := by
    rw [m.z_left p.2.1]
    refine ⟨p.2.2, by rw [eu, one_pow], ?_⟩
    rw [Air.Overlap.v, map_mul, map_pow, ey, mul_right_comm, ← mul_pow, eu, one_pow]
  obtain ⟨hu,hv⟩ := (m.right p.2.2).unique hr
  apply Air.hom_ext
  · intro a
    rw [chartSpec_base, RingHom.comp_apply, Air.Overlap.right_algebraMap]
    exact (ef a).symm
  · rw [chartSpec_x, RingHom.comp_apply, Air.Overlap.right_x]
    exact hu
  · rw [chartSpec_y, RingHom.comp_apply, Air.Overlap.right_y]
    exact hv

variable [Smooth E A]

variable (A) in
theorem sample :
    ∃ g : Hom (Spec (Air.Overlap E A)) (m.both (Spec A)).space,
      (∀ ⦃R : LR⦄ (i : Spec (Air.Overlap E A) R),
        m.chartSpec A false (m.toLeft (g i)) = i.comp left) ∧
      ∀ {R : LR}, Function.Surjective (g.app (R := R)) := by
  have hi := m.chart_iso A false
  let f : Hom (Spec D) (U).space := hi.inv.comp (Spec.map left)
  have hf {R : LR} (i : Spec D R) :
      m.chartSpec A false (f i) = i.comp left :=
    hi.apply_inv _
  let g := (W).lift ((U).incl.comp f) (fun p =>
    ⟨(f p.x).2, by
      change IsUnit (m.u false (f p.x).1.2)
      rw [← chartSpec_x, hf]
      exact Air.Overlap.X.isUnit.map p.x⟩)
  refine ⟨g, @hf, ?_⟩
  intro R p
  have ux : IsUnit (m.chartSpec A false (m.toLeft p) Air.x) := by
    rw [chartSpec_x]
    exact p.2.2
  obtain ⟨i,ei⟩ := factor_away ux
  have eq : f i = m.toLeft p := m.inj_chartSpec ((hf i).trans ei)
  exact ⟨i, Subtype.ext (congrArg (fun x : (U).space R => x.1) eq)⟩

omit [Smooth E A] in
theorem diff_sample (a : Air E A false) (b : Air E A true)
    (p : (W).space R) (i : D →+* R)
    (h : m.chartSpec A false (m.toLeft p) = i.comp left) :
    (m.coeff A false a).val (m.toLeft p) -
      (Xr * (m.coeff A true b).val) (m.toRight p)
      = i (left a - left Air.x * inc b) := by
  have ex : i (left Air.x) = m.x p.1.2 :=
    (DFunLike.congr_fun h.symm _).trans (m.chartSpec_x _)
  rw [Val.mul_apply, coeff_val, coeff_val, h, m.sample_right p i h,
    map_sub, map_mul, ex]
  rfl

variable (A) in
public theorem split_two : m.Split (Tw) := by
  obtain ⟨g,hg,hsur⟩ := m.sample A
  intro s hs
  rw [Line.nsmul_pull, theta_both, smul_zero, Line.zero_section_iff] at hs
  obtain ⟨d,hd⟩ := hs g.isPlot
  obtain ⟨a,b,hab⟩ := Air.Overlap.two_coker d
  refine ⟨(m.coeff A false a).val, (Xr * (m.coeff A true b).val), ?_, ?_, ?_⟩
  · rw [Line.nsmul_pull, theta_left, smul_zero, Line.zero_section_iff]
    exact (m.coeff A false a).reg
  · have := ((m.section_xO (Spec A)).pull (V).incl).mul
      (Line.zero_section_iff.mpr (m.coeff A true b).reg)
    rwa [add_zero] at this
  · refine Val.ext _ _ (fun {R} p => ?_)
    obtain ⟨i,rfl⟩ := hsur p
    exact (m.diff_sample a b _ i (hg i)).trans
      ((congrArg i hab).trans (hd R i).symm)

theorem right_coeff {s : Val (V).space}
    (hs : ((Tw).pull (V).incl).Section s) :
    ∃ b, Xr * (m.coeff A true b).val = s := by
  have hs' := (((m.section_xO _).pull (V).incl).inv (fun p => p.x.2)).mul hs
  rw [neg_add_cancel, Line.zero_section_iff] at hs'
  obtain ⟨b,hb⟩ := (m.coeff_bijective A true).surjective ⟨_,hs'⟩
  refine ⟨b, ?_⟩
  rw [hb]
  have h : Xr * (Xr).inv = 1 :=
    Val.ext _ _ (fun p => Ring.mul_inverse_cancel _ p.2)
  change Xr * ((Xr).inv * s) = s
  rw [← mul_assoc, h, one_mul]

public theorem two_sections {s : Val (m.over (Spec A))} (hs : (Tw).Section s) :
    ∃ a b : A, s = a • (m.zO (Spec A))^2 + b • m.xO (Spec A) := by
  have hl := hs.pull (U).incl
  rw [Line.nsmul_pull, theta_left, smul_zero, Line.zero_section_iff] at hl
  obtain ⟨f,hf⟩ := (m.coeff_bijective A false).surjective ⟨_,hl⟩
  replace hf := congrArg O.val hf
  dsimp only at hf
  obtain ⟨g,hg⟩ := m.right_coeff (hs.pull (V).incl)
  have he : left f = left Air.x * inc g := by
    obtain ⟨k,hk,-⟩ := m.sample A
    refine eq_of_lr (fun R i => sub_eq_zero.mp ?_)
    rw [← map_sub, ← m.diff_sample f g _ i (hk i), hf, hg]
    exact sub_self _
  obtain ⟨a,b,rfl,rfl⟩ := Air.Overlap.two_ker _ _ he
  rw [map_add, map_smul, map_smul, coeff_x, map_one] at hf hg
  refine ⟨a,b,Val.ext _ _ (fun {R} p => ?_)⟩
  change s p = p.1 a * m.z p.2 ^ 2 + p.1 b * m.x p.2
  rcases m.cover p.2 with h|h
  · rw [m.z_left h, one_pow]
    exact congrArg (Val.eval (⟨p,h⟩ : (U).space R)) hf.symm
  · have e : s p = m.x p.2 * (p.1 a * m.u true p.2 + p.1 b * 1) :=
      congrArg (Val.eval (X := (V).space) (R := R) ⟨p,h⟩) hg.symm
    rw [e, ← (m.right h).ux]; ring

public theorem theta_sections_of_cartier
    (hc : (m.thetaO (Spec A)).Cartier (m.zO (Spec A)))
    {s : Val (m.over (Spec A))} (hs : (m.thetaO (Spec A)).Section s) :
    ∃ a : A, s = a • m.zO (Spec A) := by
  let z := m.zO (Spec A)
  have hz := m.section_zO (Spec A)
  obtain ⟨a,b,h⟩ := m.two_sections (s := z*s) (by rw [two_smul]; exact hz.mul hs)
  obtain rfl : b = 0 := by
    refine eq_of_lr (fun R i => ?_)
    have e : m.z (m.o R) * s (i,m.o R) = i a * m.z (m.o R)^2 + i b * m.x (m.o R) :=
      congrArg (Val.eval (X := m.over (Spec A)) (i,m.o R)) h
    simpa using e.symm
  rw [zero_smul, add_zero, sq, ← mul_smul_comm] at h
  exact ⟨a, hc.cancel hs (hz.smul a) h⟩

public theorem split_theta_of_cartier
    (hc : (m.thetaO (Spec A)).Cartier (m.zO (Spec A))) :
    m.Split (m.thetaO (Spec A)) := by
  refine m.split_of_add hc ?_ ?_
  · rw [← two_smul ℕ]
    exact m.evalSurj_of_unit (m.section_xO _) (by intro p; change IsUnit (m.x (m.o p.R)); simp)
  · rw [← two_smul ℕ]; exact m.split_two A

end Model
end OAI.NumberTheory.BSD.AG.Curve
