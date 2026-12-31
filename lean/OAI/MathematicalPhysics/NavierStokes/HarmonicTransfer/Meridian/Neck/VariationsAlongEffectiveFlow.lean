module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Neck.Orbit


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian.Neck
open Analysis.AsymptoticField Set Dynamics
open scoped FastNormed FastCol FastAv

variable [Scale]

open Filter
open Long (clock run)
open Long.Transit (clock₀ clock_ord)

section
variable (K : State → 𝓡) (p : State)

/-- Evolution matrix applied to a vector. -/
def mat (y : Plane) : Plane :=
  (-(dz K p + p.2.1 * da (dz K) p) * y.1 - dz (dz K) p * y.2,
    p.2.1 * (da (g K) p * y.1 + da (dz K) p * y.2))

def Udot : Plane := dirDerivWithin univ (1, wind K p) (U K) p
/-- Forcing that makes U *itself* a solution of the weighted linearization. -/
def Uforce : Plane := Udot K p - mat K p (U K p)
end

variable {r : 𝓡} {K : State → 𝓡}

namespace Driver

variable (D : Driver r K)
include D

lemma dirDerivWithin_g (p v : State) (hv : v.2.1 = 0) :
    dirDerivWithin univ v (g K) p = g (dirDerivWithin univ v K) p := by
  have he := D.reg.regAt (x := p) univ_mem
  unfold g
  chain_cd [he, D.regular_da.regAt (x := p) univ_mem]
  unfold da
  rw [he.dirDerivWithin_comm]
  simp [hv]

lemma dz_g (p) : dz (g K) p = dz K p + p.2.1 * da (dz K) p :=
  D.dirDerivWithin_g p (0, 0, 1) rfl

lemma dt_g (p) : dt (g K) p = g (dt K) p := D.dirDerivWithin_g p (1, 0) rfl

lemma adjoint (p) (y) :
    dot (Udot K p) y + dot (U K p) (mat K p y) = dot (U (dt K) p) y := by
  have hw : dt (dz K) p = dz (dt K) p := (D.reg.regAt univ_mem).dirDerivWithin_comm ..
  unfold Udot U
  rw [(D.regular_g.regAt univ_mem).cdr.dirDerivWithin_prod (D.regular_dz.regAt univ_mem).cdr,
    dirDerivWithin_state, dirDerivWithin_state, D.dz_g, D.dt_g, hw]
  unfold dot mat wind
  ring

lemma jitter {p : State} (hp : Safe p.2) : cmag (U (dt K) p) ≺ₚ 1 := by
  unfold U g
  ptrop [D.tiny hp, hp.lim]

lemma mat_snd {p : State} (hp : Limited p.2) (y) :
    (mat K p y).2 ≼ₐ p.2.1 * cmag y := by
  have hv : Limited ((0, 1, 0) : State) := by actrop
  unfold mat da
  ptrop [((D.av_g hp).cd hv).limited, ((D.av_dz hp).cd hv).limited]

lemma mat_le {p : State} (hp : Limited p.2) (y) :
    cmag (mat K p y) ≼ₐ cmag y := by
  have hv : Limited ((0, 1, 0) : State) := by actrop
  have hw : Limited ((0, 0, 1) : State) := by actrop
  have hm : (mat K p y).1 ≼ₐ cmag y := by
    have hh : AvRegAt (dirDerivWithin univ (0, 0, 1) K) p := D.av_dz hp
    unfold mat da dz
    ptrop [hp, hh.limited, (hh.cd hv).limited, (hh.cd hw).limited]
  rw [cmag_prod]
  ptrop [hp, hm, D.mat_snd hp y]

lemma Udot_lim {p : State} (hp : Limited p.2) : Limited (Udot K p) :=
  ((D.av_U hp).cd (limited_one.prod D.av_wind.limited)).limited

lemma weight_force (t) (x y y' : Plane) :
    (y'.1, (-x.1 * dz K (t, x)) * y.2 + x.1 * y'.2) =
      mat K (t, x) (weightAt x y) +
      weightAt x (y' - dirDerivWithin univ y (windAt K t) x) := by
  have he : dirDerivWithin univ y (windAt K t) x =
      ((-y.1) * dz K (t, x) - x.1 * dirDerivWithin univ (0, y) (dz K) (t, x),
        dirDerivWithin univ (0, y) (g K) (t, x)) := by
    unfold windAt
    rw [(D.regular_wind.regAt (x := (t, x)) univ_mem).dirDerivWithin_right]
    unfold wind
    chain_cd [D.regular_dz.regAt (x := (t, x)) univ_mem, D.regular_g.regAt (x := (t, x)) univ_mem]
    simp [sub_eq_add_neg]
  rw [he, dirDerivWithin_state, dirDerivWithin_state, D.dz_g]
  ext <;> simp [mat, weightAt] <;> ring

end Driver

/-! ## Evolved vectors -/

variable {X Y : 𝓡 → Plane} {t : 𝓡}

/-- Forced weighted linearization at one time. -/
def Evo (K : State → 𝓡) (X Y : 𝓡 → Plane) (t : 𝓡) (e : Plane) : Prop :=
  HasDerivAt Y (mat K (t, X t) (Y t) + e) t

lemma ni_dot {I : Set 𝓡} (hx : NearlyInternalOn X I) (hy : NearlyInternalOn Y I) :
    NearlyInternalOn (fun t => dot (X t) (Y t)) I :=
  (hx.fst.mul hy.fst).add (hx.snd.mul hy.snd)

namespace Voyage

variable (M : Voyage r K X)
include M

lemma evo_weight (ht : t ∈ clock) {y'} (hy : HasDerivAt Y y' t) :
    Evo K X (fun t => weightAt (X t) (Y t)) t
      (weightAt (X t) (y' - dirDerivWithin univ (Y t) (windAt K t) (X t))) :=
  ((deriv_fst hy).prodMk ((M.deriv_a ht).mul (deriv_snd hy))).congr_deriv
    (M.weight_force ..)

lemma ni_U : NearlyInternalOn (fun t => U K (t, X t)) clock := M.regular_U.ni.after M.ni_state

lemma deriv_U (ht : t ∈ clock) :
    HasDerivAt (fun t => U K (t, X t)) (Udot K (t, X t)) t :=
  hasDerivAt_dirDerivWithin_comp (M.regular_U.regAt univ_mem).diff (M.deriv_state ht)

/-- The D evolution, from the adjoint identity. -/
lemma deriv_D {e} (ht : t ∈ clock) (hy : Evo K X Y t e) :
    HasDerivAt (fun t => dot (U K (t, X t)) (Y t))
      (dot (U (dt K) (t, X t)) (Y t) + dot (U K (t, X t)) e) t := by
  have h := M.deriv_U ht
  refine (((deriv_fst h).mul (deriv_fst hy)).add
    ((deriv_snd h).mul (deriv_snd hy))).congr_deriv ?_
  rw [← M.adjoint]
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

/-- U evolves with forcing Uforce. Wedge evolution: trace plus forcing terms. -/
lemma deriv_wedge {e} (ht : t ∈ clock) (hy : Evo K X Y t e) :
    HasDerivAt (fun t => wedge (U K (t, X t)) (Y t))
      (wedge (Uforce K (t, X t)) (Y t) + wedge (U K (t, X t)) e -
        wedge (U K (t, X t)) (Y t) * dz K (t, X t)) t := by
  have h := M.deriv_U ht
  refine (((deriv_fst h).mul (deriv_snd hy)).sub
    ((deriv_snd h).mul (deriv_fst hy))).congr_deriv ?_
  simp only [Uforce, mat, wedge, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

lemma U_lim (ht : t ∈ clock) : Limited (U K (t, X t)) :=
  (M.av_U (p := (t, X t)) (M.lim ht)).limited

lemma Uforce_lim (ht : t ∈ clock) : Limited (Uforce K (t, X t)) := by
  unfold Uforce
  ptrop [M.Udot_lim (p := (t, X t)) (M.lim ht), M.U_lim ht,
    M.mat_le (p := (t, X t)) (M.lim ht) (U K (t, X t))]

end Voyage

/-!
## Triangularization through the neck

The nearly conserved component is D = U·Y.
Use also α = (U∧Y)/|U|² (`angle`, the coefficient along perp(U)).
Then α' = −h α + twist, where the twist is small if D is.
The homogeneous evolution here is just that of the radial coordinate.
Together with the forward radius ratios, this gives our linear estimate.
-/

section
variable (K) (p : State) (y e : Plane)

private def base := dot (U K p) (U K p)
private def angle := wedge (U K p) y / base K p
private def twist :=
  (wedge (U K p) e + wedge (Uforce K p) (U K p) * dot (U K p) y / base K p
    - angle K p y * dot (U (dt K) p) (U K p)) / base K p

private lemma wedge_split (h : base K p ≠ 0) :
    wedge (Uforce K p) y =
    wedge (Uforce K p) (U K p) * dot (U K p) y / base K p +
    angle K p y * dot (U K p) (Uforce K p) := by
  unfold angle
  field_simp
  unfold base dot wedge
  ring

end

private lemma deriv_ratio {f g : 𝓡 → 𝓡} {a b}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) (h : g t ≠ 0) :
    HasDerivAt (fun t => f t / g t) ((a - f t / g t * b) / g t) t := by
  refine (hf.div hg h).congr_deriv ?_
  field_simp

private lemma Voyage.deriv_angle (M : Voyage r K X) (ht : t ∈ clock)
    {e} (hy : Evo K X Y t e) (hn : base K (t, X t) ≠ 0) :
    HasDerivAt (fun t => angle K (t, X t) (Y t))
      (twist K (t, X t) (Y t) e - angle K (t, X t) (Y t) * dz K (t, X t)) t := by
  have evo : Evo K X (fun t => U K (t, X t)) t (Uforce K (t, X t)) := by
    rw [Evo, Uforce, add_sub_cancel]
    exact M.deriv_U ht
  refine (deriv_ratio (M.deriv_wedge ht hy) (M.deriv_D ht evo) hn).congr_deriv ?_
  unfold twist
  rw [wedge_split K _ _ hn]
  unfold angle base
  unfold base at hn
  field_simp
  ring

private lemma Voyage.deriv_angle_div (M : Voyage r K X) (ht : t ∈ clock)
    {e} (hy : Evo K X Y t e) (hn : base K (t, X t) ≠ 0) (ha : (X t).1 ≠ 0) :
    HasDerivAt (fun t => angle K (t, X t) (Y t) / (X t).1)
      (twist K (t, X t) (Y t) e / (X t).1) t := by
  refine (deriv_ratio (M.deriv_angle ht hy hn) (M.deriv_a ht) ha).congr_deriv ?_
  rw [← mul_assoc, mul_neg, div_mul_cancel₀ _ ha]
  ring

/-- Path suitability on a time segment in either direction. -/
structure Passage (r : 𝓡) (K : State → 𝓡) (X : 𝓡 → Plane) (a b : 𝓡) : Prop
    extends Voyage r K X where
  duringPassage : uIcc a b ⊆ run
  ratio {s t : 𝓡} : t ∈ uIcc a b → s ∈ uIcc a t → (X t).1 ≼ₚ (X s).1

lemma Voyage.passage (M : Voyage r K X) (ht : t ∈ run) : Passage r K X 0 t :=
  let sub := run_ord.uIcc_subset run_zero ht
  ⟨M, sub, fun h h' => by
    have hu := sub h
    rw [uIcc_of_le hu.2] at h'
    exact M.ratio (earlier hu h') hu h'.2⟩

namespace Passage
variable {a b B : 𝓡}
variable (P : Passage r K X a b)
include P

lemma time : uIcc a b ⊆ clock := fun _ ht => (P.duringPassage ht).1

lemma reverse (h : 1 ≼ₚ (X b).1) : Passage r K X b a := by
  have sub := (uIcc_comm b a).subset
  refine ⟨P.toVoyage, sub.trans P.duringPassage, ?_⟩
  intro s t ht hs
  ctrop [P.lim_a (P.time (sub ht)), h,
    P.ratio right_mem_uIcc (sub (uIcc_subset_uIcc_left ht hs))]

private lemma base_lo (ht : t ∈ uIcc a b) : 1 ≼ₚ base K (t, X t) := by
  rw [base, dot_self]
  ptrop [P.regular (P.duringPassage ht)]

private lemma ne (ht : t ∈ uIcc a b) : base K (t, X t) ≠ 0 := by
  ctrop (mode := polylog) [P.base_lo ht]

private lemma angle_le (ht : t ∈ uIcc a b) (y) :
    angle K (t, X t) y ≼ₚ cmag y := by
  unfold angle
  ptrop [P.U_lim (P.time ht), P.base_lo ht]

private lemma twist_lt (ht : t ∈ uIcc a b) {y e} (hy : cmag y ≼ₚ B) (he : cmag e ≺ₚ B)
    (hd : dot (U K (t, X t)) y ≺ₚ B) :
    twist K (t, X t) y e ≺ₚ B := by
  have hc := P.time ht
  unfold twist
  ptrop [hy, he, hd, P.angle_le ht y, P.base_lo ht, P.U_lim hc, P.Uforce_lim hc,
    P.jitter (p := (t, X t)) (P.safe (P.duringPassage ht))]

private lemma ni_angle_div (hy : NearlyInternalOn Y (uIcc a b)) :
    NearlyInternalOn (fun t => angle K (t, X t) (Y t) / (X t).1) (uIcc a b) :=
  let hu := P.ni_U.mono P.time
  let hn := (hu.fst.mul hy.snd).sub (hu.snd.mul hy.fst)
  (hn.div (ni_dot hu hu) (fun _ ht => P.ne ht)).div
    (P.ni.fst.mono P.time) (fun _ ht => (P.pos (P.time ht)).ne')

variable {E : 𝓡 → Plane}

lemma D_drift (hy : NearlyInternalOn Y (uIcc a b))
    (he : ∀ t ∈ uIcc a b, Evo K X Y t (E t))
    (hb : ∀ t ∈ uIcc a b, cmag (Y t) ≼ₚ B)
    (hf : ∀ t ∈ uIcc a b, cmag (E t) ≺ₚ B)
    (ht : t ∈ uIcc a b) :
    dot (U K (t, X t)) (Y t) - dot (U K (a, X a)) (Y a) ≺ₚ B := by
  have sub := uIcc_subset_uIcc_left ht
  obtain ⟨w, hw, e⟩ := ((ni_dot (P.ni_U.mono P.time) hy).mono sub).mvt
    fun _ hw => P.deriv_D (P.time (sub hw)) (he _ (sub hw))
  have h := sub hw
  rw [e]
  ptrop [hb w h, hf w h, P.U_lim (P.time h), P.jitter (p := (w, X w)) (P.safe (P.duringPassage h)),
    clock_len (P.time left_mem_uIcc) (P.time ht)]

/-- Use D-drift, then integrate the other component. -/
private lemma improved (hy : NearlyInternalOn Y (uIcc a b))
    (he : ∀ t ∈ uIcc a b, Evo K X Y t (E t))
    (hb : ∀ t ∈ uIcc a b, cmag (Y t) ≼ₚ B)
    (hf : ∀ t ∈ uIcc a b, cmag (E t) ≺ₚ B)
    (hi : cmag (Y a) ≺ₚ B)
    (ht : t ∈ uIcc a b) : cmag (Y t) ≺ₚ B := by
  have ca := P.time left_mem_uIcc
  have hd {u} (hu : u ∈ uIcc a b) : dot (U K (u, X u)) (Y u) ≺ₚ B := by
    ptrop [P.D_drift hy he hb hf hu, hi, P.U_lim ca]
  have ha : angle K (t, X t) (Y t) ≺ₚ B := by
    have sub := uIcc_subset_uIcc_left ht
    obtain ⟨w, hw, e⟩ := ((P.ni_angle_div hy).mono sub).mvt fun _ h =>
      P.deriv_angle_div (P.time (sub h)) (he _ (sub h)) (P.ne (sub h)) (P.pos (P.time (sub h))).ne'
    have h := sub hw
    ctrop [e, clock_len ca (P.time ht), P.ratio ht left_mem_uIcc, P.ratio ht hw,
      hi, P.pos (P.time ht), P.angle_le left_mem_uIcc (Y a), P.twist_lt h (hb _ h) (hf _ h) (hd h)]
  rw [angle, base, dot_self] at ha
  ptrop [ha, hd ht, P.regular (P.duringPassage ht), P.U_lim (P.time ht),
    dot_wedge_sq (U K (t, X t)) (Y t)]

/-- Central estimate on a passage; bootstrap at maximum. -/
lemma bound (hy : NearlyInternalOn Y (uIcc a b))
    (he : ∀ t ∈ uIcc a b, Evo K X Y t (E t))
    (hi : cmag (Y a) ≼ₚ B)
    (hf : ∀ t ∈ uIcc a b, cmag (E t) ≼ₚ B) :
    ∀ t ∈ uIcc a b, cmag (Y t) ≼ₚ B := by
  obtain ⟨w, hw, hmax⟩ := kSet_uIcc.exists_isMaxOn ⟨a, left_mem_uIcc⟩ (ni_cmag.after hy)
  have hb t (ht : t ∈ uIcc a b) : cmag (Y t) ≼ₚ cmag (Y w) :=
    VScale.poly.of_le (cmag_nonneg _) (hmax ht)
  have hh : cmag (Y w) ≼ₚ B := by
    by_contra h
    have := P.improved hy he hb (fun t ht => by ctrop [hf t ht, h]) (by ctrop [hi, h]) hw
    ctrop (mode := polylog) [this]
  intro t ht
  ctrop [hb t ht, hh]

end Passage

/-! ## Upward tangent at tiny endpoints -/

lemma Voyage.up (M : Voyage r K X) (ht : t ∈ run)
    (hy : NearlyInternalOn Y (uIcc 0 t))
    (he : ∀ s ∈ uIcc 0 t, Evo K X Y s 0)
    (hi : cmag (Y 0) ≼ₚ 1)
    (hd : r ^ 10 < dot (U K (0, X 0)) (Y 0))
    (ha : (X t).1 ≺ₚ 1) :
    (Y t).1 ≼ₚ 1 ∧ 0 < (Y t).2 ∧ 1 ≼ₐ (Y t).2 := by
  have P := M.passage ht
  have hb := P.bound (E := fun _ => 0) hy he hi (fun _ _ => by actrop)
  -- Capture the second component at saddle time using the near-conservation.
  refine ⟨by ptrop [hb t right_mem_uIcc], ?_⟩
  obtain ⟨s, hs, ha', hk⟩ := M.saddle_time ht ha
  have hs' : s ∈ uIcc 0 t := by rwa [uIcc_of_le ht.2]
  have rs := earlier ht hs
  have drift := P.D_drift (E := fun _ => 0) hy he hb (fun _ _ => by actrop) hs'
  have hg : g K (s, X s) ≺ₚ 1 := by
    unfold g
    actrop [ha', hk, (M.av_da (p := (s, X s)) (M.lim rs.1)).limited]
  have hh : 1 / 2 < dz K (s, X s) := ((M.tests_at rs).saddle ha' hk).2
  have hl : Limited (dz K (s, X s)) := (M.av_dz (p := (s, X s)) (M.lim rs.1)).limited
  -- Later, second-component forcing from the rest of Y is very small.
  have tail : (Y t).2 - (Y s).2 ≺ₚ 1 := by
    have sub := uIcc_subset_uIcc_right hs'
    have eq v hv := deriv_snd (he v hv)
    simp only [add_zero] at eq
    obtain ⟨w, hw, e⟩ := (hy.snd.mono sub).mvt fun _ h => eq _ (sub h)
    have rw' := run_ord.uIcc_subset rs ht hw
    have hb' := hb _ (sub hw)
    rw [uIcc_of_le hs.2] at hw
    have ratio := M.ratio rs rw' hw.1
    rw [e]
    ctrop [ratio, ha', clock_len rs.1 ht.1, hb',
      M.mat_snd (p := (w, X w)) (M.lim rw'.1) (Y w)]
  have gap : dot (U K (0, X 0)) (Y 0) - dz K (s, X s) * (Y t).2 ≺ₚ 1 := by
    have e : dot (U K (0, X 0)) (Y 0) - dz K (s, X s) * (Y t).2 =
        -(dot (U K (s, X s)) (Y s) - dot (U K (0, X 0)) (Y 0))
        + g K (s, X s) * (Y s).1 - dz K (s, X s) * ((Y t).2 - (Y s).2) := by
      unfold U dot
      ring
    rw [e]
    ptrop [drift, hg, hb _ hs', hl, tail]
  have rp := pow_pos M.radius.pos 10
  have hp : 0 < dz K (s, X s) * (Y t).2 := by
    have hi' : dot (U K (0, X 0)) (Y 0) - dz K (s, X s) * (Y t).2 < r ^ 10 := by
      ctrop [gap, M.radius.fat, rp]
    linarith only [hi', hd]
  exact ⟨pos_of_mul_pos_right hp (by linarith only [hh]), by actrop [gap, rp, M.radius.fat, hd, hl]⟩

/-!
## Higher variations of the flow

At final radial scale B, steps B induce jets along the path at the
anisotropic scales (B, B/current radial scale). The same works backwards
for a regular final point. We also deduce the tangent estimate when the
endpoint is not regular.
-/

local notation "ballP" => VScale.poly.ball

def frame (x : Plane) (B : 𝓡) : Set Plane := ballP B ×ˢ ballP (B / x.1)

variable {x : Plane} {B : 𝓡}

lemma frame_zero : 0 ∈ frame x B :=
  ⟨VScale.poly.czero _, VScale.poly.czero _⟩

lemma frame_add : ∀ u ∈ frame x B, ∀ v ∈ frame x B, u + v ∈ frame x B := by
  simp only [frame, mem_prod, VScale.mem_ball, Prod.fst_add, Prod.snd_add]
  exact fun _ hu _ hv => ⟨VScale.le.cadd hu.1 hv.1, VScale.le.cadd hu.2 hv.2⟩

lemma frame_iff {y : Plane} : y ∈ frame x B ↔ y.1 ≼ₚ B ∧ y.2 ≼ₚ B / x.1 := by
  rw [frame, mem_prod, VScale.mem_ball, VScale.mem_ball, VScale.scalar, VScale.scalar]

lemma frame_weight {y} (hp : 0 < x.1) :
    y ∈ frame x B ↔ cmag (weightAt x y) ≼ₚ B := by
  rw [frame_iff]
  unfold weightAt
  constructor
  · intro h; actrop [h, hp]
  · intro h; exact ⟨by actrop [h], by actrop [h, hp]⟩

lemma subset_frame (hl : Limited x) (hp : 0 < x.1) : ballP B ⊆ frame x B := by
  intro y hy
  change cmag y ≼ₚ B at hy
  exact frame_iff.mpr ⟨by ptrop [hy], by ptrop [hy, hp, hl]⟩

lemma frame_one (hl : Limited x) (hb : B ≼ₚ x.1) : frame x B ⊆ ballP 1 := by
  intro y hy
  show cmag y ≼ₚ 1
  rw [cmag_prod]
  ptrop [frame_iff.mp hy, hl, hb]

private lemma frame_span (hp : 0 < x.1) (hb : 0 < B) :
    ∀ d ∈ frame x B, VSpan .poly (frame x x.1) (B / x.1) d := by
  intro d hd
  rw [← smul_inv_smul₀ (div_pos hb hp).ne' d]
  refine VSpan.smul (VScale.poly.refl _) (frame_iff.mpr ?_)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact ⟨by ctrop [hp, hb, frame_iff.mp hd], by ctrop [hp, hb, frame_iff.mp hd]⟩

variable {a b : 𝓡}

lemma Driver.wind_frame (D : Driver r K) (t) (hl : Limited x) (hp : 0 < x.1)
    (hb : 0 < B) (hs : B ≼ₚ x.1) :
    PositiveOrderJetBound (frame x B) (windAt K t) x (frame x B) := by
  have hz' : AvRegAt (fun y => dz K (t, y)) x :=
    (D.av_dz (p := (t, x)) hl).comp_map (.prod (.const t) .id)
  have hg : AvRegAt (fun y => g K (t, y)) x :=
    (D.av_g (p := (t, x)) hl).comp_map (.prod (.const t) .id)
  have sub := frame_one hl (VScale.poly.refl x.1)
  have hi : VJet .poly (frame x x.1) Prod.fst x x.1 :=
    vJet_fst (VScale.scalar.mpr (VScale.poly.refl _)) fun _ hd => hd.1
  have ha := hi.neg.mul ((hz'.jetNorm_ball .poly).mono_set sub)
  have hs' : B / x.1 ≼ₚ 1 := by ctrop [hs]
  -- Shrink both input/output steps by B/x.1.
  have hu := ha.offset.shrink_span (frame_span hp hb) hs'
  have hv := ((hg.jetNorm_ball .poly).mono_set sub).offset.shrink_span (frame_span hp hb) hs'
  rw [mul_one, div_mul_cancel₀ _ hp.ne'] at hu
  rw [mul_one] at hv
  exact hu.map.prod hv.map

lemma Passage.evolve (P : Passage r K X a b)
    {z z' : 𝓡 → Plane} (hn : NearlyInternalOn z (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, HasDerivAt z (z' t) t)
    (hi : z a ∈ frame (X a) B)
    (hf : ∀ t ∈ uIcc a b,
      z' t - dirDerivWithin univ (z t) (windAt K t) (X t) ∈ frame (X t) B) :
    ∀ t ∈ uIcc a b, z t ∈ frame (X t) B := by
  have hy : NearlyInternalOn (fun t => weightAt (X t) (z t)) (uIcc a b) :=
    hn.fst.prod ((P.ni.fst.mono P.time).mul hn.snd)
  have h := P.bound hy (fun t ht => P.evo_weight (P.time ht) (hd t ht))
    ((frame_weight (P.pos (P.time left_mem_uIcc))).mp hi)
    (fun t ht => (frame_weight (P.pos (P.time ht))).mp (hf t ht))
  exact fun t ht => (frame_weight (P.pos (P.time ht))).mpr (h t ht)

lemma Voyage.move_track (M : Voyage r K X) (ha : a ∈ clock) (ht : t ∈ clock) :
    move K a t (X a) = X t :=
  have h : CTraj (windAt K) X clock :=
    ⟨M.ni, fun _ hs => (M.deriv hs).hasDerivWithinAt⟩
  ((M.flow.good ha ht (mem_univ (X a))).eq
    (h.mono (clock_ord.uIcc_subset ha ht)) rfl right_mem_uIcc).symm

/-- Differentiated ODE on any such time interval. -/
lemma Driver.move_var (D : Driver r K) (ha : a ∈ clock) (hb : b ∈ clock) (x ds) :
    NearlyInternalOn (fun t => cds univ ds (move K a t) x) (uIcc a b) ∧
    ∀ t ∈ uIcc a b, HasDerivAt (fun t => cds univ ds (move K a t) x)
      (cds univ ds (fun q => windAt K t (move K a t q)) x) t := by
  have fam {s t} (sub : uIcc s t ⊆ clock) :=
    cds_traj (y := move K a) (F := fun u q => windAt K u (move K a u q))
      ((D.reg_move_joint ha).mono (prod_mono sub Subset.rfl))
      (fun q hq => ((D.flow.traj ha hq).mono sub).deriv) isOpen_univ (mem_univ x) ds
  have sub := clock_ord.uIcc_subset ha hb
  refine ⟨(fam sub).1, fun t ht => ?_⟩
  obtain ⟨l, u, h, nh, seg⟩ := exists_Icc_mem_subset_of_mem_nhds (Long.Transit.clock_mem (sub ht))
  rw [← uIcc_of_le (h.1.trans h.2)] at nh seg h
  exact ((fam seg).2.2 t h).hasDerivAt nh

/-- Anisotropic variational induction. -/
lemma Passage.move_frame (P : Passage r K X a b) (hp : 0 < B) (hs : B ≼ₚ (X b).1)
    (ht : t ∈ uIcc a b) :
    PositiveOrderJetBound (ballP B) (move K a t) (X a) (frame (X t) B) := by
  have ha := P.time left_mem_uIcc
  have hb := P.time right_mem_uIcc
  have hi : PositiveOrderJetBound (ballP B) (move K a a) (X a) (frame (X a) B) := by
    rw [show move K a a = fun q => q by funext; simp]
    exact PositiveOrderJetBound.id frame_zero (subset_frame (P.lim ha) (P.pos (P.time left_mem_uIcc)))
  have reg {s} (h : s ∈ uIcc a b) : RegularAt (move K a s) (X a) :=
    (P.regular_move ha (P.time h)).regAt univ_mem
  refine ⟨reg ht, fun ds hds hn => ?_⟩
  induction ds using (measure List.length).wf.induction generalizing t with
  | h ds ih =>
    obtain ⟨hz, hd⟩ := P.move_var ha hb (X a) ds
    -- Suffices: the forcing term is within frame.
    refine P.evolve hz hd (hi.maps ds hds hn) ?_ t ht
    intro s h
    have eq := P.move_track ha (P.time h)
    have hw : PositiveOrderJetBound (frame (X s) B)
      (windAt K s) (move K a s (X a)) (frame (X s) B) := by
      rw [eq]
      exact P.wind_frame s (P.lim (P.time h)) (P.pos (P.time h)) hp
        (by ctrop [hs, P.ratio right_mem_uIcc h])
    -- Only shorter lists needed: top-order derivative subtracted in the forcing.
    have hf := cds_comp_sub_mem (Q := frame (X s) B) (reg h) hw.reg
      frame_zero frame_add ds hds hn
      (fun es he ne lt => ih es lt h he ne)
      (fun es he ge _ => hw.maps es he (by rintro rfl; cases ge))
    rwa [eq] at hf

namespace Voyage

lemma move_inverse (M : Voyage r K X) (ht : t ∈ run) (h : 1 ≼ₚ (X t).1) :
    PositiveOrderJetBound (ballP 1) (move K t 0) (X t) (ballP 1) :=
  have hf : 1 ≼ₚ (X 0).1 := by ctrop [M.fat]
  (Passage.move_frame ((M.passage ht).reverse h) zero_lt_one hf right_mem_uIcc).mono
    (frame_one (M.lim clock₀) hf)

lemma tangent_up (M : Voyage r K X) (ht : t ∈ run) {u v}
    (hr : Round r (X 0) u) (hv : Limited v) (hs : Slope r u v)
    (ha : (X t).1 ≺ₚ 1) :
    let w := dirDerivWithin univ v (move K 0 t) (X 0)
    w.1 ≼ₚ 1 ∧ 0 < (X t).1 * w.2 ∧ 1 ≼ₐ (X t).1 * w.2 := by
  let z s := dirDerivWithin univ v (move K 0 s) (X 0)
  let Y s := weightAt (X s) (z s)
  have init : Y 0 = weightAt (X 0) v := by
    unfold Y z
    rw [show move K 0 0 = fun q => q by funext; simp, dirDerivWithin_id_univ]
  have sub := clock_ord.uIcc_subset clock₀ ht.1
  obtain ⟨hz, hd⟩ := M.move_var clock₀ ht.1 (X 0) [v]
  refine M.up (Y := Y) ht (hz.fst.prod ((M.ni.fst.mono sub).mul hz.snd)) ?_ ?_ ?_ ha
  · intro s hs'
    have cs := sub hs'
    have he := hd s hs'
    simp only [cds_singleton] at he
    have hg := (M.av_windAt (x := move K 0 s (X 0)) s).reg
    have hf := (M.regular_move clock₀ cs).regAt (x := X 0) univ_mem
    rw [hg.cdr.dirDerivWithin_after hf.cdr, M.move_track clock₀ cs] at he
    have hy := M.evo_weight cs he
    rw [sub_self, show weightAt (X s) 0 = 0 by ext <;> simp [weightAt]] at hy
    exact hy
  · rw [init, weightAt]
    ptrop [hv, M.lim clock₀]
  · rw [init]
    rcases (M.start hr hv).crossing hs (M.tiny_start ht ha) with h | h
    · exact ((M.side ht ha).not_gt h.2).elim
    · exact h.2.2

end Voyage

end HarmonicTransfer.Meridian.Neck

end

end OAI.MathematicalPhysics.NavierStokes
