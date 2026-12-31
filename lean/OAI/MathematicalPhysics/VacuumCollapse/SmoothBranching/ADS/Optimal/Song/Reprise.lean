module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Song.Price

/-!
# Quadratic parity at top order

Averaging over one traverse of the hemisphere (time π). Diagonal signs
are compared using moving tests and an anticommutator trick; off-diagonal
signs are removed by temporal integration by parts. No derivative loss:
only the equation and an L² bound are used for the top voice.

The principal diagonal test D of sign s is transported by free speed s;
the sign itself is a spectral projector for free Dirac. We cannot use D as
is: the genuinely perturbed principal generator would not commute even to
highest order. But after replacing D by a symmetrized product with the
speed-adjusted generator, the commutator reduces to one with the dispersion
(square), where we gain a full derivative. The order-zero terms in the
transport equation are then estimated against the free case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Song

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped InnerProductSpace ComplexConjugate Topology ContDiff Real
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open Ultra Set
local notation "ι" => Complex.I

section

/-! ### Notation -/

def form (A : Op) (x y : H) : ℂ := ⟪x,A y⟫_ℂ

lemma form_add (A B) (x y) : form (A+B) x y = form A x y + form B x y := inner_add_right ..
lemma form_sub (A B) (x y) : form (A-B) x y = form A x y - form B x y := inner_sub_right ..

variable {w : Beat} {m n p : ℕ} {t : Hy ℝ} {c : Clifford}

lemma Cheap.form {A : Hy Op} {x y : Hy H}
    (h : Cheap w m A) (k : Cheap w n x) (l : Cheap w p y) :
    Cheap w (n+(m+p)) (form A x y) :=
  k.inner (h.app l)

def reflect : Op := -W

lemma refl_twice (x) : reflect (reflect x) = x := by
  rw [reflect,op_neg,op_neg,map_neg,neg_neg,W_twice]

lemma refl_sq : reflect * reflect = 1 :=
  ContinuousLinearMap.ext refl_twice

lemma refl_inner (x y) : ⟪reflect x, reflect y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [reflect,op_neg,op_neg,inner_neg_left,inner_neg_right,neg_neg,W_inner]

lemma refl_form (A x y) :
    form (reflect*A*reflect) x y = form A (reflect x) (reflect y) := by
  rw [form,op_mul,op_mul,← refl_inner,refl_twice]; rfl

variable [S3.Peter] {f : Hy Key}

lemma refl_up : U π = reflect := U_pi
lemma refl_dn : U (-π) = reflect := by
  calc
    _ = U (-π) * (reflect*reflect) := by rw [refl_sq,mul_one]
    _ = _ := by rw [← mul_assoc,← refl_up,U_mul,neg_add_cancel,U_zero,one_mul]

lemma refl_J : reflect * J = J * reflect := refl_up ▸ UJ π
lemma refl_R (i) : reflect * R i = R i * reflect := refl_up ▸ UR π i
lemma refl_P (c) : reflect * P c = P c * reflect := refl_up ▸ (PU c π).symm

lemma KeyOK.close (h : KeyOK w c f t) : Nice w 1 ((f:Key).C t - P c) :=
  (h.shift.nice.add h.movB.nice).eq (.of_forall (sub_add_sub_cancel ..))

/-! ### Free parity -/

structure Trail where
  y : ℝ → H
  z : ℝ → H
  high : ℝ → H

structure Walk (w : Beat) (v : Hy Trail) (t : Hy ℝ) : Prop where
  cheap : Cheap w 1 ((v:Trail).y t)
  dy : Ev (HasDerivAt (v:Trail).y ((v:Trail).z t) t)
  jy : Ev (J ((v:Trail).high t) = (v:Trail).y t)

def force (f : Key) (v : Trail) (t) := v.z t + ι • f.C t (v.high t)

structure Sings (w : Beat) (f : Hy Key) (v : Hy Trail) (t : Hy ℝ) : Prop extends Walk w v t where
  error : Cheap w 2 (force f v t)

def weak (c : Clifford) (v : Trail) (t) := J (v.z t) + ι • P c (v.y t)

structure Lead (w : Beat) (c : Clifford) (v : Hy Trail) (t : Hy ℝ) : Prop extends Walk w v t where
  error : Cheap w 2 (weak c v t)

variable {u v : Hy Trail}

lemma Walk.dom (h : Walk w v t) : Ev ((v:Trail).y t ∈ range J) :=
  h.jy.mono fun j => ⟨_,j⟩

lemma Walk.low (h : Walk w v t) : Cheap w 1 (J ((v:Trail).high t)) :=
  h.cheap.eq (h.jy.mono Eq.symm)

lemma Sings.lead (h : Sings w f v t) (k : KeyOK w c f t) : Lead w c v t := by
  refine ⟨h.toWalk,?_⟩
  have d := (saveJ.mul k.close).apply h.toWalk.low
  refine (((cheap_const J).app h.error).sub (d.smul ι)).eq ?_
  filter_upwards [h.jy] with _ j
  rw [force,weak,map_add,map_smul,mul_sub,← PJ,op_sub,op_mul,op_mul,j,smul_sub]
  abel

def turn (v : Trail) : Trail where
  y t := reflect (v.y (t+π))
  z t := reflect (v.z (t+π))
  high t := reflect (v.high (t+π))

def gap (v : Trail) : Trail where
  y t := v.y t - (turn v).y t
  z t := v.z t - (turn v).z t
  high t := v.high t - (turn v).high t

omit [S3.Peter] in
lemma act_deriv (A : Op) {y : ℝ → H} {x t} (h : HasDerivAt y x t) :
    HasDerivAt (fun s => A (y s)) (A x) t :=
  (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ h

lemma lead_turn (h : Lead w c v (t+π)) : Lead w c (turn v) t := by
  have r : Cheap w 0 reflect := cheap_const _
  refine ⟨⟨r.app h.cheap,h.dy.mono fun d => act_deriv reflect ?_,?_⟩,
    (r.app h.error).eq (.of_forall ?_)⟩
  · exact d.comp_add_const
  · filter_upwards [h.jy] with _ j
    dsimp only [turn]
    rw [← op_mul,← refl_J,op_mul,j]
  · intro
    dsimp only [turn,weak]
    rw [map_add,map_smul,← op_mul,refl_J,op_mul,← op_mul reflect,refl_P,op_mul]

lemma lead_gap (h : Lead w c v t) (h' : Lead w c v (t+π)) : Lead w c (gap v) t := by
  have k := lead_turn h'
  refine ⟨⟨h.cheap.sub k.cheap,(h.dy.and k.dy).mono fun d => d.1.sub d.2,?_⟩,
    (h.error.sub k.error).eq (.of_forall ?_)⟩
  · filter_upwards [h.jy,k.jy] with _ j l
    dsimp only [gap]; rw [map_sub,j,l]
  · intro; dsimp only [gap,weak]
    rw [map_sub,map_sub,smul_sub,sub_add_sub_comm]

def proj (c : Clifford) (s : ℝ) : Op := (2⁻¹ : ℂ) • (1 + (s:ℂ) • P c)

def Signed (s : ℝ) := s = 1 ∨ s = -1

omit [S3.Peter] in
lemma Signed.sq {s} (h : Signed s) : (s:ℂ)*(s:ℂ) = 1 := by
  rcases h with rfl|rfl <;> simp

lemma proj_sum (c) : proj c 1 + proj c (-1) = 1 := by
  simp only [proj,Complex.ofReal_neg,neg_smul]
  rw [← smul_add,add_add_add_comm,add_neg_cancel,add_zero,← two_smul ℂ,smul_smul]
  norm_num

def Diag (c : Clifford) (s : ℝ) (A : Op) :=
  P c * A = (s:ℂ) • A ∧ A * P c = (s:ℂ) • A

variable {s : ℝ}

lemma proj_diag (c) (hs : Signed s) : Diag c s (proj c s) := by
  constructor <;>
    simp only [proj,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,PP] <;>
    rw [smul_comm (s:ℂ),smul_add (s:ℂ),smul_smul (s:ℂ),hs.sq,one_smul,add_comm]

def short (t τ : Hy ℝ) := Ev ((τ:ℝ) ∈ Icc t (t+π))

omit [S3.Peter] in
lemma short_start (t : Hy ℝ) : short t t :=
  .of_forall ⟨le_rfl,le_add_of_nonneg_right Real.pi_pos.le⟩

omit [S3.Peter] in
lemma short_end (t : Hy ℝ) : short t (t+π) :=
  .of_forall ⟨le_add_of_nonneg_right Real.pi_pos.le,le_rfl⟩

lemma echo_deriv {v : Trail} (hs : Signed s) (c : Clifford) (t τ : ℝ)
    (dy : HasDerivAt v.y (v.z τ) τ) :
    HasDerivAt (fun r => proj c s (U (-s*(r-t)) (J (v.y r))))
      (proj c s (U (-s*(τ-t)) (weak c v τ))) τ := by
  have dd : HasDerivAt (fun r => -s*(r-t)) (-s) τ := by
    simpa only [mul_one] using (((hasDerivAt_id' τ).sub_const t).const_mul (-s))
  have d := act_deriv (proj c s) (travel_deriv dd (act_deriv J dy) _ rfl)
  refine d.congr_deriv ?_
  rw [Complex.ofReal_neg,neg_mul_neg,map_add,map_smul,
    weak,map_add,map_add,map_smul,map_smul]

  rw [← op_mul _ (P c),← PU,op_mul,← op_mul _ (P c),
    (proj_diag c hs).2,op_smul,smul_smul,mul_comm ι,add_comm]

lemma echo (h : ∀ τ : Hy ℝ, short t τ → Lead w c v τ) :
    Cheap w 2 (J ((gap v).y t)) := by
  have r (s) (hs : Signed s) : Cheap w 2 (proj c s (J ((gap v).y t))) := by
    let F : Hy (ℝ → H) := fun τ => proj c s (U (-s*(τ-t)) (J ((v:Trail).y τ)))
    have b : Cheap w 2 (F (t+π) - F t) :=
      cheap_period F fun τ ht => ⟨_,
        (h _ ht).dy.mono (echo_deriv hs c _ τ),
        (cheap_const _).app ((cheapU _).app (h _ ht).error)⟩
    have e : U (-s*π) = reflect := by
      rcases hs with rfl|rfl
      · rw [neg_one_mul,refl_dn]
      · rw [neg_neg,one_mul,refl_up]
    refine b.neg.eq (.of_forall ?_)
    intro; dsimp only [F,gap,turn]
    rw [neg_sub,sub_self,mul_zero,U_zero,op_one,add_sub_cancel_left,e,← op_mul reflect,
      refl_J,op_mul,map_sub,map_sub]
  exact ((r 1 (.inl rfl)).add (r (-1) (.inr rfl))).eq
    (.of_forall (by intro; rw [← op_add,proj_sum,op_one]))

lemma parity_low (h : Lead w c u t) (k : Lead w c u (t+π))
    (a : ∀ τ : Hy ℝ, short t τ → Lead w c v τ)
    (e : Ev ((u:Trail).z = (v:Trail).y)) :
    Cheap w 2 ((gap u).y t) := by
  have d : Cheap w 2 (J ((gap u).z t)) := by
    apply (echo a).eq
    filter_upwards [e] with _ eq
    dsimp only [gap,turn]; rw [eq]
  refine ((cheap_const (P c)).app (((lead_gap h k).error.sub d).smul (-ι))).eq
    (.of_forall ?_)
  intro; rw [weak,add_sub_cancel_left,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,P_twice]

/-! ### Diagonal transport -/

/-- Transport criterion. -/
structure Keeps (w : Beat) (f : Hy Key) (A : Hy Path) (t : Hy ℝ) : Prop where
  cheap : Cheap w 1 (A t)
  defect : Save w 2 (star ((f:Key).C t) * A t - A t * (f:Key).C t)
  equation : ∃ D E : Hy Op, Ev (Grad (star ((f:Key).C t) * A t) D) ∧
    Ev (Motion t A E) ∧ Cheap w 2 ((E:Op) + ι • (D:Op))

def charge (A : Path) (v : Trail) (t : ℝ) : ℂ :=
  form (A t) (v.y t) (v.y t)

lemma charge_deriv {t : ℝ} {v : Trail} {A : Path} {f : Key} {D E}
    (y : HasDerivAt v.y (v.z t) t) (j : J (v.high t) = v.y t)
    (d : Grad (star (f.C t) * A t) D) (m : Motion t A E) :
    HasDerivAt (charge A v) (
      form (A t) (force f v t) (v.y t) +
      form (A t) (v.y t) (force f v t) +
      form (E + ι • D) (v.y t) (v.y t) +
      ι • form (star (f.C t)*A t - A t*f.C t) (v.y t) (v.high t)) t := by
  have z : ⟪f.C t (v.high t), A t (v.y t)⟫_ℂ =
      ⟪v.y t, star (f.C t) (A t (v.high t)) + D (v.y t)⟫_ℂ := by
    rw [op_left,← j,← op_mul,← op_mul,d.left,op_mul,
      op_right,J_star,op_add,op_mul,op_mul]
  refine (inner_deriv y (m ⟨_,j⟩ y)).congr_deriv ?_
  simp only [form,force,map_add,map_smul,op_add,op_smul,op_sub,op_mul,inner_add_left,
    inner_add_right,inner_sub_right,inner_smul_left,inner_smul_right,z,
    Complex.conj_I,smul_eq_mul,mul_sub,mul_add,neg_mul]
  abel

lemma Keeps.local_deriv {A : Hy Path} (k : Keeps w f A t) (h : Sings w f v t) :
    ∃ d : Hy ℂ, Ev (HasDerivAt (charge A v) d t) ∧ Cheap w 4 d := by
  obtain ⟨_,_,d,e,b⟩ := k.equation
  have b₁ := k.cheap.form h.error h.cheap
  have b₂ := k.cheap.form h.cheap h.error
  have b₃ := b.form h.cheap h.cheap
  have b₄ := (h.cheap.inner (k.defect.apply h.toWalk.low)).smul ι
  refine ⟨_,?_,((b₁.add b₂).add b₃).add b₄⟩
  filter_upwards [h.dy,h.jy,d,e] with _ dy j grad motion
  exact charge_deriv dy j grad motion

lemma Diag.carry {M} (h : Diag c s M) (t) : Diag c s (carry t M) := by
  unfold Song.carry
  constructor
  · rw [← mul_assoc,← mul_assoc, PU,mul_assoc _ (P c),h.1,mul_smul_comm,smul_mul_assoc]
  · rw [mul_assoc,← PU,← mul_assoc,mul_assoc _ M,h.2,mul_smul_comm,smul_mul_assoc]

def chord (s : ℝ) (B M : Op) : Op :=
  ((s:ℂ)/2) • (B*M+M*B)

lemma Diag.chord {M} (h : Diag c s M) (hs : Signed s) : chord s (P c) M = M := by
  rw [Song.chord,h.1,h.2,← two_smul ℂ,smul_smul,div_mul_cancel₀ _ (by norm_num),
    smul_smul,hs.sq,one_smul]

def test (s : ℝ) (f : Key) (D : Path) (t : ℝ) :=
  f.S t * chord s (f.B t) (D t)

omit [S3.Peter] in
lemma chord_comm (s C B M) :
    ⁅C-B,chord s B M⁆ + ((s:ℂ)/2) • ⁅B*B-1,M⁆ = ⁅C,chord s B M⁆ := by
  simp only [chord,Ring.lie_def,smul_mul_assoc,mul_smul_comm,← smul_sub,← smul_add,
    mul_sub,sub_mul,mul_add,add_mul,mul_assoc,mul_one,one_mul]
  congr 1
  abel

lemma test_save {D : Hy Path} (h : KeyOK w c f t) (g : Good w 1 (D t)) (s) :
    Save w 2 (star ((f:Key).C t)*test s f D t - test s f D t*(f:Key).C t) := by
  let Q : Hy Op := chord s ((f:Key).B t) (D t)
  have q : Good w 1 Q :=
    ((h.goodB.mul g).add (g.mul h.goodB)).smul _
  have i : Save w 2 ⁅(f:Key).C t,(Q:Op)⁆ :=
    ((h.shift.test q).add ((h.pureB.test g).smul _)).eq (.of_forall (chord_comm s ..))
  have b : Cheap w 0 ((f:Key).S t) :=
    (h.movS.nice.cheap.down.add (cheap_const 1)).eq (.of_forall (sub_add_cancel ..))
  have a := h.sym.mul q.nice
  have d := b.lsave i
  refine (a.add d).eq (.of_forall ?_)
  intro
  rw [Ring.lie_def,sub_mul,mul_sub,mul_assoc,mul_assoc,sub_add_sub_cancel,
    ← mul_assoc _ (Q:Op)]
  rfl

omit [S3.Peter] in
lemma chord_sub (s B P M) :
    chord s (B-P) M = chord s B M - chord s P M := by
  rw [chord,chord,chord,mul_sub,sub_mul,sub_add_sub_comm,smul_sub]

lemma test_close {D : Hy Path} (h : KeyOK w c f t) (hs : Signed s)
    (d : Ev (∀ r : ℝ, Diag c s (D r))) (g : Moving w 1 t D) :
    Moving w 2 t (fun r => test s f D r - D r) := by
  let Q : Hy Path := fun r => chord s ((f:Key).B r) (D r)
  have a : Moving w 2 t (fun r => Q r - D r) := by
    refine (((h.movB.mul g).add (g.mul h.movB)).smul ((s:ℂ)/2)).eq ?_
    filter_upwards [d] with _ e
    funext r
    rw [← chord,chord_sub,(e r).chord hs]
  have b : Moving w 1 t Q :=
    (a.down.add g).eq (.of_forall (funext fun _ => sub_add_cancel ..))
  refine ((h.movS.mul b).add a).eq (.of_forall ?_)
  intro; funext r
  rw [sub_mul,one_mul,sub_add_sub_cancel]; rfl

lemma motion_recover {A D : Path} {F E t} (m : Motion t (fun r => A r - D r) F)
    (g : Motion t D E) : Motion t A (F+E) := by
  simpa only [sub_add_cancel] using m.add g

def tide (s t : ℝ) (M : Op) (r : ℝ) := carry (s*(r-t)) M

lemma tide_keeps {r : Hy ℝ} {M : Hy Op} (hs : Signed s)
    (g : Good w 1 M) (m : Ev (Diag c s M)) (h : KeyOK w c f r) (t : Hy ℝ) :
    Keeps w f (test s f (tide s t M)) r ∧
    Cheap w 2 (test s f (tide s t M) r - tide s t M r) := by
  let D : Hy Path := tide s t M
  let A : Hy Path := test s f D
  have d : Good w 1 (D r) := g.carry _
  have p : Ev (∀ τ : ℝ, Diag c s (D τ)) := m.mono fun i _ => i.carry _
  obtain ⟨X,bx,x⟩ := d.nice.grad
  have motion : Ev (Motion r D (((s:ℂ)*-ι) • (X:Op))) := by
    filter_upwards [x] with _ e
    apply carry_motion (f := fun τ => s*(τ-(t:ℝ))) _ e
    simpa only [mul_one] using (((hasDerivAt_id' (r:ℝ)).sub_const (t:ℝ)).const_mul s)
  have a : Moving w 2 r (fun τ => A τ - D τ) :=
    test_close h hs p ⟨d.nice,_,bx.smul _,motion⟩
  have k : Nice w 1 (A r) :=
    (a.nice.down.add d.nice).eq (.of_forall (sub_add_cancel ..))
  refine ⟨⟨k.cheap,test_save h d s,?_⟩,a.nice.cheap⟩
  have q : Nice w 2 (star ((f:Key).C r)*A r - (s:ℂ) • D r) := by
    have b := h.close.star.mul k
    have e := (goodP c).nice.mul a.nice
    refine (b.add e).eq ?_
    filter_upwards [p] with _ i
    rw [star_sub,P_star,sub_mul,mul_sub,(i _).1,sub_add_sub_cancel]

  obtain ⟨Y,by',y⟩ := q.grad
  obtain ⟨Z,bz,z⟩ := a.motion
  refine ⟨(Y:Op)+(s:ℂ) • (X:Op), (Z:Op)+((s:ℂ)*-ι) • (X:Op), ?_, ?_, ?_⟩
  · filter_upwards [y,x] with _ e j
    simpa only [sub_add_cancel] using e.add (j.smul (s:ℂ))
  · filter_upwards [z,motion] with _ e j
    exact motion_recover e j
  · refine (bz.add (by'.smul ι)).eq (.of_forall ?_)
    intro; dsimp only
    rw [smul_add,smul_smul,mul_neg,mul_comm ι,neg_smul,add_add_add_comm (Z:Op),
      neg_add_cancel,add_zero]

lemma tide_start (s t M) : tide s t M t = M := by
  simp [tide,carry,U_zero]

lemma tide_end (hs : Signed s) (t M) : tide s t M (t+π) = reflect*M*reflect := by
  rw [tide,add_sub_cancel_left,carry]
  rcases hs with rfl|rfl
  · rw [one_mul,refl_up,refl_dn]
  · rw [neg_one_mul,neg_neg,refl_up,refl_dn]

def diffForm (v : Trail) (M : Op) (t) :=
  form M (v.y t) (v.y t) - form M ((turn v).y t) ((turn v).y t)

lemma diag_est {M : Hy Op}
    (k : ∀ r : Hy ℝ, short t r → KeyOK w c f r)
    (h : ∀ r : Hy ℝ, short t r → Sings w f v r)
    (hs : Signed s) (g : Good w 1 M) (m : Ev (Diag c s M)) :
    Cheap w 4 (diffForm v M t) := by
  let D : Hy Path := tide s t M
  let A : Hy Path := test s f D
  have p : Cheap w 4 (charge A v (t+π) - charge A v t) :=
    cheap_period _ fun r hr => (tide_keeps hs g m (k r hr) t).1.local_deriv (h r hr)
  have b (r : Hy ℝ) (hr : short t r) : Cheap w 4 (charge A v r - charge D v r) :=
    ((tide_keeps hs g m (k r hr) t).2.form (h r hr).cheap (h r hr).cheap).eq
      (.of_forall (form_sub ..))
  refine (((b _ (short_end t)).sub p).sub (b _ (short_start t))).eq (.of_forall ?_)
  intro
  rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_left]
  dsimp only [charge,D]
  rw [tide_start,tide_end hs,refl_form]
  rfl

/-! ### Off-diagonal integration by parts -/

def FormMotion (t : ℝ) (N : Path) (E : Op) : Prop :=
  ∀ ⦃x y : ℝ → H⦄ ⦃a b⦄, HasDerivAt x a t → HasDerivAt y b t →
    x t ∈ range J → y t ∈ range J →
    HasDerivAt (fun r => form (N r) (x r) (y r))
      (form (N t) a (y t) + form (N t) (x t) b + form E (x t) (y t)) t

lemma Motion.formMotion {t : ℝ} {N E} (h : Motion t N E) : FormMotion t N E := by
  intro x y a b dx dy _ yr
  refine (inner_deriv dx (h yr dy)).congr_deriv ?_
  rw [inner_add_right,add_comm ⟪_, E _⟫_ℂ,← add_assoc]; rfl

def adj (N : Path) (r : ℝ) := star (N r)

omit [S3.Peter] in
lemma star_form (A x y) : form (star A) x y = conj (form A y x) := by
  rw [form,form,inner_conj_symm,op_left]

lemma FormMotion.adj {t : ℝ} {N E} (h : FormMotion t N E) : FormMotion t (adj N) (star E) := by
  intro x y a b dx dy xr yr
  simp only [Song.adj,star_form,← map_add]
  rw [add_comm (form (N t) _ a)]
  exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt _ (h dy dx yr xr)

def Anti (c : Clifford) (A : Op) : Prop := A * P c = -(P c * A)

structure Cross (w : Beat) (c : Clifford) (N : Hy Path) (t : Hy ℝ) : Prop where
  nice : Nice w 1 (N t)
  anti : Ev (Anti c (N t))
  motion : ∃ E : Hy Op, Cheap w 1 E ∧ Ev (FormMotion t N E)

lemma Anti.star {A} (h : Anti c A) : Anti c (star A) := by
  have d := congrArg Star.star h
  rw [star_mul,P_star,star_neg,star_mul,P_star] at d
  rw [Anti,d,neg_neg]

variable {N : Hy Path}

lemma Cross.adj (h : Cross w c N t) : Cross w c (adj N) t :=
  let ⟨E,b,e⟩ := h.motion
  ⟨h.nice.star, h.anti.mono Anti.star,
    star (E:Op), b.star, e.mono FormMotion.adj⟩

lemma make_cross (h : Moving w 1 t N) (a : Ev (Anti c (N t))) : Cross w c N t :=
  let ⟨E,b,e⟩ := h.motion
  ⟨h.nice,a,E,b,e.mono Motion.formMotion⟩

def heat (N : Path) (v u : Trail) (r) := form (N r) (v.y r) (J (u.y r))

lemma heat_deriv {N : Path} {t : ℝ} {E D} {v u : Trail}
    (h : FormMotion t N E) (g : Grad (N t) D) (a : Anti c (N t))
    (dv : HasDerivAt v.y (v.z t) t) (du : HasDerivAt u.y (u.z t) t)
    (dom : v.y t ∈ range J) :
    HasDerivAt (heat N v u)
      ((2*ι)*form (P c * N t) (v.y t) (u.y t) + (
        form (N t) (weak c v t) (u.y t) +
        form (N t) (v.y t) (weak c u t) +
        form D (J (v.z t)) (J (u.y t)) +
        form E (v.y t) (J (u.y t)))) t := by
  refine (h dv (act_deriv J du) dom ⟨_,rfl⟩).congr_deriv ?_
  have d x y : ⟪x,N t (J y)⟫_ℂ = ⟪J x,N t y⟫_ℂ + ⟪J x,D (J y)⟫_ℂ := by
    rw [← op_mul,g.left,op_mul,op_right,J_star,op_add,op_mul,inner_add_right]
  simp only [form,weak,inner_add_left,map_add,inner_add_right,
    map_smul,inner_smul_left,inner_smul_right,Complex.conj_I,op_mul]
  rw [d,op_left (P c),P_star,← op_mul (N t) (P c),a,op_neg,op_mul,inner_neg_right,
    mul_neg,neg_mul,mul_assoc,two_mul]
  abel

structure Slip (w : Beat) (t : Hy ℝ) (g : Hy (ℝ → ℂ)) (z : Hy ℂ) : Prop where
  cheap : Cheap w 4 (g t)
  approx : ∃ e : Hy ℂ, Cheap w 4 e ∧ Ev (HasDerivAt g ((2*ι)*(z:ℂ) + (e:ℂ)) t)

lemma Lead.slow (h : Lead w c v t) : Cheap w 1 (J ((v:Trail).z t)) :=
  (h.error.down.sub (((cheap_const (P c)).app h.cheap).smul ι)).eq
    (.of_forall (add_sub_cancel_right ..))

lemma slip_heat (p : Cross w c N t) (h : Lead w c v t) (k : Lead w c u t)
    (l : Cheap w 2 (J ((u:Trail).y t))) :
    Slip w t (heat N v u) (form (P c * N t) ((v:Trail).y t) ((u:Trail).y t)) := by
  obtain ⟨_,b,e⟩ := p.motion
  obtain ⟨_,a,d⟩ := p.nice.grad
  have b₁ := p.nice.cheap.form h.error k.cheap
  have b₂ := p.nice.cheap.form h.cheap k.error
  have b₃ := a.form h.slow l
  have b₄ := b.form h.cheap l
  refine ⟨p.nice.cheap.form h.cheap l,_,((b₁.add b₂).add b₃).add b₄,?_⟩
  filter_upwards [e,d,p.anti,h.dy,k.dy,h.toWalk.dom] with _ motion grad anti dv du dom
  exact heat_deriv motion grad anti dv du dom

section
omit [S3.Peter]
variable {g h : Hy (ℝ → ℂ)} {x y : Hy ℂ}

lemma Slip.add (a : Slip w t g x) (b : Slip w t h y) :
    Slip w t (fun r => g r + h r) ((x:ℂ)+(y:ℂ)) := by
  obtain ⟨_,d,z⟩ := a.approx
  obtain ⟨_,e,u⟩ := b.approx
  refine ⟨a.cheap.add b.cheap,_,d.add e,?_⟩
  filter_upwards [z,u] with _ p q
  rw [mul_add,add_add_add_comm]
  exact p.add q

lemma Cheap.conj (a : Cheap w m x) : Cheap w m (conj (x:ℂ)) :=
  cheap_of a (.of_forall (Complex.norm_conj _).le)

lemma Slip.conj (a : Slip w t g x) : Slip w t (fun r => conj (g r)) (-conj (x:ℂ)) := by
  obtain ⟨_,b,z⟩ := a.approx
  refine ⟨a.cheap.conj,_,b.conj,?_⟩
  filter_upwards [z] with _ d
  refine (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt _ d).congr_deriv ?_
  change starRingEnd ℂ _ = _
  rw [map_add,map_mul,map_mul,map_ofNat,Complex.conj_I,mul_neg,mul_neg,neg_mul]

lemma Slip.change (a : Slip w t g x) (b : Cheap w 4 ((y:ℂ)-(x:ℂ))) : Slip w t g y := by
  obtain ⟨_,d,z⟩ := a.approx
  refine ⟨a.cheap,_,d.sub (b.smul (2*ι)),?_⟩
  filter_upwards [z] with _ p
  refine p.congr_deriv ?_
  rw [smul_eq_mul,mul_sub]; abel

lemma Slip.eq (a : Slip w t g x) (e : Ev ((x:ℂ)=y)) : Slip w t g y :=
  a.change (cheap_zero.eq (e.mono fun z => (sub_eq_zero.mpr z.symm).symm))
end

def slips (N : Path) (v : Trail) (r) :=
  heat N v (gap v) r + conj (heat (adj N) (turn v) (gap v) r)

lemma slip_gap (p : Cross w c N t) (h : ∀ r : Hy ℝ, short t r → Lead w c v r) :
    Slip w t (slips N v) (diffForm v (P c * N t) t) := by
  have y := h _ (short_start t)
  have z := h _ (short_end t)
  have k := lead_gap y z
  have l := echo h
  refine ((slip_heat p y k l).add (slip_heat p.adj (lead_turn z) k l).conj).eq ?_
  filter_upwards [p.anti] with _ a
  rw [← star_form,adj,star_mul,P_star,star_star,a]
  dsimp only [diffForm,gap,form]
  rw [op_neg,inner_neg_right,neg_neg,map_sub,inner_sub_right,inner_sub_left,sub_add_sub_cancel]

/-! ### Combining the signs -/

def block (c : Clifford) (s r : ℝ) (M : Op) := proj c s * M * proj c r

def off (c : Clifford) (M : Path) (t : ℝ) :=
  block c 1 (-1) (M t) - block c (-1) 1 (M t)

lemma left_block (hs : Signed s) (c r M) :
    P c * block c s r M = (s:ℂ) • block c s r M := by
  rw [block,← mul_assoc,← mul_assoc,(proj_diag c hs).1,smul_mul_assoc,smul_mul_assoc]

lemma right_block (hs : Signed s) (c r M) :
    block c r s M * P c = (s:ℂ) • block c r s M := by
  rw [block,mul_assoc,(proj_diag c hs).2,mul_smul_comm]

lemma off_anti (c M t) : Anti c (off c M t) := by
  have a : Signed 1 := .inl rfl
  have b : Signed (-1) := .inr rfl
  rw [Anti,off,sub_mul,mul_sub,left_block a,left_block b,right_block a,right_block b,
    Complex.ofReal_neg,neg_smul,neg_smul]
  abel

lemma blocks (c M t) :
    M t - P c * off c M t = block c 1 1 (M t) + block c (-1) (-1) (M t) := by
  have a : Signed 1 := .inl rfl
  have b : Signed (-1) := .inr rfl
  rw [off,mul_sub,left_block a,left_block b,Complex.ofReal_neg,Complex.ofReal_one,
    one_smul,neg_one_smul]
  unfold block
  nth_rw 1 [← one_mul (M t), ← mul_one (1 * M t)]
  rw [← proj_sum c]
  simp only [mul_add,add_mul]; abel

lemma good_proj (c s) : Good w 0 (proj c s) :=
  (pure_one.good.add ((goodP c).smul _)).smul _

variable {M : Hy Path}

lemma moving_block (h : Moving w 1 t M) (c s r) :
    Moving w 1 t (fun τ => block c s r (M τ)) :=
  (((good_proj c s).nice.move t).mul h).mul ((good_proj c r).nice.move t)

lemma moving_cross (h : Moving w 1 t M) (c) : Cross w c (off c M) t :=
  make_cross ((moving_block h c 1 (-1)).sub (moving_block h c (-1) 1)) (.of_forall (off_anti ..))

lemma slip_diffForm
    (k : ∀ r : Hy ℝ, short t r → KeyOK w c f r)
    (h : ∀ r : Hy ℝ, short t r → Sings w f v r)
    (g : Good w 1 (M t)) (m : Moving w 1 t M) :
    Slip w t (slips (off c M) v) (diffForm v (M t) t) := by
  have d s (hs : Signed s) : Cheap w 4 (diffForm v (block c s s (M t)) t) :=
    diag_est k h hs (((good_proj c s).mul g).mul (good_proj c s))
      (.of_forall ⟨left_block hs ..,right_block hs ..⟩)
  apply (slip_gap (moving_cross m c) fun r hr => (h _ hr).lead (k _ hr)).change
  refine ((d 1 (.inl rfl)).add (d (-1) (.inr rfl))).eq (.of_forall ?_)
  intro; dsimp only [diffForm]
  rw [sub_add_sub_comm,← form_add,← form_add,← blocks,form_sub,form_sub,sub_sub_sub_comm]

lemma slip_pair
    (k : ∀ r : Hy ℝ, short t r → KeyOK w c f r)
    (h : ∀ r : Hy ℝ, short t r → Sings w f v r)
    (g : Good w 1 (M t)) (m : Moving w 1 t M)
    (odd : Cheap w 2 (reflect * M t * reflect + M (t+π))) :
    Slip w t (slips (off c M) v) (charge M v t + charge M v (t+π)) := by
  apply (slip_diffForm k h g m).change
  have b := (h _ (short_end t)).cheap
  refine (odd.form b b).eq (.of_forall ?_)
  intro; rw [form_add,refl_form]
  dsimp only [charge,diffForm,turn]; abel

def coda (g : ℝ → ℂ) (t : ℝ) : ℝ := ((2*ι)⁻¹ * g t).re

omit [S3.Peter] in
lemma Cheap.re {x : Hy ℂ} (h : Cheap w n x) : Cheap w n (x:ℂ).re :=
  cheap_of h (.of_forall (Complex.abs_re_le_norm _))

omit [S3.Peter] in
lemma Slip.finish {g : Hy (ℝ → ℂ)} {x : Hy ℂ} {r : Hy ℝ}
    (h : Slip w t g x) (b : Cheap w 4 ((r:ℝ)-(x:ℂ).re)) :
    Ev (DifferentiableAt ℝ (coda g) t) ∧ |coda g t| ≲ (w.ε:ℝ)^4 ∧
      |(r:ℝ)-deriv (coda g) t| ≲ (w.ε:ℝ)^4 := by
  obtain ⟨e,k,d⟩ := h.approx
  let a := (2*ι)⁻¹

  have df : Ev (HasDerivAt (coda g) ((x:ℂ).re + (a*(e:ℂ)).re) t) := by
    filter_upwards [d] with _ i
    have p := i.const_mul a
    have q : a * (2*ι) = 1 := inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    rw [mul_add,← mul_assoc,q,one_mul] at p
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ p
  refine ⟨df.mono (fun i => i.differentiableAt),(h.cheap.smul a).re,?_⟩
  change Cheap w 4 ((r:ℝ)-deriv (coda g) t)
  refine (b.sub (k.smul a).re).eq ?_
  filter_upwards [df] with _ i; rw [i.deriv,sub_sub,smul_eq_mul]

/-! ### Substituting lower spatial derivatives -/

lemma approx_high (k : KeyOK w c f t) (h : Sings w f u t) (d : Cheap w 1 ((u:Trail).z t)) :
    Cheap w 2 ((u:Trail).high t - ι • P c ((u:Trail).z t)) := by
  let x : Hy H := (u:Trail).high t
  let y : Hy H := (f:Key).C t x
  let D : Hy Op := (f:Key).C t - P c
  have b : Cheap w 2 ((y:H) - ι • (u:Trail).z t) :=
    (h.error.smul (-ι)).eq (.of_forall (by
      intro; rw [force,smul_add,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,
        one_smul,neg_smul,add_comm,← sub_eq_add_neg]))
  have cy : Cheap w 1 y :=
    (b.down.add (d.smul ι)).eq (.of_forall (sub_add_cancel ..))
  have small : ‖(D:Op)‖ ≺ 1 :=
    Bound.trans_strict (by simpa only [pow_one] using k.close.cheap.bound) w.tiny

  have rel : Ev ((y:H)-(D:Op) x = P c x) := .of_forall (sub_sub_cancel ..)
  have cx : Cheap w 1 x := by
    apply cheap_of (cy.bound.const_mul 2)
    filter_upwards [rel,small.lt_mul (by norm_num : (0:ℝ)<1/2)] with _ e p
    rw [abs_norm,abs_one,mul_one] at p
    have q := (norm_sub_le ..).trans (add_le_add (le_refl ‖(y:H)‖)
      (((D:Op).le_opNorm x).trans (mul_le_mul_of_nonneg_right p.le (norm_nonneg _))))
    rw [e,P_norm] at q
    linarith only [q]
  have cd : Cheap w 2 ((D:Op) x) := k.close.cheap.app cx
  refine ((cheap_const (P c)).app (b.sub cd)).eq ?_
  filter_upwards [rel] with _ e
  rw [sub_right_comm,e,map_sub,P_twice,map_smul]

end

/-! ### PairAPI -/

variable [S3.Peter] {c : Clifford} {w : Beat} {p : Hy Play} {a b t : Hy ℝ}
variable {x y : Hy (Side Fiber)} {K : Hy (Side Endo)} {N : Hy (Fin 3 → Side Endo)}

def trail (x : Side Fiber) : Trail where
  y := voice x
  z := voice (diff 0 x)
  high := high x

omit [S3.Peter] in
lemma cheap_rep {n : ℕ} {v : Hy H} (r : Ev (Rep v (now x t)))
    (h : ∀ s : Bool, slice t (x s) ≲ (w.ε:ℝ)^n) : Cheap w n v :=
  cheap_of (Bound.sum (f := fun s => slice t (x s)) (s := Finset.univ)
    (fun s _ => h s)) (r.mono fun q => q.le_slices)

lemma note_sings (h : Tempo c p a b w.ε) (hx : Note c p a b w.ε x)
    (ht : Ev ((t:ℝ) ∈ Icc a b)) :
    Sings w (key c p) (trail x) t := by
  refine ⟨⟨cheap_rep (hx.stitch.mono fun s => voice_rep s.smooth t) (fun s => ?_),
    hx.stitch.mono fun s => voice_deriv s.smooth t,
    (hx.stitch.and ht).mono fun j => (high_eq j.1 j.2).1⟩,?_⟩
  · simp only [pow_one]
    exact hx.size s t ht

  · have r : Cheap w 2 (ι • voice (diff 0 x) t - (key c p).C t (high x t)) := by
      refine cheap_rep ?_ (fun s => hx.error s t ht)
      filter_upwards [h.plays,hx.stitch,ht] with _ g q i
      exact residual g i q
    refine (r.smul (-ι)).eq (.of_forall ?_)
    intro; dsimp only [trail,force]
    rw [smul_sub,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,neg_smul,sub_neg_eq_add]

omit [S3.Peter] in
lemma inside (h : Ev (both a b t)) {r : Hy ℝ} (hr : short t r) :
    Ev ((r:ℝ) ∈ Icc a b) :=
  (h.and hr).mono fun z => ⟨z.1.1.trans z.2.1,z.2.2.trans z.1.2⟩

lemma pair_parity (h : Tempo c p a b w.ε) (hx : Note c p a b w.ε x)
    (hy : Note c p a b w.ε (diff 0 x)) (ht : Ev (both a b t)) (s : Bool) :
    slice t (Δ x s) ≲ (w.ε:ℝ)^2 := by
  have v {r : Hy ℝ} (hr : short t r) : Lead w c (trail x) r :=
    (note_sings h hx (inside ht hr)).lead (key_ok h (inside ht hr))
  have d := parity_low (v (short_start t)) (v (short_end t))
    (fun _ hr => (note_sings h hy (inside ht hr)).lead (key_ok h (inside ht hr)))
    (.of_forall rfl)
  refine (Bound.of_le (.of_forall MeasureTheory.lpNorm_nonneg) ?_).trans d.bound
  filter_upwards [hx.stitch] with _ q
  dsimp only [gap,turn,trail]
  rw [reflect,op_neg,sub_neg_eq_add]
  exact Rep.slice_le ((voice_rep q.smooth _).add (voice_rep q.smooth _).flip) s

def winds (N : Fin 3 → Side Endo) (t) :=
  ∑ i, instrument (N i) t * R i

def pipe (c : Clifford) (j : ℝ) : Op :=
  (ι*(j:ℂ)) • P c

def overtone (c : Clifford) (j : ℝ) (K : Side Endo) (N : Fin 3 → Side Endo) (t) :=
  instrument K t + winds N t * pipe c j

lemma winds_good (n : ∀ i : Fin 3, Tune w (N i) t) : Good w 1 (winds N t) :=
  good_sum fun i => (n i).inst.mul (goodR i)

lemma winds_move (n : ∀ i : Fin 3, Tune w (N i) t) : Moving w 1 t (winds N) :=
  moving_sum fun i => (n i).inst_move.mul ((goodR i).nice.move t)

def ache (A : Path) (t : ℝ) := reflect * A t * reflect + A (t+π)

omit [S3.Peter] in
lemma accent_ache (h : Accent a b w.ε K) (ht : Ev (both a b t)) :
    Cheap w 2 (ache (instrument K) t) := by
  obtain ⟨M,b,pos,d⟩ := table (fun s q => ‖Δ K s (t,q)‖) ((w.ε:ℝ)^2) (h.odd t ht)
  apply cheap_of b
  filter_upwards [h.stitch,pos,d] with _ st p e
  have r : MRep (ache (instrument K) t) (fun s q => Δ K (!s) (t,q)) := by
    rw [ache,reflect,neg_mul,neg_mul_neg]
    refine ((instrument_rep st.smooth t).flip.add (instrument_rep st.smooth _)).congr ?_
    intro s q _; rw [Δ,Bool.not_not]; rfl
  exact r.bound p fun s q hq => e (!s) q hq

lemma overtone_ache (c : Clifford) (j : ℝ)
    (h : Accent a b w.ε K) (n : ∀ i : Fin 3, Accent a b w.ε (N i))
    (ht : Ev (both a b t)) :
    Cheap w 2 (ache (overtone c j K N) t) := by
  have v : Cheap w 2 (ache (winds N) t) := by
    refine (cheap_sum fun i => (accent_ache (n i) ht).mul (cheap_const (R i))).eq
      (.of_forall ?_)
    intro
    simp only [ache,winds,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [add_mul,mul_assoc _ reflect,refl_R,← mul_assoc,← mul_assoc]
  refine ((accent_ache h ht).add (v.mul (cheap_const (pipe c j)))).eq (.of_forall ?_)
  intro
  have e : reflect * pipe c j = pipe c j * reflect := by
    rw [pipe,mul_smul_comm,smul_mul_assoc,refl_P]
  simp only [ache,overtone,add_mul,mul_add,mul_assoc,e]
  exact add_add_add_comm ..

lemma obs_voice {x y : Side Fiber} {K : Side Endo} {N : Fin 3 → Side Endo}
    {I : Set ℝ} {t : ℝ} (hx : Stitched 0 I x) (hy : Stitched 0 I y)
    (r : MRep (instrument K t) (now K t))
    (n : ∀ i, MRep (instrument (N i) t) (now (N i) t))
    (ht : t ∈ I) (c : Clifford) (j : ℝ) :
    (form (winds N t) (voice y t) (high x t - pipe c j (voice y t))).re =
      obs x y K N t - (charge (overtone c j K N) (trail y) t).re := by
  have e : obs x y K N t =
      (⟪voice y t,instrument K t (voice y t) + winds N t (high x t)⟫_ℂ).re := by
    symm
    refine congrArg Complex.re ((voice_rep hy.smooth t).bracket ?_)
    simp only [winds,op_sum,op_mul,(high_eq hx ht).2]
    exact (r.act (voice_rep hy.smooth t)).add
      (rep_sum fun i => (n i).act (voice_rep (freq_smooth hx.smooth i) t))
  rw [form,map_sub,e,charge,form,overtone,op_add,op_mul]
  dsimp only [trail]
  rw [← Complex.sub_re,← inner_sub_right,add_sub_add_left_eq_sub]

lemma obs_cheap (h : Tempo c p a b w.ε) (hx : Note c p a b w.ε x)
    (hy : Note c p a b w.ε y) (j : ℝ)
    (e : Ev (diff 0 x = j • (y:Side Fiber)))
    (k : Tune w K t) (n : ∀ i : Fin 3, Tune w (N i) t)
    (ht : Ev ((t:ℝ) ∈ Icc a b)) :
    Cheap w 4 (obs x y K N t - (charge (overtone c j K N) (trail y) t).re) := by
  have r : Cheap w 1 (voice y t) := (note_sings h hy ht).cheap
  have eq : Ev ((j:ℂ) • voice y t = (trail x).z t) := by
    filter_upwards [e,hx.stitch,hy.stitch] with _ i q s
    rw [show (j:ℂ) = algebraMap ℝ ℂ j from rfl,algebraMap_smul]
    refine ((voice_rep s.smooth t).real j).eq
      (voice_rep (diff_smooth q.smooth 0) t) (fun _ _ _ => ?_)
    rw [i]; rfl
  have z : Cheap w 2 (high x t - pipe c j (voice y t)) := by
    refine (approx_high (key_ok h ht) (note_sings h hx ht)
      ((r.smul _).eq eq)).eq ?_
    filter_upwards [eq] with _ i
    rw [← i,map_smul,smul_smul]; rfl
  have s : Ev (∀ i, MRep (instrument (N i) t) (now (N i) t)) :=
    Filter.eventually_all.mpr fun i => (n i).inst_rep
  refine ((winds_good n).nice.cheap.form r z).re.eq ?_
  filter_upwards [hx.stitch,hy.stitch,k.inst_rep,s,ht] with _ x' y' r' s' t'
  exact obs_voice x' y' r' s' t' c j

lemma pair_correct (h : Tempo c p a b w.ε) (hx : Note c p a b w.ε x)
    (hy : Note c p a b w.ε y) (j : ℝ)
    (e : Ev (diff 0 x = j • (y:Side Fiber)))
    (k : Accent a b w.ε K) (n : ∀ i : Fin 3, Accent a b w.ε (N i)) :
    ∃ g : Hy (ℝ → ℝ), ∀ t : Hy ℝ, Ev (both a b t) →
      Ev (DifferentiableAt ℝ (g:ℝ → ℝ) t) ∧ |g t| ≲ (w.ε:ℝ)^4 ∧
      |obs x y K N t + obs x y K N (t+π) - deriv g t| ≲ (w.ε:ℝ)^4 := by
  let M : Hy Path := overtone c j K N
  refine ⟨coda (slips (off c M) (trail y)),fun t ht => ?_⟩
  have A {r : Hy ℝ} (hr : short t r) : Tune w K r :=
    k.rate.tune k.stitch le_rfl (inside ht hr)
  have B {r : Hy ℝ} (hr : short t r) (i : Fin 3) : Tune w (N i) r :=
    (n i).rate.tune (n i).stitch le_rfl (inside ht hr)
  have s := short_start t
  have l : Good w 0 (pipe c j) := (goodP c).smul _
  have v : Good w 1 (M t) := (A s).inst.add ((winds_good (B s)).mul l)
  have m : Moving w 1 t M :=
    (A s).inst_move.add ((winds_move (B s)).mul (l.nice.move t))

  have p := slip_pair (fun _ hr => key_ok h (inside ht hr))
    (fun _ hr => note_sings h hy (inside ht hr)) v m (overtone_ache c j k n ht)
  apply p.finish
  have b {r : Hy ℝ} (hr : short t r) := obs_cheap h hx hy j e (A hr) (B hr) (inside ht hr)
  exact ((b s).add (b (short_end t))).eq (.of_forall
    (by intro; rw [sub_add_sub_comm,Complex.add_re]))

public theorem pair : PairAPI where
  ibp hx hy _ ht i := ibp hx hy ht i
  elliptic c _ _ hy _ ht i s := elliptic c hy ht i s
  parity h _ hx hy _ ht s := pair_parity (w := ⟨_,h.tiny⟩) h hx hy ht s
  correct h _ _ hx hy j e _ _ k n := pair_correct (w := ⟨_,h.tiny⟩) h hx hy j e k n

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Optimal.Song.pair
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Song
