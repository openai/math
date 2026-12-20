module
public import OAI.NumberTheory.BSD.C06.Orient.Trace

noncomputable section

namespace OAI.NumberTheory.BSD.C06.TraceActs

open scoped Quaternion RealInnerProductSpace

universe u

variable {Tag : Type} (T : TraceActs.{u} Tag)
variable {i j k l : Tag}

def span (i j : Tag) : Submodule ℝ (T.Arr i j → ℝ) :=
  Submodule.span ℝ (Set.range T.ip)

def H (i j : Tag) : Type u := T.span i j

instance : AddCommGroup (T.H i j) := inferInstanceAs (AddCommGroup (T.span i j))
instance : Module ℝ (T.H i j) := inferInstanceAs (Module ℝ (T.span i j))

def e (a : T.Arr i j) : T.H i j :=
  ⟨T.ip a, Submodule.subset_span (Set.mem_range_self _)⟩

namespace H

variable {T}

def ev (a : T.Arr i j) : T.H i j →ₗ[ℝ] ℝ where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ev_e (a b : T.Arr i j) : ev b (T.e a) = T.ip a b := rfl

lemma ext {x y : T.H i j} (h : ∀ a, ev a x = ev a y) : x = y :=
  Subtype.ext (funext h)

@[elab_as_elim]
lemma induction {P : T.H i j → Prop} (x : T.H i j)
    (atom : ∀ a, P (T.e a)) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : ℝ) x, P x → P (r • x)) : P x := by
  exact Submodule.span_induction (p := fun x h => P ⟨x, h⟩)
    (by rintro _ ⟨a,rfl⟩; exact atom a) zero
    (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _) x.2

lemma exists_dual (x : T.H i j) :
    ∃ L : T.H i j →ₗ[ℝ] ℝ, ∀ a, L (T.e a) = ev a x := by
  induction x using induction with
  | atom b => exact ⟨ev b, fun a => T.ip_comm a b⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ hx hy =>
    obtain ⟨L,hL⟩ := hx
    obtain ⟨M,hM⟩ := hy
    exact ⟨L+M, by simp [hL,hM]⟩
  | smul r _ hx =>
    obtain ⟨L,hL⟩ := hx
    exact ⟨r • L, by simp [hL]⟩

lemma dual_ext {L M : T.H i j →ₗ[ℝ] ℝ} (h : ∀ a, L (T.e a) = M (T.e a)) : L = M := by
  ext x
  induction x using induction <;> simp [*]

def dual (x : T.H i j) := (exists_dual x).choose

lemma dual_e (x : T.H i j) (a : T.Arr i j) :
    dual x (T.e a) = ev a x :=
  (exists_dual x).choose_spec _

def g : T.H i j →ₗ[ℝ] T.H i j →ₗ[ℝ] ℝ where
  toFun := dual
  map_add' _ _ := dual_ext (by simp [dual_e])
  map_smul' _ _ := dual_ext (by simp [dual_e])

lemma g_e (x : T.H i j) (a : T.Arr i j) : g x (T.e a) = ev a x :=
  dual_e x a

lemma g_e_e (a b : T.Arr i j) : g (T.e a) (T.e b) = T.ip a b :=
  g_e _ b

lemma g_comm (x y : T.H i j) : g x y = g y x := by
  induction x using induction with
  | atom =>
    induction y using induction with
    | atom => rw [g_e_e, g_e_e, T.ip_comm]
    | _ => simp [*]
  | _ => simp [*]

/- Reversal and left multiplication by generators act by precomposition on functions. -/

private def pull (p : T.Arr i j → T.Arr k l) (q : T.Arr k l → T.Arr i j)
    (adj : ∀ a b, T.ip (p a) b = T.ip a (q b)) :
    T.H i j →ₗ[ℝ] T.H k l where
  toFun x := ⟨fun b => ev (q b) x, by
    induction x using induction with
    | atom a =>
      simp only [ev_e, ← adj]
      exact (T.e (p a)).2
    | zero => exact (T.span k l).zero_mem
    | add _ _ hx hy => exact (T.span k l).add_mem hx hy
    | smul r _ hx => exact (T.span k l).smul_mem r hx⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flip : T.H i j →ₗ[ℝ] T.H j i :=
  pull T.rev T.rev T.ip_rev

lemma flip_e (a : T.Arr i j) : flip (T.e a) = T.e (T.rev a) :=
  ext fun _ => (T.ip_rev _ _).symm

def left (a : T.Arr j k) : T.H i j →ₗ[ℝ] T.H i k :=
  pull (T.comp a) (T.comp (T.rev a)) (T.ip_comp a)

lemma left_e (a : T.Arr j k) (b : T.Arr i j) :
    left a (T.e b) = T.e (T.comp a b) :=
  ext fun _ => (T.ip_comp _ _ _).symm

lemma ip_comp_rev_rev (a : T.Arr j k) (b : T.Arr i j) (c : T.Arr i k) :
    T.ip (T.comp (T.rev (T.rev a)) b) c = T.ip (T.comp a b) c := by
  rw [T.ip_comp a b, T.ip_comm b, T.ip_comp (T.rev a), T.ip_comm]

lemma ip_comp_right (a : T.Arr j k) (b : T.Arr i j) (c : T.Arr i k) :
    T.ip (T.comp a b) c = T.ip a (T.comp c (T.rev b)) := by
  rw [← T.ip_rev_rev, T.ip_rev_comp, T.ip_comp, T.ip_comm, ip_comp_rev_rev,
    T.ip_comm, T.ip_rev, T.ip_comm, T.ip_rev_comp, ip_comp_rev_rev, T.ip_comm]

lemma mk_mem (x : T.H j k) (y : T.H i j) :
    (fun c => g x (left c (flip y))) ∈ T.span i k := by
  induction x using induction with
  | atom a =>
    induction y using induction with
    | atom b =>
      simp only [flip_e, left_e, g_e_e, ← ip_comp_right]
      exact (T.e (T.comp a b)).2
    | zero =>
      simp only [map_zero]
      exact (T.span i k).zero_mem
    | add _ _ hx hy =>
      simp only [map_add]
      exact (T.span i k).add_mem hx hy
    | smul r _ hx =>
      simp only [map_smul]
      exact (T.span i k).smul_mem r hx
  | zero =>
    simp only [map_zero, LinearMap.zero_apply]
    exact (T.span i k).zero_mem
  | add _ _ hx hy =>
    simp only [map_add, LinearMap.add_apply]
    exact (T.span i k).add_mem hx hy
  | smul r _ hx =>
    simp only [map_smul, LinearMap.smul_apply]
    exact (T.span i k).smul_mem r hx

private def mk (x : T.H j k) (y : T.H i j) : T.H i k :=
  ⟨_, mk_mem x y⟩

private lemma ev_mk (x : T.H j k) (y : T.H i j) (c : T.Arr i k) :
    ev c (mk x y) = g x (left c (flip y)) := rfl

def m : T.H j k →ₗ[ℝ] T.H i j →ₗ[ℝ] T.H i k := by
  refine LinearMap.mk₂ ℝ mk ?_ ?_ ?_ ?_ <;> intros <;> exact ext fun c => by simp [ev_mk]

local infixr:70 " ⋆ " => m

lemma m_e (a : T.Arr j k) (b : T.Arr i j) :
    T.e a ⋆ T.e b = T.e (T.comp a b) := by
  change mk _ _ = _
  exact ext fun c => by rw [ev_mk, flip_e, left_e, g_e_e, ← ip_comp_right, ev_e]

lemma assoc (x : T.H k l) (y : T.H j k) (z : T.H i j) :
    (x ⋆ y) ⋆ z = x ⋆ y ⋆ z := by
  induction x using induction with
  | atom =>
    induction y using induction with
    | atom =>
      induction z using induction with
      | atom =>
        simp only [m_e]
        exact ext fun _ => T.ip_assoc _ _ _ _
      | _ => simp [*]
    | _ => simp [*]
  | _ => simp [*]

lemma adj_left (x : T.H j k) (y : T.H i j) (z : T.H i k) :
    g (x ⋆ y) z = g y (flip x ⋆ z) := by
  induction x using induction with
  | atom =>
    induction y using induction with
    | atom =>
      induction z using induction with
      | atom => rw [m_e, flip_e, m_e, g_e_e, g_e_e, T.ip_comp]
      | _ => simp [*]
    | _ => simp [*]
  | _ => simp [*]

lemma adj_right (x : T.H j k) (y : T.H i j) (z : T.H i k) :
    g (x ⋆ y) z = g x (z ⋆ flip y) := by
  induction x using induction with
  | atom =>
    induction y using induction with
    | atom =>
      induction z using induction with
      | atom => rw [m_e, flip_e, m_e, g_e_e, g_e_e, ip_comp_right]
      | _ => simp [*]
    | _ => simp [*]
  | _ => simp [*]

lemma flip_m (x : T.H j k) (y : T.H i j) : flip (x ⋆ y) = flip y ⋆ flip x := by
  induction x using induction with
  | atom =>
    induction y using induction with
    | atom =>
      simp only [m_e, flip_e]
      exact ext fun _ => T.ip_rev_comp _ _ _
    | _ => simp [*]
  | _ => simp [*]

lemma flip_flip (x : T.H i j) : flip (flip x) = x := by
  induction x using induction with
  | atom =>
    rw [flip_e, flip_e]
    exact ext fun _ => by rw [ev_e, ev_e, T.ip_rev, T.ip_rev_rev]
  | _ => simp [*]

def un (i : Tag) : T.H i i := T.e (T.one i)

lemma g_un_un (i : Tag) : g (un (T := T) i) (un i) = 1 := by
  rw [un, g_e_e, T.ip_one_one]

lemma flip_un (i : Tag) : flip (un (T := T) i) = un i := by
  rw [un, flip_e]
  exact ext fun _ => T.ip_rev_one _

lemma un_m (x : T.H i j) : un j ⋆ x = x := by
  induction x using induction with
  | atom =>
    rw [un, m_e]
    exact ext fun _ => T.ip_one_comp _ _
  | _ => simp [*]

lemma m_un (x : T.H i j) : x ⋆ un i = x := by
  rw [← flip_flip (x ⋆ _), flip_m, flip_un, un_m, flip_flip]

lemma add_flip (x : T.H i i) :
    x + flip x = (2 * g x (un i)) • un (T := T) i := by
  induction x using induction with
  | atom a =>
    refine ext fun b => ?_
    rw [flip_e, un, g_e_e, map_add, map_smul, ev_e, ev_e, ev_e, smul_eq_mul,
      T.ip_comm a b, T.ip_comm (T.rev a), T.skein, T.ip_comm b]
    ring
  | zero => simp
  | add x y hx hy =>
    rw [map_add, add_add_add_comm, hx, hy, map_add, LinearMap.add_apply, mul_add, add_smul]
  | smul r x hx =>
    rw [map_smul, ← smul_add, hx, map_smul, LinearMap.smul_apply, smul_eq_mul,
      mul_left_comm (2:ℝ) r, smul_smul]

lemma pure_flip {x : T.H i i} (hx : g x (un i) = 0) : flip x = -x := by
  apply add_left_cancel (a := x)
  rw [add_flip, hx, mul_zero, zero_smul, add_neg_cancel]

lemma cross (x y : T.H i j) :
    x ⋆ flip y + y ⋆ flip x = (2 * g x y) • un (T := T) j := by
  have h := add_flip (x ⋆ flip y)
  rwa [flip_m, flip_flip, adj_right, flip_flip, un_m] at h

lemma anti {x y : T.H i i} (hx : g x (un i) = 0)
    (hy : g y (un i) = 0) (h : g x y = 0) :
    y ⋆ x = -(x ⋆ y) := by
  have h' := cross x y
  rw [pure_flip hx, pure_flip hy, map_neg, map_neg, h, mul_zero, zero_smul] at h'
  exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h')).symm

lemma m_flip (x : T.H i j) :
    x ⋆ flip x = (g x x) • un (T := T) j := by
  have h := cross x x
  refine smul_right_injective _ (show (2 : ℝ) ≠ 0 by norm_num) ?_
  dsimp only
  rwa [smul_smul, two_smul ℝ]

lemma flip_m_self (x : T.H i j) :
    flip x ⋆ x = (g x x) • un (T := T) i := by
  have h := add_flip (flip x ⋆ x)
  rw [flip_m, flip_flip, adj_left, flip_flip, m_un] at h
  refine smul_right_injective _ (show (2 : ℝ) ≠ 0 by norm_num) ?_
  dsimp only
  rwa [smul_smul, two_smul ℝ]

lemma unit_m_flip {x : T.H i j} (h : g x x = 1) : x ⋆ flip x = un j := by
  rw [m_flip, h, one_smul]

lemma unit_flip_m {x : T.H i j} (h : g x x = 1) : flip x ⋆ x = un i := by
  rw [flip_m_self, h, one_smul]

lemma unit_pure_sq {x : T.H i i} (hp : g x (un i) = 0) (hu : g x x = 1) :
    x ⋆ x = -un i := by
  rw [← unit_m_flip hu, pure_flip hp, map_neg, neg_neg]

/- If there are two perpendicular unit pure endomorphisms,
the whole endomorphism space is quaternionic. -/

structure Basis (T : TraceActs.{u} Tag) (M : Tag) where
  I : T.H M M
  J : T.H M M
  gI : g I (un M) = 0
  gJ : g J (un M) = 0
  gIJ : g I J = 0
  gII : g I I = 1
  gJJ : g J J = 1

namespace Basis

variable {M : Tag} (b : Basis T M)

def K := b.I ⋆ b.J

lemma flipI : flip b.I = -b.I := pure_flip b.gI
lemma flipJ : flip b.J = -b.J := pure_flip b.gJ

lemma II : b.I ⋆ b.I = -un M := unit_pure_sq b.gI b.gII
lemma JJ : b.J ⋆ b.J = -un M := unit_pure_sq b.gJ b.gJJ
lemma IJ : b.I ⋆ b.J = b.K := rfl
lemma JI : b.J ⋆ b.I = -b.K := anti b.gI b.gJ b.gIJ

lemma IK : b.I ⋆ b.K = -b.J := by
  rw [K, ← assoc, b.II, map_neg, LinearMap.neg_apply, un_m]

lemma JK : b.J ⋆ b.K = b.I := by
  rw [K, ← assoc, b.JI, map_neg, LinearMap.neg_apply, K, assoc, b.JJ, map_neg, m_un, neg_neg]

lemma gK : g b.K (un M) = 0 := by
  rw [K, adj_right, un_m, b.flipJ, map_neg, b.gIJ, neg_zero]

lemma flipK : flip b.K = -b.K := pure_flip b.gK

lemma gKI : g b.K b.I = 0 := by
  rw [K, adj_left, unit_flip_m b.gII, b.gJ]

lemma gKJ : g b.K b.J = 0 := by
  rw [K, adj_right, unit_m_flip b.gJJ, b.gI]

lemma gKK : g b.K b.K = 1 := by
  rw [K, adj_left, ← assoc, unit_flip_m b.gII, un_m, b.gJJ]

lemma g_I : g (un M) b.I = 0 := (g_comm ..).trans b.gI
lemma g_J : g (un M) b.J = 0 := (g_comm ..).trans b.gJ

lemma g_K : g (un M) b.K = 0 := (g_comm ..).trans b.gK
lemma gJI : g b.J b.I = 0 := (g_comm ..).trans b.gIJ
lemma gIK : g b.I b.K = 0 := (g_comm ..).trans b.gKI
lemma gJK : g b.J b.K = 0 := (g_comm ..).trans b.gKJ

/-- No orthogonal complement: it would anticommute with I, J but also with IJ. -/
lemma zero (x : T.H M M) (hx : g x (un M) = 0) (hi : g x b.I = 0)
    (hj : g x b.J = 0) (hk : g x b.K = 0) : x = 0 := by
  have h : b.K ⋆ x = x ⋆ b.K := by
    rw [K, assoc, anti hx b.gJ hj, map_neg, ← assoc, anti hx b.gI hi,
      map_neg, LinearMap.neg_apply, neg_neg, assoc]
  rw [anti hx b.gK hk] at h
  have hxk : x ⋆ b.K = 0 := by
    apply smul_right_injective _ (show (2:ℝ) ≠ 0 by norm_num)
    dsimp only
    rw [smul_zero, two_smul ℝ, ← neg_eq_iff_add_eq_zero]
    exact h
  rw [← m_un x, ← unit_m_flip b.gKK, ← assoc, hxk, map_zero, LinearMap.zero_apply]

attribute [local simp] g_un_un gI gJ gK g_I g_J g_K
attribute [local simp] gII gJJ gKK gIJ gJI gKI gIK gKJ gJK

lemma reconstruct (x : T.H M M) :
    x = g x (un M) • un M + g x b.I • b.I + g x b.J • b.J + g x b.K • b.K := by
  rw [← sub_eq_zero]
  apply b.zero <;> simp

def coords : T.H M M →ₗ[ℝ] ℍ where
  toFun x := ⟨g x (un M), g x b.I, g x b.J, g x b.K⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

lemma coords_apply (x : T.H M M) :
    b.coords x = (⟨g x (un M), g x b.I, g x b.J, g x b.K⟩ : ℍ) := rfl

lemma coords_un : b.coords (un M) = 1 := by ext <;> simp [coords_apply]
lemma coordsI : b.coords b.I = qi := by ext <;> simp [coords_apply, qi]

lemma coords_mI (x : T.H M M) :
    b.coords (b.I ⋆ x) = b.coords b.I * b.coords x := by
  ext <;> simp [coords_apply, adj_left, b.flipI, m_un, b.II, b.IJ, b.IK]

lemma coords_mJ (x : T.H M M) :
    b.coords (b.J ⋆ x) = b.coords b.J * b.coords x := by
  ext <;> simp [coords_apply, adj_left, b.flipJ, m_un, b.JI, b.JJ, b.JK]

lemma coords_mK (x : T.H M M) :
    b.coords (b.K ⋆ x) = b.coords b.K * b.coords x := by
  rw [K, assoc, b.coords_mI, b.coords_mJ, b.coords_mI, mul_assoc]

lemma coords_m (x y : T.H M M) :
    b.coords (x ⋆ y) = b.coords x * b.coords y := by
  rw [b.reconstruct x]
  simp [add_mul, coords_un, un_m, coords_mI, coords_mJ, coords_mK]

lemma coords_flip (x : T.H M M) : b.coords (flip x) = star (b.coords x) := by
  apply add_left_cancel (a := b.coords x)
  rw [← map_add, add_flip, map_smul, coords_un, coords_apply]
  ext <;> simp [two_mul]

lemma inner_coords (x y : T.H M M) :
    ⟪b.coords x, b.coords y⟫ = g x y := by
  rw [Quaternion.inner_def, ← coords_flip, ← coords_m]
  change g _ (un M) = _
  rw [adj_right, flip_flip, un_m]

end Basis

variable {M : Tag}

/-- The live element gives a second imaginary unit by orthogonalization.
The form was not assumed positive: positivity here uses the strict live inequality. -/
lemma live_basis (B I : T.H M M) (hBB : g B B = 1)
    (hII : g I I = 1) (hI : g I (un M) = 0)
    (live : g ((I ⋆ B) ⋆ flip I) B < 1) :
    ∃ b : Basis T M, b.coords I = qi ∧ 0 < (b.coords B).imJ ∧ (b.coords B).imK = 0 := by
  let c := g B (un M) • un M + g B I • I
  let p := B - c
  have sum : c + p = B := by simp [p]
  have hp : g p (un M) = 0 := by simp [p, c, g_un_un, hI]
  have hpI : g p I = 0 := by simp [p, c, hII, (g_comm ..).trans hI]
  have hc : I ⋆ c = c ⋆ I := by simp [c, m_un, un_m]
  have conjB : (I ⋆ B) ⋆ flip I = B - (p + p) := by
    rw [← sum, map_add, hc, anti hp hI hpI]
    simp [assoc, unit_m_flip hII, m_un]
    exact (sub_eq_add_neg _ _).symm
  have pos : 0 < g p B := by
    rw [conjB, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hBB] at live
    linarith
  have pp : g p p = g p B := by
    rw [← sum, map_add]
    simp [c, hp, hpI]
  let r := Real.sqrt (g p B)
  have rp : 0 < r := Real.sqrt_pos_of_pos pos
  have rsq : r^2 = g p B := Real.sq_sqrt pos.le
  let b : Basis T M :=
    { I := I
      J := r⁻¹ • p
      gI := hI
      gJ := by simp [hp]
      gIJ := by rw [g_comm]; simp [hpI]
      gII := hII
      gJJ := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pp, ← rsq]
        field_simp }
  have pj : p = r • b.J := by simp [b, rp.ne']
  have expr : B = g B (un M) • un M + g B I • b.I + r • b.J := by
    rw [← pj]
    exact sum.symm
  refine ⟨b, b.coordsI, ?_, ?_⟩
  · change 0 < g B b.J
    rw [expr]
    simpa [b.g_J, b.gIJ, b.gJJ]
  · change g B b.K = 0
    rw [expr]
    simp [b.g_K, b.gIK, b.gJK]

/-- Move all arrows to endomorphisms at M via the chosen unit connectors. -/
def close (u : (i : Tag) → T.H i M) (x : T.H i j) : T.H M M :=
  u j ⋆ x ⋆ flip (u i)

lemma g_close (u : (i : Tag) → T.H i M) (h : ∀ i, g (u i) (u i) = 1)
    (x y : T.H i j) : g (close u x) (close u y) = g x y := by
  rw [close, close, adj_left, ← assoc (flip (u j)), unit_flip_m (h j), un_m,
    adj_right, flip_flip, assoc, unit_flip_m (h i), m_un]

lemma close_m (u : (i : Tag) → T.H i M) (h : ∀ i, g (u i) (u i) = 1)
    (x : T.H j k) (y : T.H i j) :
    close u (x ⋆ y) = close u x ⋆ close u y := by
  simp only [close, assoc]
  rw [← assoc (flip (u j)), unit_flip_m (h j), un_m]

def rep (b : Basis T M) (u : (i : Tag) → T.H i M)
    (h : ∀ i, g (u i) (u i) = 1) : T.Rep where
  val x := b.coords (close u (T.e x))
  map_comp _ _ := by rw [← m_e, close_m u h, b.coords_m]
  map_one i := by rw [close, ← un, un_m, unit_m_flip (h i), b.coords_un]
  map_rev _ := by rw [← b.coords_flip, close, close, flip_m, flip_m, flip_flip, assoc, flip_e]
  inner_val _ _ := by rw [b.inner_coords, g_close u h, g_e_e]

end H

open H in
/-- Quaternion recovery with normalization at a live triple of arrows. -/
public theorem recovery : Recovery.{u} := by
  intro tags t E M hne hall X B I h
  have gx : g (t.e X) (t.e X) = 1 := (g_e_e ..).trans h.ipX
  obtain ⟨b,hI,hB,hB'⟩ := live_basis (t.e B) (t.e I)
    ((g_e_e ..).trans h.ipB) ((g_e_e ..).trans h.ipI)
    ((g_e_e ..).trans h.pure) (by rw [m_e, flip_e, m_e, g_e_e]; exact h.live)
  classical
  let u : (i : tags) → t.H i M := fun i =>
    if hi : i = E then hi.symm ▸ t.e X
    else if hi : i = M then by rw [hi]; exact un M
    else 0
  have uE : u E = t.e X := by simp [u]
  have uM : u M = un M := by simp [u, hne.symm]
  have hu (i : tags) : g (u i) (u i) = 1 := by
    rcases hall i with hi | hi
    · rw [hi, uE, gx]
    · rw [hi, uM, g_un_un]
  have value (a : t.Arr M M) : (rep b u hu).val a = b.coords (t.e a) := by
    simp [rep, close, uM, un_m, flip_un, m_un]
  refine ⟨rep b u hu, ?_, (value I).trans hI, by rwa [value], by rwa [value]⟩
  simp [rep, close, uM, uE, un_m, unit_m_flip gx, b.coords_un]

end OAI.NumberTheory.BSD.C06.TraceActs
