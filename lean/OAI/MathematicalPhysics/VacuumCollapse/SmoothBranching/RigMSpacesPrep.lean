module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesBase

/-! ### Spaces proof toolbox

Regular torus fields; writing the divergence-form wave operator as a
finite sum of monomials; macroscopic coefficient estimates; scalar vs.
vector tests, duality on continuous fields.
Also: two selection arguments (Mf). Telescoping spatial-frequency
fees let us select a dyad in testing continuous fields. At the packet
level, a finite-dimensional normal equation and modulation telescope
let us select an atom; see `Normal.selected`. Here we only need an
abstract first-order projector commutator estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Rig.Spaces
open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

open MeasureTheory _root_.Set Micro Cyl Gauge Ultra Zoom
open scoped _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Reg (n : WithTop ℕ∞) (u : V 4 → E) : Prop where
  p : TPer u
  d : ContDiff ℝ n u

abbrev TR (n : ℕ∞ω) (u : Hy (V 4 → E)) : Prop := Ev (Reg n u)

def sh {A : Type} (y : V 4) (u : V 4 → A) (x : V 4) := u (x+y)

section
variable {u v : V 4 → E} {z : V 4 → ℝ} {n m : ℕ∞ω}

lemma pd_sh (u : V 4 → E) (y : V 4) (i : Fin 4) :
    pd i (sh y u) = sh y (pd i u) := by
  funext x; unfold pd sh; rw [fderiv_comp_add_right]

lemma pds_sh (u : V 4 → E) (y : V 4) (l : List (Fin 4)) :
    pds l (sh y u) = sh y (pds l u) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [pds_cons, pds_cons, ih, pd_sh]

lemma per_pd (h : TPer u) (i : Fin 4) : TPer (pd i u) := by
  intro x n
  change sh (grid n) (pd i u) x = _
  rw [← pd_sh, show sh (grid n) u = u from funext (fun y => h y n)]

lemma per_pds (h : TPer u) (l : List (Fin 4)) : TPer (pds l u) := by
  induction l with
  | nil => exact h
  | cons i _ ih => exact per_pd ih i

namespace Reg

lemma mk0 (hp : TPer u) (hc : Continuous u) : Reg 0 u := ⟨hp, contDiff_zero.mpr hc⟩

lemma c (h : Reg n u) : Continuous u := h.d.continuous

lemma mono (h : Reg n u) (le : m ≤ n) : Reg m u := ⟨h.p, h.d.of_le le⟩

lemma base (h : Reg n u) : Reg 0 u := mk0 h.p h.c

lemma const {c : E} : Reg n (fun _ => c) := ⟨fun _ _ => rfl, contDiff_const⟩

lemma zero : Reg n (0 : V 4 → E) := const

lemma clm (h : Reg n u) (L : E →L[ℝ] F) : Reg n (L ∘ u) :=
  ⟨fun x k => congrArg L (h.p x k), L.contDiff.comp h.d⟩

lemma neg (h : Reg n u) : Reg n (-u) :=
  ⟨fun x k => congrArg Neg.neg (h.p x k), h.d.neg⟩

lemma add (h : Reg n u) (g : Reg n v) : Reg n (u+v) :=
  ⟨fun x k => congrArg₂ (·+·) (h.p x k) (g.p x k), h.d.add g.d⟩

lemma sub (h : Reg n u) (g : Reg n v) : Reg n (u-v) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

lemma smul (hz : Reg n z) (h : Reg n u) : Reg n (z • u) :=
  ⟨fun x k => congrArg₂ (· • ·) (hz.p x k) (h.p x k), hz.d.smul h.d⟩

lemma scale (h : Reg n u) (c : ℝ) : Reg n (c • u) :=
  smul (const (c:=c)) h

lemma bil {v : V 4 → F} (h : Reg n u) (g : Reg n v)
    (L : E →L[ℝ] F →L[ℝ] G) : Reg n (fun x => L (u x) (v x)) :=
  ⟨fun x k => congrArg₂ (fun x y => L x y) (h.p x k) (g.p x k),
   (h.clm L).d.clm_apply g.d⟩

lemma shift (h : Reg n u) (y : V 4) : Reg n (sh y u) :=
  ⟨fun x k => by unfold sh; rw [add_right_comm, h.p],
   h.d.comp (contDiff_id.add contDiff_const)⟩

lemma pd (h : Reg n u) (i : Fin 4) (le : m+1 ≤ n) : Reg m (pd i u) :=
  ⟨per_pd h.p i, h.d.pd i le⟩

lemma pds (h : Reg n u) (l : List (Fin 4)) (le : m+l.length ≤ n) :
    Reg m (pds l u) :=
  ⟨per_pds h.p l, h.d.pds l le⟩

lemma sum {ι : Type*} {s : Finset ι} {u : ι → V 4 → E}
    (h : ∀ i ∈ s, Reg n (u i)) : Reg n (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Reg

lemma Band.reg {C k} (h : Band C k u) : Reg ∞ u := ⟨h.per, h.smooth⟩

end

namespace TR

variable {u v : Hy (V 4 → E)} {z : Hy (V 4 → ℝ)} {n m : ℕ∞ω}

lemma mk (hp : Ev (TPer u)) (hd : Ev (ContDiff ℝ n u)) : TR n u := by
  filter_upwards [hp, hd] with i a b using Reg.mk a b

lemma mk0 (hp : Ev (TPer u)) (hc : Ev (Continuous u)) : TR 0 u := by
  filter_upwards [hp, hc] with i a b using Reg.mk0 a b

lemma of_band {C : ℝ} {k : Hy ℝ} (h : Ev (Band C k u)) : TR ∞ u := h.mono Band.reg

lemma p (h : TR n u) : Ev (TPer u) := h.mono Reg.p

lemma d (h : TR n u) : Ev (ContDiff ℝ n u) := h.mono Reg.d

lemma c (h : TR n u) : Ev (Continuous u) := h.mono Reg.c

lemma lower (h : TR n u) (le : m ≤ n) : TR m u := h.mono (fun h => h.mono le)

lemma base (h : TR n u) : TR 0 u := mk0 h.p h.c

lemma clm (h : TR n u) (L : Hy (E →L[ℝ] F)) : TR n (L ∘ u) :=
  h.mono (fun h => h.clm L)

lemma shift (h : TR n u) (y : Hy (V 4)) : TR n (sh y u) :=
  h.mono (fun h => h.shift y)

lemma scale (h : TR n u) (c : Hy ℝ) : TR n (c • u) :=
  h.mono (fun h => h.scale c)

lemma add (h : TR n u) (g : TR n v) : TR n (u+v) := by
  filter_upwards [h, g] with i a b using Reg.add a b

lemma sub (h : TR n u) (g : TR n v) : TR n (u-v) := by
  filter_upwards [h, g] with i a b using Reg.sub a b

lemma smul (hz : TR n z) (h : TR n u) : TR n (z • u) := by
  filter_upwards [hz, h] with i a b using Reg.smul a b

lemma pd (h : TR n u) (i : Fin 4) (le : m+1 ≤ n) : TR m (pd i u) :=
  h.mono (fun h => h.pd i le)

lemma pds (h : TR n u) (l : List (Fin 4)) (le : m+l.length ≤ n) : TR m (pds l u) :=
  h.mono (fun h => h.pds l le)

end TR

/-! #### Sum of wave monomials -/

def entry (i j : Fin 4) : Mat 4 4 →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

abbrev WTerm := Fin 4 × Fin 4 × Bool

namespace WTerm

def dirs (t : WTerm) : List (Fin 4) :=
  if t.2.2 then [t.1, t.2.1] else [t.2.1]

def subdirs (t : WTerm) : List (Fin 4) :=
  if t.2.2 then [] else [t.1]

lemma len (t : WTerm) : t.dirs.length ≤ 2 := by
  unfold dirs; split <;> simp

lemma len' (t : WTerm) : t.subdirs.length ≤ 1 := by
  unfold subdirs; split <;> simp

def coef (t : WTerm) (a : Coeff) : V 4 → ℝ :=
  (-entry t.1 t.2.1) ∘ pds t.subdirs a

lemma coef_cd (t : WTerm) {a : Coeff} {n : ℕ∞ω} (ha : ContDiff ℝ (n+1) a) :
    ContDiff ℝ n (t.coef a) :=
  (-entry _ _).contDiff.comp (ha.pds _ (add_le_add le_rfl (by exact_mod_cast t.len')))

lemma coef_reg (t : WTerm) {a : Coeff} {n : ℕ∞ω} (ha : Reg (n+1) a) :
    Reg n (t.coef a) :=
  (ha.pds _ (add_le_add le_rfl (by exact_mod_cast t.len'))).clm _

lemma dirs_reg (t : WTerm) {u : V 4 → E} {n : ℕ∞ω} (hu : Reg (n+2) u) :
    Reg n (pds t.dirs u) :=
  hu.pds _ (add_le_add le_rfl (by exact_mod_cast t.len))

end WTerm

section
variable {u : V 4 → E} {a : Coeff}

lemma wave_terms (a : Coeff) (u : V 4 → E) :
    wave a u = ∑ t : WTerm, t.coef a • pds t.dirs u := by
  funext x
  rw [wave_def, Finset.sum_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  change -(_ + _) = (-a x i j) • pd i (pd j u) x + (-pd i a x i j) • pd j u x
  rw [neg_smul, neg_smul, neg_add_rev]

lemma wave_cd' {n : ℕ∞ω} (ha : ContDiff ℝ (n+1) a) (hu : ContDiff ℝ (n+2) u) :
    ContDiff ℝ n (wave a u) := by
  rw [wave_terms]
  change ContDiff ℝ n (fun x => (∑ t : WTerm, t.coef a • pds t.dirs u) x)
  simp only [Finset.sum_apply]
  exact ContDiff.sum fun t _ =>
    (t.coef_cd ha).smul (hu.pds _ (add_le_add le_rfl (by exact_mod_cast t.len)))

lemma wave_cd {n : ℕ} (ha : ContDiff ℝ (n+1 : ℕ) a) (hu : ContDiff ℝ (n+2 : ℕ) u) :
    ContDiff ℝ n (wave a u) :=
  wave_cd' (by simpa using ha) (by simpa using hu)

lemma wave_sh (y : V 4) : wave (sh y a) (sh y u) = sh y (wave a u) := by
  funext x; change _ = wave a u _
  rw [wave_def, wave_def]
  simp only [pd_sh]
  rfl

lemma wave_per (ha : TPer a) (hu : TPer u) : TPer (wave a u) := by
  intro x n
  change sh (grid n) (wave a u) x = _
  rw [← wave_sh, show sh (grid n) a = a from funext (fun x => ha x n),
    show sh (grid n) u = u from funext (fun x => hu x n)]

lemma Reg.wave {n : ℕ∞ω} (ha : Reg (n+1) a) (hu : Reg (n+2) u) :
    Reg n (wave a u) :=
  ⟨wave_per ha.p hu.p, wave_cd' ha.d hu.d⟩

end

section
variable [Zoom] {u : Hy (V 4 → E)} {a : Hy Coeff} {z : Hy (V 4 → ℝ)}

namespace MacField

lemma tr (h : MacField u) (n : ℕ) : TR n u := TR.mk h.per (h.cd n)

lemma val (h : MacField u) (x : Hy (V 4)) : ‖u x‖ ≲[subp] 1 :=
  (h.jet x).val

lemma smul (hz : MacField z) (h : MacField u) : MacField (z • u) :=
  ⟨((hz.tr 0).smul (h.tr 0)).p, fun x => by simpa only [mul_one] using! (hz.jet x).smul (h.jet x)⟩

lemma pds (h : MacField u) (l : List (Fin 4)) : MacField (pds l u) :=
  ⟨h.per.mono (fun g => per_pds g l), fun x => (h.jet x).pds l⟩

lemma pd (h : MacField u) (i : Fin 4) : MacField (pd i u) := h.pds [i]

lemma coef (h : MacField a) (t : WTerm) : MacField (t.coef a) := by
  let L := -entry t.1 t.2.1
  have g := h.pds t.subdirs
  exact ⟨((g.tr 0).clm L).p, fun x => by
    simpa only [mul_one] using! (g.jet x).clm_comp (L := L) (.const _)⟩

lemma lip (h : MacField u) (x y : Hy (V 4)) :
    ‖u (x+y) - u x‖ ≲[subp] ‖y‖ := by
  obtain ⟨C, hC, -, g⟩ := subp.uniform (fun _ => True)
    (fun x => ‖fderiv ℝ u x‖) (fun _ => 1) (fun x _ => (h.jet x).fderiv.val)
  apply subp.of_at hC
  filter_upwards [g, h.cd 1] with i g d
  simp only [abs_norm, abs_one, mul_one, forall_const] at g ⊢
  simpa only [add_sub_cancel_left] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => d.differentiable (by decide) z) (fun z _ => g z)
    (mem_univ x) (mem_univ (x+y))

lemma tr_wave (h : MacField a) (hu : TR 2 u) : TR 0 (wave a u) := by
  filter_upwards [h.tr 1, hu] with i a u
  exact a.wave (n:=0) u

end MacField

end

/-! #### Scalar reductions -/

section

abbrev Dim (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Fin (Module.finrank ℝ E)

variable [FiniteDimensional ℝ E]

def coord (i : Dim E) : E →L[ℝ] ℝ :=
  ((Module.finBasis ℝ E).coord i).toContinuousLinearMap

def dir (i : Dim E) : ℝ →L[ℝ] E :=
  .toSpanSingleton ℝ (Module.finBasis ℝ E i)

lemma reassemble (x : E) : ∑ i : Dim E, dir i (coord i x) = x :=
  (Module.finBasis ℝ E).sum_repr x

lemma reassembleF {α : Type} (u : α → E) :
    ∑ i : Dim E, dir i ∘ coord i ∘ u = u := by
  funext x; rw [Finset.sum_apply]; exact reassemble (u x)

lemma ext_dual {x y : E} (h : ∀ L : E →L[ℝ] ℝ, L x = L y) : x = y := by
  rw [← reassemble x, ← reassemble y]
  exact Finset.sum_congr rfl (fun i _ => congrArg (dir i) (h _))

lemma ext_dual_f {u v : V 4 → E} (h : ∀ L : E →L[ℝ] ℝ, L ∘ u = L ∘ v) : u = v :=
  funext fun x => ext_dual (fun L => congrFun (h L) x)

lemma reg_dual {u : V 4 → E} {n : ℕ∞ω} (h : ∀ L : E →L[ℝ] ℝ, Reg n (L ∘ u)) :
    Reg n u := by
  rw [← reassembleF u]
  exact .sum fun _ _ => (h _).clm _

lemma band_dual {u : V 4 → E} {C k} (h : ∀ L : E →L[ℝ] ℝ, Band C k (L ∘ u)) :
    Band C k u := by
  rw [← reassembleF u]
  exact .sum fun _ _ => (h _).clm _

end

section

variable {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} {A D : Hy ℝ}
variable {u : Hy (V 4 → E)} {a : Hy Coeff} {w : Hy (ℝ → ℝ)} {s : Hy ℝ}

lemma norm_clm_small (L : E →L[ℝ] F) (x : Hy E) : ‖L x‖ ≲[B] ‖x‖ :=
  B.of_at (B.const ‖L‖) (.of_forall (by intro i; simpa using L.le_opNorm x))

section
variable [hr : GRel R B]
include hr

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.l_clm
    {α : Type} [MeasurableSpace α] [Nonempty α] {u : Hy (α → E)}
    {μ : Hy (Measure α)} {p : OneTwo}
    (h : GBound R (L p μ) u A) (L : E →L[ℝ] F) :
    GBound R (Gauge.L p μ) (L ∘ u) A :=
  h.ldom fun x => norm_clm_small L (u x)

variable [FiniteDimensional ℝ E]

lemma g_dual
    {α : Type} {u : Hy (α → E)} {G : Hy (Gauge (α → E))} (hg : EvValid G)
    (h : ∀ (L : E →L[ℝ] ℝ) (M : ℝ →L[ℝ] E), GBound R G (M ∘ L ∘ u) A) :
    GBound R G u A := by
  have g : GBound R G (∑ i : Dim E, dir i ∘ coord i ∘ u) A :=
    hg.sum fun _ _ => h _ _
  exact g.congr (.of_forall (reassembleF u))

lemma l_dual
    {α : Type} [MeasurableSpace α] [Nonempty α] {u : Hy (α → E)}
    {μ : Hy (Measure α)} {p : OneTwo}
    (h : ∀ L : E →L[ℝ] ℝ, GBound R (Gauge.L p μ) (L ∘ u) A) :
    GBound R (Gauge.L p μ) u A :=
  g_dual L_ev fun L M => (h L).l_clm M

lemma yt_dual (h : ∀ L : E →L[ℝ] ℝ, GBound R (Yt a w) (L ∘ u) A) :
    GBound R (Yt a w) u A :=
  g_dual yt_ok fun L M => (h L).ytClm M

lemma xt_dual (h : ∀ L : E →L[ℝ] ℝ, GBound R (Xt a w) (L ∘ u) A) :
    GBound R (Xt a w) u A :=
  g_dual xt_ok fun L M => (h L).xtClm M

lemma ht_dual (h : ∀ L : E →L[ℝ] ℝ, GBound R (Ht s w) (L ∘ u) A) :
    GBound R (Ht s w) u A :=
  g_dual ht_ok fun L M => (h L).htClm M

lemma x_dual (h : ∀ L : E →L[ℝ] ℝ, GBound R (X a w) (L ∘ u) A) :
    GBound R (X a w) u A :=
  g_dual x_ok fun L M => (h L).xClm M

lemma h_dual (h : ∀ L : E →L[ℝ] ℝ, GBound R (H s w) (L ∘ u) A) :
    GBound R (H s w) u A :=
  g_dual h_ok fun L M => (h L).hClm M

lemma y_dual (h : ∀ L : E →L[ℝ] ℝ, GBound R (Y a w) (L ∘ u) A) :
    GBound R (Y a w) u A :=
  g_dual y_ok fun L M => (h L).yClm M

end

lemma norm_dual [FiniteDimensional ℝ E] [GRel R B] {x : Hy E}
    (h : ∀ L : E →L[ℝ] ℝ, R ‖L x‖ A) : R ‖x‖ A := by
  have hg : EvValid (ofNorm (E:=E)) := .of_forall ofNorm_valid
  have g : GBound R ofNorm (∑ i : Dim E, dir i (coord i x)) A :=
    hg.sum (fun _ _ => gbound_ofNorm_iff.mpr
      (GRel.pre (norm_clm_small _ _) (h _)))
  exact gbound_ofNorm_iff.mp (g.congr (.of_forall (reassemble x)))

lemma select_some {ι : Type*} {s : Finset ι} {f : Hy (ι → ℝ)}
    {P : Hy ℝ → Prop} (h0 : ∃ x, P x) (hf : ∀ i ∈ s, P (f i)) :
    ∃ x, P x ∧ (∑ i ∈ s, f i) ≲ x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := h0
    simp only [Finset.sum_empty]
    exact ⟨_,hx,.zero⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    obtain ⟨x,hx,b⟩ := ih (fun j hj => hf _ (Finset.mem_insert_of_mem hj))
    rcases bound_total (f i) x with c|c
    · exact ⟨_, hx, c.add b⟩
    · exact ⟨_, hf i (Finset.mem_insert_self ..), .add .rfl (b.trans c)⟩

lemma probe_dual [FiniteDimensional ℝ E] {N : Hy ((V 4 → E) → ℝ)}
    (hn : Ev (WeakProbe N)) (hu : TR ∞ u) :
    ∃ (L : E →L[ℝ] ℝ) (M : ℝ →L[ℝ] E), N u ≲ N (M ∘ L ∘ u) := by
  obtain ⟨x, ⟨L,M,rfl⟩, g⟩ := select_some
    (P := fun x => ∃ (L : E →L[ℝ] ℝ) (M : ℝ →L[ℝ] E),
      @x = (fun [UIdx] => N (M ∘ L ∘ u)))
    (f := fun i : Dim E => N (dir i ∘ coord i ∘ u))
    (s := Finset.univ) ⟨_,0,0,rfl⟩ (fun _ _ => ⟨_,_,rfl⟩)
  refine ⟨L,M,Bound.trans ?_ g⟩
  apply Bound.of_le
  · filter_upwards [hn, hu] with i n h using n.nonneg ⟨h.p,h.d⟩
  filter_upwards [hn, hu] with i n h
  have q : ProbeOn (Reg ∞) N := n.mono fun _ h => ⟨h.p,h.d⟩
  exact (congrArg N (reassembleF u)).symm.le.trans
    (q.sum Reg.zero (fun _ _ => Reg.add) (fun _ _ => (h.clm _).clm _))

/-! #### Testing -/

section

variable {v u₀ : V 4 → E} {z z' : V 4 → ℝ} {ι : Type*} {s₀ : Finset ι}

omit [NormedSpace ℝ E] in
lemma tor_int (h : Continuous v) : Integrable v tvol :=
  h.integrableOn_Icc

lemma test_sub (hz : Continuous z) (hu : Continuous v) (hv : Continuous u₀) :
    test z (v-u₀) = test z v - test z u₀ := by
  simp only [test_def, Pi.sub_apply, smul_sub]
  exact integral_sub (tor_int (hz.smul hu)) (tor_int (hz.smul hv))

lemma test_sum (hz : Continuous z) {v : ι → V 4 → E} (h : ∀ i ∈ s₀, Continuous (v i)) :
    test z (∑ i ∈ s₀, v i) = ∑ i ∈ s₀, test z (v i) := by
  simp only [test_def, Finset.sum_apply, Finset.smul_sum]
  exact integral_finsetSum _ fun i hi => tor_int (hz.smul (h i hi))

lemma sum_test (hv : Continuous v) {z : ι → V 4 → ℝ} (h : ∀ i ∈ s₀, Continuous (z i)) :
    test (∑ i ∈ s₀, z i) v = ∑ i ∈ s₀, test (z i) v := by
  simp only [test_def, Finset.sum_apply, Finset.sum_smul]
  exact integral_finsetSum _ fun i hi => tor_int ((h i hi).smul hv)

lemma test_comm (z z' : V 4 → ℝ) : test z z' = test z' z := by
  simp only [test_def, smul_eq_mul]
  simp_rw [mul_comm (z _) (z' _)]

lemma test_slide : test z (z' • v) = test (z' • z) v := by
  rw [test_def, test_def]
  congr 1; funext x
  change z x • z' x • v x = (z' x * z x) • v x
  rw [mul_comm, mul_smul]

lemma norm_test_le {r s} (hz : L2 tvol z r) (hv : L2 tvol v s) : ‖test z v‖ ≤ r*s := by
  rw [test_def]
  exact (hz.lcs hv (fun x => (norm_smul _ _).le)).lintegral

omit [NormedSpace ℝ E] in
lemma tor_l2 (h : Continuous v) : (L2 tvol).mem v :=
  ⟨_, Gauge.ball.lof_integrable_sq (tor_int (h.norm.pow 2))⟩

lemma test_self (h : Continuous z) : test z z = (L2 tvol).norm z ^ 2 := by
  rw [L2_norm_sq (tor_int (h.norm.pow 2)), test_def]
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, ← sq]

lemma l2_norm_dual (h : Continuous z) :
    ∃ c : ℝ, L2 tvol (c • z) 1 ∧ test (c • z) z = (L2 tvol).norm z := by
  let r := (L2 tvol).norm z
  refine ⟨r⁻¹, L_valid.mono (L_valid.smul _ (L_valid.self (tor_l2 h))) ?_, ?_⟩
  · have hr : 0 ≤ r := L_valid.norm_nonneg z
    rw [abs_inv, abs_of_nonneg hr]
    exact inv_mul_le_one
  · rw [smul_test, test_self h, smul_eq_mul, sq, ← mul_assoc]
    exact inv_mul_mul_self r

end

section
variable {z : Hy (V 4 → ℝ)} [hr : GRel R B]
include hr

lemma test_bound (hz : z ≲g[B, L2 tvol] A) (hu : GBound R (L2 tvol) u D) :
    R ‖test z u‖ (A*D) := by
  obtain ⟨_,h,g⟩ := hz
  obtain ⟨_,k,l⟩ := hu
  exact GRel.pre (.of_le (.of_forall (norm_nonneg _))
    (by filter_upwards [h, k] with i h k using norm_test_le h k))
    (GRel.mul_right g l)

lemma l2_test_dual [FiniteDimensional ℝ E] (hu : Ev (Continuous u))
    (h : ∀ (L : E →L[ℝ] ℝ) (c : Hy ℝ), Ev (L2 tvol (c • (L ∘ u)) 1) →
      R ‖test (c • (L ∘ u)) u‖ A) :
    GBound R (L2 tvol) u A := by
  apply l_dual
  intro L
  let v : Hy (V 4 → ℝ) := L ∘ u
  have hv : Ev (Continuous v) := hu.mono fun g => L.continuous.comp g
  obtain ⟨c,hc⟩ := ev_exists.mp (hv.mono l2_norm_dual)
  refine L_ev.iff.mpr ⟨hv.mono tor_l2, GRel.pre ?_ (h L c hc.left)⟩
  refine B.of_at (B.const ‖L‖) ?_
  filter_upwards [hu, hv, hc.right] with i u' v' eq
  change |(L2 tvol).norm v| ≤ ‖L‖ * |‖test (c • v) u‖|
  rw [← eq, abs_norm]
  change |test (c • v) (L ∘ u)| ≤ _
  rw [test_clm (v'.const_smul c) u' L]
  exact L.le_opNorm _

lemma l2_test_reg [FiniteDimensional ℝ E] {n : ℕ∞ω} (hu : TR n u)
    (h : ∀ z : Hy (V 4 → ℝ), TR n z → z ≲g[B, L2 tvol] 1 → R ‖test z u‖ A) :
    GBound R (L2 tvol) u A :=
  l2_test_dual hu.c (fun L c e => h _ ((hu.clm L).scale c) ⟨1,e,.rfl⟩)

end

/-! #### Selection against finite probes -/

namespace Fee

/- Bounded decreasing tolls, whose *drops* absorb localization costs.
Telescoping these will dispense with several geometric summations. -/

def slow (k : ℝ) : ℝ := 1 / logFee k

def near (l ε k : ℝ) : ℝ := 1 / (1+(k/l)^ε)

lemma slow_mem {k} (hk : 1 ≤ k) : slow k ∈ Icc 0 1 :=
  ⟨one_div_nonneg.mpr (zero_le_one.trans (one_le_logFee hk)),
    one_div_le_one_div_of_le one_pos (one_le_logFee hk) |>.trans (by simp)⟩

lemma near_mem {k l ε} (hk : 1 ≤ k) (hl : 1 ≤ l) : near l ε k ∈ Icc 0 1 := by
  have h : 1 ≤ 1+(k/l)^ε := le_add_of_nonneg_right (Real.rpow_nonneg
    (div_nonneg (zero_le_one.trans hk) (zero_le_one.trans hl)) _)
  exact ⟨one_div_nonneg.mpr (zero_le_one.trans h),
    one_div_le_one_div_of_le one_pos h |>.trans (by simp)⟩

def drop (f : ℝ → ℝ) (k : ℝ) := f k - f (k*2)

variable {k l : Hy ℝ} {ε : ℝ}

lemma slow_fee (hk : Ev (1 ≤ k)) :
    Ev (0 ≤ drop slow k) ∧ 1 ≲ logFee k ^ 2 * drop slow k := by
  have c : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have p := hk.mono one_le_logFee
  have h : Ev (drop slow k = Real.log 2 / (logFee k * (logFee k + Real.log 2))) := by
    filter_upwards [p,hk] with i p hk
    have s := one_pos.trans_le p
    have t : logFee (k*2) = logFee k + Real.log 2 := by
      unfold logFee
      rw [Real.log_mul (one_pos.trans_le hk).ne' (by norm_num), add_assoc]
    unfold drop slow
    rw [t, div_sub_div _ _ s.ne' (add_pos s c).ne']
    simp
  ugrow [p,h,c]

lemma near_fee (hk : Ev (1 ≤ k)) (hl : Ev (1 ≤ l)) (he : 0 < ε) :
    Ev (0 ≤ drop (near l ε) k) ∧ 1 ≲ (k/l+l/k)^ε * drop (near l ε) k := by
  have c : 1 < (2:ℝ)^ε := Real.one_lt_rpow (by norm_num) he
  let x : Hy ℝ := (k/l)^ε
  have p : Ev (0 < x ∧ x ≤ (k/l+l/k)^ε ∧ x⁻¹ ≤ (k/l+l/k)^ε) := by
    filter_upwards [hk,hl] with i hk hl
    have a := one_pos.trans_le hk
    have b := one_pos.trans_le hl
    unfold x
    rw [← Real.inv_rpow (div_pos a b).le, inv_div]
    exact ⟨by positivity, Real.rpow_le_rpow (by positivity)
      (le_add_of_nonneg_right (by positivity)) he.le,
      Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left (by positivity)) he.le⟩
  have h : Ev (drop (near l ε) k =
      (2^ε - 1) * x / ((1+x)*(1+x*2^ε))) := by
    filter_upwards [hk,hl] with i hk hl
    have a := one_pos.trans_le hk
    have b := one_pos.trans_le hl
    unfold drop near x
    rw [mul_div_right_comm, Real.mul_rpow (div_pos a b).le (by norm_num),
      div_sub_div _ _ (by positivity) (by positivity)]
    congr 1; ring
  ugrow [p,h,c,sub_pos.mpr c]

lemma drops_select {l ε : ℝ} (hl : 1 ≤ l) {N : ℝ} (hN : 0 ≤ N)
    {b : ℝ → ℝ} {n : ℕ} (hn : 0 < n)
    (h : N ≤ ∑ i ∈ Finset.range n, 2 * b (2^i)) :
    ∃ k, Dyadic k ∧ N * (drop slow k + drop (near l ε) k) ≤ 4 * b k := by
  have sumle (f : ℝ → ℝ) (hf : ∀ k, 1 ≤ k → f k ∈ Icc 0 1) :
      (∑ i ∈ Finset.range n, drop f (2^i)) ≤ 1 := by
    simp only [drop, ← pow_succ]
    rw [Finset.sum_range_sub' (fun i => f (2^i))]
    exact sub_le_self _ (hf _ (one_le_pow₀ (by norm_num))).1 |>.trans
      (hf _ (one_le_pow₀ (by norm_num))).2
  have hsum : (∑ i ∈ Finset.range n,
      N * (drop slow (2^i) + drop (near l ε) (2^i))) ≤
      ∑ i ∈ Finset.range n, 4 * b (2^i) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (sumle slow (fun _ => slow_mem)) (sumle (near l ε) (fun _ g => near_mem g hl))) hN) ?_
    rw [← Finset.mul_sum] at h ⊢
    linarith only [h]
  obtain ⟨i,-,g⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hn.ne') hsum
  exact ⟨_, ⟨i,rfl⟩, g⟩

lemma select (hl : Ev (1 ≤ l)) (he : 0 < ε)
    {N : Hy ℝ} (hN : Ev (0 ≤ N)) {b : Hy (ℝ → ℝ)}
    (h : Ev (∃ n : ℕ, 0 < n ∧ N ≤ ∑ i ∈ Finset.range n, 2 * b (2^i))) :
    ∃ k : Hy ℝ, Ev (Dyadic k) ∧ N ≲ logFee k ^ 2 * b k ∧ N ≲ (k/l+l/k)^ε * b k := by
  have s : Ev (∃ k, Dyadic k ∧ N * (drop slow k + drop (near l ε) k) ≤ 4 * b k) := by
    filter_upwards [hl,hN,h] with i hl hN ⟨_,hn,h⟩ using drops_select hl hN hn h
  obtain ⟨k,g⟩ := ev_exists.mp s
  refine ⟨k,g.left,?_⟩
  have hk := g.left.mono Dyadic.one_le
  ugrow [g.right, hN, slow_fee hk, near_fee hk hl he]

end Fee

/-- Uniform-resolution approximation; no convergence in the ultimate
Besov norm is needed. -/
structure Resolution (u : V 4 → E) (v : ℝ → V 4 → E) : Prop where
  good : Reg 0 u
  term {k} : Dyadic k → Reg 0 (v k)
  approx (ε : ℝ) : 0 < ε → ∃ n : ℕ, 0 < n ∧ ∀ x,
    ‖u x - (∑ i ∈ Finset.range n, v (2^i)) x‖ ≤ ε

lemma Admits.reg {N : (V 4 → E) → ℝ} (h : Admits N) : ProbeOn (Reg 0) N :=
  h.toProbeOn.mono fun _ u => ⟨u.p, u.c⟩

lemma Resolution.detect {u : V 4 → E} {v : ℝ → V 4 → E} (h : Resolution u v)
    {N : (V 4 → E) → ℝ} (g : Admits N) :
    ∃ n : ℕ, 0 < n ∧ N u ≤ ∑ i ∈ Finset.range n, 2 * N (v (2^i)) := by
  obtain ⟨K,hK,b⟩ := g.bound
  have hv (i : ℕ) := h.term (k := 2^i) ⟨i,rfl⟩
  rcases le_or_gt (N u) 0 with nu|nu
  · exact ⟨1, one_pos, nu.trans (Finset.sum_nonneg fun i _ =>
      mul_nonneg (by norm_num) (g.reg.nonneg (hv i)))⟩
  let ε := (N u / 2)/(K+1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨n,hn,app⟩ := h.approx ε he
  let s := ∑ i ∈ Finset.range n, v (2^i)
  have hs : Reg 0 s := .sum fun i _ => hv i
  have d := h.good.sub hs
  have e : N (u-s) ≤ N u / 2 := calc
    _ ≤ K*ε := b d.p d.c app
    _ ≤ (K+1)*ε := add_one_mul K ε ▸ le_add_of_nonneg_right he.le
    _ = _ := mul_div_cancel₀ _ (by positivity)
  refine ⟨n,hn,?_⟩
  rw [← Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show N s ≤ _ from
    g.reg.sum Reg.zero (fun _ _ => Reg.add) (fun i _ => hv i)) (by norm_num))
  have t := g.reg.add d hs
  rw [sub_add_cancel] at t
  linarith only [e,t]

lemma select_resolution {v : Hy (ℝ → V 4 → E)} (h : Ev (Resolution u v))
    {N : Hy ((V 4 → E) → ℝ)} (hn : Ev (Admits N)) {l : Hy ℝ} (hl : Ev (1 ≤ l))
    {ε : ℝ} (he : 0 < ε) :
    ∃ k : Hy ℝ, Ev (Dyadic k) ∧
      N u ≲ logFee k ^ 2 * N (v k) ∧
      N u ≲ (k/l + l/k) ^ ε * N (v k) :=
  Fee.select (b := fun k => N (v k)) hl he
    ((hn.and h).mono fun ⟨g,h⟩ => g.reg.nonneg h.good)
    ((hn.and h).mono fun ⟨g,h⟩ => h.detect g)

/-! #### Interpolation to atomic selection

Given a family approximating a packet to the modulation-`m` accuracy with
the corresponding wave cost (see the normal equations in the extraction
proof), select a modulation and a single atom paying any given weak probe.
This implements the dyadic telescoping in modulation.
-/

structure Approx [Zoom] (a : Hy Coeff) (C : ℝ) (k : Hy ℝ) (u : Hy (V 4 → E))
    (A m : Hy ℝ) (v : Hy (V 4 → E)) : Prop where
  band : Ev (Band C k v)
  err : u-v ≲g[subp, L2 tvol] A / √(k*m)
  cost : wave a v ≲g[subp, L2 tvol] A * √(k*m)

def Selected [Zoom] (a : Hy Coeff) (C : ℝ) (k : Hy ℝ) (u : Hy (V 4 → E)) (A : Hy ℝ) : Prop :=
  ∀ ⦃N : Hy ((V 4 → E) → ℝ)⦄, Ev (WeakProbe N) →
    ∃ (m : Hy ℝ) (z : Hy (V 4 → E)), Ev (Atom a C k m z) ∧
      N u ≲[subp] A * logFee k * N z

lemma wave_sub {v w : V 4 → E} {a : Coeff} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) :
    wave a (v-w) = wave a v - wave a w := by
  rw [eq_sub_iff_add_eq, ← wave_add (u:=v-w) (hv.sub hw) hw, sub_add_cancel]

namespace Approx

variable [Zoom] {k m : Hy ℝ} {C : ℝ} {v w : Hy (V 4 → E)}

lemma jump (hm : Ev (1 ≤ m)) (hk : Ev (m ≤ k))
    (h : Approx a C k u A m v) (g : Approx a C k u A (m*2) w) :
    AtomBd a C k m (w-v) A where
  m1 := hm
  mle := hk
  band := (g.band.and h.band).mono fun p => p.1.sub p.2
  size := (L_ev.sub h.err (g.err.trans (by ugrow [hm,hk]))).congr
    (.of_forall (sub_sub_sub_cancel_left _ _ _))
  waveSize := (L_ev.sub (g.cost.trans (by ugrow [hm,hk])) h.cost).congr
    ((g.band.and h.band).mono fun p => (wave_sub (p.1.smooth.of_le (by decide))
      (p.2.smooth.of_le (by decide))).symm)

lemma congr (h : Approx a C k u A m v) (e : Ev (v = w)) :
    Approx a C k u A m w :=
  ⟨(h.band.and e).mono (fun p => p.2 ▸ p.1),
   h.err.congr (e.mono fun e => congrArg _ e),
   h.cost.congr (e.mono fun e => congrArg _ e)⟩

omit [Zoom] in
private lemma step {k : ℝ} (hk : 1 ≤ k) (f : ℝ → ℝ) {x}
    (h : f 1 = 0) (g : ∀ t > k, f t = x) :
    ∃ m r : ℝ, 1 ≤ m ∧ m ≤ k ∧ 1 ≤ r ∧ (r-1) * Real.log 2 ≤ Real.log k ∧
      x ≤ r * (f (m*2) - f m) := by
  obtain ⟨n,hn,hg⟩ := exists_nat_pow_near hk (one_lt_two (α:=ℝ))
  have sum := Finset.sum_range_sub (fun i => f (2^i)) (n+1)
  rw [pow_zero, h, sub_zero, g _ hg] at sum
  have eq : (∑ _i ∈ Finset.range (n+1), x) =
      ∑ i ∈ Finset.range (n+1), (n+1 : ℝ) * (f (2^(i+1)) - f (2^i)) := by
    rw [← Finset.mul_sum, sum]; simp
  obtain ⟨i,hi,le⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)) eq.le
  rw [pow_succ] at le
  refine ⟨2^i,n+1,one_le_pow₀ (by norm_num),
    (pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans hn,
    by simp, ?_, le⟩
  rw [add_sub_cancel_right, ← Real.log_pow]
  exact Real.log_le_log (by positivity) hn

lemma select (hk : Ev (1 ≤ k)) (hu : Ev (Band C k u))
    (small : u ≲g[subp, L2 tvol] A / √k)
    (band_end : ∀ z : Hy (V 4 → E), Ev (Band C k z) →
      z ≲g[subp, L2 tvol] A / k →
      wave a z ≲g[subp, L2 tvol] A * k)
    (V' : Hy (ℝ → V 4 → E))
    (hV : ∀ m : Hy ℝ, Ev (1 ≤ m) → Ev (m ≤ k) →
      Approx a C k u A m (V' m)) :
    Selected a C k u A := by
  have endcost : wave a u ≲g[subp, L2 tvol] A * k := by
    have p := hV k hk (.of_forall le_rfl)
    have b := band_end (u-V' k) ((hu.and p.band).mono fun e => e.1.sub e.2)
      (p.err.trans (by ugrow [hk]))
    refine (L_ev.add b (p.cost.trans (by ugrow [hk]))).congr ?_
    filter_upwards [hu, p.band] with i e f
    rw [wave_sub (e.smooth.of_le (by decide)) (f.smooth.of_le (by decide)), sub_add_cancel]
  let U : Hy (ℝ → V 4 → E) := fun m => if m = 1 then 0 else if k < m then u else V' m
  have app (m : Hy ℝ) (hm : Ev (1 ≤ m)) : Approx a C k u A m (U m) := by
    by_cases e : Ev (m = 1)
    · have g : Approx a C k u A m 0 := by
        refine ⟨.of_forall Band.zero, ?_, ?_⟩
        · simp only [sub_zero]
          exact small.trans (by ugrow [e])
        · simp only [wave_zero]
          exact .lzero
      exact g.congr (e.mono fun e => (ite_eq_left e).symm)
    have ne := ev_not.mpr e
    by_cases l : Ev (k < m)
    · have g : Approx a C k u A m u :=
        ⟨hu, by simp only [sub_self]; exact .lzero, endcost.trans (by ugrow [l,hk])⟩
      exact g.congr (by filter_upwards [ne,l] with i ne l; simp [U,ne,l])
    have le := ev_not.mpr l
    exact (hV m hm (le.mono le_of_not_gt)).congr
      (by filter_upwards [ne,le] with i ne l; simp [U,ne,l])
  intro N hn
  have mext : Ev (∃ m r : ℝ, 1 ≤ m ∧ m ≤ k ∧ 1 ≤ r ∧
      (r-1)*Real.log 2 ≤ Real.log k ∧ N u ≤ r * (N (U (m*2)) - N (U m))) := by
    filter_upwards [hk,hn] with i hk hn
    refine step hk (fun m => N (U m)) ?_ ?_
    · simpa [U] using hn.zero ⟨fun _ _ => rfl, Reg.zero.d⟩
    · intro t ht
      simp [U,(hk.trans_lt ht).ne',ht]
  obtain ⟨m, em⟩ := ev_exists.mp mext
  obtain ⟨r,s⟩ := ev_exists.mp em
  have p := app m s.left
  have q := app (m*2) (s.left.mono fun h => one_le_mul_of_one_le_of_one_le h (by norm_num))
  have j := jump s.left s.right.left p q
  obtain ⟨c,z,hc,hz,e⟩ := j.normalize
  refine ⟨m,z,hz,?_⟩
  have le : Ev (0 ≤ N u ∧ N u ≤ r * (|c| * N z)) := by
    filter_upwards [hn, hu, s, p.band, j.band, hz, e]
      with i n a s b d z eq
    rcases s with ⟨_,_,r1,_,l⟩
    refine ⟨n.nonneg ⟨a.per,a.smooth⟩, l.trans (mul_le_mul_of_nonneg_left ?_
      (zero_le_one.trans r1))⟩
    have add := n.add ⟨d.per,d.smooth⟩ ⟨b.per,b.smooth⟩
    rw [sub_add_cancel, eq, n.smul c ⟨z.band.per,z.band.smooth⟩] at add
    exact sub_le_iff_le_add.mpr add
  have lr : r ≲ logFee k := by
    unfold logFee
    ugrow [s.right.right.right.left, s.right.right.left, hk.mono Real.log_nonneg,
      Real.log_pos (by norm_num : (1:ℝ) < 2)]
  ugrow [le, lr, hc]

end Approx

lemma ProbeOn.pre {p : (V 4 → E) → Prop} {q : (V 4 → F) → Prop}
    {N : (V 4 → F) → ℝ} (h : ProbeOn q N) {T : (V 4 → E) → V 4 → F}
    (hq : ∀ ⦃u⦄, p u → q (T u))
    (ha : ∀ ⦃u v⦄, p u → p v → T (u+v) = T u + T v)
    (hs : ∀ ⦃u⦄ (c : ℝ), p u → T (c • u) = c • T u) :
    ProbeOn p (fun u => N (T u)) where
  nonneg hu := h.nonneg (hq hu)
  add hu hv := by rw [ha hu hv]; exact h.add (hq hu) (hq hv)
  smul c hu := by rw [hs c hu]; exact h.smul c (hq hu)

lemma WeakProbe.clm {N : (V 4 → F) → ℝ} (h : WeakProbe N)
    (L : E →L[ℝ] F) : WeakProbe (fun u => N (L ∘ u)) :=
  ProbeOn.pre h (T := fun u => L ∘ u)
    (fun _ e => ⟨fun x k => congrArg L (e.1 x k), L.contDiff.comp e.2⟩)
    (fun _ _ _ _ => funext fun _ => map_add ..)
    (fun _ _ _ => funext fun _ => map_smul ..)

lemma Selected.dual [Zoom] [FiniteDimensional ℝ E]
    (hu : TR ∞ u) {C : ℝ} {k : Hy ℝ}
    (h : ∀ L : E →L[ℝ] ℝ, Selected a C k (L ∘ u) A) :
    Selected a C k u A := by
  intro N hn
  obtain ⟨L,M,p⟩ := probe_dual hn hu
  obtain ⟨m,z,a₁,q⟩ := h L (N := fun v => N (M ∘ v)) (hn.mono fun g => g.clm M)
  obtain ⟨c,v,hc,hv,e⟩ := ((AtomBd.ofAtom a₁).clm M).normalize
  refine ⟨m,v,hv,?_⟩
  have eq : Ev (N (M ∘ z) = |c| * N v) := by
    filter_upwards [hn,hv,e] with i g b e
    rw [e]
    exact g.smul c ⟨b.band.per,b.band.smooth⟩
  ugrow [p,q,hc,eq]

end

/-! #### Producing the interpolation family by normal equations -/

def bandSpace (C k : ℝ) : Submodule ℝ (V 4 → E) where
  carrier := {u | Band C k u}
  zero_mem' := Band.zero
  add_mem' := Band.add
  smul_mem' c _ h := Band.smul h c

namespace Normal

private lemma gram {H : Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (g : H → Module.Dual ℝ H)
    (hs : ∀ x y, g x y = g y x)
    (hd : ∀ x, g x x = 0 → x = 0)
    (f : Module.Dual ℝ H) :
    ∃ x, ∀ y, g x y = f y := by
  let L : H →ₗ[ℝ] Module.Dual ℝ H := {
    toFun := g
    map_add' := by
      intro x y
      refine LinearMap.ext (fun z => ?_)
      rw [LinearMap.add_apply, hs, map_add, hs z x, hs z y]
    map_smul' := by
      intro c x
      refine LinearMap.ext (fun z => ?_)
      rw [LinearMap.smul_apply, hs, map_smul, hs z]
      rfl }
  have inj : Function.Injective L :=
    (injective_iff_map_eq_zero L).mpr (fun x e => hd _ (DFunLike.congr_fun e x))
  obtain ⟨x,e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp inj f
  exact ⟨x,DFunLike.congr_fun e⟩

local notation "S" => V 4 → ℝ

def bTerm (a : Coeff) (t : ℝ) (v : S) : S := t⁻¹ • wave a v

/-- The identity is written with the error in second position. -/
structure Solution (a : Coeff) (C k t : ℝ) (u v : S) : Prop where
  band : Band C k v
  identity {z} : Band C k z →
    t * test z (u-v) = test (bTerm a t v) (wave a z)

section

variable {a : Coeff} {C k t : ℝ} {u v : S}

lemma ex (hf : FiniteDimensional ℝ (bandSpace (E:=ℝ) C k))
    (hu : Continuous u) (ha : Reg 1 a) (ht : 0 < t) :
    ∃ v, Solution a C k t u v := by
  let H := bandSpace (E:=ℝ) C k
  have reg (x : H) : Reg 2 (x : S) := (Band.reg x.prop).mono (by decide)
  have c (x : H) := (reg x).c
  have w (x : H) := (ha.wave (n:=0) (reg x)).c
  let G (x : H) : Module.Dual ℝ H := {
    toFun := fun y => t * test x y + t⁻¹ * test (wave a x) (wave a y)
    map_add' := by
      intro y z
      rw [Submodule.coe_add, wave_add (reg y).d (reg z).d,
        test_add (c x) (c y) (c z), test_add (w x) (w y) (w z),
        mul_add, mul_add, add_add_add_comm]
    map_smul' := by
      intro s y
      simp only [Submodule.coe_smul_of_tower, wave_smul, test_smul,
        RingHom.id_apply, smul_eq_mul]
      rw [mul_left_comm _ s, mul_left_comm t⁻¹ s, ← mul_add] }
  have hs (x y : H) : G x y = G y x :=
    congrArg₂ (fun f g => t*f+t⁻¹*g) (test_comm ..) (test_comm ..)
  have hd (x : H) (e : G x x = 0) : x = 0 := by
    change t * test x x + t⁻¹ * test (wave a x) (wave a x) = 0 at e
    rw [test_self (c _), test_self (w _)] at e
    have b := (add_eq_zero_iff_of_nonneg
      (mul_nonneg ht.le (sq_nonneg _))
      (mul_nonneg (inv_pos.mpr ht).le (sq_nonneg _))).mp e
    have n := sq_eq_zero_iff.mp ((mul_eq_zero.mp b.1).resolve_left ht.ne')
    have s := L_valid.self (tor_l2 (c x))
    rw [n] at s
    exact Subtype.ext (zero_of_torus_L2 (reg x).p (c x) s)
  let f : Module.Dual ℝ H := {
    toFun := fun y => t * test u y
    map_add' := fun x y => by rw [Submodule.coe_add, test_add hu (c x) (c y), mul_add]
    map_smul' := fun s x => by
      rw [Submodule.coe_smul_of_tower, test_smul]
      exact mul_left_comm .. }
  obtain ⟨v,h⟩ := gram G hs hd f
  refine ⟨v,v.prop, fun {z} hz => ?_⟩
  have p : _ = t * test u z := h ⟨z,hz⟩
  rw [test_sub hz.continuous hu (c v), test_comm z u, test_comm z v,
    mul_sub, ← p, bTerm, smul_test]
  exact add_sub_cancel_left _ _

lemma Solution.energy (h : Solution a C k t u v) (hu : Continuous u) (ha : Reg 1 a) :
    t * test u (u-v) =
      t * (L2 tvol).norm (u-v) ^ 2 + t⁻¹ * (L2 tvol).norm (wave a v) ^ 2 := by
  have rv := h.band.reg
  have e := h.identity h.band
  rw [bTerm, smul_test, smul_eq_mul,
    test_self (ha.wave (n:=0) (rv.mono (by decide))).c] at e
  have c : Continuous (u-v) := hu.sub rv.c
  rw [← test_self c, ← e, ← mul_add, test_comm v, ← test_add c c rv.c,
    sub_add_cancel, test_comm u]

end

variable [Zoom]

/-- Smooth self-adjoint annular projector onto an enlarged band (not
required to be idempotent), with first-order commutator bound. -/
structure Projector (a : Hy Coeff) (C : ℝ) (k : Hy ℝ)
    (P : Hy ((S) → S)) : Prop where
  band {z : Hy (S)} : TR 0 z → Ev (Band C k (P z))
  adj {z y : Hy (S)} : TR 0 z → TR 0 y → Ev (test (P z) y = test z (P y))
  l2 {z : Hy (S)} {D : Hy ℝ} : TR 0 z →
    z ≲g[subp, L2 tvol] D → P z ≲g[subp, L2 tvol] D
  comm {z : Hy (S)} {D : Hy ℝ} : TR 2 z →
    z ≲g[subp, L2 tvol] D →
    P (wave a z) - wave a (P z) ≲g[subp, L2 tvol] k * D

variable {a : Hy Coeff} {C : ℝ} {k m A : Hy ℝ} {u v : Hy (S)} {P : Hy ((S) → S)}

lemma approx
    (ha : MacField a)
    (ibp : ∀ ⦃x y : Hy (S)⦄, TR 2 x → TR 2 y →
      Ev (test x (wave a y) = test (wave a x) y))
    (p : Projector a C k P)
    (hm : Ev (1 ≤ m)) (hk : Ev (m ≤ k))
    (hu : TR 2 u) (fixP : Ev (P u = u))
    (small : u ≲g[subp, L2 tvol] A / √k)
    (bound : ∀ ⦃z : Hy (S)⦄ ⦃D : Hy ℝ⦄, AtomBd a C k m z D →
      test z (wave a u) ≲[subp] D * A)
    (h : Ev (Solution a C k (k*m) u v)) :
    Approx a C k u A m v := by
  have band := h.mono Solution.band
  have rv : TR 2 v := (TR.of_band band).lower (by decide)
  have wv := ha.tr_wave rv
  let b : Hy (S) := bTerm a (k*m) v
  let Q : Hy ℝ := √(k*m * test u (u-v))
  have rb : TR 0 b := wv.scale _
  have ei : Ev (k*m * test u (u-v) =
      k*m * (L2 tvol).norm (u-v) ^ 2 + (k*m)⁻¹ * (L2 tvol).norm (wave a v) ^ 2) := by
    filter_upwards [h,hu.c,ha.tr 1] with i h r d using h.energy r d
  have err : u-v ≲g[subp, L2 tvol] Q / √(k*m) :=
    L_ev.iff.mpr ⟨(hu.sub rv).c.mono tor_l2, by unfold Q; ugrow [hm,hk,ei]⟩
  have cost : wave a v ≲g[subp, L2 tvol] Q * √(k*m) :=
    L_ev.iff.mpr ⟨wv.c.mono tor_l2, by unfold Q; ugrow [hm,hk,ei]⟩
  have bc : b ≲g[subp, L2 tvol] Q / √(k*m) :=
    (L_ev.smul (.refl (k*m)⁻¹) cost).trans (by ugrow [hm,hk])
  -- Projected Euler-Lagrange identity, up to the commutator
  have cmp (z : Hy (S)) (hz : TR 2 z)
      (D : Hy ℝ) (cz : z ≲g[subp, L2 tvol] D) :
      test (P b) (wave a z) - k*m * test (P z) (u-v)
        ≲[subp] Q / √(k*m) * (k * D) := by
    have eq : Ev (test (P b) (wave a z) - k*m * test (P z) (u-v) =
        test b (P (wave a z) - wave a (P z))) := by
      have wz := ha.tr_wave hz
      have bz := p.band hz.base
      have wp := ha.tr_wave ((TR.of_band bz).lower (by decide))
      filter_upwards [h, p.adj rb wz, bz, p.band wz, rb.c, wp.c]
        with i h adj bz bw c d
      rw [test_sub c bw.continuous d, adj, h.identity bz]
    ugrow [eq,test_bound bc (p.comm hz cz)]
  -- P b is an atom up to the energy.
  have pb := p.band rb
  have rpb : TR 2 (P b) := (TR.of_band pb).lower (by decide)
  have wpb : TR 2 (wave a (P b)) := by
    filter_upwards [ha.tr 3,pb] with i d bz
    exact d.wave (n:=2) (bz.reg.mono (by decide))
  have atom : AtomBd a C k m (P b) Q := by
    refine ⟨hm,hk,pb,p.l2 rb bc,l2_test_reg wpb ?_⟩
    intro z hz cz
    have eq : Ev (test z (wave a (P b)) = test (P b) (wave a z)) :=
      (ibp rpb hz).mono fun e => (test_comm ..).trans e.symm
    ugrow [eq,hm,hk,cmp z hz 1 cz,test_bound (p.l2 hz.base cz) err]
  -- Use the equation also with z=u; this time the pairing of the
  -- projected b with wave u is controlled by atomic testing.
  have gain : Q ≲[subp] A := by
    have c := cmp u hu _ small
    have e : Ev (Q = √(k*m * test (P u) (u-v))) := by
      filter_upwards [fixP] with i f
      rw [f]
    ugrow [c,e,bound atom,hk,hm]
  exact ⟨band, err.trans (by ugrow [gain]), cost.trans (by ugrow [gain])⟩

/-- Extract the atomic estimate from testing wave at unit price,
given L²-normalization and Fourier multiplier properties. -/
lemma selected
    (ha : MacField a)
    (ibp : ∀ ⦃x y : Hy (S)⦄, TR 2 x → TR 2 y →
      Ev (test x (wave a y) = test (wave a x) y))
    (p : Projector a C k P)
    (finite : Ev (FiniteDimensional ℝ (bandSpace (E:=ℝ) C k)))
    (band_end : ∀ z : Hy (S), Ev (Band C k z) →
      z ≲g[subp, L2 tvol] A / k →
      wave a z ≲g[subp, L2 tvol] A * k)
    (hk : Ev (1 ≤ k))
    (hu : Ev (Band C k u)) (fixP : Ev (P u = u))
    (small : u ≲g[subp, L2 tvol] A / √k)
    (bound : ∀ ⦃m : Hy ℝ⦄ ⦃z : Hy (S)⦄ ⦃D : Hy ℝ⦄, AtomBd a C k m z D →
      test z (wave a u) ≲[subp] D * A) :
    Selected a C k u A := by
  have s : Ev (∃ f : ℝ → S, ∀ m ≥ 1, Solution a C k (k*m) u (f m)) := by
    filter_upwards [hk,hu,finite,ha.tr 1] with i hk hu fin d
    choose! f hf using (fun m (hm : 1 ≤ m) =>
      ex fin hu.continuous d (mul_pos (one_pos.trans_le hk) (one_pos.trans_le hm)))
    exact ⟨f,hf⟩
  obtain ⟨f,hf⟩ := ev_exists.mp s
  apply Approx.select hk hu small band_end f
  intro m hm le
  exact approx ha ibp p hm le ((TR.of_band hu).lower (by decide))
    fixP small (@bound m) (hm.mp (hf.all m))

end Normal

end Rig.Spaces

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
