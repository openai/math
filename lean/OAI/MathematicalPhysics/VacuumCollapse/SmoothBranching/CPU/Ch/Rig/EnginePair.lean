module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig.EngineClip

/-!
# Compatibility of neighboring steps

If a pair product survives at two positions, each step has a gate and the
two gates fit to precision frequency^(-.499) at their meeting ends
(`link`). We include adjoint products; a fixed output position is honored
exactly when it's at a non-meeting output.

We tune the frequency scale in each step separately and do a single stationary
test in the joint variables. Momentum compatibility, from the middle-position
gradient, then forces equality of the two frequency exponents. These arguments
are symmetric in the two legs; we use a flag to specify the meeting end.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix DecArith

open Ultra Param Filter Bichar MeasureTheory SpK
open scoped FastInstances FastInstances.Normed
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

open Micro

/-! ## Matrix note operations -/

def flipM : Mtx →L[ℝ] Mtx := (starL' ℝ).toContinuousLinearMap

def mix : Mtx →L[ℝ] Mtx →L[ℝ] Mtx :=
  (isBoundedBilinearMap_of_linear (LinearMap.mul ℝ Mtx)).toContinuousLinearMap

theorem mix_apply (A B : Mtx) : mix A B = A * B := rfl

namespace Note

def flip (n : Note Mtx) : Note Mtx := ⟨-n.ph,n.ampᴴ⟩
def mul (n m : Note Mtx) : Note Mtx := n.combine (·*·) m

theorem flip_val (n : Note Mtx) : n.flip.val = n.valᴴ := by
  simp only [val,flip,Matrix.conjTranspose_smul,Complex.star_def,conj_cis]

theorem mul_val (n m : Note Mtx) : (n.mul m).val = n.val * m.val := by
  simp only [val,mul,combine,cis_add,smul_mul_assoc,mul_smul_comm,mul_smul]
  exact smul_comm ..

end Note

section

variable [Scale] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Hy ℝ} {n m : Hy (E → Note Mtx)} {x : Hy E}

theorem Paid.flip [Sound] (h : Paid p 0 n x) : Paid p 0 (fun z => (n z).flip) x :=
  ⟨h.phase.neg,h.amp.map flipM⟩

theorem Paid.mul [Sound] (h : Paid p 0 n x) (g : Paid p 0 m x) :
    Paid p 0 (fun z => (n z).mul (m z)) x :=
  (h.combine mix g).cost (.of_forall (add_zero _))

theorem hush_compare [Sound] (hf : Paid p 0 n x) (hg : Paid p 0 m x)
    (h : Hush p (fun z => (n z).flip.mul (m z)) x) (v : E) :
    Gap (-p) (fderiv ℝ (fun z => (n z).ph) x v) (fderiv ℝ (fun z => (m z).ph) x v) := by
  apply Gap.symm
  refine (hush_apply h v).congr ?_
  filter_upwards [hf.diff,hg.diff] with _ hn hm
  exact (DFunLike.congr_fun
    (hn.hasFDerivAt.neg.add hm.hasFDerivAt).fderiv v).trans (neg_add_eq_sub ..)

end

/-! ## Orienting the leg -/

/-- Orient a step toward a given end (`true` = exit; `false` = entry). -/
def toward : Bool → SpK → SpK
  | true => id
  | false => SpK.adj

/-- Port of a step at the given end. -/
def Take.port (T : Take) (b : Bool) (F : Sym) (q : Phase) : Phase :=
  match b with
  | true => exit F T.s T.t q
  | false => entry F T.s T.t q

structure Leg where
  T : Take
  anchor : V 3
  K : ℝ

namespace Leg

def cam (A : Leg) := A.T.camera A.K

variable (A : Leg)

def x : Bool → V 3 → V 3
  | true,d => d
  | false,_ => A.anchor

def y : Bool → V 3 → V 3
  | true,_ => A.anchor
  | false,d => d

def w (b : Bool) (d u : V 3) : Args := (A.T.s,A.T.t,A.x b d,u)

def base (b : Bool) (F : Sym) (d u : V 3) :=
  A.cam.clip F (A.w b d u) (A.y b d)

def voice : Bool → Sym → V 3 → V 3 → Note Mtx
  | true,F,d,u => A.base true F d u
  | false,F,d,u => (A.base false F d u).flip

def kernel (b : Bool) (F : Sym) (d : V 3) : Mtx :=
  toward b (A.T.tap F) d A.anchor

theorem integrates {F : Sym} (hk : A.K ≠ 0) (hg : F.Regular 0 A.T.m A.T.s A.T.t)
    (b : Bool) (d : V 3) :
    Integrates (fun u => (A.voice b F d u).val) (A.cam.jac • A.kernel b F d) := by
  cases b
  · have h := (A.cam.integrates hk hg A.anchor d).map flipM
    rw [map_smul] at h
    simp only [voice, Note.flip_val]
    exact h
  · exact A.cam.integrates hk hg ..

theorem base_ne {b : Bool} {F : Sym} {d u : V 3} (h : (A.voice b F d u).amp ≠ 0) :
    (A.base b F d u).amp ≠ 0 := by
  cases b
  · intro he
    exact h (by simp [voice,Note.flip,he])
  exact h

def point (b : Bool) (d u : V 3) := A.cam.point (A.w b d u)

def port (b : Bool) (F : Sym) (d u : V 3) := A.T.port b F (A.point b d u)

def kick : Bool → Sym → V 3 → V 3 → V 3
  | true,F,d,u => recoil F A.cam (A.w true d u) (A.y true d)
  | false,F,d,u => -recoil F A.cam (A.w false d u) (A.y false d)

end Leg

abbrev Duo := (V 3 × V 3) × V 3

def middle : Duo →L[ℝ] V 3 :=
  (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.fst ..)
def u₁ : Duo →L[ℝ] V 3 :=
  (ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.fst ..)
def u₂ : Duo →L[ℝ] V 3 := ContinuousLinearMap.snd ..

def song (A : Leg) (b : Bool) (F : Sym) (u : Duo →L[ℝ] V 3) (z : Duo) :=
  A.voice b F (middle z) (u z)

def duet (A B : Leg) (a b : Bool) (F : Sym) (z : Duo) :=
  (song A a F u₁ z).flip.mul (song B b F u₂ z)

theorem duet_ne {A B : Leg} {a b : Bool} {F : Sym} {z : Duo}
    (h : (duet A B a b F z).amp ≠ 0) :
    (song A a F u₁ z).amp ≠ 0 ∧ (song B b F u₂ z).amp ≠ 0 := by
  change (song A a F u₁ z).ampᴴ * (song B b F u₂ z).amp ≠ 0 at h
  exact ⟨fun he => h (by rw [he,Matrix.conjTranspose_zero,zero_mul]),right_ne_zero_of_mul h⟩

/-! ## Cross products -/

def cross (a b : Bool) (K L : SpK) : SpK :=
  (toward a K).adj.comp (toward b L)

theorem toward_nice (a : Bool) {K : SpK} (h : K.Nice) : (toward a K).Nice := by
  cases a
  · exact h.adj
  · exact h

theorem cross_eq (a b : Bool) {K L : SpK} (h : K.Nice) (g : L.Nice) (x y : V 3) :
    cross a b K L x y = ∫ d, (toward a K d x)ᴴ * toward b L d y :=
  (toward_nice a h).adj.comp_eq (toward_nice b g) x y

theorem int_mix {f g : V 3 → Mtx} {A B : Mtx} (h : Integrates f A) (g' : Integrates g B) :
    ∫ u, ∫ v, (f u)ᴴ * g v = Aᴴ * B := by
  have inner (u) : ∫ v, (f u)ᴴ * g v = (f u)ᴴ * B := (g'.map (mix _)).2
  simp only [inner]
  exact (h.map ((mix.flip B).comp flipM)).2

def Leg.Reg (A : Leg) (F : Sym) : Prop :=
  A.K ≠ 0 ∧ F.Regular 0 A.T.m A.T.s A.T.t

theorem duet_integral {A B : Leg} {F : Sym} (a b : Bool)
    (hA : A.Reg F) (hB : B.Reg F) :
    ∫ d, ∫ u, ∫ v, (duet A B a b F ((d,u),v)).val =
      A.cam.jac • B.cam.jac • cross a b (A.T.tap F) (B.T.tap F) A.anchor B.anchor := by
  unfold Take.tap
  rw [cross_eq _ _ (hA.2.nice _) (hB.2.nice _),←integral_smul,←integral_smul]
  refine integral_congr_ae (.of_forall fun d => ?_)
  simp only [duet,Note.mul_val,Note.flip_val]
  refine (int_mix (A.integrates hA.1 hA.2 a d) (B.integrates hB.1 hB.2 b d)).trans ?_
  rw [Matrix.conjTranspose_smul,star_trivial,smul_mul_assoc,mul_smul_comm]
  rfl

/-! ## Legs in tune -/

section
open scoped FilterAll

variable [Scale] [Scene]

structure Leg.SetUp (e : Hy ℝ) (A : Hy Leg) : Prop where
  tune : Tuned e A.cam
  slot : Slot A.T.s A.T.t

namespace Leg.SetUp

variable {e p : Hy ℝ} {A : Hy Leg} (h : SetUp e A)
include h

theorem reg : Ev (A.Reg film) :=
  filter_all _ => ⟨¡h.tune.rate.nz,¡((h.tune.ready h.slot).regular (.const 0))⟩

theorem exposed {b : Bool} {u : Duo →L[ℝ] V 3} {z : Hy Duo}
    (g : Chimes (song A b film u) z) :
    Exposed e A.cam (A.w b (middle z) (u z)) (A.y b (middle z)) :=
  h.tune.exposed h.slot (g.mono fun g => A.base_ne g)

theorem modest {b : Bool} {u : Duo →L[ℝ] V 3} {z : Hy Duo}
    (g : Chimes (song A b film u) z) :
    Modest (middle z) ∧ Modest (u z) :=
  let h := h.exposed g
  ⟨by cases b; exact .unit h.space; exact .unit h.probe.space,.of_lim h.test.test.norm.1⟩

theorem sweep (hf : Ev (0.501*e ≤ p)) (b : Bool) (u : Duo →L[ℝ] V 3) (z : Hy Duo) :
    Sweep e p (fun z => A.w b (middle z) (u z)) (fun z => A.y b (middle z)) z := by
  refine .basic h.tune.fine (.prodMk (.const _) (.prodMk (.const _)
    (.prodMk ?_ (Tracks.id.map u)))) ?_ hf
  all_goals cases b <;> first | exact Tracks.id.map middle | exact .const _

theorem paid (hf : Ev (0.501*e ≤ p)) {b : Bool} {u : Duo →L[ℝ] V 3} {z : Hy Duo}
    (g : Nearby (Chimes (song A b film u)) z) :
    Paid p 0 (song A b film u) z := by
  have hs := h.sweep hf b u z
  have hp := hs.paid h.tune (hs.aimed g (fun _ hx => (h.exposed hx).toAim))
  cases b
  · exact hp.flip
  · exact hp

theorem slope {b : Bool} {u : Duo →L[ℝ] V 3} {z : Hy Duo}
    (g : Chimes (song A b film u) z) (v : Hy Duo) :
    Ev (fderiv ℝ (fun z => (song A b film u z).ph) z v =
      middle v ⬝ᵥ (A.port b film (middle z) (u z)).2 +
        u v ⬝ᵥ A.kick b film (middle z) (u z)) := by
  filter_upwards [(h.sweep (.of_forall le_rfl) b u z).flux_eq (h.exposed g).toAim v] with _ hf
  have hs := hasFDerivAt_const (𝕜 := ℝ) A.T.s z
  have ht := hasFDerivAt_const (𝕜 := ℝ) A.T.t z
  have hc := hasFDerivAt_const (𝕜 := ℝ) A.anchor z
  cases b
  · have hw : fderiv ℝ (fun z => A.w false (middle z) (u z)) z v =
        (0,0,0,u v) :=
      DFunLike.congr_fun (hs.prodMk (ht.prodMk (hc.prodMk u.hasFDerivAt))).fderiv v
    have hy : fderiv ℝ (fun z => A.y false (middle z)) z v = middle v :=
      DFunLike.congr_fun middle.fderiv v
    rw [hw,hy] at hf
    simp only [song,Leg.voice,Note.flip,Leg.base]
    rw [fderiv_fun_neg,neg_apply,hf]
    simp only [flux,action,Leg.kick,zero_mul,zero_add,zero_dotProduct,zero_sub,
      dotProduct_neg,neg_add,neg_neg]
    rfl
  · have hw : fderiv ℝ (fun z => A.w true (middle z) (u z)) z v =
        (0,0,middle v,u v) :=
      DFunLike.congr_fun (hs.prodMk (ht.prodMk
        (middle.hasFDerivAt.prodMk u.hasFDerivAt))).fderiv v
    have hy : fderiv ℝ (fun z => A.y true (middle z)) z v = 0 :=
      DFunLike.congr_fun hc.fderiv v
    refine hf.trans ?_
    rw [hw,hy]
    simp only [flux,action,zero_mul,zero_add,zero_dotProduct,sub_zero]
    rfl

theorem kick_gap {b : Bool} {d u : Hy (V 3)} (g : Quote (-p) (A.kick b film d u)) :
    Gap (e-p) (A.port b film d u).1 d := by
  cases b
  · have gh := g.neg
    simp only [Leg.kick,neg_neg] at gh
    exact (h.tune.recoil_gap gh).shift (.of_forall (by intro; darith))
  · exact Gap.self

end Leg.SetUp

/-! ## Joint test -/

omit [Scale] [Scene] in
theorem prod_haar (E F : Type) [AddGroup E] [TopologicalSpace E] [MeasureSpace E]
    [AddGroup F] [TopologicalSpace F] [MeasureSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [Measure.IsAddHaarMeasure (volume : Measure F)]
    [SFinite (volume : Measure E)] [SFinite (volume : Measure F)]
    [MeasurableAdd E] [MeasurableAdd F] :
    Measure.IsAddHaarMeasure (volume : Measure (E × F)) :=
  Measure.prod.instIsAddHaarMeasure volume volume

section

variable {a b : Bool} {A B : Hy Leg} {z : Hy Duo}

theorem duet_chimes (h : Chimes (duet A B a b film) z) :
    Chimes (song A a film u₁) z ∧ Chimes (song B b film u₂) z :=
  ev_and.mp (h.mono duet_ne)

variable {e f p : Hy ℝ} (hA : Leg.SetUp e A) (hB : Leg.SetUp f B)
  (he : Ev (0.501*e ≤ p)) (hf : Ev (0.501*f ≤ p))
include hA hB he hf

theorem duet_test
    (hl : Live (cross a b (A.T.tap film) (B.T.tap film) A.anchor B.anchor)) :
    ∃ z : Hy Duo, Chimes (song A a film u₁) z ∧ Chimes (song B b film u₂) z ∧
      Hush p (duet A B a b film) z := by
  have := prod_haar (V 3) (V 3)
  have := prod_haar (V 3 × V 3) (V 3)
  have hs : Screen p 0 (duet A B a b film) := by
    refine ⟨.const _,⟨0,fun z hz => ?_⟩,fun z hz => ?_⟩
    · obtain ⟨ha,hb⟩ := duet_chimes hz
      obtain ⟨h₁,h₂⟩ := hA.modest ha
      exact ((h₁.pair h₂).pair (hB.modest hb).2).sub (.const 0)
    · exact (hA.paid he (hz.mono fun _ h => (duet_chimes h).1)).flip.mul
        (hB.paid hf (hz.mono fun _ h => (duet_chimes h).2))
  have hi := hA.tune.jac_live.smul (hB.tune.jac_live.smul hl)
  obtain ⟨z,hz,hd⟩ := hs.stationary (Live.prod3
    (hi.congr (filter_all _ => (duet_integral a b ¡hA.reg ¡hB.reg).symm))
    hs.integrable)
  obtain ⟨ha,hb⟩ := duet_chimes hz
  exact ⟨z,ha,hb,hd⟩

theorem duet_compat (ha : Chimes (song A a film u₁) z)
    (hb : Chimes (song B b film u₂) z) (hd : Hush p (duet A B a b film) z) :
    Gap (-p) (A.port a film (middle z) (u₁ z)).2 (B.port b film (middle z) (u₂ z)).2 ∧
      Gap (e-p) (A.port a film (middle z) (u₁ z)).1 (middle z) ∧
      Gap (f-p) (B.port b film (middle z) (u₂ z)).1 (middle z) := by
  have h (v v₁ v₂ : V 3) :
      Gap (-p)
        (v ⬝ᵥ (A.port a film (middle z) (u₁ z)).2 + v₁ ⬝ᵥ A.kick a film (middle z) (u₁ z))
        (v ⬝ᵥ (B.port b film (middle z) (u₂ z)).2 + v₂ ⬝ᵥ B.kick b film (middle z) (u₂ z)) :=
    (hush_compare (hA.paid he (.self ha)) (hB.paid hf (.self hb)) hd ((v,v₁),v₂)).congr
      (hA.slope ha _) (hB.slope hb _)
  refine ⟨Quote.dot_all (fun v => ?_),
    hA.kick_gap (.dot_all fun v => ?_),hB.kick_gap (.dot_all fun v => ?_)⟩
  · simpa only [zero_dotProduct,add_zero,dotProduct_sub] using (h v 0 0).diff
  · simpa only [zero_dotProduct,zero_add,sub_zero] using (h 0 v 0).diff
  · simpa only [zero_dotProduct,zero_add,sub_zero] using (h 0 0 v).symm.diff

end

theorem Probe.pitch_port {T : Hy Take} {q : Hy Phase} {e : Hy ℝ}
    (h : Probe e T.s T.t q) (b : Bool) : Pitch e (T.port b film q).2 := by
  cases b
  · exact h.pitch_entry
  · exact h.pitch_exit

omit [Scene] in
theorem match_rates [Sound] {E : Type} [NormedAddCommGroup E] {e f p : Hy ℝ} {x y : Hy E}
    (hx : Rate (-e) x) (hy : Rate (-f) y) (he : Std YY e) (hf : Std YY f) (hp : Std YY p)
    (hle : Ev (p < e ∨ p < f)) (h : Gap (-p) x y) : Ev (e = f) := by
  have se := he.map (-·)
  have sf := hf.map (-·)
  have sp := hp.map (-·)
  have eq : Ev (-e = -f) := by
    rcases ev_or.mp hle with j|j
    · exact (hx.perturb h se sp (j.mono neg_lt_neg)).unique hy se sf
    · exact hx.unique (hy.perturb h.symm sf sp (j.mono neg_lt_neg)) se sf
  exact eq.mono fun e => neg_injective e

/-- Conclusion of a successful twin-step test. -/
def Link (a b : Bool) (T U : Hy Take) (x y : Hy (V 3)) : Prop :=
  ∃ (e : Hy ℝ) (q r : Hy Phase),
    Passes T q ∧ Passes U r ∧ Probe e T.s T.t q ∧ Probe e U.s U.t r ∧
    Tie e (0.499*e) (T.port a film q) (U.port b film r) ∧
    (a = false → Ev (q.1 = x)) ∧ (b = false → Ev (r.1 = y))

theorem link_setup {A B : Hy Leg} {a b : Bool} {e f : Hy ℝ}
    (hA : Leg.SetUp e A) (hB : Leg.SetUp f B)
    (hl : Live (cross a b (A.T.tap film) (B.T.tap film) A.anchor B.anchor)) :
    Link a b A.T B.T A.anchor B.anchor := by
  let p : Hy ℝ := max (0.501*e) (0.501*f)
  have ha : Ev (0.501*e ≤ p) := .of_forall (le_max_left ..)
  have hb : Ev (0.501*f ≤ p) := .of_forall (le_max_right ..)
  obtain ⟨z,h₁,h₂,hd⟩ := duet_test hA hB ha hb hl
  have g := hA.exposed h₁
  have k := hB.exposed h₂
  obtain ⟨hm,hga,hgb⟩ := duet_compat hA hB ha hb h₁ h₂ hd
  have he := hA.tune.fine
  have hf := hB.tune.fine
  have hp : Std YY p := he.std.map₂ hf.std (fun e f => max (0.501*e) (0.501*f))
  have eq : Ev (e=f) := by
    refine match_rates ((Probe.pitch_port (T := A.T) g.probe a).rate)
      ((Probe.pitch_port (T := B.T) k.probe b).rate) he.std hf.std hp ?_ hm
    unfold p
    filter_upwards [he.pos,hf.pos] with _ he hf
    rcases max_choice (0.501*e) (0.501*f) with h|h
    · exact .inl (by darith [he,h])
    · exact .inr (by darith [hf,h])
  have ep : Ev (p=0.501*e) := by
    unfold p
    filter_upwards [eq] with _ eq
    rw [eq,max_self]
  refine ⟨e,A.point a (middle z) (u₁ z),B.point b (middle z) (u₂ z),
    g.passes,k.passes,g.probe,k.probe.shift (eq.mono Eq.symm),⟨?_,?_⟩,?_,?_⟩
  · exact (hga.trans (hgb.symm.shift (filter_all _ => by darith [¡eq]))).shift
      (filter_all _ => by darith [¡ep])
  · exact hm.shift (filter_all _ => by darith [¡ep])
  all_goals rintro rfl; exact .of_forall rfl

end

/-! ## Reducing to tuned legs -/

-- Explicit noncomputable modifiers to bypass an IR compiler issue here.

noncomputable def compR (B : SpK) : SpK →ₗ[ℝ] SpK where
  toFun A := A.comp B
  map_add' _ _ := add_comp ..
  map_smul' _ _ := smul_comp ..

noncomputable def compL (A : SpK) : SpK →ₗ[ℝ] SpK where
  toFun B := A.comp B
  map_add' _ _ := comp_add ..
  map_smul' _ _ := comp_smul ..

noncomputable def adjK : SpK →ₗ[ℝ] SpK where
  toFun := adj
  map_add' _ _ := funext fun _ => funext fun _ => flipM.map_add _ _
  map_smul' _ _ := funext fun _ => funext fun _ => flipM.map_smul _ _

noncomputable def towardK (b : Bool) : SpK →ₗ[ℝ] SpK where
  toFun := toward b
  map_add' _ _ := by cases b; exact adjK.map_add _ _; rfl
  map_smul' _ _ := by cases b; exact adjK.map_smul _ _; rfl

noncomputable def crossR (a b : Bool) (L : SpK) : SpK →ₗ[ℝ] SpK :=
  compR (toward b L) ∘ₗ adjK ∘ₗ towardK a

noncomputable def crossL (a b : Bool) (K : SpK) : SpK →ₗ[ℝ] SpK :=
  compL (toward a K).adj ∘ₗ towardK b

noncomputable def evalK (x y : V 3) : SpK →ₗ[ℝ] Mtx where
  toFun K := K x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Scale] [Scene]

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Hy Take}

theorem pin_tap (L : Hy (SpK →ₗ[ℝ] E)) {s : ℝ} (hs : 0 < s)
    (h : Live (L (T.tap film))) :
    ∃ i : Hy Label, Live (L ((T.pin s i).tap film)) := by
  have he : Ev (L (T.tap film) = ∑ i ∈ catalog s, L ((T.pin s i).tap film)) := by
    filter_upwards [tap_partition T hs] with _ hp
    rw [hp,map_sum]
  obtain ⟨i,_,hi⟩ := Live.sum (catalog_small _) (h.congr he)
  exact ⟨i,hi⟩

theorem Ready.setup {T : Hy Take} (h : Ready 0.498 T) {s : ℝ} {p : Hy Phase} (hs : 0 < s)
    (hg : Stained s p T.m) (anchor : Hy (V 3)) (L : Hy (SpK →ₗ[ℝ] E))
    (hl : Live (L (T.tap film))) :
    ∃ K e : Hy ℝ, Leg.SetUp e ⟨T,anchor,K⟩ := by
  have hv : Ev (∃ x y, T.tap film x y ≠ 0) := by
    filter_upwards [hl.nz] with _ hn
    by_contra! he
    exact hn (by rw [show T.tap film = 0 from funext fun x => funext (he x),map_zero])
  obtain ⟨x,hx⟩ := ev_exists.mp hv
  obtain ⟨y,hy⟩ := ev_exists.mp hx
  obtain ⟨K,e,hc⟩ := h.tune hs hg hy
  exact ⟨K,e,hc,h.slot⟩

end

variable {a b : Bool} {T U : Hy Take} {x y : Hy (V 3)}

theorem link_stained (hT : Ready 0.498 T) (hU : Ready 0.498 U)
    {s : ℝ} {p q : Hy Phase} (hs : 0 < s)
    (hp : Stained s p T.m) (hq : Stained s q U.m)
    (hl : Live (cross a b (T.tap film) (U.tap film) x y)) :
    Link a b T U x y :=
  let ⟨_,_,h⟩ := hT.setup hs hp x (evalK x y ∘ₗ crossR a b (U.tap film)) hl
  let ⟨_,_,g⟩ := hU.setup hs hq y (evalK x y ∘ₗ crossL a b (T.tap film)) hl
  link_setup h g hl

/-- Two steps with a live cross product can be linked. -/
theorem link (hT : Ready 0.498 T) (hU : Ready 0.498 U)
    (hl : Live (cross a b (T.tap film) (U.tap film) x y)) :
    Link a b T U x y := by
  have hs : (0 : ℝ) < 0.498 := by darith
  obtain ⟨i,hi⟩ := pin_tap (T := T) (evalK x y ∘ₗ crossR a b (U.tap film)) hs hl
  obtain ⟨j,hj⟩ := pin_tap (T := U)
    (evalK x y ∘ₗ crossL a b ((T.pin 0.498 i).tap film)) hs hi
  obtain ⟨e,q,r,hq,hr,h⟩ := link_stained (a := a) (b := b) (x := x) (y := y)
    (hT.pin hs (.of_forall le_rfl) i) (hU.pin hs (.of_forall le_rfl) j)
    hs (.pin ..) (.pin ..) hj
  exact ⟨e,q,r,(pass_pin hq).1,(pass_pin hr).1,h⟩

omit [Scale] [Scene] in
theorem cross_ft (K L : SpK) : cross false true K L = K.comp L := by
  simp only [cross,toward,id,SpK.adj_adj]

omit [Scale] [Scene] in
theorem cross_ff (K L : SpK) : cross false false K L = K.comp L.adj := by
  simp only [cross,toward,SpK.adj_adj]

/-- Same-step cell pieces of one color are orthogonal modulo negligible
errors, on both sides. -/
theorem orthogonal (b : Bool) (h : Ready 0.498 T) {s : ℝ} (hs : 0 < s) (hle : s ≤ 0.498)
    {i j : Hy Label} (hne : Ev (i ≠ j)) (hc : Ev (hue i = hue j)) (x y : Hy (V 3)) :
    Flat (cross b b ((T.pin s i).tap film) ((T.pin s j).tap film) x y) := by
  intro hl
  obtain ⟨e,q,r,hq,hr,g,k,ht,_⟩ := link
    (h.pin hs (.of_forall hle) i) (h.pin hs (.of_forall hle) j) hl
  change Probe _ T.s T.t _ at g k
  change Tie e _ (T.port b film q) (T.port b film r) at ht
  have he : Tie e (0.499*e) q r := by
    cases b
    · exact g.of_entry k ht
    · exact g.of_exit k ht
  exact ev_not.mp hne (he.same_label g.pitch hs
    (g.pitch.fine.mul_left _ (by darith))
    (g.pitch.epos.mono fun hp => mul_lt_mul_of_pos_right (by darith [hle]) hp)
    (pass_pin hq).2 (pass_pin hr).2 hc)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig
