module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorGGeoTideFlat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Traffic
public import Mathlib.Tactic.ScopedNS

/-!
# Peeling a flat indicial field
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Screen AxK
open Screen.SS hiding D
open scoped Matrix

open Screen.Tip Cal Filter

variable [Zoom]

/-! ## Punctured domain -/

variable {w p q : ℝ} {k : ℤ} {x : X4}

private lemma dot_nonneg (v : KV 3) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma punct_disc (hp : 0 ≤ p) (hx : x ∈ punctured) :
    discAF p x ⊆ punctured := by
  intro y hy
  change 0 < srad x at hx
  apply K.sqrt_pos.mpr
  apply (dot_nonneg _).lt_of_ne
  intro ee
  have h : High 0 ((srad x)⁻¹ • (ksp y - ksp x)) :=
    high_pi_iff.mpr fun i => (high_pi_iff.mp hy i.succ).mono hp
  rw [dotProduct_self_eq_zero.mp ee.symm, zero_sub, smul_neg] at h
  let v := (srad x)⁻¹ • ksp x
  have hv : High 0 v := neg_neg v ▸ h.neg
  have d : High (0+0) (v ⬝ᵥ v) :=
    .sum fun i _ => (high_pi_iff.mp hv i).mul (high_pi_iff.mp hv i)
  have r : srad x ^ 2 = ksp x ⬝ᵥ ksp x := K.sq_sqrt (dot_nonneg _)
  unfold v at d
  rw [add_zero, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← r, sq,
    inv_mul_cancel_left₀ hx.ne', inv_mul_cancel₀ hx.ne'] at d
  exact ExactPrice.one.2 d

lemma punct_mem (hx : x ∈ punctured) : punctured ∈ hood x := by
  obtain ⟨q, hq⟩ := exists_exact (ne_of_gt (show 0 < srad x from hx))
  refine (disc_mem_nhdsZ q).mono fun _ hy => punct_disc le_rfl hx ?_
  exact (hq.inv.price.smul_high hy).mono (neg_add_cancel _).symm.le

lemma punct_dom : ParDomain punctured where
  wide := fun _ => punct_mem
  stable := by
    intro x hx
    change 0 < srad (parity x)
    rw [parity, srad, ksp_ktx, neg_dotProduct, dotProduct_neg, neg_neg]
    exact hx

lemma action_parity : action (-1) = parity := by
  funext y; rw [action, Matrix.neg_mulVec, Matrix.one_mulVec]; rfl

lemma parity_orth : (-1 : KMat 3 3)ᵀ * (-1) = 1 := by
  rw [Matrix.transpose_neg, Matrix.transpose_one, neg_mul_neg, one_mul]

/-! ## Note families -/

variable {E R I : Type}

/-- A travelling family of indicial terms, with a price loss `c`. -/
structure Mix [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Reps E R]
    (τ : Traffic I) (p : ℝ) (k : ℤ) (c : ℝ) (f : I → X4 → E) : Prop where
  note : ∀ i, Note p k (f i)
  price : ∀ i, InTune k (τ.rate i - c) (f i)
  travels : Travels τ punctured f

namespace Mix

private def one (q : ℝ) : Traffic Unit where
  rate _ := q
  sum _ _ _ := False
  path _ _ := False
  bound h := h.elim

variable {τ : Traffic I} {c : ℝ}

section

variable [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Reps E R]
  {f g : I → X4 → E}

lemma mono (hf : Mix τ p k c f) {d} (h : c ≤ d) : Mix τ p k d f :=
  ⟨hf.note, fun i => (hf.price i).mono (sub_le_sub_left h _), hf.travels⟩

private lemma single {f : X4 → E} (hf : Note p k f) (hq : InTune k q f) :
    Mix (one q) p k 0 (fun _ => f) :=
  ⟨fun _ => hf, fun _ => (sub_zero q).symm ▸ hq, fun h => False.elim h, fun h => False.elim h⟩

variable [Cart E] [AddCommGroup R] [Module ℝ R] [RepsCart E R]

lemma solve [PoissonTheory] (hf : Mix τ p (k-2) c f) (hp : 0 ≤ p) :
    Mix τ p k c (fun i => poisson k (f i)) where
  note i := ((hf.note i).solves hp).note
  price i := (hf.note i).price_poisson hp (hf.price i)
  travels := by
    refine ⟨?_, ?_⟩
    · intro i j l ha
      rw [poisson_congr (hf.travels.plus ha), (hf.note j).poisson_add (hf.note l) hp]
      intro; intros; rfl
    · intro B R' _ t b hb
      obtain ⟨q, hq⟩ := τ.bound hb
      exact lifts_poisson hp (fun _ _ => hf.note _)
        (fun y hy => (hf.price _).mono (sub_le_sub_right (hq y hy) c)) (hf.travels.lifts hb)

variable [EarTheory]

lemma sub (hf : Mix τ p k c f) (hg : Mix τ p k c g) :
    Mix τ p k c (fun i x => f i x - g i x) :=
  ⟨fun i => (hf.note i).sub (hg.note i), fun i => (hf.price i).sub (hg.price i),
    hf.travels.sub hg.travels⟩

lemma add (hf : Mix τ p k c f) (hg : Mix τ p k c g) :
    Mix τ p k c (fun i x => f i x + g i x) :=
  ⟨fun i => (hf.note i).add (hg.note i), fun i => (hf.price i).add (hg.price i),
    hf.travels.add hg.travels⟩

lemma sum {α : Type} {s : Finset α} {g : I → X4 → α → E}
    (hg : ∀ a ∈ s, Mix τ p k c (fun i x => g i x a)) :
    Mix τ p k c (fun i x => ∑ a ∈ s, g i x a) where
  note i := Note.sum (a := fun a x => g i x a) fun a ha => (hg a ha).note i
  price i x hx := by
    rw [Finset.smul_sum]; exact .sum fun a ha => (hg a ha).price i x hx
  travels := .sum fun a ha => (hg a ha).travels

lemma scale (hf : Mix τ p k c f) {a : K} (ha : Price 0 a) :
    Mix τ p k c (fun i x => a • f i x) where
  note i := (hf.note i).const_smul a
  price i x hx := by
    rw [smul_comm _ a]
    exact (ha.smul (hf.price i x hx)).mono (zero_add _).symm.le
  travels := hf.travels.smul (.const a)

variable {α β : Type} [Fintype α] [Fintype β]

lemma eval {f : I → X4 → α → E} (hf : Mix τ p k c f) (a : α) :
    Mix τ p k c (fun i x => f i x a) where
  note i := (hf.note i).apply a
  price i x hx := (hf.price i x hx) a
  travels := hf.travels.eval a

lemma pi {f : I → X4 → α → E} (hf : ∀ a, Mix τ p k c (fun i x => f i x a)) :
    Mix τ p k c f where
  note i := .pi fun a => (hf a).note i
  price i x hx := fun a => (hf a).price i x hx
  travels := .pi fun a => (hf a).travels

lemma entry {f : I → X4 → Matrix α β E} (hf : Mix τ p k c f) (a : α) (b : β) :
    Mix τ p k c (fun i x => f i x a b) where
  note i := (hf.note i).entry a b
  price i x hx := (hf.price i x hx).entry a b
  travels := hf.travels.entry a b

lemma matrix {f : I → X4 → Matrix α β E} (hf : ∀ a b, Mix τ p k c (fun i x => f i x a b)) :
    Mix τ p k c f where
  note i := .matrix fun a b => (hf a b).note i
  price i x hx := price_matrix_iff.mpr fun a b => (hf a b).price i x hx
  travels := .matrix fun a b => (hf a b).travels

end

variable [Cal.ZoomTheory] [TransferTheory] [FilterTheory] [EarTheory] {f : I → F4}

lemma diff (hf : Mix τ p k c f) (hp : 0 ≤ p) (i : I4) :
    Mix τ p (k-1) (c+p) (fun a => D i (f a)) where
  note a := (hf.note a).D hp i
  price a := by rw [← sub_sub]; exact (hf.note a).price_D hp (hf.price a) i
  travels := hf.travels.diff hp (fun _ hx => hx) (fun _ => punct_disc hp)
    (fun a => (hf.note a).hol) i

lemma lapS_mix (hf : Mix τ p k c f) (hp : 0 ≤ p) :
    Mix τ p (k-2) (c+2*p) (fun a => lapS (f a)) := by
  rw [two_mul, ← add_assoc, show k-2 = k-1-1 by omega]
  unfold lapS
  apply sum
  intro i _
  exact (hf.diff hp _).diff hp _

end Mix

/-! ## Construction of the three terms -/

namespace Peel

def Y (k : ℤ) (h : Ten) (j : I4) : F4 :=
  poisson (k+1) (breach h j)

def X (k : ℤ) (h : Ten) : Vec := up (Y k h)

def u (k : ℤ) (h : Ten) : Ten :=
  fun x => Matrix.of fun i j => corrected h (Y k h) i j x

def source (k : ℤ) (h : Ten) (i j : I4) : F4 :=
  lapS (fun x => u k h x i j)

def r (k : ℤ) (h : Ten) : Ten :=
  fun x => Matrix.of fun i j => poisson k (source k h i j) x

def d (k : ℤ) (h : Ten) : Ten :=
  u k h - r k h

section

variable [Cal.ZoomTheory] [TransferTheory] [FilterTheory] [EarTheory]
  {τ : Traffic I} {c : ℝ} {h : I → Ten}

lemma breach_mix (hh : Mix τ p k c h) (hp : 0 ≤ p) (j : I4) :
    Mix τ p (k+1-2) (c+p) (fun a => breach (h a) j) := by
  rw [show k+1-2 = k-1 by omega]
  unfold breach
  apply Mix.sum
  intro i _
  exact (((hh.entry _ _).diff hp i).sub
    (((hh.entry i i).diff hp j).scale price_half)).scale (price_sgn _)

variable [PoissonTheory]

lemma Y_mix (hh : Mix τ p k c h) (hp : 0 ≤ p) (j : I4) :
    Mix τ p (k+1) (c+p) (fun a => Y k (h a) j) :=
  (breach_mix hh hp j).solve hp

lemma X_mix (hh : Mix τ p k c h) (hp : 0 ≤ p) :
    Mix τ p (k+1) (c+p) (fun a => X k (h a)) :=
  .pi fun i => (Y_mix hh hp i).scale (price_sgn _)

lemma u_mix (hh : Mix τ p k c h) (hp : 0 ≤ p) :
    Mix τ p k (c+2*p) (fun a => u k (h a)) := by
  have hm (i j : I4) := (Y_mix hh hp j).diff hp i
  simp only [add_sub_cancel_right] at hm
  rw [two_mul, ← add_assoc]
  have hc : c ≤ c+p+p := by linarith
  exact .matrix fun i j => (((hh.entry i j).mono hc).sub (hm i j)).sub (hm j i)

lemma source_mix (hh : Mix τ p k c h) (hp : 0 ≤ p) (i j : I4) :
    Mix τ p (k-2) (c+4*p) (fun a => source k (h a) i j) := by
  rw [show c + 4*p = c + 2*p + 2*p by ring]
  exact ((u_mix hh hp).entry i j).lapS_mix hp

lemma r_mix (hh : Mix τ p k c h) (hp : 0 ≤ p) :
    Mix τ p k (c+4*p) (fun a => r k (h a)) :=
  .matrix fun i j => (source_mix hh hp i j).solve hp

lemma d_mix (hh : Mix τ p k c h) (hp : 0 ≤ p) :
    Mix τ p k (c+4*p) (fun a => d k (h a)) :=
  ((u_mix hh hp).mono (by linarith)).sub (r_mix hh hp)

end

lemma lap_scalar (f : F4) : lap f = lapS f := by
  funext x; rw [lap, Finset.sum_apply]; rfl

lemma poisson_lap [PoissonTheory] {f : F4} (hf : Note p (k-2) f) (hp : 0 ≤ p) :
    Set.EqOn (lapS (poisson k f)) f punctured := by
  rw [← lap_scalar]; exact (hf.solves hp).lap_eq

variable {h : Ten} [EarTheory]

lemma lap_entry [Cal.ZoomTheory] (hh : Note p k h) (hp : 0 ≤ p)
    (hx : x ∈ punctured) (i j : I4) :
    lap h x i j = lapS (fun y => h y i j) x := by
  rw [lap, Finset.sum_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  have m := niceM_zoom.mpr ((hh.D hp a.succ).holAt _ hx)
  refine (m.difZ_D ..).trans (D_congr (m i j) ?_ _)
  exact (punct_mem hx).mono fun y hy => (niceM_zoom.mpr (hh.holAt y hy)).difZ_D ..

variable [PoissonTheory]

lemma poisson_character {f : F4} (hf : Note p (k-2) f) (hp : 0 ≤ p)
    {c : K} (hc : Character punctured c f) :
    Character punctured c (poisson k f) where
  smooth := (hf.solves hp).note.holAt
  acts x _ := by
    have e := hf.poisson_action hp parity_orth x
    have eq : Set.EqOn (fun y => f (parity y)) (c • f) punctured := fun _ hx => hc.acts _ hx
    rw [action_parity, poisson_congr eq, hf.poisson_smul hp] at e
    exact e.symm

variable [Cal.ZoomTheory] [TransferTheory] [FilterTheory]

structure Data (p : ℝ) (k : ℤ) (h : Ten) : Prop where
  hp : 0 ≤ p
  h_note : Note p k h
  breach_note : ∀ i, Note p (k+1-2) (breach h i)
  Y_note : ∀ i, Note p (k+1) (Y k h i)
  u_note : Note p k (u k h)
  source_note : ∀ i j, Note p (k-2) (source k h i j)
  X_note : Note p (k+1) (X k h)
  r_note : Note p k (r k h)
  d_note : Note p k (d k h)

private lemma data (hp : 0 ≤ p) (hh : Note p k h) : Data p k h := by
  obtain ⟨_, hq⟩ := hh.bounded
  have m := Mix.single hh hq
  exact ⟨hp, hh, fun i => (breach_mix m hp i).note (), fun i => (Y_mix m hp i).note (),
    (u_mix m hp).note (), fun i j => (source_mix m hp i j).note (), (X_mix m hp).note (),
    (r_mix m hp).note (), (d_mix m hp).note ()⟩

omit [TransferTheory] [FilterTheory] in
section

namespace Data

variable (m : Data p k h)
include m

omit [PoissonTheory] in
private lemma u_eq (hx : x ∈ punctured) :
    u k h x = h x - LFlat (X k h) x :=
  Matrix.ext fun i j => corrected_eq _ (fun a => (m.Y_note a).holAt _ hx) i j

omit [EarTheory] [Cal.ZoomTheory] in
private lemma lap_r (hx : x ∈ punctured) (i j : I4) :
    lapS (fun y => r k h y i j) x = source k h i j x :=
  poisson_lap (m.source_note i j) m.hp hx

private lemma harmonic : Harmonic (d k h) := by
  intro x hx
  ext i j
  rw [lap_entry m.d_note m.hp hx]
  have eu : nice (fun y => u k h y i j) x := (m.u_note.entry i j).holAt _ hx
  have er : nice (fun y => r k h y i j) x := (m.r_note.entry i j).holAt _ hx
  refine (lapS_sub eu er).trans ?_
  rw [m.lap_r hx, source, sub_self]; rfl

private lemma source_eq (hs : ∀ x ∈ punctured, (h x).IsSymm)
    (hx : x ∈ punctured) (i j : I4) :
    source k h i j x = -2 * EE.rev (keta 4) (keta 4) (AFlat h x) i j :=
  lapS_corrected
    (niceM_zoom.mpr (m.h_note.holAt _ hx))
    ((punct_mem hx).mono fun _ => m.h_note.sta _)
    ((punct_mem hx).mono hs)
    (fun i => (m.Y_note i).holAt _ hx)
    (fun i => (punct_mem hx).mono fun _ hz => poisson_lap (m.breach_note i) m.hp hz)
    i j

private lemma price_r (hs : ∀ x ∈ punctured, (h x).IsSymm)
    (hq : InTune (k-2) q (AFlat h)) :
    InTune k q (r k h) ∧ InTune (k-2) q (lap (r k h)) := by
  have hf (i j : I4) : InTune (k-2) q (source k h i j) := by
    rw [inTune_iff]
    intro x hx s e
    rw [m.source_eq hs hx]
    have h2 : Price 0 (-2 : K) := by
      rw [← one_add_one_eq_two]
      exact (Price.one.add Price.one).neg
    exact (h2.mul ((price_rev (inTune_iff.mp hq x hx s e)).entry i j)).mono
      (zero_add _).symm.le
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact price_matrix_iff.mpr fun i j => (m.source_note i j).price_poisson m.hp (hf i j) x hx
  · rw [price_matrix_iff]
    intro i j
    rw [Matrix.smul_apply, lap_entry m.r_note m.hp hx, m.lap_r hx]
    exact hf i j x hx

private lemma symm (hs : ∀ x ∈ punctured, (h x).IsSymm) (hx : x ∈ punctured) :
    (r k h x).IsSymm ∧ (d k h x).IsSymm := by
  have u' y hy := (m.u_eq (x := y) hy).symm ▸ (hs y hy).sub (lFlat_symmetric (X k h) y)
  have e (i j : I4) : Set.EqOn (source k h j i) (source k h i j) punctured :=
    fun _ hy => lapS_congr ((m.u_note.entry j i).holAt _ hy)
      ((punct_mem hy).mono fun _ hz => (u' _ hz).apply i j)
  have r' : (r k h x).IsSymm :=
    Matrix.ext fun i j => congrFun (poisson_congr (k := k) (e i j)) x
  exact ⟨r', (u' _ hx).sub r'⟩

private lemma even (he : ∀ x ∈ punctured, EvenAt h x) (hx : x ∈ punctured) :
    X k h (parity x) = parity (X k h x) ∧ EvenAt (r k h) x ∧ EvenAt (d k h) x := by
  have hh (i j) : Character punctured (signP i * signP j) (fun y => h y i j) :=
    ⟨(m.h_note.entry i j).holAt, fun y hy => even_iff.mp (he y hy) i j⟩
  have hy i : Character punctured (signP i) (Y k h i) :=
    poisson_character (m.breach_note i) m.hp (breach_char punct_dom hh i)
  have hu := corrected_char punct_dom hh hy
  have hr i j := poisson_character (m.source_note i j) m.hp ((hu i j).lap punct_dom)
  exact ⟨up_even hy hx, even_iff.mpr fun i j => (hr i j).acts _ hx,
    even_iff.mpr fun i j => ((hu i j).sub (hr i j)).acts _ hx⟩

end Data

end

lemma split (hp : 0 ≤ p) (hh : Note p k h)
    (hs : ∀ x ∈ punctured, (h x).IsSymm)
    (he : ∀ x ∈ punctured, EvenAt h x) :
    FlatRemainder p k h (X k h) (r k h) (d k h) := by
  have m := data hp hh
  exact {
    eqn := by
      intro x hx
      simp only [d, Pi.add_apply, Pi.sub_apply, m.u_eq hx]
      rw [sub_sub, add_comm (_ + _), sub_add_cancel]
    note_X := m.X_note
    note_r := m.r_note
    note_d := m.d_note
    even_X := fun _ hx => (m.even he hx).1
    even_r := fun _ hx => (m.even he hx).2.1
    even_d := fun _ hx => (m.even he hx).2.2
    symm_r := fun _ hx => (m.symm hs hx).1
    symm_d := fun _ hx => (m.symm hs hx).2
    harmonic := m.harmonic
    price_X := fun hq => (zero_add p) ▸ (X_mix (Mix.single hh hq) hp).price ()
    price_r := m.price_r hs
  }

end Peel

/-! ## Leading term calculation -/

variable {h g : Ten} {X Y : Vec} {P : Pilot} {T : K}

variable [Cal.ZoomTheory]

lemma aFlat_sub (hh : niceM h x) (hg : niceM g x) :
    AFlat (h-g) x = AFlat h x - AFlat g x := by
  rw [aFlat_eq, aFlat_eq, aFlat_eq, ← map_sub]
  exact congrArg _ (EE.Spot.ddm_sub hh hg)

lemma lFlat_sub (hh : niceV X x) (hg : niceV Y x) :
    LFlat (X-Y) x = LFlat X x - LFlat Y x := by
  ext i j
  simp only [Matrix.sub_apply, lFlat_apply, Pi.sub_apply, D_sub (hh _) (hg _), mul_sub,
    add_sub_add_comm]

variable [EarTheory]

lemma note_aFlat (hh : Note p k h) (hp : 0 ≤ p) : Note p (k-2) (AFlat h) := by
  rw [funext (aFlat_eq h), show k-2 = k-1-1 by omega]
  have hd : Note p (k-1-1) (EE.Spot.ddm h) :=
    .pi fun _ => .pi fun _ => .matrix fun _ _ => ((hh.entry _ _).D hp _).D hp _
  exact hd.linear _

lemma ear_aFlat (hh : Ear w p T k h) (ht : Tuned w p T) :
    Ear w p T (k-2) (AFlat h) := by
  rw [funext (aFlat_eq h), show k-2 = k-1-1 by omega]
  have hd : Ear w p T (k-1-1) (EE.Spot.ddm h) :=
    .pi fun _ => .pi fun _ => .matrix fun _ _ => ((hh.entry _ _).D ht _).D ht _
  exact hd.linear _

lemma note_lFlat (hh : Note p k X) (hp : 0 ≤ p) : Note p (k-1) (LFlat X) := by
  refine .matrix fun i j => ?_
  simp only [lFlat_apply]
  exact (((hh.apply j).D hp i).const_smul _).add (((hh.apply i).D hp j).const_smul _)

lemma ear_lFlat (hh : Ear w p T k X) (ht : Tuned w p T) :
    Ear w p T (k-1) (LFlat X) := by
  refine .matrix fun i j => ?_
  simp only [lFlat_apply]
  exact (((hh.apply j).D ht i).const_smul _).add (((hh.apply i).D ht j).const_smul _)

omit [Cal.ZoomTheory] in
lemma top_lead {h g : Ten} {b : Ten} (hh : Ear w p T k h) (ht : Tuned w p T)
    (hg : Ear w p T (k-1) (h-g)) (hb : Note p k b)
    (hd : Ear w p T (k-1) (g-b)) :
    Set.EqOn (Ear.top T k h) b punctured := by
  apply Ear.top_eq hh ht hb
  rw [← sub_add_sub_cancel h g b]
  exact hg.add hd

lemma top_A [EarOpsTheory]
    (hh : Ear w p T k h) (ht : Tuned w p T) (hP : Okay P w) :
    Set.EqOn (Ear.top T (k-2) (A P h)) (AFlat (Ear.top T k h)) punctured := by
  obtain ⟨ha,hd⟩ := (EarOpsTheory.ops hP ht.nonneg ht.le ht.one_le).A_ear hh
  rw [show k-3 = k-2-1 by omega] at hd
  have hb := hh.note_top ht
  apply top_lead ha ht hd (note_aFlat hb ht.nonneg)
  rw [sub_right_comm]
  refine (ear_aFlat (hh.remainder ht) ht).congr ht fun x hx => aFlat_sub ?_ ?_
  · exact niceM_zoom.mpr (hh.holAt ht.nonneg' x hx)
  · exact niceM_zoom.mpr ((hb.ear ht).holAt ht.nonneg' x hx)

lemma top_L [EarOpsTheory]
    (hh : Ear w p T k X) (ht : Tuned w p T) (hP : Okay P w) :
    Set.EqOn (Ear.top T (k-1) (L P X)) (LFlat (Ear.top T k X)) punctured := by
  obtain ⟨ha,hd⟩ := (EarOpsTheory.ops hP ht.nonneg ht.le ht.one_le).L_ear hh
  rw [show k-2 = k-1-1 by omega] at hd
  have hb := hh.note_top ht
  apply top_lead ha ht hd (note_lFlat hb ht.nonneg)
  refine (ear_lFlat (hh.remainder ht) ht).congr ht fun x hx => lFlat_sub ?_ ?_
  · exact niceV_zoom.mpr (hh.holAt ht.nonneg' x hx)
  · exact niceV_zoom.mpr ((hb.ear ht).holAt ht.nonneg' x hx)

omit [Cal.ZoomTheory] in
lemma top_symm (hh : Ear w p T k h) (ht : Tuned w p T)
    (hs : ∀ x ∈ extAF w, (h x).IsSymm) :
    ∀ x ∈ punctured, (Ear.top T k h x).IsSymm := by
  intro x hx
  exact ((hh.top_linear ht (Matrix.transposeLinearEquiv ..).toLinearMap hx).symm.trans
    (hh.top_congr ht (fun _ hy => (hs _ hy).eq.symm) hx).symm)

omit [Cal.ZoomTheory] in
lemma top_action (hh : Ear w p T k h) (ht : Tuned w p T)
    {Q : KMat 3 3} (hQ : Qᵀ * Q = 1) :
    Set.EqOn (Ear.top T k (fun x => h (action Q x)))
      (fun x => Ear.top T k h (action Q x)) punctured :=
  (hh.comp_action ht hQ).top_eq ht ((hh.note_top ht).comp_action ht.nonneg hQ)
    ((hh.remainder ht).comp_action ht hQ)

omit [Cal.ZoomTheory] in
lemma top_even (hh : Ear w p T k h) (ht : Tuned w p T)
    (he : ∀ x ∈ extAF w, EvenAt h x) :
    ∀ x ∈ punctured, EvenAt (Ear.top T k h) x := by
  intro x hx
  rw [EvenAt, ← action_parity]
  let σ := LinearMap.mulLeftRight K (parityM, parityM)
  have e : Set.EqOn (fun x => h (action (-1) x)) (fun x => σ (h x)) (extAF w) := by
    rw [action_parity]; exact fun _ hy => he _ hy
  exact (top_action hh ht parity_orth hx).symm.trans
    (((hh.comp_action ht parity_orth).top_congr ht e hx).trans (hh.top_linear ht σ hx))

end

section

open ZoomCalc Screen Screen.SS Screen.Tip

theorem flatRemainderTheory [Cal.ZoomTheory] [TransferTheory] [FilterTheory]
    [EarTheory] [PoissonTheory] [EarOpsTheory] : FlatRemainderTheory where
  split hp hh hs he := ⟨_, _, _, Peel.split hp hh hs he⟩
  note_AFlat := note_aFlat
  note_LFlat := note_lFlat
  top_A := top_A
  top_L := top_L
  top_symm := top_symm
  top_even := top_even

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Tide.flatRemainderTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide
