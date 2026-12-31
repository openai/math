module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Encode

/-!
# Transporting linear solvers

We pass from mode solvers to a solver on profiles, in a setting
generic enough for several rows and wall conditions.

**Mask restoration.** The solver for families of amplitudes doesn't
see the condition of localization to clock masks. We recover this
first with a dummy frequency replacing one clock frequency in the
chime (thus a parameter of the solver), so that we can resynthesize
the clock and use a priori estimates at a chosen clock position.
We then pass to the diagonal by moments, using analyticity in the
dummy.

The exact band, holomorphy and Fourier calculus make this an exact
localization argument.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc
open scoped FastAdd

variable [Zoom]

open Mono

-- Internal results stated in uniform context throughout.

set_option linter.unusedSectionVars false
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [FourierTheory] [Theory] [ElemTheory]
variable {I I₀ : Type} [Reps I I₀]
  {X X₀ : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
  {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
  [Module KC Y] [IsScalarTower K KC Y] [PriceSMul KC Y]
  {P : Pad I} {M : Mesh X} {a : I → Prism X} {s : Signal} {N : Set X}
  {p q : ℝ} {f : I → Ang → X → Y} {A : I × Token → X → Y} {i : I} {x : X} {k : Ang}

/-! ## The diagonal argument -/

namespace Moments

/-- A band of liftable coefficients at clock frequencies. -/
structure Tape (g : K → Y) : Prop where
  lift : LiftsOn g gridZ.set
  band : ∀ j, CartInt j → g j ≠ 0 → Price (-μG) j

variable {g w : K → Y} {U : Set K}

theorem Tape.support (h : Tape g) : GridSupportZ g := ⟨_,h.band⟩

private theorem Tape.weight (h : Tape g) {p : K → K} (l : LiftsOn p gridZ.set) :
    Tape (fun j => p j • g j) where
  lift := l.smul h.lift
  band j hj hn := h.band j hj (fun e => hn (by rw [e,smul_zero]))

private theorem Tape.poly (h : Tape g) (s : K) (p : Polynomial K) :
    Tape (fun j => p.eval (s*j) • g j) := by
  apply h.weight
  induction p using Polynomial.induction_on with
  | C a => simp only [Polynomial.eval_C]; exact .const _
  | add _ _ hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    simp_rw [Polynomial.eval_mul, Polynomial.eval_X]
    simp only [Polynomial.eval_mul] at ih
    exact ih.mul (.mul (.const s) .id)

def Quiet (U : Set K) (g : K → Y) : Prop := ∀ r ∈ U, synthZ g r = 0

private theorem Quiet.add (h : Quiet U g) (i : Quiet U w) : Quiet U (g+w) :=
  fun r hr => (synthZ_add ..).trans (by rw [h r hr, i r hr, add_zero])

private theorem first_moment (o : ∀ r ∈ U, U ∈ nhdsZ r)
    (h : Tape g) (q : Quiet U g) (s : K) : Quiet U (fun j => (s*j) • g j) := by
  intro r hr
  let v := s / (2*K.pi)
  have d := ((hasDifZ_synthZ h.lift h.support r v).congr (g := fun _ => 0)
    (Filter.eventually_of_mem (o r hr) (fun x hx => q x hx))).difZ
  rw [difZ_const] at d
  have e (j) : (KC.I * KC.ofK (2*K.pi * pairZ j v)) • g j =
      KC.I • ((s*j) • g j) := by
    rw [pairZ_k, mul_comm j, ← mul_assoc,
      show 2*K.pi*v = s from mul_div_cancel₀ _ (by simp [K.pi_ne_zero]),
      mul_smul]
    rw [show KC.ofK (s*j) = algebraMap K KC _ from rfl, IsScalarTower.algebraMap_smul]
  simp only [e] at d
  rw [synthZ_smul] at d
  exact (smul_eq_zero.mp d.symm).resolve_left KC.I_ne_zero

theorem polynomial_moment (o : ∀ r ∈ U, U ∈ nhdsZ r)
    (h : Tape g) (q : Quiet U g) (s : K) (p : Polynomial K) :
    Quiet U (fun j => p.eval (s*j) • g j) := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro r hr
    simp only [Polynomial.eval_C]
    rw [synthZ_smul_k, q r hr, smul_zero]
  | add _ _ hp hq =>
    simp only [Polynomial.eval_add, add_smul]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, mul_smul]
    simpa [mul_smul] using first_moment o (h.poly s _) ih s

theorem Tape.zero (h : Tape g) {j} (hj : CartInt j) (n : ¬ Price (-μG) j) :
    g j = 0 := by
  by_contra hn
  exact n (h.band _ hj hn)

private theorem tape_sum {n : ℕ} {g : Fin n → K → Y}
    (h : ∀ j, Tape (g j)) : Tape (fun k => ∑ j, g j k) where
  lift := .sum fun j _ => (h j).lift
  band k hk hn := by
    by_contra e
    exact hn (Finset.sum_eq_zero fun j _ => (h j).zero hk e)

private theorem quiet_sum {n : ℕ} {g : Fin n → K → Y}
    (h : ∀ j, Quiet U (g j)) : Quiet U (fun k => ∑ j, g j k) := by
  intro r hr
  simp_rw [← Finset.sum_apply]
  rw [← synthZLinear_apply, map_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => h j r hr

private theorem closed (h : Tape g)
    (lim : ∀ q, ∃ w, Tape w ∧ Quiet U w ∧
      ∀ j, CartInt j → Price (-μG) j → Price q (g j - w j)) :
    Quiet U g := by
  intro r hr
  apply zero_of_price
  intro p
  rw [← sub_add_cancel p (Nat.card (Cart.Index K) * min (-μG) 0)]
  obtain ⟨w,l,q,e⟩ := lim (p - Nat.card (Cart.Index K) * min (-μG) 0)
  rw [← sub_zero (synthZ g r), ← q r hr, ← synthZ_sub]
  apply price_synthZ (h.lift.sub l.lift)
  · intro j hj hn
    by_contra n
    exact hn (by rw [h.zero hj n,l.zero hj n,sub_self])
  · intro j hj
    by_cases n : Price (-μG) j
    · exact e j hj n
    rw [h.zero hj n,l.zero hj n,sub_self]
    exact .zero

/-- If a family vanishes after synthesis on an open set,
so does the diagonal across frequencies. -/
theorem diagonal (o : ∀ r ∈ U, U ∈ nhdsZ r)
    {g : K → K → Y} (h : ∀ t ∈ delta, Tape (g t))
    (b : ∀ t ∈ delta, ∃ p, ∀ j, CartInt j → Price p (g t j))
    (a : ∀ j, CartInt j → Arc (fun t => g t j))
    (z : ∀ t ∈ delta, Quiet U (g t))
    {s : K} (hs : Price (1/500) s)
    (l : Tape (fun j => g (s*j) j)) :
    Quiet U (fun j => g (s*j) j) := by
  apply closed l
  intro q
  obtain ⟨n,t,P,ht,_,e⟩ := arc_interp
    (fun j : {j : K // CartInt j} => a j.1 j.2)
    (fun r hr => (b r hr).imp (fun _ p j => p j.1 j.2)) (by rarith : 0 < μG) q
  have td j : t j ∈ delta := (ht j).high (by rarith)
  refine ⟨_,tape_sum (fun j => (h _ (td j)).poly s (P j)),
    quiet_sum (fun j => polynomial_moment o (h _ (td j)) (z _ (td j)) _ _),
    fun j hj pj => e ⟨j,hj⟩ _ ((hs.mul pj).mono (by rarith))⟩

end Moments

/-! ## Twisting one clock

Fix all frequencies but that of this clock, with the corresponding
hand active. Since resetting the clock frequency to zero doesn't
change the prism's tests (and only improves the frequency size),
we can sum across the clock and still have an admissible amplitude.
-/

set_option backward.isDefEq.respectTransparency.types false in
theorem grade_setClk {d} (h : Live d k) (v) : grade (setClk d v k) = grade k := by
  funext l
  simp only [grade, visitor_setClk]
  by_cases visit : visitor l k ≠ 0
  · simp only [ite_eq_left visit]
  simp only [ite_eq_right visit]
  by_cases he : ∃ b, Live (l,b) k
  · rw [ite_eq_left (show ∃ b, Live (l,b) (setClk d v k) from he), ite_eq_left he]
  · rw [ite_eq_right (show ¬ ∃ b, Live (l,b) (setClk d v k) from he), ite_eq_right he]
    have n b : (l,b) ≠ d := fun e => he ⟨b, e.symm ▸ h⟩
    simp [n]

theorem Hello.reset {a : Prism X} (h : Hello s a k x) {d} (hl : Live d k) :
    Hello s a (setClk d 0 k) x where
  int := cartInt_setClk d .zero h.int
  grade_eq := (grade_setClk hl 0).trans h.grade_eq
  price j := by
    rw [setClk_apply]
    split
    · exact .zero
    · exact h.price j
  std j hj := by
    rw [setClk_apply]
    split
    · exact .zero
    · exact h.std j hj
  knows j v := (setClk_knows ..).mpr (h.knows j v)
  lit j v := by
    apply h.lit
    rcases v with n|u
    · rw [clk_setClk] at n
      split at n
      · exact (n rfl).elim
      · exact .inl n
    · exact .inr u
  hosting := h.hosting

structure Twist where
  d : Plane
  k : Ang
  int : CartInt k
  live : Live d k
  zero : clk d k = 0

namespace Twist
variable (w : Twist)

def freq (j : K) := setClk w.d j w.k

/-- Angular frequency from j; chime from r. -/
def token (r j : K) : Token :=
  (w.freq j,fun d => clk d (w.freq r))

theorem token_diag (j) : w.token j j = trueToken (w.freq j) := rfl

theorem chime_token {a : Prism X} (r j) :
    chime a (w.token r j) = chime a (w.token r 0) := rfl

variable {r j : K}

theorem int_freq (hj : CartInt j) : CartInt (w.freq j) :=
  cartInt_setClk w.d hj w.int

theorem auth (pr : Price (-(1/500)) r) (hj : CartInt j) : Authorized (w.token r j) where
  int := w.int_freq hj
  price pj d := by
    have pd : Price (-(1/500)) (clk d (w.freq j)) := (pj (.clk d)).mono (by rarith)
    by_cases e : d = w.d
    · simpa [token, freq, e] using pr
    · simpa [token, freq, e] using pd
  eq d hd := by
    have e : d ≠ w.d := by
      rintro rfl
      exact hd w.live
    simp [token, freq, e]

theorem reset {a : Prism X} (h : Hello s a (w.freq j) x) :
    Hello s a (w.freq 0) x := by
  simpa [freq] using h.reset (d := w.d) w.live

theorem price_j {a : Prism X} (h : Hello s a (w.freq j) x) : Price (-μG) j := by
  have e : Price (-μG) (clk w.d (w.freq j)) := h.price (.clk w.d)
  simpa [freq] using e

theorem lift_token {J J₀ : Type} [Reps J J₀] {D : Set J} {r j : J → K}
    (hr : LiftsOn r D) (hj : LiftsOn j D) :
    LiftsOn (fun z => w.token (r z) (j z)) D :=
  .pair (lift_setClk _ hj (.const _)) (.pi fun _ => (lift_setClk _ hr (.const _)).linear _)

def rangeZ (t : K) := mon (-(1/500)) * t

theorem range_price {t : K} (ht : t ∈ delta) : Price (-(1/500)) (rangeZ t) := by
  simpa only [add_zero, rangeZ] using (Price.mon (-(1/500))).mul (High.price ht)

theorem range_diag (j : K) : rangeZ (mon (1/500) * j) = j := by
  rw [rangeZ, ← mul_assoc, ← mon_add, neg_add_cancel, mon_zero, one_mul]

theorem path (hj : CartInt j) : tokens.Path (fun t => w.token (rangeZ t) j) where
  maps _ ht := w.auth (range_price ht) hj
  plot := by
    refine ⟨fun _ _ => rfl, ?_⟩
    intro d
    simp only [token, freq, clk_setClk]
    by_cases e : d = w.d
    · simp only [ite_eq_left e]
      exact .mul (.const _) .id
    · simp only [ite_eq_right e]
      exact .const _

def blocked (a : Prism X) : Set K := (a.mask w.d (mark w.d w.k))ᶜ

theorem blocked_open {a : Prism X} (u : a.Tuned M) (t) (ht : t ∈ w.blocked a) :
    w.blocked a ∈ nhdsZ t :=
  Filter.mem_of_superset (disc_mem_nhdsZ μG) (fun _ hv e =>
    ht ((u.stable _ _ (x := t) trivial hv).mp e))

end Twist

/-- A stronger masked property off diagonal. -/
def Remains (w : Twist) (a : Prism X) (F : Token → Y) :=
  ∀ r, Price (-(1/500)) r →
    Moments.Quiet (w.blocked a) (fun j => F (w.token r j))

def RemainsOn (P : Pad I) (M : Mesh X) (a : I → Prism X) (A : I × Token → X → Y) :=
  ∀ w, ∀ i ∈ P.s, ∀ x ∈ M.s, Remains w (a i) (fun u => A (i,u) x)

theorem Row.remainsOn (h : Row P M a s N p f) (u : Sound P M a) :
    RemainsOn P M a (encode a f) :=
  fun w _ hi _ hx _ _ => h.stitch.encode_masks u _ hi _ hx w.d w.k w.int w.zero w.live

def Twist.play (w : Twist) (A : I × Token → X → Y) (i) (r t) (x) :=
  synthZ (fun j => A (i,w.token r j) x) t

namespace Notes

variable (h : Notes P M a s N p A) (w : Twist)
include h

theorem tape (hi : i ∈ P.s) (hx : x ∈ M.s) {r} (lr : LiftsOn r gridZ.set)
    (u : ∀ j, CartInt j → Authorized (w.token (r j) j)) :
    Moments.Tape (fun j => A (i,w.token (r j) j) x) where
  lift := h.lift.comp (.pair (.pair (.const i) (w.lift_token lr .id)) (.const x))
    fun j hj => ⟨⟨hi,u j hj⟩,hx⟩
  band j hj hn := w.price_j (h.support hi (u j hj) hx hn).1

variable {r : K}

theorem tapeAt (hi : i ∈ P.s) (hx : x ∈ M.s) (pr : Price (-(1/500)) r) :
    Moments.Tape (fun j => A (i,w.token r j) x) :=
  h.tape w hi hx (.const _) (fun _ => w.auth pr)

theorem restore (hi : i ∈ P.s) (hx : x ∈ M.s) (u : (a i).Tuned M)
    (q : Remains w (a i) (fun v => A (i,v) x)) :
    Moments.Quiet (w.blocked (a i)) (fun j => A (i,trueToken (w.freq j)) x) := by
  have l := h.tape w hi hx .id fun _ hj =>
    authorized_trueToken (w.int_freq hj)
  have g := Moments.diagonal (w.blocked_open u)
    (fun _ ht => h.tapeAt w hi hx (Twist.range_price ht))
    (fun _ ht => ⟨p, fun _ hj =>
      (h.note hi (w.auth (Twist.range_price ht) hj)).price hx⟩)
    (fun _ hj => h.arc (.pair (.pair (.const hi) (w.path hj)) (.const hx)))
    (fun _ ht => q _ (Twist.range_price ht)) (Price.mon _)
  simp only [Twist.range_diag] at g
  exact g l

theorem masks (u : Sound P M a) (q : RemainsOn P M a A) : Masks P M a A :=
  fun _ hi _ hx d k hk hk0 hl =>
    h.restore ⟨d,k,hk,hl,hk0⟩ hi hx (u.tuned _ hi) (q _ _ hi _ hx)

variable (hi : i ∈ P.s) (pr : Price (-(1/500)) r)
include hi pr

/-- Summing across clock frequencies while fixing the dummy.
Still admissible as amplitude at frequency zero in this clock. -/
theorem play (t) : Note M (a i) s N (w.token r 0)
    (p-μG) (w.play A i r t) where
  lift := liftsOn_synthZ
    (h.lift.comp (.pair (.pair (.const i) (w.lift_token (.const r) LiftsOn.id.snd)) LiftsOn.id.fst)
      (fun _ ht => ⟨⟨hi,w.auth pr ht.2⟩,ht.1⟩))
    ⟨_,fun _ hx => (h.tapeAt w hi hx pr).band⟩ (.const _)
  price hx := by
    have k := h.tapeAt w hi hx pr
    have g := price_synthZ k.lift k.band
      (fun _ hj => (h.note hi (w.auth pr hj)).price hx) t
    rwa [show Nat.card (Cart.Index K) = 1 by change Nat.card Unit = _; simp, Nat.cast_one,
      one_mul, min_eq_left (by rarith), ← sub_eq_add_neg] at g
  arc hg := (arc_synthZ_iff
    (fun _ ht => (h.tapeAt w hi (hg.maps ht) pr).lift)
    (fun _ ht => (h.tapeAt w hi (hg.maps ht) pr).support)).mpr
      (fun _ hj => (h.note hi (w.auth pr hj)).arc hg) t
  vanish {x} hx he := by
    have g j (hj : CartInt j) : A (i,w.token r j) x = 0 :=
      (h.note hi (w.auth pr hj)).vanish hx fun e => he ⟨w.reset e.1,e.2⟩
    rw [Twist.play, synthZ_apply]
    exact (integralZ_congr' fun j hj => by rw [g j hj, smul_zero]).trans (integralZ_zero _)

end Notes

theorem Sound.chime_hol (u : Sound P M a) (hi : i ∈ P.s) {v : Token} {y}
    (e : Hello s (a i) v.1 y) (hx : x ∈ M.s) :
    HolAt (fun x => KC.wave (chime (a i) v x)) x := by
  refine HolAt.comp ⟨_,hol_wave _⟩ (.add (.sum ?_) (.sum fun l _ =>
    .mul (.const _) (((u.psi l).fixLeft hi).holAt u.cozy hx)))
  intro d _
  refine .add (.mul (.const _) (((u.C d).fixLeft hi).holAt u.cozy hx)) ?_
  by_cases h : key d v.1 = 0
  · simp only [h,zero_dotProduct]
    exact .const _
  obtain ⟨t,ht⟩ := (e.knows _ (.inl h)).mask
  have g := (((u.paint d).fixLeft hi).fixLeft (x := t) trivial).holAt u.cozy hx
  have k : HolAt ((a i).ink d (mark d v.1)) x :=
    g.congr (Filter.eventually_of_mem (disc_mem_nhdsZ M.cost) (fun _ hy =>
      (u.tuned _ hi).ink _ _ _ ht _ (u.cozy.sub hx (u.cozy.disc hx hy))))
  exact .sum fun j _ => .mul (.const _) (k.apply j)

theorem Notes.play_pair (h : Notes P M a s N p A) (u : Sound P M a)
    (hi : i ∈ P.s) (w : Twist) {r : K} (pr : Price (-(1/500)) r) :
    Pair M (fun t => soundNote (a i) (w.token r 0) (w.play A i r t))
      (fun j => soundNote (a i) (w.token r j) (A (i,w.token r j))) := by
  by_cases g : ∃ y, Hello s (a i) (w.token r 0).1 y
  · obtain ⟨_,e⟩ := g
    have k := fun x hx => h.tapeAt w hi (x := x) hx pr
    have t : Pair M (w.play A i r) (fun j => A (i,w.token r j)) :=
      { lifts := fun hx => lifts_synthZ (k _ hx).lift (k _ hx).support
        periodic := fun _ => periodicZ_synthZ _
        hol := fun hx => (Filter.eventually_ge_atTop M.cost).mono fun _ hd t =>
          ((h.play w hi pr t).toFringe.hol_disc u.cozy hx).mono (disc_anti hd)
        coeff := fun hx => fourierCoeffZ_synthZ (k _ hx).lift (k _ hx).support }
    exact t.smul fun _ => u.chime_hol hi e
  refine Pair.zero.congr u.cozy (fun t x hx => ?_) (fun j hj x hx => ?_)
  · rw [soundNote, (h.play w hi pr t).vanish hx (fun e => g ⟨_,e.1⟩), smul_zero]
  · rw [soundNote, (h.note hi (w.auth pr hj)).vanish hx (fun e => g ⟨_,w.reset e.1⟩), smul_zero]

/-! ## Passing the key -/

variable {β γ : Type}

/-- Multiply rowwise by waves. -/
def voice (φ : β → X → K) (f : β → X → Y) :=
  fun j x => KC.wave (φ j x) • f j x

def notesAt (A : β → I × Token → X → Y) (t) := fun j => A j t

def atAngles (f : β → I → Ang → X → Y) (i) (θ) := fun j => f j i θ

/-- A key solves a law, on amplitudes with given phases. -/
structure ModeKey (P : Pad I) (M : Mesh X) (s : Signal) (N : Set X)
    (b : β → I → Prism X) (c : γ → I → Prism X) (E : Law β γ X Y)
    (φ : I × Token → β → X → K) (ψ : I × Token → γ → X → K) : Prop where
  solve {p : ℝ} {A : β → I × Token → X → Y} : (∀ j, Notes P M (b j) s N p (A j)) →
    ∃ H : γ → I × Token → X → Y, (∀ j, Notes P M (c j) s N (p-10) (H j)) ∧
      ∀ t ∈ (P.prod tokens).s,
        E (voice (φ t) (notesAt A t)) (voice (ψ t) (notesAt H t))
  bound {i : I} : i ∈ P.s → ∀ {u}, Authorized u → ∀ {p} {A : β → X → Y} {q} {H : γ → X → Y},
    (∀ j, Note M (b j i) s N u p (A j)) → (∀ j, Note M (c j i) s N u q (H j)) →
    E (voice (φ (i,u)) A) (voice (ψ (i,u)) H) →
    ∀ j, ∀ x ∈ M.s, Price (p-10) (H j x)

def chimes (b : β → I → Prism X) (t : I × Token) (j) :=
  chime (b j t.1) t.2

abbrev NoteKey (P : Pad I) (M : Mesh X) (s : Signal) (N : Set X)
    (b : β → I → Prism X) (c : γ → I → Prism X) (E : Law β γ X Y) :=
  ModeKey P M s N b c E (chimes b) (chimes c)

/-- Key solving actual profiles. -/
structure ScoreKey (P : Pad I) (M : Mesh X) (s : Signal) (N : Set X)
    (b : β → I → Prism X) (c : γ → I → Prism X) (E : Law β γ X Y) : Prop where
  solve {p : ℝ} {f : β → I → Ang → X → Y} : (∀ j, Row P M (b j) s N p (f j)) →
    ∃ h : γ → I → Ang → X → Y, (∀ j, Row P M (c j) s N (p-debitG) (h j)) ∧
      ∀ i ∈ P.s, ∀ θ, E (atAngles f i θ) (atAngles h i θ)
  bound {i : I} : i ∈ P.s → ∀ {p} {f : β → Ang → X → Y} {q} {h : γ → Ang → X → Y},
    (∀ j, Piece M (b j i) s N p (f j)) → (∀ j, Piece M (c j i) s N q (h j)) →
    (∀ θ, E (fun j => f j θ) (fun j => h j θ)) →
    ∀ j θ, ∀ x ∈ M.s, Price (p-debitG) (h j θ x)

variable {b : β → I → Prism X} {c : γ → I → Prism X} {E : Law β γ X Y}

namespace NoteKey

variable (key0 : NoteKey P M s N b c E)
  (st : Stable M E)
  (ub : ∀ j, Sound P M (b j))
  (uc : ∀ j, Sound P M (c j))
  (sync : ∀ i ∈ P.s, ∀ j l, (b j i).mask = (c l i).mask)
include key0 st ub uc sync

/-- If the data meet the stronger mask criterion with dummy
frequencies (as encoded profiles do), so does the solution. -/
theorem remains {F : β → I × Token → X → Y} {H : γ → I × Token → X → Y}
    (f : ∀ j, Notes P M (b j) s N p (F j)) (m : ∀ j, RemainsOn P M (b j) (F j))
    (h : ∀ j, Notes P M (c j) s N q (H j))
    (e : ∀ t ∈ (P.prod tokens).s,
      E (voice (chimes b t) (notesAt F t)) (voice (chimes c t) (notesAt H t))) (l) :
    RemainsOn P M (c l) (H l) := by
  intro w i hi x hx r pr t ht
  have d := (st.line (fun j => (f j).play_pair (ub j) hi w pr)
    (fun j => (h j).play_pair (uc j) hi w pr)).mpr
      (fun n hn => e (i,w.token r n) ⟨hi, w.auth pr hn⟩) t
  have ft j y (hy : y ∈ M.s) : w.play (F j) i r t y = 0 :=
    m j w i hi y hy r pr t (by rwa [Twist.blocked, sync i hi j l])
  apply zero_of_price
  intro v
  rw [← add_sub_cancel_right v 10]
  exact key0.bound hi (w.auth pr .zero) (p := v+10)
    (A := fun j => w.play (F j) i r t) (H := fun j => w.play (H j) i r t)
    (fun j => ((f j).play w hi pr t).reprice (fun y hy => by rw [ft j y hy]; exact .zero))
    (fun j => (h j).play w hi pr t) d l x hx

/-- From an amplitude solver, obtain a solver on actual profiles. -/
theorem scoreKey : ScoreKey P M s N b c E where
  solve {p f} g := by
    have a j := (g j).notes (ub j)
    obtain ⟨H,h,e⟩ := key0.solve (A := fun j => encode (b j) (f j)) a
    have r := key0.remains st ub uc sync a (fun j => (g j).remainsOn (ub j)) h e
    have m j := (h j).masks (uc j) (r j)
    exact ⟨fun j => decode (c j) (H j), fun j => ((h j).row (uc j) (m j)).mono (by rarith),
      fun i hi => (st.ang
        (fun j => (g j).stitch.tune_pair (ub j) hi)
        (fun j => (h j).decode_pair (uc j) (m j) hi)).mpr
          (fun k hk => e (i,trueToken k) ⟨hi,authorized_trueToken hk⟩)⟩
  bound := by
    intro i hi p f q h hf hh e l θ x hx
    have v j := (ub j).at_param hi
    have w j := (uc j).at_param hi
    have hp := (st.ang
      (fun j => (hf j).pat.tune_pair (v j) (i := 0) trivial)
      (fun j => (hh j).pat.tune_pair (w j) (i := 0) trivial)).mp e
    refine ((hh l).pat.price_of_tune (w l) (i := 0) trivial θ hx (q := p-10)
      (fun k hk => ?_)).mono (by rarith)
    exact key0.bound hi (authorized_trueToken hk)
      (fun j => (hf j).note (v j) hk)
      (fun j => (hh j).note (w j) hk)
      (hp k hk) l x hx

end NoteKey

/-! ## Changing phase convention

Mode solvers use corrected phases. The difference from the chime is
regular on the canvas, so amplitudes can be transferred back and
forth.
-/

theorem hello_hood {a : Prism X} (u : a.Tuned M) (hx : x ∈ M.s)
    {y} (hy : y ∈ M.hood x) :
    Hello s a k y ↔ Hello s a k x :=
  ⟨fun h => { h with
              lit := fun d e => (u.lit _ hx hy).mp (h.lit d e)
              hosting := fun l e => (u.hosting _ hx hy).mp (h.hosting l e) },
   fun h => { h with
              lit := fun d e => (u.lit _ hx hy).mpr (h.lit d e)
              hosting := fun l e => (u.hosting _ hx hy).mpr (h.hosting l e) }⟩

theorem Sound.lined_canvas (u : Sound P M a) : (canvas P M a s).Lined where
  still := by
    intro g hg t ht
    change Hello _ _ _ _ ↔ Hello _ _ _ _
    rw [u.rigid hg.fst.fst _ ht,
      show (g t).1.2.1 = (g 0).1.2.1 from hg.plot.1.2.1 _ ht]
    exact hello_hood (u.tuned _ hg.zero.1.1) hg.zero.2 (hg.plot.2.2 ht)
  hood hi hx hy := hello_hood (u.tuned _ hi.1) hx hy

theorem Sound.lined_score (u : Sound P M a) (n : M.Sat N) : (score P M a s N).Lined :=
  u.lined_canvas.inter (.compl (.snd n))

def rub (φ ψ : X → K) (g : X → Y) (x : X) := KC.wave (φ x - ψ x) • g x

theorem voice_rub (φ ψ : β → X → K) (g : β → X → Y) :
    voice ψ (fun j => rub (φ j) (ψ j) (g j)) = voice φ g := by
  funext j x
  rw [voice, voice, rub, ← mul_smul, ← KC.wave_add, add_sub_cancel]

theorem price_of_rub {φ ψ : X → K} {g : X → Y} (h : Price p (rub φ ψ g x)) :
    Price p (g x) := by
  have k := (Price.wave (-(φ x - ψ x))).smul h
  rwa [zero_add, rub, ← mul_smul, ← KC.wave_add, neg_add_cancel, KC.wave_zero, one_smul] at k

structure Blend (P : Pad I) (M : Mesh X) (a : I → Prism X) (s : Signal) (N : Set X)
    (φ ψ : I × Token → X → K) : Prop where
  lined : (score P M a s N).Lined
  has : (score P M a s N).Has 0 (fun t x => KC.wave (φ t x - ψ t x))

namespace Blend
variable {φ ψ : I × Token → X → K} (l : Blend P M a s N φ ψ)
include l

theorem symm : Blend P M a s N ψ φ where
  lined := l.lined
  has := l.has.conj.congr fun _ _ => by
    simp only [Function.uncurry, KC.conj_wave, neg_sub]

theorem notes (h : Notes P M a s N p A) :
    Notes P M a s N p (fun t => rub (φ t) (ψ t) (A t)) := by
  have r := l.has.smul_cut h l.lined.still
  rwa [zero_add] at r

theorem note (hi : i ∈ P.s) {u} (hu : Authorized u)
    {g : X → Y} (h : Note M (a i) s N u p g) :
    Note M (a i) s N u p (rub (φ (i,u)) (ψ (i,u)) g) := by
  let D := score P M a s N
  have t : (i,u) ∈ D.P.s := ⟨hi,hu⟩
  have f : Fringe (M.pad.cut {x | ((i,u),x) ∈ D.W}) 0
      (fun x => KC.wave (φ (i,u) x - ψ (i,u) x)) :=
    l.has.comp (.cut (.mono_left (.pair (.const t) .id) Pad.cut_le) (fun _ hx => hx.2))
  have r := f.smul_cut h (l.lined.sat t).still
  rwa [zero_add] at r

end Blend

theorem blend_of_shift (u : Sound P M a) (n : M.Sat N) {φ}
    (h : Shift (canvas P M a s) a φ) :
    Blend P M a s N φ (fun t => chime (a t.1) t.2) where
  lined := u.lined_score n
  has := h.restrict (Pad.cut_mono le_rfl (fun _ ht => ht.1))

theorem ModeKey.rephase {φ ψ φ' ψ'}
    (key0 : ModeKey P M s N b c E φ ψ)
    (l : ∀ j, Blend P M (b j) s N (fun t => φ t j) (fun t => φ' t j))
    (m : ∀ j, Blend P M (c j) s N (fun t => ψ t j) (fun t => ψ' t j)) :
    ModeKey P M s N b c E φ' ψ' where
  solve {p F} f := by
    obtain ⟨H,h,e⟩ := key0.solve (fun j => (l j).symm.notes (f j))
    refine ⟨_,fun j => (m j).notes (h j),fun t ht => ?_⟩
    have i := e t ht
    unfold notesAt at i ⊢
    rw [voice_rub] at i ⊢
    exact i
  bound := by
    intro i hi u hu p F q H f h e j x hx
    have v := key0.bound hi hu (fun j => (l j).symm.note hi hu (f j))
      (fun j => (m j).symm.note hi hu (h j))
      (by rw [voice_rub, voice_rub]; exact e) j x hx
    exact price_of_rub v

/-! ## One-row equations -/

variable [Bins Y] [Binned Y] [Racked Y]
  {L : (X → Y) → X → Y}

theorem bulk_of_noteKey
    (u : Sound P M a) (n : M.Sat N) (l : Turns M (-debitG) L)
    (g : NoteKey P M s N (fun _ => a) (fun _ => a) (Body M L)) :
    BulkKeyAt debitG P M a s N L := by
  have k := g.scoreKey (stable_body u.cozy u.cost l) (fun _ => u) (fun _ => u)
    (fun _ _ _ _ => rfl)
  exact {
    solve := by
      intro p f hf af
      obtain ⟨h,r,e⟩ := k.solve (f := fun _ => f) (fun _ => ⟨hf,af⟩)
      exact ⟨h (), (r ()).stitch, (r ()).along, e⟩
    bound := by
      intro i hi q h hh ah p b
      have v := u.at_param hi
      have d : Piece M (a i) s N p (fun θ => L (h θ)) :=
        ⟨(l.stitch v hh).reprice (fun _ _ => b), l.along v hh n ah⟩
      exact k.bound hi (fun _ => d) (h := fun _ => h) (fun _ => ⟨hh,ah⟩)
        (fun _ _ _ => rfl) ()
    stitch := fun h => (l.stitch u h).mono (by rarith)
    comm := fun hi _ _ h s θ _ => l.comm (u.at_param hi) h s θ
  }

abbrev ChordKey (P : Pad I) (M : Mesh X) (a : I → Prism X) (s : Signal) (N : Set X)
    (φ : I × Token → X → K) (L : (X → Y) → X → Y) :=
  Key (score P M a s N) (fun t => Phased M.s (φ t) L)

theorem ChordKey.modeKey {φ} (h : ChordKey P M a s N φ L) :
    ModeKey P M s N (fun _ => a) (fun _ => a) (Body M L)
      (fun t _ => φ t) (fun t _ => φ t) where
  solve {p A} f := by
    obtain ⟨H,g,e⟩ := h.solve (f ())
    exact ⟨fun _ => H,fun _ => g, fun t ht => e t ⟨ht,trivial⟩⟩
  bound := by
    intro i hi u hu p A q H f g e _
    exact h.bound (i := (i,u)) ⟨⟨hi,hu⟩,trivial⟩ (f ()) (g ()) e

theorem bulk_of_chord {φ}
    (u : Sound P M a) (n : M.Sat N) (l : Turns M (-debitG) L)
    (t : Shift (canvas P M a s) a φ) (h : ChordKey P M a s N φ L) :
    BulkKeyAt debitG P M a s N L :=
  bulk_of_noteKey u n l (h.modeKey.rephase (fun _ => blend_of_shift u n t)
    (fun _ => blend_of_shift u n t))

theorem score_empty : score P M a s ∅ = canvas P M a s := by
  unfold score mute canvas
  simp

theorem bulk_empty {φ}
    (u : Sound P M a) (l : Turns M (-debitG) L)
    (t : Shift (canvas P M a s) a φ)
    (h : Key (canvas P M a s) (fun i => Phased M.s (φ i) L)) :
    BulkKeyAt debitG P M a s ∅ L := by
  apply bulk_of_chord u (fun _ _ _ _ => Iff.rfl) l t
  rwa [ChordKey, score_empty]

theorem full_bulk (h : BulkKeyAt debitG P M a s N L) :
    BulkKey P M a s N L where
  solve t e := by
    obtain ⟨g,r,w⟩ := h.solve t e
    exact ⟨g,r.mono (by rarith),w⟩
  bound hi _ _ r e _ v θ x hx := (h.bound hi r e v θ x hx).mono (by rarith)
  stitch t := (h.stitch t).mono (by rarith)
  comm := h.comm

/-! ## Optical and exterior operators -/

variable [Mono.Theory]

theorem solve_opt {J : Mesh (TS K)} {b : I → Prism (TS K)} {V}
    (u : Sound P J b) (c : J.cost ≤ wallFee)
    (hv : Fringe J.pad (-100 * σG) V) (r : Rings P J b s V) :
    BulkKey P J b s ∅ (Opt V) := by
  obtain ⟨φ,μ,d,t,g⟩ := r
  exact full_bulk (bulk_empty u (turns_opt hv) t
    (Mono.Theory.optical u.lined_canvas u.cozy c g))

theorem score_pull :
    (score P M a s N).Pull (canvas P M a s) id where
  pad := .id
  mesh := le_rfl
  window _ _ _ _ e := e.1
  reg _ := id

variable {E₀ : Mono.Exterior} {pr : I → Prism (KV 4)} {T : KV 4 → KV 4}
  (r : E₀.Ready) (u : Sound P E₀.sea pr) (v : Resounds P E₀ pr s T)
include r u v

theorem solve_rack (l : Turns E₀.sea (-debitG) (Waves.Rack E₀.physical (colorV T))) :
    BulkKey P E₀.sea pr s ∅ (Waves.Rack E₀.physical (colorV T)) := by
  obtain ⟨φ,μ,θ,t,w,d⟩ := v
  have e := Mono.Theory.exterior r (u.lined_canvas (s := s))
  apply full_bulk
  apply bulk_empty u l t
  rcases d with ⟨_,_,m⟩|⟨_,_,_,m,_⟩ <;> exact e.rack (e.full rfl) m.toMode w

theorem solve_aug (l : Turns E₀.sea (-debitG) (Waves.Aug E₀.physical (colorV T)))
    {h} (hh : h ∈ Set.Icc (0.2:K) 2) (n : E₀.sea.Sat (Foam h)) :
    BulkKey P E₀.sea pr s (Foam h) (Waves.Aug E₀.physical (colorV T)) := by
  obtain ⟨φ,μ,θ,t,w,d⟩ := v
  have e := Mono.Theory.exterior r (u.lined_score (s := s) n)
  apply full_bulk
  apply bulk_of_chord u n l t
  rcases d with ⟨_,_,m⟩|⟨_,_,_,m,j,c⟩
  · exact e.mixed (e.full rfl) (m.pull score_pull) (w.pull score_pull)
  · exact e.pure rfl (m.pull score_pull) (w.pull score_pull) (c _ hh) (j.pull score_pull)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile
