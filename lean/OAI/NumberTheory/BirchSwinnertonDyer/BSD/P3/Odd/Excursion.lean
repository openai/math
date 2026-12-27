module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Swing

/-!
# Bridge interface

This is transport through an inner product of jumps, together with a
cancellation identity. It is the bridge before the final high/low cleanup.
Stated here qualified only by `Route.Speed`.

* `hop`, `many`: single and successive jumps on a band.
* `Packet`, `Excursion`: exchange arrows and the promised laws as well as
  asymmetric price estimates.
* `Config.acc`: the data that will feed the trials.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P4 Log BSD.Bound P5 P5.Trial _root_.CategoryTheory CategoryTheory Real

variable (R : Realization) [R.World] (P : Primary)

def Drop.jumper (d : Drop) (z : ℝ) : R.OSat z d.fee :=
  (d.jump_admits (R.costs z)).choose

@[simp] lemma Drop.jumper_motion (d : Drop) (z : ℝ) :
    (d.jumper R z).motion = d.jump (R.ops z) :=
  (d.jump_admits (R.costs z)).choose_spec

def hop (x : ℝ) (d : Drop) (s t : ℝ) :
    R.archL x P.obj.ι s t ⟶ R.archL x P.obj.ι s t :=
  R.swing x _ _ _ _ _ (d.jumper R (realAxis x))

def many (x : ℝ) (d : ℕ → Drop) (s t : ℝ) (n : ℕ) :
    R.archL x P.obj.ι s t ⟶ R.archL x P.obj.ι s t :=
  match n with
  | 0 => 𝟙 _
  | j+1 => many x d s t j ≫ hop R P x (d j) s t

/-- The two-way exchange on one route. Source background b at x; there to y,
then jumps, then back to b raised. -/
structure Packet (r : Config) (q : Route r.β) where
  /-- End of long input at x. No bounds from above. -/
  t' : ℝ
  /-- Background at y. -/
  bg : Backdrop
  /-- Start at y. -/
  s : ℝ
  /-- Short and long ends at y. -/
  u : ℝ
  u' : ℝ
  count : ℕ

  A : Fin count → (R.archL q.x P.obj.ι q.p q.t ⟶ R.archL q.y P.obj.ι s u)
  long : Fin count → (R.archL q.x P.obj.ι q.p t' ⟶ R.archL q.y P.obj.ι s u')
  B : Fin count → (R.archL q.y P.obj.ι s u' ⟶ R.archL q.x P.obj.ι q.p q.z)

  x_long : q.z ≤ t'
  width_lo : 2 * q.a ≤ bg.mass - s
  width_hi : bg.mass - s ≤ r.c * q.a
  y_short : bg.mass + G * q.a + q.a ≤ u
  y_long : u ≤ u'
  start : |s| ≤ r.c * q.box
  size : bg.size ≤ r.c * q.box
  stop : |u'| ≤ r.c * q.box
  bound : count ≤ (512:ℝ)^q.n * r.c * (q.a + q.a⁻¹)

  supp_A (i) : (A i).over (R.live {q.x,q.y})
  supp_B (i) : (B i).over (R.live {q.x,q.y})

  short (i) :
    R.cropL q.x P.obj.ι q.p t' q.p q.t ≫ A i =
      long i ≫ R.cropL q.y P.obj.ι s u' s u
  there (i) (p n) :
    (R.sheet q.x P q.b q.a q.p t' p n).push ((R.eye p n).map (long i)) ≤
      R.sheet q.y P bg q.a s u' p n
  back (i) (p n) :
    (R.sheet q.y P (bg.bump (G * q.a)) q.a s u' p n).push ((R.eye p n).map (B i)) ≤
      R.sheet q.x P (q.b.raise r.f q.a) (r.K * q.a) q.p q.z p n

  cancel :
    ∑ i, long i ≫ many R P q.y q.list s u' q.n ≫ B i =
      q.weight • R.cropL q.x P.obj.ι q.p t' q.p q.z

def Excursion : Prop :=
  ∃ r : Config, ∀ {I : Type} {u : I → ℝ} {q : I → Route r.β}, Route.Speed u q →
  ∃ h : ∀ i, Packet R P r (q i),
    let J := Σ i, Fin (h i).count
    R.plot.Good (.quick (u ∘ Sigma.fst)) (fun ij : J => ((h ij.1).A ij.2).matrix) ∧
    R.plot.Good (.quick (u ∘ Sigma.fst)) (fun ij : J => ((h ij.1).B ij.2).matrix)

namespace Config

def acc (r : Config) : Accelerator (R.kit P) where
  toMotor := r.motor
  M x s := hop R P x (asDrop s)

lemma acc_many (r : Config) (x : ℝ) (l : ℕ → Step) (s t : ℝ) (n : ℕ) :
    (r.acc R P).many x l s t n = many R P x (fun i => asDrop (l i)) s t n := by
  induction n with
  | zero => rw [many, Accelerator.many]; rfl
  | succ n ih => rw [Accelerator.many, many, ih]; rfl

end Config

/-! ### Further facts on hops -/

lemma Drop.fee_pays (d : Drop) (s : ℝ) : d.fee.PaysArch s s := by
  intro x hx
  simp [fee, Z, Pole.atBase_inl, show x.base = _ from hx]

lemma Drop.fee_swing (d : Drop) (s t : ℝ) : d.fee.CanSwing s t s t :=
  ⟨d.fee_pays _, d.fee_pays _⟩

@[reassoc]
lemma hop_crop (x) (d : Drop) {s t s' t' : ℝ} (hs : s' ≤ s) (ht : t' ≤ t) :
    R.cropL x P.obj.ι s t s' t' ≫ hop R P x d s' t' =
    hop R P x d s t ≫ R.cropL x P.obj.ι s t s' t' := by
  rw [hop,hop, R.cropL_swing _ hs ht (d.fee_swing ..), R.swing_cropL _ (d.fee_swing ..) hs ht]

lemma hop_over (x d s t) {S : Set ℝ} (hx : x ∈ S) :
    (hop R P x d s t).over (R.live S) :=
  R.swing_over _ hx

variable {I : Type} {b : Budget I} {d : I → Drop}

lemma Drop.tidy_jumper (z : I → ℝ) (h : Budgeted b d) :
    TidySat R.plot b (fun i => (d i).jumper R (z i)) :=
  (R.tidy_jump z h).toSat (R.tidy_sWire ..) h.ok (fun _ => jumper_motion ..)

lemma good_hop (x : I → ℝ) (h : Drop.Budgeted b d)
    {s t : I → ℝ} (hw : ScaledModerate b.v b.T (fun i => (t i - s i)⁺)) :
    R.plot.Good b (fun i => (hop R P (x i) (d i) (s i) (t i)).matrix) :=
  R.good_swing (Budget.room ..) hw hw (Drop.tidy_jumper R _ h)
    (fun i => (d i).fee_swing ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd
