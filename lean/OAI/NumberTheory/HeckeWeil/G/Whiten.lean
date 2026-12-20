module
public import OAI.NumberTheory.HeckeWeil.G.LiftStep
public import OAI.NumberTheory.HeckeWeil.G.Repeat
public import OAI.NumberTheory.HeckeWeil.G.ReplicationCLT
public import OAI.NumberTheory.HeckeWeil.G.UScene
public import OAI.NumberTheory.HeckeWeil.G.Amplify

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Whiten: factorial replication supplies Gaussianity and arbitrary equal refinements -/

open OAI.NumberTheory.HeckeWeil.AR Web

section
open scoped Real
variable {P : Type} {ν : P → ℝ} {F : Frame} {A : F} {W : Web F}

lemma scalePt_pow (c) (x : W A) (n : ℕ) :
    scalePt c (powPt x n) = powPt (scalePt c x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powPt_succ, powPt_succ, ← ih]; rfl

lemma split_powReg (W : Web F) (A : F) (n m : ℕ) :
    ∃ g : powReg A n ▣ powReg A m ⟶ᵍ powReg A (m + n),
      ∀ x : W A, g ▷ᵍ (powPt x n ⊗ᵍ powPt x m) = powPt x (m + n) := by
  induction n with
  | zero =>
    refine ⟨F.swap F.unit _ ≫ᵍ F.unitor _, fun x => ?_⟩
    change (F.swap F.unit _ ≫ᵍ F.unitor _) ▷ᵍ (W.o F.unit ⊗ᵍ powPt x m) = powPt x m
    simp
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨F.assoc A _ _ ≫ᵍ F.id _ ⊠ᵍ g, fun x => ?_⟩
    change (F.assoc A _ _ ≫ᵍ F.id _ ⊠ᵍ g) ▷ᵍ
      ((x ⊗ᵍ powPt x n) ⊗ᵍ powPt x m) = x ⊗ᵍ powPt x (m + n)
    simp [hg]

lemma mul_powReg (W : Web F) (A : F) {n k m : ℕ} (h : n * k = m) :
    ∃ g : powReg (powReg A n) k ⟶ᵍ powReg A m,
      ∀ x : W A, g ▷ᵍ powPt (powPt x n) k = powPt x m := by
  subst m
  induction k with
  | zero => exact ⟨F.id F.unit, fun x => act_zero W _⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨f, hf⟩ := split_powReg W A n (n * k)
    rw [Nat.mul_succ]
    refine ⟨F.id _ ⊠ᵍ g ≫ᵍ f, fun x => ?_⟩
    change (F.id _ ⊠ᵍ g ≫ᵍ f) ▷ᵍ (powPt x n ⊗ᵍ powPt (powPt x n) k) = powPt x (n * k + n)
    simp [hg, hf]

def Stage.replication [RescaleAPI.{1}] (s : Stage ν) {n : ℕ} (hn : 0 < n) :
    Step s (s.scaled (√n)⁻¹) :=
  repeatStep s n (by positivity)
    (by rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)])

end

namespace Scene

variable {P : Type} {ν : P → ℝ} {F : Frame} {A B : F}
variable {S T V : Scene ν F}

open Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.CAT UL
open scoped Real

/-- Requirements on a whitening. -/
structure Arrow.White (a : Arrow S T) : Prop where
  sync (n : ℕ) : a.Sync n
  robust : Robust T.st
  normal {A : F} {x : S.st.X (S.r A)} (hx : Center x) : Normal (a.gen.pt x)
  root (A : F) (k : ℕ) (hk : 0 < k) :
    ∃ B, ∃ g : powReg B k ⟶ᵍ T.r A,
      ∀ (x : S.st.X (S.r A)), Center x →
      ∃ y, Center y ∧ Normal y ∧ g ▷ᵍ powPt y k = a.gen.pt x

namespace White

abbrev I := ULift.{1} ℕ
abbrev U := Ultra.standard

def N (i : I) := i.down.factorial

lemma pos (i) : 0 < N i := Nat.factorial_pos _

lemma tends : Tendsto N U atTop :=
  tendsto_atTop_mono' _ (.of_forall fun _ => Nat.self_le_factorial _) Ultra.down

lemma dvd (k : ℕ) (hk : 0 < k) : ∀ᶠ i in U, k ∣ N i :=
  (Ultra.down.eventually (eventually_ge_atTop k)).mono fun _ => Nat.dvd_factorial hk

lemma tends_div (k : ℕ) (hk : 0 < k) : Tendsto (fun i => N i / k) U atTop :=
  tendsto_atTop.2 (fun n => (tends.eventually (eventually_ge_atTop (n * k))).mono
    (fun _ => (Nat.le_div_iff_mul_le hk).mpr))

variable [RescaleAPI.{1}] [ResetAPI] (S : Scene ν F)

abbrev node (i : I) := S.lift (S.st.replication (pos i))
def jump (i : I) : Arrow S (node S i) := S.liftArrow _
/-- Ultralimit of factorial replications. -/
abbrev world := Ultra.scene U (node S)

abbrev reg (A : F) (m : I → ℕ) : (world S).st.F :=
  fun i => powReg (S.r A) (m i)

/-- Taking m-fold powers into the scaled generic webs of the replication scenes. -/
def points (x : S.st.X (S.r A)) (m : I → ℕ) (i : I) :
    (node S i).st.X (reg S A m i) :=
  scalePt (√(N i))⁻¹ (powPt x (m i))

variable [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

/-- Roots have normal limits: m-fold replication where k * m
is the replication count used on the scene. -/
lemma whiten (x : S.st.X (S.r A)) (hx : Center x) (k : ℕ) (hk : 0 < k) {m : I → ℕ}
    (hm : ∀ᶠ i in U, m i * k = N i) (ht : Tendsto m U atTop) :
    ∃ b : (world S).st.X (reg S A m),
      Lim (points S x m) b.val ∧ Center b ∧ Normal b := by
  have c : 0 < (√k)⁻¹ := by positivity
  have e : ∀ᶠ i in U, (√(N i))⁻¹ = (√k)⁻¹ * (√(m i))⁻¹ :=
    hm.mono fun i hi => by
      rw [← hi, Nat.cast_mul, Real.sqrt_mul (by positivity), mul_inv_rev]
  have hs : Tendsto (fun i => size (points S x m i)) U (𝓝 ((√k)⁻¹ * size x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [e, ht.eventually (eventually_gt_atTop 0)] with i hi h
    change _ = Rescale.factor (√(N i))⁻¹ * size (powPt x (m i))
    rw [hi, Rescale.factor_eq (by positivity), hx.size_pow, mul_assoc,
      inv_mul_cancel_left₀ (by positivity)]
  obtain ⟨b, lb, nb⟩ := Ultra.exists_normal (R := fun i => (node S i).st)
    (A := reg S A m) hs (fun t =>
      ((hx.call_clt c t).comp ht).congr' (e.mono fun i hi =>
        congrArg (fun d => call 0 (scalePt d (powPt x (m i))) t) hi.symm))
  exact ⟨b, lb, lb.center (.of_forall fun i => (center_scalePt ..).mpr (hx.pow (m i))), nb⟩

lemma target (x : S.st.X (S.r A)) (hx : Center x) :
    ∃ b : (world S).st.X ((world S).r A),
      Lim (Ultra.aGen (U := U) ⊤ (fun i _ => jump S i) x) b.val ∧ Normal b := by
  rw [Ultra.aGen_top]
  obtain ⟨b, l, -, h⟩ := whiten S x hx 1 (by decide) (.of_forall fun _ => mul_one _) tends
  exact ⟨b, l, h⟩

lemma exists_white : ∃ b : Arrow S (world S), b.White := by
  obtain ⟨b, hb⟩ := Ultra.exists_arrow (U := U) ⊤ (fun i _ => jump S i) (by
    intro A x hx
    obtain ⟨_, l, -⟩ := target S x hx
    exact ⟨_, l⟩)
  refine ⟨b, fun n => hb.sync (.of_forall fun _ _ => S.lift_sync _ n),
    Ultra.robust U (fun i => (node S i).st), ?_, ?_⟩
  · intro A x hx
    obtain ⟨y, ly, ny⟩ := target S x hx
    have e : b.gen.pt x = y := Region.ext ((hb.gen hx).unique ly)
    exact e.symm ▸ ny
  intro A k hk
  let m := fun i => N i / k
  have hm : ∀ᶠ i in U, m i * k = N i :=
    (dvd k hk).mono fun _ => Nat.div_mul_cancel
  let p : G.Patch U := ⟨_, hm⟩
  choose f hf using fun (i : I) (hi : p i) =>
    mul_powReg (S.st.X.scaled (√(N i))⁻¹) (S.r A) (n := m i) (k := k) (m := N i) hi
  obtain ⟨g, hg⟩ := Ultra.pow_assembly ((world S).r A) (reg S A m) k p f
  refine ⟨reg S A m, g, fun x hx => ?_⟩
  obtain ⟨y, ly, cy, ny⟩ := whiten S x hx k hk hm (tends_div k hk)
  have l := hb.gen hx
  rw [Ultra.aGen_top] at l
  refine ⟨y, cy, ny, hg l ly ?_⟩
  intro i hi
  change f i hi ▷ᵍ powPt (scalePt (√(N i))⁻¹ (powPt x (m i))) k =
    scalePt (√(N i))⁻¹ (powPt x (N i))
  rw [scalePt_pow, scalePt_pow, hf]

end White

variable [RescaleAPI.{1}] [ResetAPI]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

theorem exists_white (S : Scene ν F) : ∃ T, ∃ a : Arrow S T, a.White :=
  ⟨_, White.exists_white S⟩

end OAI.NumberTheory.HeckeWeil.G.Scene
