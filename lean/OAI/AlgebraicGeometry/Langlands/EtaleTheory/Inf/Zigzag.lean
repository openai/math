module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Mix.TotMap
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Mix.Vertical
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Coefficient
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Omega

/-!
# Comparison zigzag, packaged on affine coefficients
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Zigzag

variable (R : Type) [CommRing R]

abbrev lhs (d) := coeff (0 : R) d
abbrev rhs (d) := DR.omega (DR.head d) R

@[instance_reducible]
def via : ℕ → AffCoeff R
  | 0 => lhs R 0
  | d+1 => {
      val := Mix.cx d
      r x f := Mix.map x _ f (fun _ ↦ rfl) le_rfl
      r_id x := Mix.map_id x _
      r_r x f g := Mix.map_comp x _ f (fun _ ↦ rfl) le_rfl _ g (fun _ ↦ rfl) le_rfl }

def left : (d : ℕ) → (lhs R d).Hom (via R d)
  | 0 => {
      app _ := Cx.id _
      natural _ _ _ _ := rfl }
  | d+1 => {
      app := Mix.left d
      natural _ _ _ _ := Mix.map_left .. }

def right : (d : ℕ) → (rhs R d).Hom (via R d)
  | 0 => {
      app _ := 0
      natural _ _ _ _ := map_zero _ }
  | d+1 => {
      app := Mix.dr d
      natural _ _ _ _ := Mix.map_dr .. }

def pair : (d : ℕ) → (via R d).Pair (via R d) (via R d)
  | 0 => prod 0 0
  | d+1 => {
      app := Mix.pair d
      natural _ _ := Mix.map_pair .. }

def reduce : {d e : ℕ} → e ≤ d → (via R d).Hom (via R e)
  | _, 0, _ => {
      app _ := 0
      natural _ _ _ _ := map_zero _ }
  | 0, _+1, h => (Nat.not_succ_le_zero _ h).elim
  | _+1, _+1, h => {
      app x := Mix.map x x (.id _) (fun _ ↦ rfl) (Nat.le_of_succ_le_succ h)
      natural x f i z := (Mix.map_comp x x (.id _) (fun _ ↦ rfl)
        (Nat.le_of_succ_le_succ h) _ f (fun _ ↦ rfl) le_rfl i z).trans
        (Mix.map_comp x _ f (fun _ ↦ rfl) le_rfl _ (.id _) (fun _ ↦ rfl)
          (Nat.le_of_succ_le_succ h) i z).symm }

variable {R} {A : Type} [CommRing A] (d : ℕ) (x : R →+* A)

lemma qi_left (hx : x.FormallySmooth) (rat : ∀ n : ℕ, 0 < n → IsUnit (n : A)) :
    ((left R d).app x).QI := by
  cases d
  · exact Cx.Hom.qi_of_bijective _ (fun _ ↦ Function.bijective_id)
  · exact Mix.qi_left _ _ (fun _ ↦ Mix.poincare _ _ _ hx rat)

lemma thin (i) : Subsingleton (((via R 0).val x).X i) :=
  (entry 0 0 x i).injective.subsingleton

lemma qi_right : ((right R d).app x).QI := by
  cases d
  · refine Cx.Hom.qi_of_bijective _ (fun i ↦ ⟨fun _ _ _ ↦ DR.val_ext
      (fun h ↦ (Nat.not_lt_zero i h).elim), fun _ ↦ ⟨0,(thin x i).elim ..⟩⟩)
  · exact Mix.qi_dr _ x

lemma pair_left : ((prod 0 d).app x).Comm ((pair R d).app x)
    ((left R d).app x) ((left R d).app x) ((left R d).app x) := by
  cases d
  · intros _ _ i _ _ _; exact (thin x i).elim ..
  · exact Mix.left_pair _ x

lemma pair_right : ((DR.pair R (DR.self (DR.head d))).app x).Comm ((pair R d).app x)
    ((right R d).app x) ((right R d).app x) ((right R d).app x) := by
  cases d
  · intros _ _ i _ _ _; exact (thin x i).elim ..
  · exact Mix.dr_pair _ x

lemma reduce_left {d e} (h : e ≤ d) (i z) :
    ((reduce R h).app x).f i (((left R d).app x).f i z) =
      ((left R e).app x).f i (((drop dvd_rfl h).app x).f i z) := by
  cases e
  · exact (thin x i).elim ..
  cases d
  · omega
  exact Mix.map_left x x (.id _) (fun _ ↦ rfl) (Nat.le_of_succ_le_succ h) i z

lemma reduce_right {d e} (h : e ≤ d) (i z) :
    ((reduce R h).app x).f i (((right R d).app x).f i z) =
      ((right R e).app x).f i (((DR.drop R (DR.head_le h)).app x).f i z) := by
  cases e
  · exact (thin x i).elim ..
  cases d
  · omega
  exact Mix.map_dr x x (.id _) (fun _ ↦ rfl) (Nat.le_of_succ_le_succ h)
    (.id x) (DR.head_le h) i z

lemma ground_left (z : R) (w : ((rhs R d).val x).X 0)
    (hw : 0 < d → DR.val w = Forms.C x (x z)) :
    ((left R d).app x).f 0 (ground 0 d x z) =
      ((right R d).app x).f 0 w := by
  cases d
  · exact (thin x _).elim ..
  · refine Mix.left_dr_zero _ _ _ _ _ (hw (Nat.succ_pos _)) ?_
    rw [entry_ground]
    exact Mix.f_c ..

lemma one_left (v : (box 0 1 x).X 0) (w : ((rhs R 1).val x).X 0)
    (a : A) (hv : Env.red 0 0 x (V 0) (entry _ _ _ _ v) = Red.mk 0 x a)
    (hw : DR.val w = Forms.C x a) :
    ((left R 1).app x).f 0 v = ((right R 1).app x).f 0 w := by
  refine Mix.left_dr_zero _ _ v w a hw ?_
  have inj : Function.Injective (Env.eval 0 (.id A) (Fin 1)) := by
    rw [injective_iff_map_eq_zero,← RingHom.ker_eq_bot_iff_eq_zero]
    simpa using Env.eval_nil 0 (.id A) (Fin 1)
  apply inj
  rw [Env.eval_c]
  refine (DFunLike.congr_fun (Mix.eval_f 0 x _) (entry _ _ _ _ v)).trans ?_
  rw [Env.eval,RingHom.comp_apply,hv]
  rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Zigzag

