module
public import OAI.NumberTheory.Beal.Width.Gradient
public import OAI.NumberTheory.Beal.Segre.Laws
public import OAI.NumberTheory.Beal.WindowPrice.Read
public import OAI.NumberTheory.Beal.Profile.Rules
import OAI.NumberTheory.Beal.Width.Core
import OAI.NumberTheory.Beal.Width.Pure

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice Filter

namespace Run

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)

variable {v : FinPlace K} (L : ScaledModel v 0) {W : World L.series}
variable {x : W.Val (fun _ => r.large.Assign)}

abbrev Request := Read L.series (fun _ => r.large.env)

/-- Path of readings with affine heights on both digit taps and masked
prefix taps. The core is always read. -/
def path (s : ℝ) : r.Request L :=
  r.core.read L ⊔
    ((Finset.univ.sup fun a => Finset.univ.sup fun i =>
      Finset.univ.sup fun j : Bool × Fin (P.N i) =>
        Read.tap (up (P.inp s i j.2)) fun _ x => r.digits a i x j) ⊔
    (Finset.univ.sup fun a => Finset.univ.sup fun i =>
      Finset.univ.sup fun k => (r.mask s i k).read (fun _ => r.pfx a i k)))

theorem pfx_typed (a i k) : ∀ᶠ _ : L.ι in L.U, r.large.env.Typed P.angle.all (r.pfx a i k) :=
  .of_forall fun _ => r.large.typed _

theorem interp_path :
    Read.Interp (1/2) (r.path L 0) (r.path L (2 * r.H)) (r.path L r.H) := by
  refine (Read.interp_refl ..).sup (.sup ?_ ?_)
  · exact Read.interp_finset_sup fun _ _ => Read.interp_finset_sup fun _ _ =>
      Read.interp_finset_sup fun _ _ => Read.interp_tap _
        (up_mid (by unfold Setup.inp widen ig; ring))
  · exact Read.interp_finset_sup fun _ _ => Read.interp_finset_sup fun _ _ =>
      Read.interp_finset_sup fun _ _ => Read.interp_read_mask (r.pfx_typed L ..)
        P.angle.mid_le (up_mid (by unfold og; ring))

theorem sees_path {s : ℝ} (hx : W.Assigns (fun _ => r.large.env) x) :
    W.Sees (r.path L s) x ↔ W.Sees (r.core.read L) x ∧
      r.Given W x (P.inp s) ∧ r.Prefixes W x s := by
  simp only [path, World.sees_sup, World.sees_finset_sup, Finset.mem_univ, forall_true_left,
    World.sees_tap, World.sees_read (r.pfx_typed L ..), hx, true_and]
  rfl

/-! ### Separating the letters -/

def separate : r.large.Assign ≃
    r.old.Assign × (A → ∀ i, Bool × Fin (P.N i) → P.L.k i) where
  toFun x := (r.ori x, fun a i => r.digits a i x)
  invFun x a b := (x.1 a b, fun i j => x.2 a i (b, j))
  left_inv _ := rfl
  right_inv _ := rfl

abbrev sepEnv := r.old.env.prod (Env.pi fun _ : A =>
  Env.pi fun i => Segre.env P.angle (P.N i) (P.L.k i))

theorem iso : r.large.env.IsIso r.sepEnv r.separate := by
  intro I x y
  refine ⟨fun h => ⟨fun a b hr => congrArg Prod.fst (h a b hr),
    fun a i j hr => congrArg (fun z => z.2 i j.2) (h a j.1 hr)⟩, ?_⟩
  exact fun h a b hr => Prod.ext (h.1 a b hr)
    (funext fun i => funext fun j => h.2 a i (b, j) hr)

theorem assigns_digits (hx : W.Assigns (fun _ => r.large.env) x) (a i) :
    W.Assigns (fun _ => Segre.env P.angle (P.N i) (P.L.k i))
      (fun z w => r.digits a i (x z w)) :=
  hx.map (.of_forall fun _ _ _ _ h => (r.iso.local h).2 a i)

/-- Read base together with independent digit tests on all fresh variables. -/
def independent (T : ∀ i, Pure.Reading L.series P.angle (P.N i) (P.L.k i)) :
    r.Request L :=
  ((r.base.read L).prod (Read.pi fun _ : A => Read.pi T)).comap (fun _ => r.separate)

theorem cost_independent (T) :
    (r.independent L T).cost =
      (r.base.read L).cost + ∑ _a : A, ∑ i, (T i).cost := by
  rw [independent, Read.cost_comap (.of_forall fun _ => r.iso),
    Read.prod_cost, Read.pi_cost]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => Read.pi_cost T)

theorem sees_independent (hx : W.Assigns (fun _ => r.large.env) x) (T) :
    W.Sees (r.independent L T) x ↔
      W.Sees (r.base.read L) (fun z w => r.ori (x z w)) ∧
      ∀ a i, W.Sees (T i) (fun z w => r.digits a i (x z w)) := by
  rw [independent, World.sees_comap (.of_forall fun _ => r.iso.local),
    and_iff_right hx, World.sees_prod, World.sees_pi]
  simp only [World.sees_pi]
  rfl

/-! ### Left, middle, right -/

theorem left : r.path L 0 ≤ (r.core + r.reserve).read L := by
  rw [Test.read_add]
  refine Read.le_iff.mpr fun W x hx => ?_
  have h := World.sees_sup.mp hx
  refine (r.sees_path L hx.assigns).mpr ⟨h.1, fun a i j => ?_, prefixes_zero h.2⟩
  rw [Setup.inp, ig_zero, widen_zero, up_zero]
  exact hx.assigns.zero.map (fun _ x => r.digits a i x j)

variable [L.WindowLaws]

theorem middle :
    r.independent L (fun _ => Pure.plus L.series _ _ _ r.H) ≤ r.path L r.H := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have hxa := hx.assigns
  obtain ⟨hc, hd, hp⟩ := (r.sees_path L hxa).mp hx
  have h : r.Loaded W x r.H := ⟨hxa, le_rfl, hd⟩
  refine (r.sees_independent L hxa _).mpr ⟨h.core_iff.mp hc,
    fun a i => (Pure.sees_pair (r.assigns_digits L hxa a i)).mpr
      ⟨fun j => ?_, fun k => (h.prefix_iff a i k).mp (hp a i k)⟩⟩
  exact (hd a i j).cool fun _ => by
    rw [temp_up, temp_up]
    exact le_widen _ (ig_nonneg r.nonneg ..)

theorem right :
    r.path L (2 * r.H) ≤
      r.independent L (fun i => Pure.digits L.series _ _ _ (P.bump r.H i)) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have hxa := hx.assigns
  obtain ⟨hb, ht⟩ := (r.sees_independent L hxa _).mp hx
  obtain ⟨h, hp⟩ := of_bump hxa
    (fun a i => (Pure.sees_digits (r.assigns_digits L hxa a i)).mp (ht a i))
  exact (r.sees_path L hxa).mpr ⟨h.core_iff.mpr hb, h.given, hp⟩

omit [L.WindowLaws] in
private theorem twice {x y z : Asymptotic L.U}
    (h : y ≤ (1 - (1:ℝ)/2) • x + ((1:ℝ)/2) • z) :
    y + y - z ≤ x := by
  rw [sub_le_iff_le_add]
  refine (add_le_add h h).trans_eq ?_
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  norm_num

/-- Price bound for the width step in one laboratory. -/
public theorem step (sat : Segre.Saturated L.series) :
    (r.base.read L).cost + Asymptotic.const L.U (Fintype.card A * P.totalGain r.H) ≤
      ((r.core + r.reserve).read L).cost := by
  have h := twice L (((r.interp_path L).mono (r.left L) (r.right L) (r.middle L)).cost
    ⟨by norm_num, by norm_num⟩)
  rw [cost_independent, cost_independent, add_add_add_comm, add_sub_add_comm,
    add_sub_cancel_right] at h
  refine le_trans (add_le_add le_rfl ?_) h
  rw [show Fintype.card A * P.totalGain r.H = ∑ _a : A, ∑ i,
    gain P.angle (P.N i) r.H (Real.log (Nat.card (P.L.k i))) by simp [Setup.totalGain]]
  simp only [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ => ?_
  rw [gain, two_mul, map_sub, map_add]
  have hp := Pure.val_le L.series P.angle (P.N i) (P.L.k i) sat r.nonneg
  exact sub_le_sub (add_le_add hp hp) (Pure.cost_digits _ _ _ _
    (h := P.bump r.H i) (fun j => cap_nonneg _ r.nonneg _ j)).le

end Run

end OAI.NumberTheory.Beal.Width
