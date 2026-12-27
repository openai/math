module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Reads

/-!
# Lifting the model system from the seed to any twist

We use the palette reductions at each norm radius and the strict lifting
lemma to establish an isometric isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB

open Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]


variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]
variable {c : Coord V} {w : R} [NormOneClass R]
variable {hc : c.Integral} (s : Seed hc) (hw : ‖w‖ < 1)
local notation "E" => c.et w hw
local notation "A" => CRep.liveTrio (c.et w hw)
local notation "M" => res hc

/-- Evaluations on 1-cochains. -/
def Seed.e : (A).X1 →ₗ[R] (s.S → R) where
  toFun x i := x (s.pt i).1 (s.pt i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NormOneClass R] in
lemma Seed.e_le (x) : ‖s.e hw x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => coeC _ _ _

def Seed.loom := system (eRes hc s.pt) (columns s.y)

/-- Chosen lifted 2-cocycles for the model. The bound `near` requires each cocycle to lie
within distance `θ < 1` of the digit lift of its residual representative. -/
structure Model where
  θ : ℝ
  lo : (p.1 : ℝ)⁻¹ ≤ θ
  w_le : ‖w‖ ≤ θ
  lt : θ < 1
  y : s.J → (A).X2
  near (j) : ‖(y j).val - digit R (s.y j).val‖ ≤ θ

lemma model_exists : Nonempty (Model s hw) := by
  obtain ⟨θ,hlo,hwθ,hθ⟩ := some_tint p hw
  choose y hy using fun j => lift_two hw s (s.y j) hlo hwθ hθ
  exact ⟨⟨θ,hlo,hwθ,hθ,y,hy⟩⟩

namespace Model
variable {s hw} (b : Model s hw)


omit [NormOneClass R] in
lemma nonneg : 0 ≤ b.θ := (norm_nonneg _).trans b.w_le

lemma y_le (j) : ‖b.y j‖ ≤ 1 := by
  change ‖(b.y j).val‖ ≤ 1
  simpa using add_le ((b.near j).trans b.lt.le) (digit_le R (s.y j).val)

def Y := columns (R := R) b.y

lemma ysmul_le (t : s.J → R) (j) : ‖t j • b.y j‖ ≤ ‖t‖ := by
  change ‖(t j • (b.y j).val)‖ ≤ _
  refine boundC (norm_nonneg _) (fun x i => ?_)
  change ‖t j * (b.y j).val x i‖ ≤ _
  have h : ‖(b.y j).val x i‖ ≤ 1 := (coeC ..).trans (b.y_le _)
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans
    (norm_le_pi_norm t j))

lemma Y_le (t : s.J → R) : ‖b.Y t‖ ≤ ‖t‖ :=
  sum_le (norm_nonneg _) (fun j _ => b.ysmul_le t j)

def loom := system (s.e hw) b.Y

lemma loom_le (z) : ‖b.loom z‖ ≤ ‖z‖ :=
  max_le
    (sub_le ((et_d_le hc hw z.1).trans (le_max_left _ _))
      ((b.Y_le z.2).trans (le_max_right _ _)))
    ((s.e_le hw z.1).trans (le_max_left _ _))

section
variable {r : ℝ} (P : Palette p R b.θ r)

def readIn (z : (A).X1 × (s.J → R)) (i : P.I) : (M).liveTrio.X1 × (s.J → ZMod p) :=
  (P.seeC i z.1, P.seeV i z.2)

def readOut (y : (A).X2 × (s.S → R)) (hy : ‖y‖ ≤ r) (i : P.I) :
    (M).liveTrio.X2 × (s.S → ZMod p) :=
  (⟨P.seeC i y.1.val,
    P.see_cycle hc hw b.w_le i ((le_max_left ..).trans hy) y.1.2⟩,
    P.seeV i y.2)

lemma see_Y (i) {t : s.J → R} (ht : ‖t‖ ≤ r) :
    P.seeC i (b.Y t).val = (columns s.y (P.seeV i t)).val := by
  rw [Y, columns_apply, columns_apply, Submodule.coe_sum, Submodule.coe_sum]
  rw [P.sumC]
  · exact Finset.sum_congr rfl fun j _ => P.smulC i (b.near j) ((norm_le_pi_norm ..).trans ht)
  · exact fun j _ => (b.ysmul_le t j).trans ht

lemma read_loom {z} (hz : ‖z‖ ≤ r) (i) :
    b.readOut P (b.loom z) ((b.loom_le z).trans hz) i = s.loom (b.readIn P z i) := by
  have hx : ‖z.1‖ ≤ r := (le_max_left ..).trans hz
  have ht : ‖z.2‖ ≤ r := (le_max_right ..).trans hz
  refine Prod.ext (Subtype.ext ?_) rfl
  change P.seeC i ((E).d 1 z.1 - (b.Y z.2).val) = _
  rw [P.subC, P.see_d hc hw b.w_le i hx, b.see_Y P i ht]
  · rfl
  · exact (et_d_le hc hw _).trans hx
  · exact (b.Y_le _).trans ht

omit [NormOneClass R] in
lemma read_zero {y} (hy : ‖y‖ ≤ r) (i) (h : y = 0) : b.readOut P y hy i = 0 := by
  subst y
  exact Prod.ext (Subtype.ext (P.zeroC _)) (funext fun _ => P.see_zero _)

omit [NormOneClass R] in
lemma detect {z} (hz : ‖z‖ ≤ r) (h : ∀ i, b.readIn P z i = 0) : ‖z‖ ≤ b.θ * r :=
  max_le
    ((P.detectC ((le_max_left ..).trans hz)).mp fun i => congrArg Prod.fst (h i))
    ((P.detectV ((le_max_right ..).trans hz)).mp fun i => congrArg Prod.snd (h i))

omit [NormOneClass R] in
lemma nearOut {x y} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (h : ∀ i, b.readOut P x hx i = b.readOut P y hy i) : ‖x-y‖ ≤ b.θ * r :=
  max_le
    (P.nearC (f := x.1.val) (g := y.1.val) ((le_max_left ..).trans hx) ((le_max_left ..).trans hy)
      (fun i => congrArg Subtype.val (congrArg Prod.fst (h i))))
    (P.nearV (x := x.2) (y := y.2) ((le_max_right ..).trans hx) ((le_max_right ..).trans hy)
      (fun i => congrArg Prod.snd (h i)))

open Filter

omit [NormOneClass R] in
lemma ev_out {y} (hy : ‖y‖ ≤ r) : ∀ᶠ i in cofinite, b.readOut P y hy i = 0 := by
  filter_upwards [P.ev_seeC y.1.val, P.ev_seeV y.2] with i h h'
  exact Prod.ext (Subtype.ext h) h'

omit [NormOneClass R] in
lemma liftIn (v : P.I → (M).liveTrio.X1 × (s.J → ZMod p))
    (hv : ∀ᶠ i in cofinite, v i = 0) :
    ∃ z, ‖z‖ ≤ r ∧ ∀ i, b.readIn P z i = v i := by
  obtain ⟨x,hx,ex⟩ := P.liftC (fun i => (v i).1) (hv.mono fun _ h => congrArg Prod.fst h)
  obtain ⟨t,ht,et⟩ := P.liftV (fun i => (v i).2) (hv.mono fun _ h => congrArg Prod.snd h)
  exact ⟨(x,t), max_le hx ht, fun i => Prod.ext (ex i) (et i)⟩

include P in
lemma approx {y} (hy : ‖y‖ ≤ r) : ∃ z, ‖z‖ ≤ r ∧ ‖y - b.loom z‖ ≤ b.θ*r := by
  have hb : Function.Bijective s.loom := s.bij
  choose v hv using fun i => hb.surjective (b.readOut P y hy i)
  obtain ⟨z,hz,ez⟩ := b.liftIn P v ((b.ev_out P hy).mono fun i hi => hb.injective (by
    rw [map_zero, hv, hi]))
  exact ⟨z,hz,b.nearOut P hy ((b.loom_le _).trans hz) (fun i => by rw [b.read_loom P hz, ez, hv])⟩

end

lemma loom_injective : Function.Injective b.loom := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨P⟩ := Palette.exists_palette p R b.lo b.lt hp
  refine (mul_lt_of_lt_one_left hp b.lt).not_ge (b.detect P le_rfl (fun i => ?_))
  have hi : Function.Injective s.loom := s.bij.injective
  apply hi
  rw [map_zero, ← b.read_loom P le_rfl]
  exact b.read_zero _ _ _ hz

local instance prod_ultra {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [IsUltrametricDist X] [IsUltrametricDist Y] : IsUltrametricDist (X × Y) := by
  constructor
  intro x y z
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, max_max_max_comm]
  exact max_le_max (IsUltrametricDist.dist_triangle_max ..) (IsUltrametricDist.dist_triangle_max ..)

lemma loom_lift (y) : ∃ z, b.loom z = y ∧ ‖z‖ ≤ ‖y‖ :=
  strict_lift b.loom b.loom_le b.nonneg b.lt (fun _ h =>
    (Palette.exists_palette p R b.lo b.lt h).elim fun P => b.approx P le_rfl) y

lemma loom_norm (z) : ‖b.loom z‖ = ‖z‖ := by
  obtain ⟨x,hx,h⟩ := b.loom_lift (b.loom z)
  obtain rfl := b.loom_injective hx
  exact le_antisymm (b.loom_le _) h

def score : Score A s.S s.J where
  e := s.e hw
  Y := b.Y
  bij := ⟨b.loom_injective, fun y =>
    (b.loom_lift y).imp fun _ h => h.1⟩

lemma U_D_le (s₁) : ‖b.score.U s₁‖ ≤ ‖s₁‖ ∧ ‖b.score.D s₁‖ ≤ ‖s₁‖ := by
  have he : b.loom (b.score.U s₁, b.score.D s₁) = (0,s₁) :=
    b.score.equiv.apply_symm_apply (0,s₁)
  exact max_le_iff.mp (show ‖(b.score.U s₁, b.score.D s₁)‖ ≤ _ by
    rw [← b.loom_norm, he]; exact max_le (norm_zero.trans_le (norm_nonneg _)) le_rfl)

lemma U_norm (s₁) : ‖b.score.U s₁‖ = ‖s₁‖ :=
  le_antisymm (b.U_D_le _).1 (by
    calc
      ‖s₁‖ = ‖b.score.e (b.score.U s₁)‖ := by rw [b.score.e_U]
      _ ≤ _ := s.e_le hw _)

lemma decompose (z) : ∃ x t, (A).d1 x + b.Y t = z ∧ ‖x‖ ≤ ‖z‖ ∧ ‖t‖ ≤ ‖z‖ := by
  obtain ⟨⟨x,t⟩,e,h⟩ := b.loom_lift (z,0)
  have h' : ‖(x,t)‖ ≤ ‖z‖ := h.trans (max_le le_rfl (norm_zero.trans_le (norm_nonneg _)))
  refine ⟨x,-t, ?_, (le_max_left ..).trans h', (norm_neg _).trans_le ((le_max_right ..).trans h')⟩
  rw [map_neg, ← sub_eq_add_neg]
  exact congrArg Prod.fst e

end Model
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB
