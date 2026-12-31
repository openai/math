module

public import OAI.NumberTheory.Langlands.EN.Errors
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Further pullback rules

We recall that pullback means direct image for the dual registers.
We also supply `Em.inverse` to use ordinary additive maps with no
null-label-data parameter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open ALab Lab

variable {K : LabelKit} {G : Geo K} {N : Nulls K}
variable {A B C : ALab K} {J : Lab K}

/-- Null labels in one geometry. -/
def Geo.nulls (G : Geo K) : Nulls K where
  null A := rate G A.lab = 0
  unit := rate_unit G
  prod h k := (rate_prod ..).trans (by rw [h, k, add_zero])

theorem Geo.ratesOK (G : Geo K) : RatesOK G G.nulls :=
  fun _ h => h

namespace Em

variable [EmErrorTheorem] [Control G] [Split G]

section Approx

variable (hr : RatesOK G N)
variable (f : Approx N A B) (g : Approx N B C) (a : ℝ)

theorem pull_mono : Monotone (pull hr f a) :=
  fun _ z h =>
    (pull_le ..).mpr ⟨le_pull .., (z.pull_emit hr f a).trans_id h⟩

theorem pull_sup (y z : Em G B) :
    (y ⊔ z).pull hr f a = y.pull hr f a ⊔ z.pull hr f a := by
  apply eq_of_forall_ge_iff
  intro x
  rw [sup_le_iff, pull_le, pull_le, pull_le, emit_sup]
  tauto

theorem pull_id (x : Em G A) : x.pull hr (.id ..) a = c G A a ⊔ x := by
  apply eq_of_forall_ge_iff
  intro y
  rw [sup_le_iff, pull_le]
  rfl

theorem pull_c : (c G B a).pull hr f a = c G A a :=
  le_antisymm ((pull_le ..).mpr ⟨le_rfl, emit_anchor G B f.toMap le_rfl⟩) (le_pull ..)

theorem pull_le_c {a b : ℝ} (h : a ≤ b) {y : Em G B} (hy : y ≤ c G B b) :
    y.pull hr f a ≤ c G A b :=
  (pull_le ..).mpr
    ⟨c_le_c G A h, (emit_anchor G B f.toMap (le_refl b)).trans_id hy⟩

theorem pull_pull (z : Em G C) :
    (z.pull hr g a).pull hr f a = z.pull hr (g.comp f) a := by
  apply eq_of_forall_ge_iff
  intro x
  rw [pull_le, pull_le, emit_pull_iff]
  exact ⟨fun ⟨h, _, k⟩ => ⟨h, k⟩,
    fun ⟨h, k⟩ => ⟨h, Low.all (B := A) h B f.toMap, k⟩⟩

theorem pull_higher {a b : ℝ} (h : a ≤ b) (y : Em G B) :
    y.pull hr f b = y.pull hr f a ⊔ c G A b := by
  apply eq_of_forall_ge_iff
  intro x
  rw [sup_le_iff, pull_le, pull_le]
  exact ⟨fun ⟨hx, k⟩ => ⟨⟨(c_le_c G A h).trans hx, k⟩, hx⟩,
    fun ⟨⟨_, k⟩, hx⟩ => ⟨hx, k⟩⟩

theorem pull_of_gate (e : ApproxGate N A B) (y : Em G B) :
    y.pull hr e.fwd a = c G A a ⊔ y.act hr e.symm := by
  apply eq_of_forall_ge_iff
  intro x
  rw [sup_le_iff, pull_le, le_def (x := y.act ..), Emits, emit_act_iff]
  rfl

theorem pull_congr (k : Approx N A B)
    (h : Small N A.lab B.lab (fun u => f u - k u)) (y : Em G B) :
    y.pull hr f a = y.pull hr k a := by
  apply eq_of_forall_ge_iff
  intro x
  rw [pull_le, pull_le]
  exact and_congr_right' ((EmErrorTheorem.errors hr).congr _ _ x.capped y.capped h)

theorem act_shift (e : ApproxGate N A B) (x : Em G A) (s : ℝ) :
    (shift x s).act hr e = shift (x.act hr e) s :=
  ext (push_warm ..)

theorem pull_shift (y : Em G B) (s : ℝ) :
    (shift y s).pull hr f (a+s) = shift (y.pull hr f a) s := by
  rw [pull, pull, ← translate_c, shift_eq, pair_translate, ← shift_eq,
    act_shift, shift_eq, ker_translate]
  rfl

theorem dist_act (e : ApproxGate N A B) (x y : Em G A) :
    dist (x.act hr e) (y.act hr e) = dist x y :=
  dist_push ..

theorem dist_pull_le (y z : Em G B) : dist (y.pull hr f a) (z.pull hr f a) ≤ dist y z := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [pull, pull]
  refine (le_add_of_nonneg_left (sq_nonneg _)).trans ((dist_quot_ker ..).trans ?_)
  rw [dist_act, dist_pair_sq, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add]

end Approx

/-- Ordinary pullback. -/
def inverse (f : A.Hom B) (a : ℝ) (y : Em G B) : Em G A :=
  y.pull G.ratesOK (.exact _ f) a

variable (f : A.Hom B) (a : ℝ)

theorem emit_inverse_iff (y : Em G B) (g : Map J A.lab) (z : State G J) :
    Emit A g z (y.inverse f a).state ↔
      Low A g z a ∧ Emit B (f.toMap.comp g) z y.state :=
  emit_pull_iff G.ratesOK (.exact _ f) a y g z

theorem inverse_le {x : Em G A} {y : Em G B} :
    y.inverse f a ≤ x ↔ c G A a ≤ x ∧ Emit B f.toMap x.state y.state :=
  pull_le G.ratesOK (.exact _ f) a

theorem inverse_eq (hr : RatesOK G N) (y : Em G B) :
    y.inverse f a = y.pull hr (.exact _ f) a := rfl

theorem inverse_inverse (g : B.Hom C) (z : Em G C) :
    (z.inverse g a).inverse f a = z.inverse (g.comp f) a :=
  pull_pull G.ratesOK (.exact _ f) (.exact _ g) a z

theorem inverse_mono : Monotone (inverse (G := G) f a) :=
  pull_mono ..

theorem inverse_sup (y z : Em G B) :
    (y ⊔ z).inverse f a = y.inverse f a ⊔ z.inverse f a :=
  pull_sup ..

theorem inverse_id (x : Em G A) : x.inverse (.id A) a = c G A a ⊔ x :=
  pull_id G.ratesOK ..

theorem le_inverse (y : Em G B) : c G A a ≤ y.inverse f a :=
  le_pull ..

theorem inverse_emit (y : Em G B) : Emit B f.toMap (y.inverse f a).state y.state :=
  pull_emit G.ratesOK (.exact _ f) ..

theorem inverse_c : (c G B a).inverse f a = c G A a :=
  pull_c ..

theorem inverse_le_c {a b : ℝ} (h : a ≤ b) {y : Em G B} (hy : y ≤ c G B b) :
    y.inverse f a ≤ c G A b :=
  pull_le_c _ _ h hy

theorem inverse_i (p : Flag A B C) (y : Em G B) :
    y.inverse p.i a = c G A a ⊔ y.ker p := by
  apply eq_of_forall_ge_iff
  intro x
  rw [inverse_le, sup_le_iff, ker_le]

theorem dist_inverse_le (y z : Em G B) : dist (y.inverse f a) (z.inverse f a) ≤ dist y z :=
  dist_pull_le ..


/-! ### Further gate action rules -/

section Act

variable (hr : RatesOK G N) (e : ApproxGate N A B)

theorem act_inf (x y : Em G A) :
    (x ⊓ y).act hr e = x.act hr e ⊓ y.act hr e :=
  (action hr e).map_inf x y

theorem act_sup (x y : Em G A) :
    (x ⊔ y).act hr e = x.act hr e ⊔ y.act hr e :=
  (action hr e).map_sup x y

@[simp] theorem act_zero : (0 : Em G A).act hr e = 0 :=
  ext (push_zero ..)

theorem dist_act_zero (x : Em G A) :
    dist (x.act hr e) 0 = dist x 0 := by
  rw [← dist_act hr e x 0, act_zero]

theorem act_pair {D : ALab K} (g : ApproxGate N C D) (x : Em G A) (y : Em G C) :
    (x.pair y).act hr (e.prod g) = (x.act hr e).pair (y.act hr g) :=
  ext (push_prod ..)

@[simp] theorem act_refl (x : Em G A) : x.act hr (.refl ..) = x :=
  ext (push_refl ..)

theorem act_trans (g : ApproxGate N B C) (x : Em G A) :
    x.act hr (e.trans g) = (x.act hr e).act hr g :=
  ext (push_trans ..)

@[simp] theorem act_le_act {x y : Em G A} : x.act hr e ≤ y.act hr e ↔ x ≤ y :=
  (action hr e).le_iff_le

theorem act_le {x : Em G A} {y : Em G B} :
    x.act hr e ≤ y ↔ x ≤ y.act hr e.symm := by
  rw [← act_le_act hr e.symm, act_inv_act]

theorem le_act {x : Em G A} {y : Em G B} :
    y ≤ x.act hr e ↔ y.act hr e.symm ≤ x := by
  rw [← act_le_act hr e.symm, act_inv_act]

theorem gap_act (x y : Em G A) :
    gap (x.act hr e) (y.act hr e) = gap x y := by
  rw [gap, ← act_inf, rk_act, rk_act, gap]

theorem act_interp (x y : Em G A) (t : ℝ) :
    (interp x y t).act hr e = interp (x.act hr e) (y.act hr e) t := by
  ext : 1
  rw [state_act, state_interp, state_interp]
  exact push_interp ..

theorem act_dilate [IsCone G] (x : Em G A) (t : ℝ) :
    (dilate t x).act hr e = dilate t (x.act hr e) := by
  ext : 1
  rw [state_act, state_dilate, state_dilate]
  exact push_dilate ..

end Act

end Em
end OAI.NumberTheory.Langlands.EN
