module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spoke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.WindowOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Spokes from windows

Basic operations on Spokes and their profiles and masses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke

open P2 P3.Stars MeasureTheory
open scoped NNReal

open Classical in
/-- A monochrome spoke (at level F). -/
def single (F : Level) (γ : F.G) (w : Window) : Spoke :=
  fun g => if F.res g = γ then w else 0

/-- Reverse the edge. -/
def transpose (w : Spoke) : Spoke :=
  fun g => (w g⁻¹).transpose

/-- Delay by x (in leaf units). -/
def shift (w : Spoke) (x : ℝ) : Spoke :=
  fun g => (w g).shift x

variable {F : Level} {γ : F.G} {w : Window} {p q : Spoke}

lemma single_eq {g : GQ} (h : F.res g = γ) : single F γ w g = w := by
  simp [single,h]

lemma single_ne {g : GQ} (h : F.res g ≠ γ) : single F γ w g = 0 := by
  simp [single,h]

@[simp] lemma transpose_apply (p : Spoke) (g : GQ) :
    transpose p g = (p g⁻¹).transpose := rfl

@[simp] lemma shift_apply (p : Spoke) (x : ℝ) (g : GQ) :
    shift p x g = (p g).shift x := rfl

lemma single_support {g t} (h : 0 < single F γ w g t) : F.res g = γ ∧ 0 < w t := by
  by_cases e : F.res g = γ
  · simpa only [e, true_and] using (show 0 < w t by simpa [single,e] using h)
  · simp [single,e] at h

lemma single_pos_iff {g t} : 0 < single F γ w g t ↔ F.res g = γ ∧ 0 < w t :=
  ⟨single_support, fun ⟨e,h⟩ => by simpa [single_eq e]⟩

@[simp] lemma transpose_transpose : p.transpose.transpose = p := by funext g; simp

@[simp] lemma transpose_add : (p + q).transpose = p.transpose + q.transpose := by funext g; simp

@[gcongr] lemma transpose_mono (h : p ≤ q) : p.transpose ≤ q.transpose :=
  fun _ => Window.transpose_mono (h _)

@[simp] lemma transpose_single :
    (single F γ w).transpose = single F γ⁻¹ w.transpose := by
  classical
  funext g
  simp only [transpose_apply, single, map_inv, inv_eq_iff_eq_inv]
  split
  · rfl
  · simp

@[simp] lemma shift_single (x : ℝ) :
    (single F γ w).shift x = single F γ (w.shift x) := by
  funext g
  simp only [shift_apply, single]
  split
  · rfl
  · simp

@[gcongr] lemma single_mono {w' : Window} (h : w ≤ w') :
    single F γ w ≤ single F γ w' := by
  intro g
  simp only [single]
  split
  · exact h
  · exact le_rfl

@[simp] lemma atLevel_single : (single F γ w).AtLevel F := by
  intro g g' h
  classical
  exact congrArg (fun x : F.G => if x = γ then w else 0) h

@[simp] lemma valid_single : (single F γ w).Valid := atLevel_single.valid

lemma AtLevel.add (hp : p.AtLevel F) (hq : q.AtLevel F) : (p+q).AtLevel F :=
  hp.zip hq (· + ·)

lemma Valid.add (hp : p.Valid) (hq : q.Valid) : (p+q).Valid := hp.zip hq (· + ·)

lemma AtLevel.smul (hp : p.AtLevel F) (a : ℝ≥0) : (a • p).AtLevel F :=
  hp.zip hp fun x _ => a • x

lemma Valid.smul (hp : p.Valid) (a : ℝ≥0) : (a • p).Valid :=
  hp.zip hp fun x _ => a • x

lemma AtLevel.transpose (hp : p.AtLevel F) : p.transpose.AtLevel F := by
  intro g g' h
  have e : p g⁻¹ = p g'⁻¹ := hp (by rw [map_inv,map_inv,h])
  simp [e]

lemma Valid.transpose (hp : p.Valid) : p.transpose.Valid :=
  hp.imp fun _ h => h.transpose

lemma AtLevel.shift (hp : p.AtLevel F) (x : ℝ) : (p.shift x).AtLevel F :=
  hp.zip hp fun w _ => w.shift x

lemma Valid.shift (hp : p.Valid) (x : ℝ) : (p.shift x).Valid :=
  hp.zip hp fun w _ => w.shift x

lemma profile_add (hp : p.Valid) (hq : q.Valid) :
    (p+q).profile = p.profile + q.profile := by
  ext z
  simp [(hp.add hq).apply,hp.apply,hq.apply]

lemma profile_smul (hp : p.Valid) (a : ℝ≥0) :
    (a • p).profile = (a:ℝ) • p.profile := by
  ext z
  simp [(hp.smul a).apply,hp.apply]

lemma profile_transpose (hp : p.Valid) :
    p.transpose.profile = p.profile.transpose := by
  ext z
  simp [hp.transpose.apply,hp.apply,Real.exp_neg,TimeType.R]

lemma profile_shift (hp : p.Valid) (x : ℝ) :
    (p.shift x).profile = p.profile.right ⟨x,1⟩ := by
  ext z
  simp [(hp.shift x).apply,hp.apply,sub_eq_add_neg]

lemma mass_add (hp : p.Valid) (hq : q.Valid) :
    (p+q).mass = p.mass + q.mass := by simp [mass,profile_add hp hq]

lemma mass_smul (hp : p.Valid) (a : ℝ≥0) :
    (a • p).mass = (a:ℝ) * p.mass := by simp [mass,profile_smul hp]

lemma mass_transpose (hp : p.Valid) :
    p.transpose.mass = p.profile.nu := by simp [mass,profile_transpose hp]

lemma mass_shift (hp : p.Valid) (x : ℝ) :
    (p.shift x).mass = p.mass := by simp [mass,profile_shift hp]

lemma mass_mono (hp : p.Valid) (hq : q.Valid) (h : p ≤ q) : p.mass ≤ q.mass :=
  Profile.mu_mono <| (hp.profile_le hq).mpr h

lemma AtLevel.profile_down (hp : p.AtLevel F) (z : F.Time) :
    p.profile.down F z = p.down F z.g z.t := by
  change p.profile (F.liftTime z) = _
  rw [hp.valid.apply]
  rfl

lemma AtLevel.mass_formula (hp : p.AtLevel F) :
    p.mass = (∑ γ : F.G, (p.down F γ).mass) / Nat.card F.G := by
  rw [Spoke.mass,hp.profile.mu_eq,
    TimeType.integral_eq_sum (p.profile.integrable_down F)]
  simp only [hp.profile_down,Window.mass,smul_eq_mul,Nat.card_eq_fintype_card]
  ring

open Classical in
lemma down_single (γ' : F.G) :
    (single F γ w).down F γ' = if γ' = γ then w else 0 := by
  obtain ⟨g,rfl⟩ := F.surjective_res γ'
  rw [atLevel_single.down_res]
  rfl

@[simp] lemma mass_single :
    (single F γ w).mass = w.mass / Nat.card F.G := by
  classical
  rw [atLevel_single.mass_formula]
  simp [down_single,apply_ite Window.mass]

@[simp] lemma mass_uniform : mass (fun _ => w) = w.mass := by
  let F : Level := Classical.ofNonempty
  rw [(AtLevel.const F w).mass_formula]
  simp [down,Nat.card_eq_fintype_card,
    mul_div_cancel_left₀ _ (by positivity : (Fintype.card F.G : ℝ) ≠ 0)]

lemma single_add (w v : Window) :
    single F γ (w + v) = single F γ w + single F γ v := by
  funext g
  simp only [Pi.add_apply,single]
  split <;> simp

lemma single_smul (w : Window) (a : ℝ≥0) :
    single F γ (a • w) = a • single F γ w := by
  funext g
  simp only [Pi.smul_apply,single]
  split <;> simp

lemma Valid.bar_le_mass (hp : p.Valid) (r : Bar)
    (h : ∀ g t, t ∈ r.times → r.height ≤ p g t) : r.area ≤ p.mass := by
  obtain ⟨F,hF⟩ := hp
  rw [hF.mass_formula, le_div_iff₀ (by rw [Nat.card_eq_fintype_card]; positivity)]
  calc
    _ = ∑ _γ : F.G, r.area := by simp [Nat.card_eq_fintype_card,mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun _ _ => Window.area_le_mass _ r.lt.le (h _)

lemma Valid.mass_large (hp : p.Valid) {ℓ bw : ℝ} (h : Super ℓ bw p) : bw < p.mass := by
  obtain ⟨_,r,hr,h⟩ := h
  exact hr.2.trans_le (hp.bar_le_mass _ h)

lemma Valid.mass_positive (hp : p.Valid) (h : p ≠ 0) : 0 < p.mass := by
  obtain ⟨F,hF⟩ := hp
  rw [hF.mass_formula]
  obtain ⟨g,hg⟩ : ∃ g, p g ≠ 0 := not_forall.mp (fun e => h (funext e))
  refine div_pos (Finset.sum_pos' (fun _ _ => Window.mass_nonneg _) ?_) (by rw [Nat.card_eq_fintype_card]; positivity)
  exact ⟨F.res g, Finset.mem_univ _, Window.mass_pos (by rw [hF.down_res]; exact hg)⟩

lemma transpose_pos {g t} :
    0 < p.transpose g t ↔ 0 < p g⁻¹ (-t) := by
  simp only [transpose_apply, Window.transpose_apply, mul_pos_iff_of_pos_left (Real.exp_pos _)]

lemma short_transpose {ℓ} (h : ShortWind ℓ p) : ShortWind ℓ p.transpose := by
  obtain ⟨a,b,h,k⟩ := h
  refine ⟨-b,-a,by linarith,fun _ _ hp => ?_⟩
  obtain ⟨l,r⟩ := k _ _ (transpose_pos.mp hp)
  exact ⟨by linarith, by linarith⟩

lemma short_single {ℓ a b} (hab : b - a < ℓ)
    (h : ∀ t, 0 < w t → t ∈ Set.Icc a b) : ShortWind ℓ (single F γ w) :=
  ⟨_,_,hab,fun _ _ hp => h _ (single_support hp).2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke
