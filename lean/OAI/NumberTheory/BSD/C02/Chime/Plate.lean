module

public import OAI.NumberTheory.BSD.C02.Chime.Settlement

/-!
# Configuration plates

Here we build explicit tensor witnesses to mixing, scaling and shift.
We avoid any canonical ordering of generators: a plate just means a particular
device implementing the settlement assets for all prices.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits (Band Sensor Scene)
open OAI.NumberTheory.RankCircuits.Bose OAI.NumberTheory.RankCircuits.Aero
open Filter NumberField

namespace OAI.NumberTheory.BSD.C02
open Bell Mill

variable {K L A B C α β : Type} [Field K] [Field L]

namespace Bell.Dev

lemma by_fields {X : Type} {l m : Layout Site X} (hl : l = m)
    {a b} (hw : ∀ x : X, a x = b x) {f : X → A} {ha hb ha' hb'} :
    (⟨⟨X,l,a,ha,f⟩,ha'⟩ : Dev A) = ⟨⟨X,m,b,hb,f⟩,hb'⟩ := by
  cases hl
  cases funext hw
  rfl

abbrev act (k : ℝ) (f : Site → Site) (x : Dev A) : Dev A :=
  ⟨⟨x.X, x.loc.map f, fun i => k*x.w i, (x.isScore.map _).const_mul _, x.val⟩,
   (x.move f).few⟩

lemma act_one (f) (x : Dev A) : x.act 1 f = x.move f :=
  by_fields rfl (fun _ => one_mul _)

lemma act_times [Monoid A] (k f) (x y : Dev A) :
    (x.times y).act k f = (x.act k f).times (y.act k f) :=
  by_fields (Layout.map_prod ..) (fun _ => mul_add ..)

end Bell.Dev

namespace Chime

local notation "Tab" => Config (Objects.cash K) scene K

variable (σ : K →+* L) (t : ℕ+)

def Plate (x : Tab α) (a : Dev (α → L)) :=
  ∀ R : Counter L, R.make a.toDevice = R.basket σ t x

namespace Plate

lemma settle (x : Tab α) : Plate σ t x (settle σ x t) :=
  fun R => R.make_settle ..

lemma zero : Plate σ t (0 : Tab α) (Dev.pure 1) := fun R => by rw [map_zero]; rfl

lemma record [Finite α] (p) (f : α → β) :
    Plate σ t (Config.record p f) (Dev.atom p (fun _ => 0) (tokenDev L p f).val) :=
  fun R => (R.make_record ..).trans (R.basket_record ..).symm

lemma mask (b : Band) (f : α → 𝓞 K) (c s) :
    Plate σ t (Config.mask b f c s) (Settle.sensor σ ⟨b,f,c,s⟩ t) :=
  fun R => (R.basket_sensor ..).symm

lemma matrix (v f c s) :
    Plate σ t (Config.matrix v f c s : Tab α) (Settle.invoice σ ⟨v,f,c,s⟩ t) :=
  fun R => (R.basket_invoice ..).symm

variable {σ t}

lemma add {x y : Tab α} {a b} (h : Plate σ t x a) (k : Plate σ t y b) :
    Plate σ t (x+y) (a.times b) := by
  intro R
  rw [map_add, ← h R, ← k R]
  exact mint_prod ..

variable [Finite α]

lemma cost {x : Tab α} {a} (h : Plate σ t x a) (R : Counter L) :
    cost (R.basket σ t x) = (a.maps fun f => ∑ᶠ i, f i).price R.P := by
  rw [← h R]
  exact cost_mint ..

end Plate

/-! ## Motion -/

private def shiftScale (k d : ℝ) (x : Site) := Scene.shift d (k • x)

private lemma act_sensor {k} (hk : 0 ≤ k) (d b) (f : α → 𝓞 K) (c s) :
    (Settle.sensor σ ⟨b,f,c,s⟩ t).act k (shiftScale k d) =
      Settle.sensor σ ⟨b,f,k*c+d,k*s⟩ t := by
  refine Dev.by_fields ?_ (fun i => ?_)
  · rw [Layout.map_prod,Layout.map_atom,Layout.map_atom]
    simp [Sensor.plus,Sensor.minus,shiftScale,Scene.smul_core hk,
      mul_add,add_right_comm,sub_eq_add_neg]
  · simp [Lens.normal,Lens.plusScore,Lens.minusScore]
    ring

private lemma act_invoice (k d) (z : Invoice (.cash K) α) :
    (Settle.invoice σ z t).act k (shiftScale k d) =
      Settle.invoice σ ⟨z.val,z.read,k*z.center+d,k*z.size⟩ t := by
  refine Dev.by_fields ?_ (fun i => ?_)
  · rw [Layout.map_prod,Layout.map_atom,Layout.map_atom]
    simp [shiftScale,Invoice.col,Invoice.row,whereAt_shift,whereAt_scale]
  · simp
    ring

section
variable [Finite α]

private lemma plate_act {k} (hk : 0 ≤ k) (d) (x : Tab α) :
    ∃ a, Plate σ t x a ∧
      Plate σ t (Config.shift d (Config.scale k x)) (a.act k (shiftScale k d)) := by
  induction x using Config.induction_on with
  | zero =>
    refine ⟨_, .zero _ _, ?_⟩
    rw [map_zero,map_zero]
    convert Plate.zero σ t using 1
    exact Dev.by_fields (loc_unit ..) (fun _ => mul_zero _)
  | add x y h k =>
    obtain ⟨_,h₁,h₂⟩ := h
    obtain ⟨_,k₁,k₂⟩ := k
    exact ⟨_, h₁.add k₁, by rw [map_add,map_add,Dev.act_times]; exact h₂.add k₂⟩
  | record p f =>
    refine ⟨_, .record _ _ _ _, ?_⟩
    rw [Config.scale_record,Config.shift_record]
    convert! Plate.record σ t (shiftScale k d p) f using 1
    exact Dev.by_fields (Layout.map_atom ..) (fun _ => mul_zero _)
  | mask =>
    refine ⟨_, .mask _ _ _ _ _ _, ?_⟩
    rw [act_sensor σ t hk,Config.scale_mask,Config.shift_mask]
    exact .mask _ _ _ _ _ _
  | matrix =>
    refine ⟨_, .matrix _ _ _ _ _ _, ?_⟩
    rw [act_invoice, Config.scale_matrix, Config.shift_matrix]
    exact .matrix _ _ _ _ _ _

lemma plate_scale {k} (hk : 0 ≤ k) (x : Tab α) :
    ∃ a, Plate σ t x a ∧ Plate σ t (Config.scale k x) (a.act k (k • ·)) := by
  have h : shiftScale k 0 = (k • ·) := by ext1; simp [shiftScale]
  simpa [h] using plate_act σ t hk 0 x

lemma plate_shift (d) (x : Tab α) :
    ∃ a, Plate σ t x a ∧ Plate σ t (Config.shift d x) (a.move (shift (Scene.xy d 0))) := by
  have h : shiftScale 1 d = shift (Scene.xy d 0) := by ext1; simp [shiftScale,shift_xy_zero]
  simpa [Dev.act_one,h] using plate_act σ t zero_le_one d x

end

/-! ## Mixing -/

variable {u : ℝ}

lemma mid (hu : u ∈ Set.Icc 0 1) {x y z : Site} (h : Scene.Mix u x y z) :
    Mid u x y z := by
  cases h with | apt a p q =>
  simp only [Mid, WireGeometry.Between, rho_apt,dist_eq_norm]
  constructor
  · rw [show p - ((1-u) • p + u • q) = u • (p-q) by module,
      norm_smul, Real.norm_of_nonneg hu.1]
  · rw [show (1-u) • p + u • q - q = (1-u) • (p-q) by module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]

private lemma sensor_path (hu : u ∈ Set.Icc 0 1) (b) (f : α → 𝓞 K) (c s d r) :
    Path u (Settle.sensor σ ⟨b,f,c,s⟩ t) (Settle.sensor σ ⟨b,f,d,r⟩ t)
      (Settle.sensor σ ⟨b,f,(1-u)*c + u*d,(1-u)*s + u*r⟩ t) := by
  refine Path.plus (Path.joins
    (Path.atom (mid hu ?_) _ ?_) (Path.atom (mid hu ?_) _ ?_)
    (fun j k i => Lens.pascal (σ (f i)) j k)) ?_

  · simp only [Sensor.plus,add_add_add_comm ((1-u)*c) (u*d),← mul_add]
    exact .core ..
  · exact fun i => le_of_eq (by simp [Lens.plusScore]; ring)
  · simp only [Sensor.minus, add_sub_add_comm, ← mul_sub]
    exact .core ..
  · exact fun i => le_of_eq (by simp [Lens.minusScore]; ring)
  · exact le_of_eq (by simp [Lens.normal]; ring)

private lemma invoice_path (hu : u ∈ Set.Icc 0 1) (v f c s d r) :
    Path u (Settle.invoice σ ⟨v,f,c,s⟩ t : Dev (α → L))
      (Settle.invoice σ ⟨v,f,d,r⟩ t)
      (Settle.invoice σ ⟨v,f,(1-u)*c + u*d,(1-u)*s + u*r⟩ t) := by
  have aux {I : Type} (x) (w : I → ℝ) :
      Path u
        (Dev.atom (whereAt c s x) (fun i => s * w i) id)
        (Dev.atom (whereAt d r x) (fun i => r * w i) id)
        (Dev.atom (whereAt ((1-u)*c+u*d) ((1-u)*s+u*r) x) (fun i => ((1-u)*s+u*r)* w i) id) :=
    Path.atom (mid hu (whereAt_mix ..)) _ (fun _ => le_of_eq (by ring))
  exact Path.plus (Path.joins
    (aux (Cash.u v) (Cash.g v t).score)
    (aux (Cash.v v) (Cash.h v t).score)
    (fun i j a => σ (Cash.coeff v t (f a) i j))) (le_of_eq (by ring))

lemma plate_mix [Finite α] {x y z : Tab α} (hu : u ∈ Set.Icc 0 1)
    (h : Config.Mix u x y z) :
    ∃ a b c, Plate σ t x a ∧ Plate σ t y b ∧ Plate σ t z c ∧ Path u a b c := by
  induction h with
  | refl x =>
    have h := Plate.settle σ t x
    exact ⟨_,_,_,h,h,h,.refl _⟩
  | add _ _ h k =>
    obtain ⟨_,_,_,a,b,c,m⟩ := h
    obtain ⟨_,_,_,a',b',c',m'⟩ := k
    exact ⟨_,_,_,a.add a',b.add b',c.add c',m.joins m' _⟩
  | record f h =>
    exact ⟨_,_,_, .record _ _ _ _, .record _ _ _ _, .record _ _ _ _,
      .atom (mid hu h) _ (fun _ => by simp)⟩
  | mask =>
    exact ⟨_,_,_, .mask _ _ _ _ _ _, .mask _ _ _ _ _ _, .mask _ _ _ _ _ _,
      sensor_path σ t hu ..⟩
  | matrix =>
    exact ⟨_,_,_, .matrix _ _ _ _ _ _, .matrix _ _ _ _ _ _, .matrix _ _ _ _ _ _,
      invoice_path σ t hu ..⟩

end Chime
end OAI.NumberTheory.BSD.C02
