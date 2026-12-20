module
public import OAI.NumberTheory.BSD.C02.Fiscal.Issue
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Compiler

Compile each configuration into a family of integral tensors (`Board`),
thin dimensions. Readings (scores) may pay fees to bound archimedean
entries, or balance other readings as needed for the product formula.
The base reading, with zero sensor penalties, is used for QReport.
Archimedean readings mint issued ledger elements; the tensor is always
the same on each side.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill.Sun
open RankCircuits hiding Config
open Transcendence.Tensor Config Filter NumberField Bose
open scoped Classical

variable {F : NF} {α β : Type}

structure Board (F : NF) (α : Type) where
  X : Ix → Type
  [fin : ∀ d, Finite (X d)]
  thin : Thin X
  loc : ∀ d, Layout Site (X d)
  T : ∀ d, X d → α → F
  integral : ∀ d i a, IsIntegral ℤ (T d i a)

attribute [instance] Board.fin

abbrev Board.prod (B C : Board F α) : Board F α where
  X d := B.X d × C.X d
  thin := B.thin.prod C.thin
  loc d := (B.loc d).prod (C.loc d)
  T d i a := B.T d i.1 a * C.T d i.2 a
  integral _ _ _ := (B.integral ..).mul (C.integral ..)

structure Reading (B : Board F α) where
  w : ∀ d, B.X d → ℝ
  score : ∀ d, (B.loc d).IsScore (w d)

variable {B C : Board F α} {x y : Spec F α}

private lemma post_eq {X : Type} [Finite X] {l : Layout Site X} {v w : X → α → ℂ}
    (h : ∀ i a, v i a = w i a) :
    Post.make l v = Post.make l w :=
  congrArg _ (funext fun _ => funext (h _))

private lemma device_eq {X L : Type} {l : Layout Site X} {w} {hw : l.IsScore w} {u v : X → α → L}
    (h : ∀ i a, u i a = v i a) :
    Device.mk X l w hw u = Device.mk X l w hw v :=
  congrArg _ (funext fun _ => funext (h _))

namespace Reading
variable (r : Reading B)

abbrev device {L : Type} [Field L] (σ : F →+* L) (d : Ix) : Device Site (α → L) where
  X := B.X d
  loc := B.loc d
  w := r.w d
  isScore := r.score d
  val i a := σ (B.T d i a)

abbrev roll (σ : Arch F) : Roll α :=
  fun d => Post.make (B.loc d) (fun i a => glow d.t (r.w d i) * σ (B.T d i a))

def Runs (x : Spec F α) (p : Set ℝ) : Prop :=
  ∀ ⦃L : Type⦄ [Field L] (σ : F →+* L) (d : Ix),
    Compiles p d.t d.M σ x (r.device σ d)

/-- Entrywise fee payment relative to base reading u. -/
def Pays (σ : Arch F) (u : Reading B) (e : ℝ) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ d in tailF, ∀ i a,
    Spot d.t (σ (B.T d i a)) (u.w d i - r.w d i + e + ε)

abbrev prod (r' : Reading C) : Reading (B.prod C) where
  w d i := r.w d i.1 + r'.w d i.2
  score d := (r.score d).prod (r'.score d)

lemma mint_prod_eq (r' : Reading C) (σ : Arch F) :
    mint ((r.prod r').roll σ) = mint (r.roll σ) + mint (r'.roll σ) := by
  rw [← mint_prod]
  refine congrArg mint (funext fun d => post_eq fun i a => ?_)
  simp only [roll,map_mul,glow_add]
  rw [mul_mul_mul_comm]

variable {r} {r' : Reading C}

lemma Runs.prod {p : Set ℝ} (h : r.Runs x p) (h' : r'.Runs y p) :
    (r.prod r').Runs (x+y) p := by
  intro L _ σ d
  have e : (r.prod r').device σ d = (r.device σ d).prod (r'.device σ d) :=
    device_eq fun _ _ => map_mul σ _ _
  rw [e]; exact .add (h σ d) (h' σ d)

lemma Pays.prod {σ : Arch F} {u : Reading B} {u' : Reading C} {e e' : ℝ}
    (h : r.Pays σ u e) (h' : r'.Pays σ u' e') :
    (r.prod r').Pays σ (u.prod u') (e + e') := by
  intro ε hε
  filter_upwards [h (half_pos hε), h' (half_pos hε)] with d hd hd' i a
  simp only [map_mul]
  exact ((hd i.1 a).mul (hd' i.2 a)).mono (by cash only)

end Reading

variable [Finite α]

structure Ready (u : Reading B) (x : Spec F α) (e : ℝ) : Prop where
  base : u.Runs x {0}
  pay (σ : Arch F) : ∃ r : Reading B, Issued σ x (mint (r.roll σ)) ∧ r.Pays σ u e
  balance (s : Finset F.Pl) {v : Arch F → Ledger α} (hv : ∀ σ, Issued σ x (v σ)) :
    ∃ (r : Reading B) (z : Arch F → Reading B), r.Runs x (Set.Ici 0) ∧
    (∀ σ, mint ((z σ).roll σ) = v σ) ∧
    ∀ d i, Balance s (r.w d i) (u.w d i) (fun σ => (z σ).w d i)

def Runnable (x : Spec F α) (e : ℝ) : Prop :=
  ∃ (B : Board F α) (u : Reading B), Ready u x e

lemma Runnable.add {e e' : ℝ} (h : Runnable x e) (g : Runnable y e') :
    Runnable (x+y) (e+e') := by
  obtain ⟨_,u,h⟩ := h
  obtain ⟨_,u',g⟩ := g
  refine ⟨_,u.prod u',h.base.prod g.base, fun σ => ?_,fun s v hv => ?_⟩
  · obtain ⟨_,hi,hp⟩ := h.pay σ
    obtain ⟨_,gi,gp⟩ := g.pay σ
    exact ⟨_, by rw [Reading.mint_prod_eq]; exact hi.add gi,hp.prod gp⟩
  · choose v₁ v₂ h₁ h₂ he using fun σ => (hv σ).split
    obtain ⟨_,z,hr,hm,hb⟩ := h.balance s h₁
    obtain ⟨_,z',gr,gm,gb⟩ := g.balance s h₂
    exact ⟨_,fun σ => (z σ).prod (z' σ), hr.prod gr,
      fun σ => by rw [Reading.mint_prod_eq,hm,gm,he], fun _ _ => (hb ..).add (gb ..)⟩

private lemma fixed {e : ℝ} (u : Reading B) (hr : ∀ p, u.Runs x p)
    (hi : ∀ σ v, Issued σ x v ↔ v = mint (u.roll σ))
    (hp : ∀ σ, u.Pays σ u e) :
    Runnable x e :=
  ⟨_,u,hr _,fun σ => ⟨_,(hi ..).mpr rfl,hp σ⟩,
    fun _ _ hv => ⟨u,fun _ => u,hr _, fun _ => ((hi ..).mp (hv _)).symm,
      fun _ _ => Balance.refl ..⟩⟩

lemma runnable_zero : Runnable (0 : Spec F α) 0 := by
  let B : Board F α :=
    { X := fun _ => Unit
      thin := .const _
      loc := fun _ => .subsingle Site Unit
      T := fun _ _ _ => 1
      integral := fun _ _ _ => isIntegral_one }
  let u : Reading B := ⟨fun _ _ => 0, fun _ => .const _ _⟩
  refine fixed u ?_ ?_ ?_
  · intro p L _ σ d
    have e : u.device σ d = Device.pure 1 := device_eq fun _ _ => map_one σ
    rw [e]; exact .zero
  · intro σ v
    have e : u.roll σ = fun _ => Post.scalar 1 :=
      funext fun _ => post_eq fun _ _ => by simp [B,u]
    rw [e,mint_zero,Issued.zero_iff]
  · intro σ ε hε
    exact .of_forall fun d _ _ => by
      simp only [B,map_one,sub_self,add_zero,zero_add]; exact (spot_one d.t).mono hε.le

lemma runnable_record [Finite β] (p : Site) (f : α → β) :
    Runnable (record p f : Spec F α) 0 := by
  let B : Board F α :=
    { X := fun _ => β
      thin := .const _
      loc := fun _ => .atom p β
      T := fun _ i a => if f a = i then 1 else 0
      integral := fun _ _ _ => by split; exact isIntegral_one; exact isIntegral_zero }
  let u : Reading B := ⟨fun _ _ => 0, fun _ => .const _ _⟩
  refine fixed u ?_ ?_ ?_
  · intro _ L _ σ d
    have e : u.device σ d = tokenDev L p f :=
      device_eq fun _ _ => by simp [B, apply_ite σ]
    rw [e]; exact .record ..
  · intro σ v
    have e : mint (u.roll σ) = token p f := by
      unfold token kiosk
      exact congrArg mint (funext fun _ => post_eq fun _ _ => by simp [B,u,apply_ite σ])
    rw [e, token_stamp, Issued.record_iff]
  · intro σ ε hε
    refine .of_forall fun d i a => ?_
    simp only [B,apply_ite σ,map_one,map_zero,sub_self,add_zero,zero_add]
    split
    · exact (spot_one d.t).mono hε.le
    · exact spot_zero ..

open Audit in
lemma runnable_matrix (q : Cash F) (f : α → q.X) (c s : ℝ) :
    Runnable (matrix q f c s : Spec F α) q.B := by
  let z : Invoice (.cash F) α := ⟨q,f,c,s⟩
  let D (d : Ix) := z.device d.t (.id F)
  let B : Board F α :=
    { X := fun d => (D d).X
      thin := (colThin q).prod (rowThin q)
      loc := fun d => (D d).loc
      T := fun d => (D d).val
      integral := fun _ _ _ => q.coeff_integral .. }
  let u : Reading B := ⟨fun d => (D d).w,fun d => (D d).isScore⟩
  refine fixed u (fun _ _ _ _ _ => .matrix z) ?_ ?_
  · intro σ v
    have e : mint (u.roll σ) = actual q σ f c s := by
      unfold actual book twin plate beam
      refine congrArg mint (funext fun _ => post_eq fun _ _ => ?_)
      simp [raw, D, z, B, u, colLev, rowLev, add_assoc]
    rw [e, Issued.matrix_iff]
  · intro σ ε hε
    filter_upwards [raw_bound q σ hε] with d h i a
    rw [sub_self,zero_add]
    exact h ..

namespace Echo
open Lens

abbrev board (z : Sensor F α) : Board F α where
  X d := Cell d × Cell d
  thin := thin.prod thin
  loc d := (device (.id F) d.t d.M z 0).loc
  T _ i a := pascal (z.read a : F) i.1 i.2
  integral _ _ a := (isIntegral_natCast _).mul ((z.read a).property.pow _)

abbrev read (z : Sensor F α) (lam : ℝ) : Reading (board z) where
  w := netScore z lam
  score d := (device (.id F) d.t d.M z lam).isScore

section
omit [Finite α]
variable (z : Sensor F α)

lemma map_pascal {L : Type} [Field L] (σ : F →+* L) (d : Ix) (i : Cell d × Cell d) (a : α) :
    σ ((board z).T d i a) = pascal (σ (z.read a)) i.1 i.2 := by
  simp [pascal]

lemma read_runs {lam : ℝ} {p : Set ℝ} (h : lam ∈ p) :
    (read z lam).Runs (sensor z) p := by
  intro L _ σ d
  have e : (read z lam).device σ d = device σ d.t d.M z lam :=
    device_eq (map_pascal z σ d)
  rw [e]; exact .sensor z h

lemma mint_read (σ : Arch F) (lam : ℝ) :
    mint ((read z lam).roll σ) = net σ z lam := by
  rw [net_plate]
  unfold plate beam
  exact congrArg mint (funext fun d => post_eq fun i a =>
    congrArg (_ * ·) (map_pascal z σ d i a))

lemma read_balance {s : Finset F.Pl} {l : ℝ} {f : Arch F → ℝ} (h : Balance s l 0 f)
    (d : Ix) (i : Cell d × Cell d) :
    Balance s ((read z l).w d i) ((read z 0).w d i)
      (fun σ => (read z (f σ)).w d i) := by
  simp only [netScore,score,plusScore]
  exact (((Balance.refl ..).add (h.mul_const _)).add (.refl ..)).add (.refl ..)

end

def high (f : α → 𝓞 F) := Real.log (2 * max 1 (⨆ a, ⨆ σ : Arch F, ‖σ (f a)‖))

omit [Finite α] in
lemma high_nonneg (f : α → 𝓞 F) : 0 ≤ high f :=
  Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left ..))

omit [Finite α] in
lemma high_pull (f : α → 𝓞 F) (g : β → α) (hg : Function.Surjective g) :
    high (f ∘ g) = high f := by
  unfold high
  exact congrArg (fun x => Real.log (2 * max 1 x)) (hg.iSup_comp (fun a => ⨆ σ : Arch F, ‖σ (f a)‖))

lemma high_bound (f : α → 𝓞 F) (a : α) (σ : Arch F) (j k : ℕ) :
    ‖pascal (σ (f a)) j k‖ ≤ Real.exp (j * high f) := by
  simp only [pascal, norm_mul, norm_pow, Complex.norm_natCast, Real.exp_nat_mul,
    high, Real.exp_log (show 0 < (2 : ℝ) * max 1 _ from mul_pos (by norm_num)
      (one_pos.trans_le (le_max_left ..))), mul_pow]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact_mod_cast Nat.choose_le_two_pow j k
  refine le_trans ?_ (pow_le_pow_right₀ (le_max_left ..) (Nat.sub_le j k))
  refine pow_le_pow_left₀ (norm_nonneg _) (le_max_of_le_right ?_) _
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove a)
  exact le_ciSup (Set.finite_range (fun τ : Arch F => ‖τ (f a)‖)).bddAbove σ

lemma read_pays (z : Sensor F α) (σ : Arch F) :
    (read z (high z.read)).Pays σ (read z 0) (high z.read * cap z) := by
  intro ε hε
  refine .of_forall fun d i a => ?_
  rw [map_pascal,spot_iff]
  refine (high_bound ..).trans (Real.exp_le_exp.mpr ?_)
  simp only [netScore,score,plusScore]
  cash only [show 0 < (d.t : ℝ) by positivity, hε]

lemma runnable_sensor (z : Sensor F α) : Runnable (sensor z) (high z.read * cap z) := by
  refine ⟨_,read z 0,read_runs z rfl, fun σ => ⟨_, ?_, read_pays z σ⟩, ?_⟩
  · rw [mint_read]; exact .sensor _ _ (high_nonneg _)
  intro s v hv
  choose f hf he using fun σ => Issued.sensor_iff.mp (hv σ)
  let l := (∑ σ, f σ) / units s
  have hl : 0 ≤ l := div_nonneg (Finset.sum_nonneg fun _ _ => hf _) (units_pos s).le
  exact ⟨read z l, fun σ => read z (f σ), read_runs z hl, fun σ => by rw [he,mint_read],
    read_balance z (.arch f)⟩

end Echo

def fees (F : NF) : Fees (.cash F) F where
  fee b f := Echo.high f * Lens.cap (K := F) ⟨b,f,0,0⟩
  nonneg _ _ := mul_nonneg (Echo.high_nonneg _) (Echo.cap_pos _).le
  fee_pull g hg b f := congrArg₂ (· * ·) (Echo.high_pull f g hg)
    (Echo.cap_pull ⟨b,f,0,0⟩ g hg)
  matrixFee q := Cash.B q
  matrixFee_nonneg q := Cash.B_nonneg q

/-- Every configuration can be read at the stated fees. -/
lemma runnable [Nonempty α] (x : Spec F α) : Runnable x ((fees F).total x) := by
  induction x using Config.induction_on with
  | zero => simp [Fees.total]; exact runnable_zero
  | add x y h g =>
    have e : (fees F).total (x+y) = (fees F).total x + (fees F).total y := by
      simp only [Fees.total,sensors_add,matrices_add,Multiset.map_add,Multiset.sum_add]
      exact add_add_add_comm ..
    rw [e]; exact h.add g
  | record p f =>
    simp [Fees.total]
    rw [record_congr (Set.rangeFactorization f) (fun _ _ => by symm; exact Subtype.ext_iff)]
    exact runnable_record ..
  | mask => simp [Fees.total,mask]; exact Echo.runnable_sensor _
  | matrix => simp [Fees.total,matrix]; exact runnable_matrix ..

end OAI.NumberTheory.BSD.C02.Mill.Sun
