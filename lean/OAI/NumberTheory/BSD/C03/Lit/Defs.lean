module

public import OAI.NumberTheory.ShaFiniteness.Green.World
import OAI.NumberTheory.RankCircuits.Place.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness
open scoped Classical

namespace OAI.NumberTheory.BSD

variable {F K L : Amb} {p : Option Nat.Primes}

namespace Spot

/-- Embeddings over a fixed rational place. -/
@[reducible] def Emb (F : Amb) : Option Nat.Primes → Type
  | none => Arch F
  | some p => FinEmb F p

def embPlace : ∀ {p}, Emb F p → Place F
  | none, e => .arch e
  | some _, e => .fin ⟨_,e⟩

def restrictEmb (h : K ≤ F) : ∀ {p}, Emb F p → Emb K p
  | none, e => e.comp (IntermediateField.inclusion h).toRingHom
  | some _, e => e.comp (IntermediateField.inclusion h).toRingHom

end Spot

/-- Places over a fixed rational place. -/
def Spot (F : Amb) (p : Option Nat.Primes) : Type :=
  Quotient (Setoid.ker (fun e : Spot.Emb F p => fun x => (Spot.embPlace e).abs x))

namespace Spot

def mk (e : Emb F p) : Spot F p := Quotient.mk _ e
def arch (e : Arch F) : Spot F none := mk e
def finite {p : Nat.Primes} (e : FinEmb F p) : Spot F (some p) := mk e

theorem mk_eq_mk {e e' : Emb F p} :
    mk e = mk e' ↔ ∀ x, (embPlace e).abs x = (embPlace e').abs x :=
  Quotient.eq.trans funext_iff

def rep (v : Spot F p) : Emb F p := Quotient.out v

@[simp] theorem mk_rep (v : Spot F p) : mk v.rep = v := Quotient.out_eq v

def abs : Spot F p → AbsoluteValue F ℝ :=
  Quotient.lift (fun e => (embPlace e).abs) (fun _ _ h => DFunLike.coe_injective h)

@[simp] theorem mk_abs (e : Emb F p) : (mk e).abs = (embPlace e).abs := rfl
@[simp] theorem arch_abs (e : Arch F) (x : F) : (arch e).abs x = ‖e x‖ := rfl
@[simp] theorem finite_abs {p : Nat.Primes} (e : FinEmb F p) (x : F) :
    (finite e).abs x = ‖e x‖ := rfl

@[ext] theorem ext {v w : Spot F p} (h : ∀ x, v.abs x = w.abs x) : v = w := by
  rw [← mk_rep v, ← mk_rep w, mk_eq_mk]
  simpa only [← mk_abs, mk_rep] using h

def restrict (v : Spot F p) (h : K ≤ F) : Spot K p :=
  Quotient.lift (fun e => mk (restrictEmb h e)) (fun _ _ hw =>
    mk_eq_mk.mpr (fun x => by cases p <;> exact congrFun hw (IntermediateField.inclusion h x))) v

@[simp] theorem restrict_mk (e : Emb F p) (h : K ≤ F) :
    (mk e).restrict h = mk (restrictEmb h e) := rfl
@[simp] theorem restrict_arch (e : Arch F) (h : K ≤ F) :
    (arch e).restrict h = arch (e.comp (IntermediateField.inclusion h).toRingHom) := rfl
@[simp] theorem restrict_finite {p : Nat.Primes} (e : FinEmb F p) (h : K ≤ F) :
    (finite e).restrict h = finite (e.comp (IntermediateField.inclusion h).toRingHom) := rfl

theorem restrict_abs (v : Spot F p) (h : K ≤ F) (x : K) :
    (v.restrict h).abs x = v.abs (IntermediateField.inclusion h x) := by
  rw [← mk_rep v]
  cases p <;> rfl

@[simp] theorem restrict_self (v : Spot F p) : v.restrict le_rfl = v :=
  ext (v.restrict_abs le_rfl)

@[simp] theorem restrict_restrict (v : Spot F p) (h : K ≤ F) (h' : L ≤ K) :
    (v.restrict h).restrict h' = v.restrict (h'.trans h) := by
  apply ext
  simp_rw [restrict_abs]
  intro; rfl

/-- Indicator as an absolute divisor. -/
def ind (v : Spot F p) (w : World) : ℝ :=
  if ∀ x : F, v.abs x = w.v x then 1 else 0

/-- Local weight via fraction of embeddings. -/
def weight (v : Spot F p) : ℝ :=
  Nat.card {e : Emb F p // mk e = v} / (Nat.card (Emb F p) : ℝ)

variable [NumberField F]

theorem finite_emb : Finite (Emb F p) := by
  cases p <;> infer_instance

theorem nonempty_emb : Nonempty (Emb F p) := by
  cases p <;> infer_instance

instance : Nonempty (Spot F p) := nonempty_emb.map mk
instance : Fintype (Spot F p) := by
  letI := finite_emb (F := F) (p := p)
  letI := Fintype.ofFinite (Emb F p)
  exact Fintype.ofInjective rep (Function.LeftInverse.injective mk_rep)

theorem weight_pos (v : Spot F p) : 0 < v.weight := by
  have : Nonempty {e : Emb F p // mk e = v} := ⟨⟨_, mk_rep v⟩⟩
  let := finite_emb (F := F) (p := p)
  let := nonempty_emb (F := F) (p := p)
  unfold weight
  exact div_pos (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)

def world (v : Spot F p) : World := ShaFiniteness.liftWorld (embPlace v.rep)
def extAbs (v : Spot F p) : AbsoluteValue ℂ ℝ := v.world.v

@[simp] theorem world_abs (v : Spot F p) (x : F) : v.world.v x = v.abs x := by
  rw [world, ← place_abs, place_liftWorld, ← mk_abs, mk_rep]

@[simp] theorem extAbs_coe (v : Spot F p) (x : F) : v.extAbs x = v.abs x := v.world_abs x

theorem restrict_extAbs [NumberField K] (v : Spot F p) (h : K ≤ F) {x : ℂ} (hx : x ∈ K) :
    (v.restrict h).extAbs x = v.extAbs x := by
  rw [(v.restrict h).extAbs_coe ⟨x,hx⟩, restrict_abs, ← extAbs_coe]
  rfl

end Spot
end OAI.NumberTheory.BSD

open OAI.NumberTheory.BSD

namespace OAI.NumberTheory.RankCircuits.EC.World

def base : World → Option Nat.Primes
  | .inf _ => none
  | .fin (p := p) _ => some p

@[simp] theorem base_inf (e) : (World.inf e).base = none := rfl
@[simp] theorem base_fin (p e) : (World.fin (p := p) e).base = some p := rfl

def spot (w : World) (F : Amb) : Spot F w.base :=
  match w with
  | .inf e => Spot.arch (e.toRingHom.comp F.val.toRingHom)
  | .fin e => Spot.finite (e.toRingHom.comp F.val.toRingHom)

@[simp] theorem spot_abs (w : World) (F : Amb) (x : F) :
    (w.spot F).abs x = w.v x := by cases w <;> rfl

@[simp] theorem restrict_spot (w : World) {K F : Amb} (h : K ≤ F) :
    (w.spot F).restrict h = w.spot K := by
  ext x; rw [Spot.restrict_abs, spot_abs, spot_abs]; rfl

end OAI.NumberTheory.RankCircuits.EC.World

namespace OAI.NumberTheory.BSD.Spot
variable {F : Amb} {p q : Option Nat.Primes}

theorem abs_prime_lt_one (v : Spot F p) (r : Nat.Primes) :
    v.abs (r.val : F) < 1 ↔ p = some r := by
  rw [← mk_rep v]
  cases p with
  | none =>
    change ‖v.rep (r.val : F)‖ < 1 ↔ _
    simp [r.property.ne_zero]
  | some p =>
    change ‖v.rep (r.val : F)‖ < 1 ↔ _
    rw [map_natCast, cp_norm_nat_lt, Nat.prime_dvd_prime_iff_eq p.prop r.prop]
    simp only [Option.some.injEq]
    exact Subtype.ext_iff.symm

theorem base_eq_of_abs_eq {v : Spot F p} {v' : Spot F q} (h : v.abs = v'.abs) : p = q := by
  have h' (r : Nat.Primes) : p = some r ↔ q = some r := by
    rw [← v.abs_prime_lt_one, ← v'.abs_prime_lt_one, h]
  cases p <;> cases q
  · rfl
  · exact (h' _).mpr rfl
  · exact ((h' _).mp rfl).symm
  · exact (h' _).mpr rfl

theorem base_eq_of_matches {v : Spot F p} {w : World} (h : ∀ x : F, v.abs x = w.v x) : p = w.base :=
  base_eq_of_abs_eq (v := v) (v' := w.spot F) (DFunLike.ext _ _ fun x => by rw [h, World.spot_abs])

@[simp] theorem base_world [NumberField F] (v : Spot F p) : v.world.base = p :=
  (base_eq_of_matches (v := v) (w := v.world) fun x => (v.world_abs x).symm).symm

theorem ind_of_base_ne (v : Spot F p) (w : World) (h : p ≠ w.base) : v.ind w = 0 :=
  ite_eq_right (fun h' => h (base_eq_of_matches h'))

end OAI.NumberTheory.BSD.Spot

end
end

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter

namespace OAI.NumberTheory.BSD.Lit
open scoped Classical
variable {Ω Ω' F K : Amb} {p : Option Nat.Primes}

/-- A function on absolute embeddings only depends on the induced place over F. -/
def OnField (F : Amb) {α : Type*} (f : World → α) : Prop :=
  ∀ ⦃w w' : World⦄, (∀ x : F, w.v x = w'.v x) → f w = f w'

theorem OnField.mono {α : Type*} {f : World → α} (hf : OnField F f) (h : F ≤ K) :
    OnField K f :=
  fun _ _ hw => hf (fun x => hw (IntermediateField.inclusion h x))

theorem OnField.over {α : Type*} {f : World → α} (hf : OnField F f) : Over F f :=
  fun _ _ hw => hf (fun x => by rw [← place_abs, ← place_abs, hw])

/-- A static divisor over some number field contained in Ω. -/
structure Budget (Ω : Amb) where
  val : World → ℝ
  over_nf : ∃ F ≤ Ω, NumberField F ∧ OnField F val
  fin : ∀ᶠ p : Nat.Primes in cofinite, ∀ (w : ℂ ≃+* Cp p), val (.fin w) = 0

namespace Budget

theorem val_injective : Function.Injective (val (Ω := Ω)) := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl

instance : FunLike (Budget Ω) World ℝ := ⟨val, val_injective⟩

@[ext] theorem ext {d e : Budget Ω} : (∀ w, d w = e w) → d = e := DFunLike.ext _ _

theorem wFinite (d : Budget Ω) : WFinite d := by
  obtain ⟨F, -, h, h'⟩ := d.over_nf
  exact ⟨⟨F,h,h'.over⟩, d.fin⟩

def of_av (h : F ≤ Ω) [NumberField F] (f : World → ℝ)
    (hf : OnField F f) (hfin : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (w : ℂ ≃+* Cp p), f (.fin w) = 0) : Budget Ω :=
  ⟨f,⟨F,h,inferInstance,hf⟩,hfin⟩

def extend (d : Budget Ω) (h : Ω ≤ Ω') : Budget Ω' :=
  ⟨d, by obtain ⟨F,hF,h'⟩ := d.over_nf; exact ⟨F,hF.trans h,h'⟩, d.fin⟩

@[simp] theorem extend_apply (d : Budget Ω) (h : Ω ≤ Ω') (w) :
    d.extend h w = d w := rfl

def restrict (d : Budget Ω) [NumberField F] (h : OnField F d) : Budget F :=
  of_av le_rfl d h d.fin

@[simp] theorem restrict_apply (d : Budget Ω) [NumberField F] (h : OnField F d) (w) :
    d.restrict h w = d w := rfl

def zip (f : ℝ → ℝ → ℝ) (hf : f 0 0 = 0) (d e : Budget Ω) : Budget Ω where
  val w := f (d w) (e w)
  over_nf := by
    obtain ⟨F,hF,h,h'⟩ := d.over_nf
    obtain ⟨K,hK,i,i'⟩ := e.over_nf
    exact ⟨F ⊔ K,sup_le hF hK,inferInstance,
      fun _ _ hw => congrArg₂ f (h'.mono le_sup_left hw) (i'.mono le_sup_right hw)⟩
  fin := by
    filter_upwards [d.fin,e.fin] with p hd he w
    exact (congrArg₂ f (hd w) (he w)).trans hf

instance : Zero (Budget Ω) := ⟨of_av (F := ⊥) bot_le (fun _ => 0)
  (fun _ _ _ => rfl) (Eventually.of_forall fun _ _ => rfl)⟩
instance : Add (Budget Ω) := ⟨zip (· + ·) (zero_add _)⟩
instance : Mul (Budget Ω) := ⟨zip (· * ·) (zero_mul _)⟩
instance : Neg (Budget Ω) := ⟨fun d => zip (fun x _ => -x) neg_zero d d⟩
instance : Sub (Budget Ω) := ⟨zip (· - ·) (sub_zero _)⟩
instance : Max (Budget Ω) := ⟨zip (· ⊔ ·) (sup_idem _)⟩
instance : Min (Budget Ω) := ⟨zip (· ⊓ ·) (inf_idem _)⟩
instance : LE (Budget Ω) := ⟨fun d e => d.val ≤ e.val⟩
instance : LT (Budget Ω) := ⟨fun d e => d.val < e.val⟩

instance : SMul ℕ (Budget Ω) := ⟨fun n d => zip (fun x _ => n • x) (smul_zero n) d d⟩
instance : SMul ℤ (Budget Ω) := ⟨fun n d => zip (fun x _ => n • x) (smul_zero n) d d⟩
instance : SMul ℝ (Budget Ω) := ⟨fun r d => zip (fun x _ => r * x) (mul_zero r) d d⟩

instance : DistribLattice (Budget Ω) :=
  Function.Injective.distribLattice val val_injective Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl)
instance : NonUnitalCommRing (Budget Ω) :=
  Function.Injective.nonUnitalCommRing val val_injective rfl (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
instance : Module ℝ (Budget Ω) :=
  Function.Injective.module ℝ (⟨⟨val,rfl⟩,fun _ _ => rfl⟩) val_injective (fun _ _ => rfl)
instance : IsOrderedAddMonoid (Budget Ω) where
  add_le_add_left d e h r := add_le_add_left (show d.val ≤ e.val from h) r.val

theorem le_def {d e : Budget Ω} : d ≤ e ↔ ∀ w, d w ≤ e w := Iff.rfl

@[simp] theorem zero_apply (w) : (0 : Budget Ω) w = 0 := rfl
@[simp] theorem neg_apply (d : Budget Ω) (w) : (-d) w = -d w := rfl
@[simp] theorem add_apply (d e : Budget Ω) (w) : (d + e) w = d w + e w := rfl
@[simp] theorem sub_apply (d e : Budget Ω) (w) : (d - e) w = d w - e w := rfl
@[simp] theorem mul_apply (d e : Budget Ω) (w) : (d * e) w = d w * e w := rfl
@[simp] theorem sup_apply (d e : Budget Ω) (w) : (d ⊔ e) w = d w ⊔ e w := rfl
@[simp] theorem inf_apply (d e : Budget Ω) (w) : (d ⊓ e) w = d w ⊓ e w := rfl

@[simp] theorem smul_apply (r : ℝ) (d : Budget Ω) (w) : (r • d) w = r * d w := rfl

def degree (d : Budget Ω) : ℝ := asum d

/-- Place over ℚ, including possibly the infinite place. -/
def rat (p : Option Nat.Primes) : Budget Ω :=
  of_av (F := ⊥) bot_le (fun w => if w.base = p then 1 else 0)
    (fun w w' h => by dsimp only; rw [Spot.base_eq_of_matches (v := w.spot ⊥) (w := w')
      (fun x => by rw [World.spot_abs]; exact h x)])
    (by
      cases p
      · exact Eventually.of_forall fun _ _ => by simp
      · rename_i p
        filter_upwards [eventually_cofinite_ne p] with q h w
        simp [h])

@[simp] theorem rat_apply (w) : (rat (Ω := Ω) p) w = if w.base = p then 1 else 0 := rfl

end Budget
end OAI.NumberTheory.BSD.Lit

namespace OAI.NumberTheory.BSD.Spot
open Lit
variable {Ω F : Amb} [NumberField F] {p : Option Nat.Primes}

/-- A single place of F as budget. -/
def budget (v : Spot F p) (h : F ≤ Ω) : Budget Ω :=
  Budget.of_av h v.ind
    (fun _ _ hw => by
      classical
      unfold ind
      exact if_congr ((forall_congr' (fun x => by rw [hw x]))) rfl rfl)
    (by
      cases p
      · exact Eventually.of_forall fun _ _ => ind_of_base_ne _ _ (by simp)
      · rename_i p
        filter_upwards [eventually_cofinite_ne p] with q h w
        exact ind_of_base_ne _ _ (by simp [Ne.symm h]))

@[simp] theorem budget_apply (v : Spot F p) (h : F ≤ Ω) (w) :
    v.budget h w = v.ind w := rfl

end OAI.NumberTheory.BSD.Spot

end
end

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology Classical Kronecker

namespace OAI.NumberTheory.BSD.Lit

/-- Sufficiently divisible. -/
def dlarge : Filter ℕ+ where
  sets := {s | ∃ m : ℕ+, ∀ n, m ∣ n → n ∈ s}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨m,hm⟩ h
    exact ⟨m,fun n hn => h (hm n hn)⟩
  inter_sets := by
    rintro _ _ ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨m*n,fun k hk =>
      ⟨hm k (dvd_of_mul_right_dvd hk), hn k (dvd_of_mul_left_dvd hk)⟩⟩

instance : dlarge.NeBot := by
  constructor; intro H
  obtain ⟨m,h⟩ : ∅ ∈ dlarge := by rw [H]; trivial
  exact h m (dvd_refl m)

theorem eventually_dlarge {P : ℕ+ → Prop} :
    (∀ᶠ D in dlarge, P D) ↔ ∃ m : ℕ+, ∀ n, m ∣ n → P n :=
  Iff.rfl

theorem dlarge_dvd {m : ℕ} (hm : 0 < m) :
    ∀ᶠ D in dlarge, m ∣ D.val := by
  refine ⟨⟨m,hm⟩, fun n hn => ?_⟩
  rcases hn with ⟨k,rfl⟩
  exact dvd_mul_right m k

theorem dlarge_le_atTop : dlarge ≤ atTop := by
  apply le_iInf
  intro n
  rw [le_principal_iff]
  filter_upwards [dlarge_dvd n.pos] with k hk
  exact Nat.le_of_dvd k.pos hk

/-- Scale. -/
def K (D : ℕ+) : ℕ := D.val ^ 2

theorem K_pos (D) : 0 < K D := pow_pos D.pos _
theorem one_le_K (D) : 1 ≤ K D := K_pos D
theorem K_tendsto : Tendsto K dlarge atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_PNat_val_atTop_atTop.mono_left dlarge_le_atTop)

/-- Family of coordinates with assigned grade. -/
structure Space where
  idx : ℕ+ → Type
  [ft : ∀ D, Fintype (idx D)]
  grade : ℕ
  bound : ∃ c : ℕ, ∀ᶠ D in dlarge, Fintype.card (idx D) ≤ c * K D ^ grade

attribute [instance] Space.ft

namespace Space

@[implicit_reducible] def unit : Space where
  idx _ := Unit
  grade := 0
  bound := ⟨1, by simp⟩

@[implicit_reducible] def tens (X Y : Space) : Space where
  idx D := X.idx D × Y.idx D
  grade := X.grade + Y.grade
  bound := by
    obtain ⟨c,hc⟩ := X.bound
    obtain ⟨e,he⟩ := Y.bound
    refine ⟨c*e, ?_⟩
    filter_upwards [hc,he] with D h h'
    rw [Fintype.card_prod,pow_add,mul_mul_mul_comm]
    exact Nat.mul_le_mul h h'

@[implicit_reducible] def sum (X Y : Space) : Space where
  idx D := X.idx D ⊕ Y.idx D
  grade := X.grade ⊔ Y.grade
  bound := by
    obtain ⟨c,hc⟩ := X.bound
    obtain ⟨e,he⟩ := Y.bound
    refine ⟨c+e, ?_⟩
    filter_upwards [hc,he] with D h h'
    rw [Fintype.card_sum,add_mul]
    exact add_le_add
      (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (K_pos D) le_sup_left)))
      (h'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (K_pos D) le_sup_right)))

@[simp] theorem grade_unit : unit.grade = 0 := rfl
@[simp] theorem grade_tens (X Y : Space) : (X.tens Y).grade = X.grade + Y.grade := rfl
@[simp] theorem grade_sum (X Y : Space) : (X.sum Y).grade = X.grade ⊔ Y.grade := rfl

/-- Matrices on literal spaces. -/
structure Mat (X Y : Space) where
  val : ∀ D, Matrix (Y.idx D) (X.idx D) ℂ

namespace Mat
variable {X Y Z W : Space} {Ω F : Amb} {p : Option Nat.Primes}

instance : DFunLike (X.Mat Y) ℕ+ (fun D => Matrix (Y.idx D) (X.idx D) ℂ) where
  coe := val
  coe_injective := by rintro ⟨_⟩ ⟨_⟩ rfl; rfl

@[ext] theorem ext {A B : X.Mat Y} (h : ∀ D, A D = B D) : A = B :=
  DFunLike.ext _ _ h

@[simp] theorem mk_apply (f : ∀ D, Matrix (Y.idx D) (X.idx D) ℂ) (D : ℕ+) :
    (mk f : X.Mat Y) D = f D := rfl

instance : One (X.Mat X) := ⟨⟨fun _ => 1⟩⟩
instance : Zero (X.Mat Y) := ⟨⟨fun _ => 0⟩⟩
instance : Neg (X.Mat Y) := ⟨fun A => ⟨fun D => -A D⟩⟩
instance : Add (X.Mat Y) := ⟨fun A B => ⟨fun D => A D + B D⟩⟩
instance : Sub (X.Mat Y) := ⟨fun A B => ⟨fun D => A D - B D⟩⟩
instance : SMul ℕ (X.Mat Y) := ⟨fun n A => ⟨fun D => n • A D⟩⟩
instance : SMul ℤ (X.Mat Y) := ⟨fun n A => ⟨fun D => n • A D⟩⟩
instance : HMul (Y.Mat Z) (X.Mat Y) (X.Mat Z) :=
  ⟨fun A B => ⟨fun D => A D * B D⟩⟩

instance : AddCommGroup (X.Mat Y) :=
  Function.Injective.addCommGroup DFunLike.coe DFunLike.coe_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def tens (A : X.Mat Y) (B : Z.Mat W) : (X.tens Z).Mat (Y.tens W) :=
  ⟨fun D => A D ⊗ₖ B D⟩

def transpose (A : X.Mat Y) : Y.Mat X :=
  ⟨fun D => (A D).transpose⟩

def reindex (e : ∀ D, X.idx D ≃ Y.idx D) : X.Mat Y :=
  ⟨fun D => Matrix.of fun i j => if e D j = i then 1 else 0⟩

@[simp] theorem one_apply (D : ℕ+) [dec : DecidableEq (X.idx D)] :
    (1 : X.Mat X) D = 1 := by
  rw [Subsingleton.elim dec (Classical.typeDecidableEq _)]
  rfl
@[simp] theorem zero_apply (D) : (0 : X.Mat Y) D = 0 := rfl
@[simp] theorem neg_apply (A : X.Mat Y) (D) : (-A) D = -A D := rfl
@[simp] theorem add_apply (A B : X.Mat Y) (D) : (A+B) D = A D + B D := rfl
@[simp] theorem sub_apply (A B : X.Mat Y) (D) : (A-B) D = A D - B D := rfl
@[simp] theorem mul_apply (A : Y.Mat Z) (B : X.Mat Y) (D) : (A*B) D = A D * B D := rfl

theorem tens_apply (A : X.Mat Y) (B : Z.Mat W) (D) :
    A.tens B D = A D ⊗ₖ B D := rfl
@[simp] theorem transpose_apply (A : X.Mat Y) (D) :
    A.transpose D = (A D).transpose := rfl

/-- Entries of A defined over F. -/
def Over (A : X.Mat Y) (F : Amb) : Prop :=
  ∀ᶠ D in dlarge, ∀ i j, A D i j ∈ F

/-- Average excess above the allowance b tends to zero. -/
def Bound (A : X.Mat Y) (b : World → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ D in dlarge,
    ∃ g : World → ℝ, WFinite g ∧ (∀ w, 0 ≤ g w) ∧ asum g ≤ ε ∧
        ∀ w i j, w.v (A D i j) ≤ Real.exp ((K D : ℝ) * (b w + g w))

/-- Within static budget, including the ambient-field condition. -/
structure Cost (A : X.Mat Y) (d : Budget Ω) : Prop where
  over_nf : ∃ F ≤ Ω, NumberField F ∧ A.Over F
  bound : A.Bound d

/-- Matrix admissible for the generic map. -/
def Good (A : X.Mat Y) (Ω : Amb) : Prop :=
  X.grade = Y.grade ∧ ∃ d : Budget Ω, A.Cost d

/-- At most the given size asymptotically at one absolute value. -/
def localBound (A : X.Mat Y) (v : AbsoluteValue ℂ ℝ) (r : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ D in dlarge,
    ∀ i j, v (A D i j) ≤ Real.exp ((K D : ℝ) * (r + ε))

def localCost (A : X.Mat Y) [NumberField F] (v : Spot F p) (r : ℝ) : Prop :=
  A.Over F ∧ A.localBound v.extAbs r

def rank (A : X.Mat Y) (U : Ultrafilter ℕ+) : ℝ :=
  limUnder U (fun D => ((A D).rank : ℝ) / (K D : ℝ)^X.grade)

end Mat

def rank (X : Space) (U : Ultrafilter ℕ+) : ℝ :=
  limUnder U (fun D => (Fintype.card (X.idx D) : ℝ) / (K D : ℝ)^X.grade)

end Space
end OAI.NumberTheory.BSD.Lit

end
end
