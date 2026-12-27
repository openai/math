module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Coffee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Fizz
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Glass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Pure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windows.Frame.Resolve

/-!
# Harvesting the filling package
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic Probe P3 Vol Local Filling P3.Paired
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex Parity _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{0}} [P.Saturated]
  {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair P.RAb ℤ} {A : PairedSlot p H}

variable {T : Plan r j A} {R : CochainComplex P.RAb ℤ}
  {M L : ∀ i, Subobject (R.X i)} {s : Well r j A R}

namespace Brew

open FM

lemma lift_zero {C : Type*} [Category* C] [Abelian C] {X : C} {Y : ℕ → C}
    (g : ∀ n, X ⟶ Y n) (x : El X) (n : ℕ) (hx : ∀ k < n, ap (g k) x = 0) :
    ∃ (Z : C) (z : Z ⟶ X) (y : El Z), ap z y = x ∧ ∀ k < n, z ≫ g k = 0 := by
  induction n with
  | zero => exact ⟨_, 𝟙 _, _, ap_id _, by simp⟩
  | succ n ih =>
    obtain ⟨Z, z, y, rfl, hz⟩ := ih fun k hk => hx k (by omega)
    obtain ⟨w, rfl⟩ := (kernel_iff (z ≫ g n) y).mp (by rw [ap_comp]; exact hx n (by omega))
    refine ⟨_, kernel.ι (z ≫ g n) ≫ z, w, ap_comp .., fun k hk => ?_⟩
    rw [assoc]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h|rfl
    · rw [hz k h, comp_zero]
    · exact kernel.condition _

section

variable (B : Bulb T R M L)

lemma delay (i n) (x : El (B.ED.X i))
    (hx : ∀ k ≤ 1000 * n, ap ((B.wetCrate i).pr k) x = 0) (b) :
    ∃ y, p.val ^ (n + 1) • y =
      ap ((B.wetCrate (i + 1)).pr b) (ap (B.ED.d i (i + 1)) x) -
      ap (B.δ i b) (ap ((B.wetCrate i).pr b) x) := by
  obtain ⟨Y, z, w, rfl, hz⟩ :=
    lift_zero _ x (1000 * n + 1) (fun k hk => hx k (by omega))
  obtain ⟨y, hy⟩ := (ap_mk_iff (p.val ^ (n + 1))
    (ap (z ≫ (B.ED.d i (i + 1) - B.dPair i)) w)).mp
      (by rw [← ap_comp, B.error _ _ _ (fun k hk => hz k (by omega)), ap_zero])
  refine ⟨ap ((B.wetCrate (i + 1)).pr b) y, ?_⟩
  rw [← map_nsmul, hy, ap_comp, ap_sub, map_sub, ← ap_comp (B.dPair i), B.pr_d, ap_comp]

variable (f : Froth r A) (pc : ∀ i, PCompact p (M i : P.RAb))

def frame : Windows.Frame p B.grow where
  G := B.K
  dry i := ⟨_, (B.dryCrate i).isLimit⟩
  wet i := ⟨_, (B.wetCrate i).isLimit⟩
  tf := B.Ktf
  complete i n := (f.whole B pc i n).complete
  small i n := (f.whole B pc i n).reductions
  gain := B.expand
  pulse i j h := h ▸ B.δ i
  back i j h := h ▸ B.back i
  identity := by rintro i j k rfl rfl b h; exact (add_comm ..).trans (B.anti i (Nat.pos_of_ne_zero h))
  width n := 1000 * n
  mono := fun _ _ h => Nat.mul_le_mul_left _ h
  zero := rfl
  wide := fun n => show n ≤ 1000 * n by omega
  delay := by rintro i j rfl; exact delay B i

end

variable (b : Flower T s L)
  (spring : Spring s L) (f : Froth r A)
  (pc : ∀ i, PCompact p (s.M i : P.RAb)) (large : 1001 ≤ r.Q)

def extract : Coffee s L where
  swell := b.m.swell
  poly := b.m.poly_swell
  bark := b.bark
  bark_eq _ := rfl
  bark_le i := (b.reaches i).2
  bark_close := b.bark_close
  bark_sub := b.bark_sub
  EU := b.EU
  ED := b.ED
  YD := b.YD
  rho := b.rho
  anchor := b.anchor
  grow := b.grow
  burst := b.burst
  anchor_qi := b.qi
  grow_qi := (frame b.toBulb f pc).quasi
  burst_mono := inferInstance
  burst_rat := b.burst_rat spring.close
  comparison := by obtain ⟨f, -, h⟩ := b.natural spring.close ((frame b.toBulb f pc).quasi); exact ⟨f, h⟩
  tf i :=
    have := b.rat_vase i
    (show TF p (b.vase.X i) from inferInstanceAs (Mono _)).of_mono (b.roots i).arrow
  complete i := .of_isLimit (b.dryCrate i).isLimit (fun _ => (f.whole _ pc ..).complete)
  reduction_small n := (frame b.toBulb f pc).reduction_small n _
  recover := b.recover large (pc _).complete

variable {b} {S : ℤ → ℝ} (sp : Poly (↑) S) (h : b.High S)

def shallow : Crown r j A S where
  V := h.V
  mute i hi := IsZero.of_epi (h.q.f i) (T.mute _ (spring.mute i hi))
  large := h.large
  ref := h.ref
  gold := h.gold
  heads i := h.coin i i
  tails i := h.coin (i + 1) i
  rapid := h.rapid sp f
  gold_close := h.gold_close sp
  heads_close := by simpa using h.coin_close sp 0
  tails_close := h.coin_close sp 1
  X := h.X
  X_eq i := by
    simp only [sandwich, sub_add_cancel]
    exact h.X_eq i
  X_sub := h.X_sub
  gold_le := h.gold_X
  route := h.route
  origin := h.origin
  inc_route := h.inc_route
  pass := T.pass
  square n t i := (h.square n t i).eqn
  start_section := h.start_section
  start_support := h.start_support
  cut_off := h.cut_off

def harvest : Foil (extract b spring f pc large) (shallow spring f sp h) where
  roll := h.roll
  roll_qi := h.roll_qi
  bill := h.bill

variable (T s L)
include spring f pc large

theorem serve : Recipe T s L := by
  intro fee
  obtain ⟨b, swell⟩ := spring.bloom T fee
  refine ⟨extract b spring f pc large, swell, _, b.m.poly_low r, fun S sp hi near => ?_⟩
  have h : b.High S := ⟨hi, near⟩
  exact ⟨_, ⟨harvest spring f pc large sp h⟩, h.unipotent⟩

end Brew
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
