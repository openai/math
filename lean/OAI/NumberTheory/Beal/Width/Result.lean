module
public import OAI.NumberTheory.Beal.Width.Laws
public import OAI.NumberTheory.Beal.WindowPrice.System
public import OAI.NumberTheory.Beal.Segre.Laws
public import OAI.NumberTheory.Beal.Profile.Rules
import OAI.NumberTheory.Beal.Width.Step
import OAI.NumberTheory.Beal.Width.Reduction
import OAI.NumberTheory.Beal.Packet.Sees
import OAI.NumberTheory.Beal.WindowPrice.Price
import OAI.NumberTheory.Beal.Segre.Read
import OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice

variable {K : Type} [Field K] [NumberField K]

namespace Setup

variable {D : ℕ} (P : Setup K D)
variable {v : FinPlace K} (L : ScaledModel v 0)

def solo := P.packet (fun _ : Unit => P.S.leaf)

def reshape : P.solo.Assign ≃ (Bool × Fin P.S.d → Res P.aux) where
  toFun x i := x () i.1 i.2
  invFun y _ b j := y (b,j)
  left_inv _ := rfl
  right_inv _ := rfl

theorem reshape_iso :
    P.solo.env.IsIso (Segre.env P.angle P.S.d (Res P.aux)) P.reshape :=
  fun _ _ _ => ⟨fun h i hi => congrFun (h () i.1 hi) i.2, fun h _ b hb =>
    funext fun j => h (b,j) hb⟩

/-- At launch the gate outputs mod the auxiliary place are the pure
convolution coefficients on the reshaped words. -/
theorem launch_row (k : Fin P.q) (x : P.solo.Assign) :
    Res.red P.aux (P.solo.row ((1 : Matrix Unit Unit (𝓞 K)) ()) k x) =
      Segre.coeff (P.reshape x) k := by
  simp [Packet.row]
  exact P.launch_red (P.reshape x) k

theorem launch (sat : Segre.Saturated L.series) (t : ℝ) (ht : 0 ≤ t) :
    Asymptotic.const L.U (seg P.angle P.S.d t (Real.log (Nat.card (Res P.aux)))) ≤
      ((P.solo.taps 1 (fun _ => t)).read L).cost := by
  refine (sat P.angle P.S.d (Res P.aux) t ht).trans ?_
  rw [← Read.cost_comap (.of_forall fun _ => P.reshape_iso)]
  refine Read.cost_mono (Read.le_iff.mpr fun W x hx => ?_)
  obtain ⟨hx, hp⟩ := P.solo.sees_taps.mp hx
  rw [World.sees_comap (.of_forall fun _ => P.reshape_iso.local),
    Segre.taps, Segre.sees_outputs]
  refine ⟨hx, hx.map (.of_forall fun _ => P.reshape_iso.local), fun k => ?_⟩
  let j : Fin P.q := ⟨k, k.isLt.trans_le ((Nat.sub_le ..).trans P.S.len.ge)⟩
  exact ((hp () j).send_exact (fun _ => (Res.red P.aux).toAddMonoidHom)).congr
    (.of_forall fun _ => funext fun _ => P.launch_row j _)

end Setup

variable {q : ℕ} {A : Type} [Fintype A]

/-! ### Reserve and pricing -/

theorem reserve [Profiles] (C : WindowPrice.System K)
    (P : Packet K q A) (base : Test K P.env)
    (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (hh : ∀ a, h a ≤ H)
    (m : ℕ) (hm : m ≠ 0) :
    C.C.cost (base + P.taps B h + P.taps B (fun _ => H) m) ≤ C.C.cost (base + P.taps B h) +
      P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m)) := by
  refine C.C_transfer.cost_le_of_ub fun L => ?_
  let c (a : A) := P.angle.cut.J.mass * (H - h a) * (Module.finrank ℚ K * Real.log m)
  have e : P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m))
      = ∑ a, ∑ _i : Fin q, c a := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      c, Angle.cut_J, Angle.mass_mid]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Test.read_add, Test.read_add, e]
  have grow : ((P.taps B (fun _ => H) m).read L).UB ((P.taps B h m).read L)
      (Asymptotic.const L.U (∑ a, ∑ _i : Fin q, c a)) := by
    simp only [Packet.taps, Packet.tap, Test.read_sum, Test.read_tap, map_sum]
    exact Read.ub_finset_sup fun a _ => Read.ub_finset_sup fun i _ =>
      Read.tapMod_grow (c := P.angle.cut) (P.typed_row (B a) i) (hh a) hm
  refine (grow.sup_left _).mono le_rfl (sup_le le_rfl (le_sup_of_le_right ?_))
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨hx, hp⟩ := P.sees_taps.mp hx
  exact P.sees_taps.mpr ⟨hx, fun a i => (hp a i).dvd (dvd_zero _)⟩

theorem pricing [Profiles] (C : WindowPrice.System K)
    (sat : ∀ L : ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → Segre.Saturated L.series) :
    Pricing C.C.cost where
  launch P t ht := by
    transfer_price C.C_transfer'
    rintro ⟨L, hL⟩
    reduce_test_cost L
    exact P.launch L (sat L hL) t ht
  step r := by
    transfer_price C.C_transfer'
    rintro ⟨L, hL⟩
    reduce_test_cost L
    exact r.step L (sat L hL)
  reserve := reserve C

/-! ### Slices -/

namespace Slices
open scoped Kronecker

variable {J : Type} [Fintype J]
variable (P : Packet K q (A × J))

def assemble : (∀ j, (P.slice j).Assign) ≃ P.Assign where
  toFun x a := x a.2 a.1
  invFun x j a := x (a,j)
  left_inv _ := rfl
  right_inv _ := rfl

omit [NumberField K] in
theorem iso : (Env.pi fun j => (P.slice j).env).IsIso P.env (assemble P) :=
  fun _ _ _ => ⟨fun h a => h a.2 a.1, fun h j a => h (a,j)⟩

omit [NumberField K] in
theorem proj (j) :
    (Env.pi fun j => (P.slice j).env).Local (P.slice j).env (fun x => x j) :=
  fun _ _ _ h => h j

theorem markers (s : A → Multiset (Slot K)) (top : ℝ) :
    (P.markers (fun a => s a.1) top).pull (iso P).local =
      ∑ j, ((P.slice j).markers s top).pull (proj P j) := by
  simp only [Packet.markers, Fintype.sum_prod_type_right, Packet.marker,
    map_sum, map_multiset_sum, Multiset.map_map]
  simp only [Function.comp_def, map_sum, Test.win, Test.pull_run]
  rfl

omit [NumberField K] in
theorem taps [DecidableEq J] (B : Matrix A A (𝓞 K)) (h : A → ℝ) (m : ℕ) :
    (P.taps (B ⊗ₖ 1) (fun a => h a.1) m).pull (iso P).local =
      ∑ j, ((P.slice j).taps B h m).pull (proj P j) := by
  simp only [Packet.taps, Fintype.sum_prod_type_right, Packet.tap,
    map_sum, Test.tap, Test.pull_run, Cmd.pull]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun i _ => congrArg (fun t => Test.run (.tap t) (h a))
      (Tap.ext rfl (funext fun x => ?_) rfl)
  simp only [Tap.pull_x, Packet.rowTap, Function.comp_apply, Packet.row,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

theorem price [Profiles] (C : WindowPrice.System K)
    {t : Test K P.env} {s : ∀ j, Test K (P.slice j).env}
    (e : t.pull (iso P).local = ∑ j, (s j).pull (proj P j)) :
    C.C.cost t = ∑ j, C.C.cost (s j) := by
  rw [← C.C_transfer.cost_iso (iso P) t, e]
  exact C.C_transfer.cost_pi s

end Slices

/-- Width API from Segre saturation in matching cold labs. -/
public theorem of_saturated [Profiles] (C : WindowPrice.System K)
    (sat : ∀ L : ScaledModel C.v₀ 0, L.testPrice.SameTaps C.C → Segre.Saturated L.series) :
    API C.C.cost where
  slice P s top B h :=
    Slices.price P C (by simp only [map_add, Slices.markers, Slices.taps,
      Finset.sum_add_distrib])
  slice_reserve P s top B h H m := by
    apply Slices.price P C
    simp only [map_add, Slices.markers, Slices.taps, Finset.sum_add_distrib]
    rw [Slices.taps P B (fun _ => H)]
  reserve := reserve C
  eventual := (pricing C sat).eventual

end OAI.NumberTheory.Beal.Width
