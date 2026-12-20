module
public import OAI.NumberTheory.HeckeWeil.EN.Landing
public import OAI.NumberTheory.HeckeWeil.G.Fee

/-!
# The lifted entropy system

We check that augmented costs have the projection property:
references can be assumed to have factors fixed by tail flips,
and then the sublevel sets are invariant under the tail.
The argument works for other costs as well (such as the restricted prices).
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.Extract

open Filter AR G

variable {s : Scale} {P : Type} {ν : P → ℝ} {T : Stage ν} {U : Upgrade T}
variable {A B : Reg s}

lemma aug_gate_fixed {C : T.F} (V : Finset P) (g : C ⟶ᵍ C) (z : ∀ v, T.Y v C)
    (hz : ∀ v ∈ V, g ▷ᵍ z v = z v)
    (f : T.X C) (hf : g ▷ᵍ f = f) (x : T.X C) :
    aug ν T.R T.h V z f (g ▷ᵍ x) = aug ν T.R T.h V z f x := by
  have e : reward ν T.R V z f (g ▷ᵍ x) = reward ν T.R V z f x := by
    unfold reward
    nth_rw 1 [← hf]
    rw [Web.pair_act]
    refine congrArg _ (Finset.sum_congr rfl fun v h => ?_)
    nth_rw 1 [← hz v h]
    rw [T.charge_act]
  rw [aug, T.isHeight.h_act, e]
  rfl

namespace Landing

variable (L : Landing s U)

/-- A family of ambient cone costs stable under tail flips on dense parameters. -/
lemma split_cost {I : Type*} [TopologicalSpace I]
    (c : I → U.T.X (L.j (A ×ₑ B)) → WithTop ℝ)
    (cost : ∀ i, ConeCost (c i)) (cont : ∀ x, Continuous (fun i => c i x))
    (d : Set I) (dense : Dense d)
    (stable : ∀ i ∈ d, ∀ᶠ n in atTop, ∀ x, c i (L.flips.part n A B ▷ᵍ x) = c i x)
    (i : I) (x : L.X (A ×ₑ B)) :
    c i (L.xx.val (projected x)) ≤ c i (L.xx.val x) := by
  refine closure_minimal ?_ (isClosed_le (cont _) (cont _)) (dense i)
  intro i hi
  let a := c i (L.xx.val x)
  refine L.tail.projected_mem (K := {y | c i (L.xx.val y) ≤ a})
    (((cost i).lsc.isClosed_preimage _).preimage L.xx.iso.continuous) ?_ ?_ (le_refl a)
  · intro y hy z hz t
    have h := sub_nonneg.mpr t.property.2
    change c i _ ≤ a
    rw [L.xx.iso.map_chord]
    refine ((cost i).convex ..).trans ((add_le_add (WT.mul_le h hy)
      (WT.mul_le t.property.1 hz)).trans ?_)
    rw [← WT.add_mul h t.property.1, sub_add_cancel, WithTop.coe_one, one_mul]
  · exact (stable i hi).mono fun n hn y hy => by
      change c i _ ≤ a
      rw [val_part, hn]
      exact hy

lemma aug_split (V : Finset P) (p : ∀ v, L.Y v A) (q : ∀ v, L.Y v B)
    (f : L.X A) (g : L.X B) (x : L.X (A ×ₑ B)) :
    let cost := aug ν L.R L.h V (fun v => p v ⊗ₑ q v) (f ⊗ₑ g)
    cost (projected x) ≤ cost x := by
  let c (i : L.X A × (∀ v, L.Y v A)) := aug ν U.T.R U.T.h V
    (fun v => (L.yy v).val (i.2 v ⊗ₑ q v)) (L.xx.val (i.1 ⊗ₑ g))
  refine L.split_cost c (fun i => U.T.arith.aug_cost ..) ?_ _
    ((L.tail.dense A).prod (dense_pi (V : Set P) (fun v _ => (L.tailY v).dense A))) ?_ (f, p) x
  · intro x
    exact continuous_const.add (WithTop.continuous_coe.comp (continuous_reward ν
      (fun v => (U.T.solar v).toIsSolar) V
      (continuous_pi (fun v => (L.yy v).iso.continuous.comp
        (continuous_tensor_comp ((continuous_apply v).comp continuous_snd) continuous_const)))
      (L.xx.iso.continuous.comp (continuous_tensor_comp continuous_fst continuous_const))
      continuous_const).neg)
  · rintro i ⟨h, h'⟩
    filter_upwards [L.tail.fixed_ten h g,
      V.eventually_all.mpr (fun v hv => (L.tailY v).fixed_ten (h' v hv) (q v))] with n hn hn'
    exact aug_gate_fixed V _ _ (fun v hv => congrArg (L.yy v).val (hn' v hv))
      _ (congrArg L.xx.val hn)

/-- The landing system. -/
@[implicit_reducible] def sys : Sys s ν where
  G := L.X
  L := L.Y
  generic_proj := L.tail.group
  local_proj v := (L.tailY v).group
  solar := L.mor
  h := L.h
  good := L.good
  h_act := L.h_act
  h_tensor := L.h_ten
  aug_split := L.aug_split

/-- Host the landed system in the upgraded stage. -/
abbrev hosting : Hosting L.sys U.T where
  r := L.j
  gen := ⟨L.xx.val, L.xx.dist_val, L.xx.val_zero, L.xx.val_act, L.xx.val_ten⟩
  loc v := ⟨(L.yy v).val, (L.yy v).dist_val, (L.yy v).val_zero,
    (L.yy v).val_act, (L.yy v).val_ten⟩
  solar v x := L.val_R v x
  height _ := le_rfl

/-- Generic decoding from initial stage. -/
def decodeX : Decode L.gen L.X := decode L.gen U.X

/-- Local decoding from initial stage. -/
def decodeY (v) : Decode (L.loc v) (L.Y v) := decode (L.loc v) (U.Y v)

lemma val_decodeX {x : T.X (L.r A)} (hx : L.gen.Fits x) :
    L.xx.val (L.decodeX.get x) = U.step.gen.pt x := val_decode L.gen U.X hx

lemma val_decodeY {v} {x : T.Y v (L.r A)} (hx : (L.loc v).Fits x) :
    (L.yy v).val ((L.decodeY v).get x) = (U.step.loc v).pt x :=
  val_decode (L.loc v) (U.Y v) hx

lemma decode_solar (v) {x : T.X (L.r A)} (hx : L.gen.Fits x) :
    (L.decodeY v).get (T.R v x) = L.R v (L.decodeX.get x) := by
  apply (L.yy v).ext
  rw [val_decodeY (L := L) (fits_R (L.agree v _) hx), val_R, L.val_decodeX hx]
  exact U.step.solar v hx.center

lemma decode_height {x : T.X (L.r A)} (hx : L.gen.Fits x) :
    L.h (L.decodeX.get x) ≤ T.h x := by
  rw [h, L.val_decodeX hx]
  exact U.step.height hx.center

/-- Landed system gives a launch. -/
def launch : Launch T L.gen where
  S := L.sys
  hosted := ⟨_, ⟨L.hosting⟩⟩
  localD := L.loc
  localD_eq v A t := (L.agree v A t).symm
  gen := L.decodeX
  loc := L.decodeY
  solar_dom v := fits_R (L.agree v _)
  solar v _ hx := L.decode_solar v hx
  height hx := by
    rw [inv_one, one_pow, WithTop.coe_one, one_mul]
    exact L.decode_height hx

end Landing

end OAI.NumberTheory.HeckeWeil.Ent.Extract
