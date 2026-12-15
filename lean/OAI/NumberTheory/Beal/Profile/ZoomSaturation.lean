module
public import OAI.NumberTheory.Beal.Profile.ZoomApply
public import OAI.NumberTheory.Beal.Profile.Saturation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
variable {I J : Sector} {S : Shape} {a b : ℝ} {f g : ℝ → ℝ}
open Saturation

variable {F : Type} [Finite F] [Nonempty F] {s : Set ℝ} {q : ℕ} {t : ℝ}

lemma exists_covers (hs : IsBand s) (hq : (1 : ℝ) < q) (hc : Covers q s) :
    ∃ A > 0, ∀ i : Z.I, Cover q ((fun r => Z.b i * r) ⁻¹' s) (A / Z.b i) := by
  obtain ⟨A, hA, h⟩ := hc.finite_tail hq hs
  refine ⟨A, hA, fun i r hr => ?_⟩
  obtain ⟨_, hn⟩ := h (Z.b i * r)
  obtain ⟨n, _, hn⟩ := hn _ ⟨(div_le_iff₀' (Z.b_pos i)).mp hr, le_rfl⟩
  exact ⟨n, mem_preimage.mpr (by rwa [← mul_div_assoc])⟩

variable [Bose]
variable (hs : IsBand s) (hq : ∃ n : ℕ, 0 < n ∧ q = v.resPrime.val ^ n)
    (hc : Covers q s) (l : Z.I → F → Z.B)
    (hl : ∀ᶠ i in Z.u, Labels (Z.lab i) q (l i))
include hs hq hc hl

theorem read_sat :
    (Read.tap (up t) (fun _ => id) : Read Z.series (fun _ => Env.atom I F)) ≤
      (Z.win I .id 0 (rise 0 t s)).read (fun j x => Z.red j (l j.1 x)) := by
  have hq' : (1 : ℝ) < q := by
    obtain ⟨n, hn, rfl⟩ := hq
    exact_mod_cast one_lt_pow₀ v.resPrime.prop.one_lt hn.ne'
  obtain ⟨A, hA, h⟩ := exists_covers Z hs hq' hc
  let e := fun i => ((Nat.card F : ℝ) - 1) * (A / Z.b i) * max 0 t
  have he : Tendsto e Z.u (𝓝 0) := by
    have h₀ := tendsto_const_nhds.div_atTop Z.tendsto_b (a := A)
    simpa using (h₀.const_mul ((Nat.card F : ℝ) - 1)).mul_const (max 0 t)
  have eq : Asymptotic.pack Z.u (LocalModel.U Z.B) (fun i => Asymptotic.const _ (e i)) = 0 := by
    rw [Asymptotic.pack_const, Asymptotic.mk_eq_const.mpr he, map_zero, map_zero]
  let R := fun i => (Read.tap (up t) (fun _ => id) :
    Read (Z.lab i).series (fun _ => Env.atom I F))
  have hr : Read.pack Z.u R = Read.tap (up t) (fun _ => id) :=
    Read.pack_tap _ _ (fun _ _ => id)
  rw [read_win Z (Eventually.of_forall fun _ => Env.typed_atom), ← hr, Read.le_iff_ub_zero, ← eq]
  apply Read.ub_pack
  filter_upwards [hl] with i hi
  have hh := bound (I := I) (t := t) hi (hq.imp fun _ hn => hn.2)
    (hs.dilate (Z.b_pos i)) (div_pos hA (Z.b_pos i)) (h i)
  exact hh

theorem at_of_win
    {W : World Z.series} {x : W.Val (fun _ => F)}
    (hx : W.Has (Z.win I .id 0 (rise 0 t s))
      (fun j ω => Z.red j (l j.1 (x j ω)))) :
    W.At (up t) x := by
  obtain ⟨hy, hz⟩ := World.assigns_atom.mp (assign Z (hs.window_rise _ _).toRadial le_rfl hx)
  have hi : ∀ᶠ j in Z.U, ∀ w w', Z.red j (l j.1 (x j w)) = Z.red j (l j.1 (x j w')) →
      x j w = x j w' :=
    Z.eventually_iff.mpr (hl.mono fun _ h => h.inj.mono fun _ hi _ _ e => hi e)
  have hw := Read.le_iff.mp (read_sat (I := I) (t := t) Z hs hq hc l hl) W x
  rw [World.sees_tap, World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
    World.assigns_atom] at hw
  exact (hw ⟨⟨hy.of_factors hi, hz.of_factors hi⟩, hx⟩).2

end OAI.NumberTheory.Beal.ScaledModel.Zooming
