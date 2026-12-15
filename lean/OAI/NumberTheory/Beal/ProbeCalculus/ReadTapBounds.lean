module
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadTap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

section

variable {X Y : Type}

private theorem mean_const [Finite X] [Nonempty X] (c : ℝ) :
    (∑' _ : X, c) / Nat.card X = c := by
  let := Fintype.ofFinite X
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]
  field_simp

private theorem mean_prod [Finite X] [Finite Y] [Nonempty Y] (f : X → ℝ) :
    (∑' z : X × Y, f z.1) / Nat.card (X × Y) = (∑' x : X, f x) / Nat.card X := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [tsum_fintype, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_prod,
    Nat.cast_mul, Nat.card_eq_fintype_card]
  rw [mul_comm _ (Fintype.card Y : ℝ)]
  exact mul_div_mul_left _ _ (by positivity)

private theorem kraft_range [Finite X] [Nonempty X] (f : X → Y) (s : Finset Y)
    (hs : (s : Set Y) ⊆ Set.range f) :
    ∑ _y ∈ s, Real.exp (-Real.log (Set.range f).ncard) ≤ 1 := by
  have hp : (0 : ℝ) < (Set.range f).ncard := by
    exact_mod_cast (Set.ncard_pos (Set.finite_range f)).mpr (Set.range_nonempty f)
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_neg, Real.exp_log hp,
      ← div_eq_mul_inv, div_le_one hp]
  have h := Set.ncard_le_ncard hs (Set.finite_range f)
  rw [Set.ncard_coe_finset] at h
  exact_mod_cast h

private theorem move_tap_le [Costs] {K : PriceModel} [Finite X] [Nonempty X]
    {d : Body K X} (hd : d.Sep) {A : Env X} {f : X → Y} (hf : A.Typed I f)
    (a b : Plane) (c : Y → ℝ)
    (hc : ∀ s : Finset Y, (s : Set Y) ⊆ Set.range f → ∑ y ∈ s, Real.exp (-c y) ≤ 1) :
    (d + Body.tap K a f).cost A ≤ (d + Body.tap K b f).cost A +
      I.width (fun r => max (temp r a - temp r b) 0) * ((∑' x, c (f x)) / Nat.card X) := by
  classical
  have h := Costs.cost_taps_le (hd.add_right (Body.tap K b f))
    hf (Finset.singleton_nonempty b) (by simp [add_assoc]) {a} c hc
  rw [Body.taps_singleton, Finset.union_comm, Finset.singleton_union,
      Sector.w_singleton, Sector.w_pair_sub, Sector.w_pair] at h
  simp only [temp_sub,temp_zero] at h
  exact (Costs.cost_mono A (hd.add_right _) ((hd.add_right _).add_right _)
    (add_le_add (Body.le_add ..) le_rfl)).trans h

end

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}
variable [Costs]

namespace Read

theorem eval_move_tap_le (hx : Γ.Assigns A x) (a b : ι → Plane)
    {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    Γ.eval (tapSeq a f : Read L A) x ≤ Γ.eval (tapSeq b f : Read L A) x +
      Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) *
          ((∑' z, c i (f i (x i z))) / Nat.card (D i))) := by
  rw [realizes_tapSeq a f hx, realizes_tapSeq b f hx, sub_add_eq_add_sub]
  refine sub_le_sub ?_ le_rfl
  rw [Ctx.price, Ctx.price, ← Asymptotic.mk_add]
  apply Asymptotic.mk_mono
  filter_upwards [Γ.sep, hx.typed hf, hc] with i hg hi hc
  simp only [Ctx.more_b, Ctx.more_A, Body.comap_tap, Function.comp_def]
  refine move_tap_le hg hi _ _ _ (fun s hs => hc s ?_)
  exact hs.trans (Set.range_comp_subset_range _ _)

theorem tapSeq_ub (a b : ι → Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (tapSeq a f : Read L A).UB (tapSeq b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) *
          Real.log (Set.range (f i)).ncard)) := by
  intro D _ _ Γ x hx
  simpa only [mean_const] using eval_move_tap_le hx a b hf
    (fun i _ => Real.log (Set.range (f i)).ncard) (.of_forall fun i => kraft_range (f i))

theorem tapSeq_bound (a b : ι → Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    (tapSeq a f : Read L A).Bound (tapSeq b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) *
          ((∑' x, c i (f i x)) / Nat.card (X i)))) := by
  intro T
  have hx := Ctx.assigns_base L A
  rw [sup_comm _ T, sup_comm (tapSeq b f) T, cost, cost,
    Ctx.eval_sup hx, Ctx.eval_sup hx, add_assoc]
  apply add_le_add le_rfl
  simpa only [id_eq, mean_prod (fun x => c _ (f _ x))] using
    eval_move_tap_le (hx.ext (Ctx.request_ext _ T.rep (fun _ => id))) a b hf c hc

theorem tap_ub (a b : Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (tap a f : Read L A).UB (tap b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) *
          Real.log (Set.range (f i)).ncard)) :=
  tapSeq_ub _ _ hf

theorem tap_bound (a b : Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    (tap a f : Read L A).Bound (tap b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) *
          ((∑' x, c i (f i x)) / Nat.card (X i)))) :=
  tapSeq_bound _ _ hf c hc

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
