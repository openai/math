module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Følner windows for averaging tapes
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly

open Finset Filter
open scoped Topology

noncomputable section
open scoped Classical

/-- The generated translation lattice in a basis. Choose a cube;
all but a bounded number of layers along the faces stay inside. -/
private lemma cube {ι G : Type*} [Finite ι] [AddCommGroup G] [IsAddTorsionFree G]
    (d : ι → G) {ε : ℝ} (hε : 0 < ε) :
    ∃ E C : Finset G, E.Nonempty ∧ C ⊆ E ∧
      (∀ y ∈ E, y ∈ Submodule.span ℤ (Set.range d)) ∧
      (∀ x ∈ C, ∀ i, x + d i ∈ E) ∧ (E.card : ℝ) ≤ (1+ε)*C.card := by
  let D := Submodule.span ℤ (Set.range d)
  have : Module.Finite ℤ D := Module.Finite.span_of_finite _ (Set.finite_range d)
  let e := (Module.finBasis ℤ D).equivFun
  let k := Module.finrank ℤ D
  let j : (Fin k → ℤ) ↪ G := ⟨fun x => (e.symm x : G),
    fun _ _ h => e.symm.injective (Subtype.ext h)⟩
  let r (i) : D := ⟨d i, Submodule.subset_span ⟨i,rfl⟩⟩
  obtain ⟨m,hm⟩ := (Set.finite_range
    (fun x : ι × Fin k => (e (r x.1) x.2).natAbs)).bddAbove
  have ht : Tendsto (fun n : ℕ => (1 + (2:ℝ)*m/(n+1))^k) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
      ((2:ℝ)*m)).const_add 1).pow k
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  let E := Fintype.piFinset (fun _ : Fin k => Icc (-(m : ℤ)) ((n : ℤ)+m))
  let C := Fintype.piFinset (fun _ : Fin k => Icc (0 : ℤ) n)
  refine ⟨E.map j, C.map j, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨_, mem_map.mpr ⟨0, Fintype.mem_piFinset.mpr (fun _ => mem_Icc.mpr (by simp; omega)), rfl⟩⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    refine mem_map.mpr ⟨y, Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr ?_), rfl⟩
    have := mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
    omega
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact (e.symm y).2
  · intro x hx i
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    refine mem_map.mpr ⟨y + e (r i), Fintype.mem_piFinset.mpr (fun t => mem_Icc.mpr ?_), ?_⟩
    · have := mem_Icc.mp (Fintype.mem_piFinset.mp hy t)
      have b : (e (r i) t).natAbs ≤ m := hm ⟨(i,t),rfl⟩
      rw [Pi.add_apply]
      omega
    · simp [j,r]
  · simp [E,C, Fintype.card_piFinset, Int.card_Icc]
    rw [show ((n : ℤ)+m+1+m).toNat = n+1+2*m by omega]
    push_cast
    rw [← div_le_iff₀ (by positivity), ← div_pow, add_div, div_self (by positivity)]
    exact hn.le

@[expose] public section

abbrev Index (ι : Type) := ℕ × Finset {P : Pole // P.IsPin} × Finset ι

variable {ι : Type}

/-- Requested width clamped from above. -/
def small (t : Index ι) (w : ℝ) : ℝ := min w (t.1 : ℝ)

def err (t : Index ι) : ℝ := 1 / (t.1 + 1 : ℝ)

structure Window (t : Index ι) where
  W : ℕ
  pos : 0 < W

  E : Type
  [ne : Nonempty E]
  [fin : Fintype E]
  /-- Interior cells; all except vanishing fraction. -/
  core : Finset E
  card_le : (Fintype.card E : ℝ) ≤ (1 + err t) * core.card

  prior : ℝ → E → Pole
  big (w : ℝ) (e : E) : 0 ≤ prior w e
  pin (w : ℝ) (e : E) : (prior w e).IsPin
  width (w : ℝ) (e : E) : (prior w e).width = W - small t w
  inj (w : ℝ) : Function.Injective (prior w)
  step {p} (hp : p ∈ t.2.1) {w v : ℝ}
      (h : small t v = small t w + p.val.width)
      {e} (he : e ∈ core) :
    ∃ f, prior w e = prior v f + p.val

attribute [instance] Window.ne Window.fin

theorem exists_window (t : Index ι) : Nonempty (Window t) := by
  let P := Pole.atBase (.finite (ratPlace ⟨2, Nat.prime_two⟩))
  have hp : P.IsPin := Pole.isPin_atBase _
  have hw : P.width = 1 := Pole.width_atBase _
  let d := fun i : t.2.1 => i.1.1.width • P - i.1.1
  have : IsAddTorsionFree Pole := ⟨fun n h x y e =>
    smul_right_injective _ (Nat.cast_ne_zero (R := ℝ) |>.mpr h)
      (by simpa only [Nat.cast_smul_eq_nsmul] using e)⟩
  obtain ⟨E,C,he,sub,span,hit,hnum⟩ := cube d (show 0 < err t by unfold err; positivity)
  have valid x (hx : x ∈ E) : x.IsPin ∧ x.width = 0 :=
    Submodule.span_induction (p := fun x _ => x.IsPin ∧ x.width = 0)
      (by rintro _ ⟨i,rfl⟩; exact ⟨(hp.smul _).sub i.1.2, by simp [d,hw]⟩)
      ⟨.zero,by simp⟩
      (fun _ _ _ _ hu hv => ⟨hu.1.add hv.1,by simp [hu.2,hv.2]⟩)
      (fun a u _ hu => by
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact ⟨hu.1.smul _,by simp [hu.2]⟩)
      (span x hx)
  let B := E.sup' he (fun x => x⁻)
  have pin : B.IsPin := sup'_induction _ _ (fun _ h _ h' => h.sup h')
    (fun x hx => (valid x hx).1.neg.sup .zero)
  obtain ⟨W,hW⟩ := exists_nat_gt (max 0 (B.width + t.1))
  obtain ⟨pos,large⟩ := max_lt_iff.mp hW
  let A := B + (W - B.width) • P
  let f : C ↪ E := ⟨fun x => ⟨x, sub x.2⟩, fun _ _ h =>
    Subtype.ext (congrArg (fun x : E => x.val) h)⟩
  have : Nonempty ↥E := he.to_subtype
  refine ⟨{
    W := W
    pos := by exact_mod_cast pos
    E := ↥E
    core := univ.map f
    card_le := by simpa
    prior := fun w e => A - small t w • P + e.val
    big := ?_
    pin := fun w e => ((pin.add (hp.smul _)).sub (hp.smul _)).add (valid _ e.2).1
    width := ?_
    inj := fun _ _ _ h => Subtype.ext (add_left_cancel h)
    step := ?_
  }⟩
  · intro w e
    rw [← neg_le_iff_add_nonneg]
    refine le_trans (show -e.val ≤ B from le_sup_left.trans (le_sup' (fun x => x⁻) e.2)) ?_
    rw [le_sub_iff_add_le]
    exact add_le_add le_rfl (smul_le_smul_of_nonneg_right
      ((min_le_right _ _).trans (le_sub_iff_add_le'.mpr large.le)) (Pole.atBase_nonneg _))
  · intro w e
    simp [A,hw,(valid _ e.2).2]
  · intro q hq w v hv e he'
    obtain ⟨x,_,rfl⟩ := mem_map.mp he'
    refine ⟨⟨_,hit x x.2 ⟨q,hq⟩⟩, ?_⟩
    simp only [hv,add_smul, f, d, Function.Embedding.coeFn_mk]
    abel

def route : Ultrafilter (Index ι) := Ultrafilter.of atTop

abbrev net (ι) : Filter (Index ι) := (@route ι)

theorem eventually_ge (j : Index ι) : ∀ᶠ i in net ι, j ≤ i :=
  Ultrafilter.of_le _ (eventually_ge_atTop j)

theorem tendsto_stage : Tendsto Prod.fst (net ι) atTop :=
  tendsto_atTop.2 fun k => (eventually_ge (k,∅,∅)).mono fun _ h => h.1

theorem eventually_axis (j : ι) : ∀ᶠ i in net ι, j ∈ i.2.2 :=
  (eventually_ge (0,∅,{j})).mono fun _ h => h.2.2 (mem_singleton_self _)

theorem eventually_has {P : Pole} (hp : P.IsPin) :
    ∀ᶠ i in net ι, (⟨P,hp⟩ : {P : Pole // P.IsPin}) ∈ i.2.1 :=
  (eventually_ge (0,{⟨P,hp⟩},∅)).mono fun _ h => h.2.1 (mem_singleton_self _)

theorem eventually_small (w : ℝ) : ∀ᶠ i in net ι, small i w = w := by
  filter_upwards [(tendsto_natCast_atTop_atTop.comp tendsto_stage).eventually
    (eventually_ge_atTop w)] with i hi
  exact min_eq_left hi

theorem tendsto_err : Tendsto (fun i => err i) (net ι) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_stage

theorem tendsto_core (Ω : ∀ i : Index ι, Window i) :
    Tendsto (fun i => ((Ω i).core.card : ℝ) / Fintype.card (Ω i).E) (net ι) (𝓝 1) := by
  have h : Tendsto (fun i => 1 / (1 + err i)) (net ι) (𝓝 1) := by
    simpa only [add_zero, div_one] using! tendsto_const_nhds (x := (1 : ℝ)) |>.div
      (tendsto_err (ι := ι) |>.const_add 1) (by simp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
  · intro i
    rw [div_le_div_iff₀ (by unfold err; positivity) (by positivity), one_mul, mul_comm]
    exact (Ω i).card_le
  · intro i
    rw [div_le_one (by positivity)]
    exact Nat.cast_le.mpr (card_le_univ _)

/-- Almost-everywhere interior matching, phrased to use equality of priors to
avoid coordinate calculations in assembly. -/
theorem eventually_step (Ω : ∀ i : Index ι, Window i)
    {w v : ℝ} {P : Pole} (hp : P.IsPin)
    (eqn : v = w + P.width) :
    ∀ᶠ i in net ι, ∀ e ∈ (Ω i).core,
      ∃ f, (Ω i).prior w e = (Ω i).prior v f + P := by
  filter_upwards [eventually_small w, eventually_small v, eventually_has hp] with i h₁ h₂ h₃
  intro e he
  exact (Ω i).step h₃ (by simpa only [h₁,h₂] using eqn) he

end

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly
