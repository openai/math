module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# Absorption by a rank-one spectator

In a saturated neutral category with objects of any prescribed positive real rank,
given a small family of rank-one objects there is a common rank-one object U absorbing
each of them under tensor product (up to isomorphism).

For one X in the family, take normalized direct sums of tensor powers. Tensor over
finite lists, then take rank-ultralimit returning to the category.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Sat

open OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle] [C.ProductLength]

/-- B a sum of n powers of X times Z. Adding one more power, project onto B. -/
private theorem powers {X : C.Ob} (hX : X.rk = 1) (Z : C.Ob) (n : ℕ) :
    ∃ B : C.Ob, B.rk = n * Z.rk ∧ ∃ f, (f :ₒ Z ⊞ X * B ⟶ B) ∧ len f = B.rk := by
  induction n with
  | zero => exact ⟨0, by simp, Ob.zero (Z ⊞ X * 0) 0, by wt, by simp⟩
  | succ n ih =>
    obtain ⟨B,hB,f,hf,h⟩ := ih
    refine ⟨Z ⊞ X * B, ?_, Z.id ⊞ X.id * f, by wt, ?_⟩
    · rw [Ob.rk_plus, Ob.rk_mul, hX, hB, Nat.cast_succ]
      ring
    · rw [Arr.len_plus, Arr.len_mul, Ob.len_id, Ob.len_id, h, Ob.rk_plus, Ob.rk_mul]

/-- Approximately absorbing via an arrow of given image rank. -/
private def Weak (X U : C.Ob) (r : ℝ) :=
  ∃ f, (f :ₒ X * U ⟶ U) ∧ len f = r

variable (supply : ∀ r : ℝ, 0 < r → ∃ X : C.Ob, X.rk = r)

include supply in
private theorem single {X : C.Ob} (hX : X.rk = 1) (n : ℕ) :
    ∃ U : C.Ob, U.rk = 1 ∧ Weak X U (1 - ((n:ℝ)+1)⁻¹) := by
  obtain ⟨Z,hZ⟩ := supply (((n:ℝ)+1)⁻¹) (by positivity)
  obtain ⟨B,hB,f,hf,h⟩ := powers hX Z n
  refine ⟨Z ⊞ X * B, ?_, Z.inr (X * B) ⊚ X.id * f, by wt, ?_⟩
  · rw [Ob.rk_plus, Ob.rk_mul, hX, hB, hZ]
    field_simp
    ring
  · rw [(Z.mono_inr _).len_comp (by wt), Arr.len_mul, Ob.len_id, h, hX, hB, hZ]
    field_simp
    ring

private theorem Weak.right {X U V : C.Ob} {r : ℝ}
    (h : Weak X U r) (hr : V.rk = 1) : Weak X (U * V) r := by
  obtain ⟨f,hf,e⟩ := h
  refine ⟨f * V.id, ?_, ?_⟩
  · rw [← mul_assoc]
    wt
  · rw [Arr.len_mul, Ob.len_id, e, hr, mul_one]

private theorem Weak.left {X U V : C.Ob} {r : ℝ}
    (h : Weak X U r) (hr : V.rk = 1) : Weak X (V * U) r := by
  obtain ⟨f,hf,e⟩ := h.right hr
  refine ⟨U.swap V ⊚ f ⊚ X.id * (V.swap U), by wt, ?_⟩
  have i : (X.id * (V.swap U)).Iso := by wt
  rw [(U.iso_swap _).mono.len_comp (by wt), i.epi.len_comp (by wt), e]

include supply in
private theorem simultaneous {ι : Type} (X : ι → C.Ob) (hX : ∀ i, (X i).rk = 1)
    (n : ℕ) (s : Finset ι) :
    ∃ U : C.Ob, U.rk = 1 ∧ ∀ i ∈ s, Weak (X i) U (1 - ((n:ℝ)+1)⁻¹) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, Ob.rk_one, by simp⟩
  | insert i s _ ih =>
    obtain ⟨U,hu,f⟩ := ih
    obtain ⟨V,hv,g⟩ := single supply (hX i) n
    refine ⟨U * V, by rw [Ob.rk_mul, hu, hv, one_mul], ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact g.left hu
    · exact (f j hj).right hv

variable [UPTheory] [C.Reg]

/-- The absorbing arrows in UP. -/
private theorem up {κ : Type} {p : Ultrafilter κ}
    (X : C.Ob) (hX : X.rk = 1)
    (U : κ → C.Ob) (hU : ∀ i, (U i).rk = 1)
    {r : κ → ℝ} (hr : Tendsto r p (𝓝 1))
    (h : ∀ᶠ i in p, Weak X (U i) (r i)) :
    ∃ f, (f :ₒ UP.ob p (fun _ => X) * UP.ob p U ⟶ UP.ob p U) ∧ f.Iso := by
  have hx : UP.Fits p (fun _ => X) := ⟨1, .of_forall fun _ => hX.le⟩
  have hu : UP.Fits p U := ⟨1, .of_forall fun i => (hU i).le⟩
  rw [← UP.ob_mul hx hu]
  let f i := Classical.epsilon fun a => (a :ₒ X * U i ⟶ U i) ∧ len a = r i
  have hf : ∀ᶠ i in p, (f i :ₒ X * U i ⟶ U i) ∧ len (f i) = r i :=
    h.mono fun _ hi => Classical.epsilon_spec hi
  have hon := hf.mono fun _ hi => hi.1
  have t := UP.arr_on hon
  have hl : len (UP.arr p f) = 1 :=
    tendsto_nhds_unique (UP.arr_len (.of_on (hx.mul hu) hu hon))
      (hr.congr' (hf.mono fun _ hi => hi.2.symm))
  refine ⟨UP.arr p f, t, Arr.mono_iff_len.mpr ?_, Arr.epi_iff_len.mpr ?_⟩
  · rw [t.src, hl]
    exact tendsto_nhds_unique
      (tendsto_const_nhds.congr fun i => by rw [Ob.rk_mul, hX, hU, mul_one]) (UP.ob_rk (hx.mul hu))
  · rw [t.tgt, hl]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun i => (hU i).symm) (UP.ob_rk hu)

variable [C.Sat]

include supply

private theorem absorb_aux {ι : Type} (X : ι → C.Ob) (hX : ∀ i, (X i).rk = 1) :
    ∃ U : C.Ob, U.rk = 1 ∧ ∀ i, ∃ f, (f :ₒ X i * U ⟶ U) ∧ f.Iso := by
  classical
  let p : Ultrafilter (ℕ × Finset ι) := Ultrafilter.of (atTop ×ˢ atTop)
  have ph : (p : Filter (ℕ × Finset ι)) ≤ atTop ×ˢ atTop := Ultrafilter.of_le _
  have pf : Tendsto (@Prod.fst ℕ (Finset ι)) p atTop := tendsto_fst.mono_left ph
  have ps : Tendsto (@Prod.snd ℕ (Finset ι)) p atTop := tendsto_snd.mono_left ph
  have : FreeUl p := ⟨Prod.fst, pf⟩
  have hr : Tendsto (fun j : ℕ × Finset ι => 1 - ((j.1:ℝ)+1)⁻¹) p (𝓝 1) := by
    have hn : Tendsto (fun j : ℕ × Finset ι => (j.1:ℝ)) p atTop :=
      tendsto_natCast_atTop_atTop.comp pf
    simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub
      ((tendsto_atTop_add_const_right _ 1 hn).inv_tendsto_atTop)

  choose B hB h using fun j : ℕ × Finset ι => simultaneous supply X hX j.1 j.2
  have b := UP.ob_rk (U := p) (X := B) ⟨1, .of_forall fun i => (hB i).le⟩

  obtain ⟨R,hR⟩ := (returns_all fun i => eventually_fixed p (X i)).exists
  refine ⟨R.φ.ob (UP.ob p B), ?_, fun i => ?_⟩
  · rw [R.φ.rk_ob (R.φ.dom_all _)]
    exact tendsto_nhds_unique b (tendsto_const_nhds.congr fun i => (hB i).symm)

  obtain ⟨f,hf,fi⟩ := up (X i) (hX i) B hB hr (by
    filter_upwards [ps.eventually (eventually_ge_atTop ({i} : Finset ι))] with j hj
    exact h j i (hj (Finset.mem_singleton_self i)))
  rw [← R.ob_eq (hR i)]
  have t := R.φ.arr_on hf
  have s := R.φ.iso_arr fi (R.φ.dom_all _)
  have st := R.φ.splits.split_on (UP.ob p fun _ => X i) (UP.ob p B)
  have si := R.φ.splits.split_iso (UP.ob p fun _ => X i) (UP.ob p B)
    (R.φ.dom_all _) (R.φ.dom_all _)
  exact ⟨_, t.comp (by wt), s.comp si.inv (by wt)⟩

/-- For any small family of rank-one objects, a common rank-one spectator
absorbing on the right. -/
public theorem absorb {ι : Type*} [Small.{0} ι] (X : ι → C.Ob)
    (hX : ∀ i, (X i).rk = 1) :
    ∃ U : C.Ob, U.rk = 1 ∧ ∀ i, ∃ f, (f :ₒ X i * U ⟶ U) ∧ f.Iso := by
  let e := equivShrink.{0} ι
  obtain ⟨U,hu,h⟩ := absorb_aux supply (X ∘ e.symm) (fun _ => hX _)
  exact ⟨U,hu,fun i => by simpa using h (e i)⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Sat
