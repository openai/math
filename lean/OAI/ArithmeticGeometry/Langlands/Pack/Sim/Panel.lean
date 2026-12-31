module

public import OAI.ArithmeticGeometry.Langlands.Pack.Sim.Device
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Sensor panels

Use device watches to read a group of keys given the other, non-suppressed
positions. Generic projection over the residue field handles many stations
at once.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.Sim
open Finset Real

section
variable {F I V S : Type} [Field F] [Fintype F] [Fintype I] [AddCommGroup V]
    [Module F V] [Fintype S]

private theorem project (card : Fintype.card S < Fintype.card F)
    (B : S → (I → F) →ₗ[F] V →ₗ[F] F)
    (alive : ∀ s w, w ≠ 0 → ∃ v, B s w v ≠ 0) :
    ∃ r : I → V, ∀ s, Function.Bijective (fun w i ↦ B s w (r i)) := by
  classical
  suffices h : ∀ t : Finset I, ∃ r : I → V,
      ∀ s (b : I → F), ∃ w, ∀ i ∈ t, B s w (r i) = b i by
    obtain ⟨r,hr⟩ := h univ
    refine ⟨r,fun s ↦ Finite.surjective_iff_bijective.mp fun b ↦ ?_⟩
    obtain ⟨w,hw⟩ := hr s b
    exact ⟨w,funext fun i ↦ hw i (mem_univ _)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨0,fun _ _ ↦ ⟨0,by simp⟩⟩
  | @insert i t hi ih =>
    obtain ⟨r,hr⟩ := ih
    have hole (s) : ∃ w, w ≠ 0 ∧ ∀ j ∈ t, B s w (r j) = 0 := by
      have hc : Fintype.card (t → F) < Fintype.card (I → F) := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe]
        apply pow_lt_pow_right₀ Fintype.one_lt_card
        rw [← card_univ]
        exact card_lt_card ⟨subset_univ _, fun h ↦ hi (h (mem_univ i))⟩
      obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun w (j : t) ↦ B s w (r j)) hc
      exact ⟨x-y,sub_ne_zero.mpr ne,fun j hj ↦ by
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
        exact congrFun e ⟨j,hj⟩⟩
    choose w hw null using hole
    let p s := LinearMap.ker (B s (w s))
    have hp (s) : p s ≠ ⊤ := by
      obtain ⟨v,hv⟩ := alive s _ (hw s)
      intro he
      have : v ∈ p s := by rw [he]; trivial
      exact hv this
    obtain ⟨v,-,hv⟩ := Set.exists_of_ssubset
      (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt univ p hp (by
        rw [card_univ, ENat.card_eq_coe_fintype_card]
        exact_mod_cast card))
    refine ⟨Function.update r i v,fun s b ↦ ?_⟩
    have vn : B s (w s) v ≠ 0 :=
      fun e ↦ hv (Set.mem_iUnion₂_of_mem (mem_univ s) e)
    obtain ⟨x,hx⟩ := hr s b
    refine ⟨((b i - B s x v) / B s (w s) v) • w s + x,fun j hj ↦ ?_⟩
    rw [map_add,map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases mem_insert.mp hj with rfl | hj
    · rw [Function.update_self, div_mul_cancel₀ _ vn, sub_add_cancel]
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi), null _ _ hj,
        mul_zero, zero_add, hx _ hj]

private theorem query (card : Fintype.card S < Fintype.card F)
    (e : S → I → V →ₗ[F] F)
    (rich : ∀ s i, ∃ v, e s i v = 1 ∧ ∀ j ≠ i, e s j v = 0) :
    ∃ r : I → V, ∀ s, Function.Bijective
      (fun (w : I → F) i ↦ ∑ j, w j * e s j (r i)) := by
  let B (s) : (I → F) →ₗ[F] V →ₗ[F] F :=
    ∑ j, (LinearMap.proj j).smulRight (e s j)
  have eq (s w v) : B s w v = ∑ j, w j * e s j v := by
    simp [B,LinearMap.sum_apply]
  simp_rw [← eq]
  apply project card
  intro s w hw
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  obtain ⟨v,one,zero⟩ := rich s i
  refine ⟨v,?_⟩
  rw [eq, sum_eq_single_of_mem i (mem_univ _)
    (fun j _ ne ↦ by rw [zero j ne,mul_zero]), one,mul_one]
  exact hi
end

private theorem perm_digits {p : ℕ} [NeZero p] {I : Type} [Fintype I]
    (m : I → I → ZMod p)
    (h : Function.Bijective (fun (w : I → ZMod p) i ↦ ∑ j, w j * m i j)) :
    ∃ e : Equiv.Perm (I → Fin p), e 0 = 0 ∧ ∀ w i,
      cell (e w i) = ZMod.toAddCircle (N := p) (∑ j, (w j).val * m i j) := by
  let enc : (I → Fin p) ≃ (I → ZMod p) :=
    { toFun := fun w i ↦ (w i).val
      invFun := fun w i ↦ ⟨(w i).val, ZMod.val_lt _⟩
      left_inv := fun w ↦ funext fun i ↦ Fin.ext (ZMod.val_natCast_of_lt (w i).isLt)
      right_inv := fun w ↦ funext fun i ↦ ZMod.natCast_zmod_val _ }
  let e := enc.trans ((Equiv.ofBijective _ h).trans enc.symm)
  have eq (w i) : (e w i).val = (∑ j, (w j).val * m i j).val := rfl
  refine ⟨e,?_,fun w i ↦ ?_⟩
  · ext i; simp [eq]
  · rw [cell, eq, ZMod.toAddCircle_apply]

namespace Device

variable {X K Y : Type} [NormedField K] {b : PhaseBase K} {d : Device K X} [Fintype X]
  {η G : ℝ}

/-- The injection of external digits to the slots. -/
def slot {J I B : Type} (key : J → X) (e : I ≃ J × B) :
    I → X × B := Prod.map key id ∘ e

private theorem word_bound (h : d.Valid η G) (θ a : K)
    (v : X × d.Copy → ZMod d.radix)
    (read : ∀ i, dist (b (θ * (a * d.coef i))) (ZMod.toAddCircle (v i)) ≤ exp (-20*d.g))
    (w w' : d.Word) :
    dist (b (θ * (a * (d.shift w - d.shift w'))))
      (ZMod.toAddCircle (N := d.radix) (∑ i, ((w i).val - ((w' i).val : ZMod d.radix)) * v i))
      ≤ exp (-18*d.g) := by
  let n i : ℤ := (w i).val - (w' i).val
  have e : θ * (a * (d.shift w - d.shift w')) =
      ∑ i, n i • (θ * (a * d.coef i)) := by
    rw [shift, shift, ← sum_sub_distrib, mul_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [zsmul_eq_mul]
    unfold n
    push_cast
    ring
  have z (i) : ((w i).val - ((w' i).val : ZMod d.radix)) * v i = n i • v i := by
    simp [n,zsmul_eq_mul]
  simp_rw [e,z,map_sum,map_zsmul]
  apply (dist_sum_sum_le ..).trans
  calc
    _ ≤ ∑ _i : X × d.Copy, exp d.g * exp (-20*d.g) := by
      apply sum_le_sum
      intro i _
      rw [dist_eq_norm, ← smul_sub, exp_g]
      apply (norm_zsmul_le ..).trans
      apply mul_le_mul _ (by simpa [dist_eq_norm] using read i) (norm_nonneg _) (by positivity)
      change |(n i : ℝ)| ≤ d.radix
      exact_mod_cast show |n i| ≤ (d.radix : ℤ) by unfold n; rw [abs_le]; omega
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
      have hg : d.g ≤ exp d.g := by linarith [add_one_le_exp d.g]
      apply (mul_le_mul_of_nonneg_right (h.cap.trans hg) (by positivity)).trans
      rw [← exp_add d.g, ← exp_add, exp_le_exp]
      linarith

variable {C F : Type} [Field C] [AddCommGroup F] [Module C F]

/-- A key column list is free modulo D. -/
def FreeMod {J : Type} [Fintype J] (D : Submodule C F) (v : J → F) : Prop :=
  ∀ c : J → C, (∑ j, c j • v j) ∈ D → c = 0

theorem FreeMod.peek {J : Type} [Fintype J] {D : Submodule C F} {v : J → F}
    (h : FreeMod D v) (j : J) :
    ∃ f : F →ₗ[C] C, f (v j) = 1 ∧ (∀ k ≠ j, f (v k) = 0) ∧
      (∀ x ∈ D, f x = 0) := by
  have ind : LinearIndependent C (D.mkQ ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simp only [Function.comp_apply, ← map_smul, ← map_sum] at hc
    apply congrFun (h c ?_) i
    exact (Submodule.Quotient.mk_eq_zero _).mp hc
  obtain ⟨f,one,zero⟩ := picker ind j
  refine ⟨f.comp D.mkQ,one,zero,fun x hx ↦ ?_⟩
  have hx' : D.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
  rw [LinearMap.comp_apply,hx',map_zero]

/-- Using a sensor panel. -/
theorem Watches.panel [Fintype Y] {a : Y → K} {v : Y × X → F} {budget : ℝ}
    (watch : d.Watches b C a v budget) (valid : d.Valid η G)
    {I J : Type} [Fintype I] [Fintype J] (D : Submodule C F)
    (key : J → X) (inj : Function.Injective key)
    (e : I ≃ J × d.Copy) (stations : Set Y)
    (free : ∀ y ∈ stations, FreeMod D (fun j ↦ v (y, key j))) :
    ∃ θ : I → K, (∀ i, ‖θ i‖ ≤ exp budget) ∧
      (∀ y (w w' : d.Word), (∀ z, w z ≠ w' z → v (y,z.1) ∈ D) → ∀ i,
        dist (b (θ i * (a y * (d.shift w - d.shift w')))) 0 ≤ exp (-18*d.g)) ∧
      ∀ y ∈ stations, ∃ p : Equiv.Perm (I → Fin d.radix), p 0 = 0 ∧
        ∀ (w w' : d.Word), (∀ z, w z ≠ w' z → z.1 ∉ Set.range key → v (y,z.1) ∈ D) → ∀ i,
          dist (b (θ i * (a y * (d.shift w - d.shift w'))))
            (cell (p (w ∘ slot key e) i) - cell (p (w' ∘ slot key e) i)) ≤ exp (-18*d.g) := by
  classical
  obtain ⟨card,rows,rich,read⟩ := watch
  -- Rows suppressing D.
  let V : Submodule (ZMod d.radix) (Y × X → d.Copy → ZMod d.radix) :=
    { carrier := {r | r ∈ rows ∧ ∀ z, v z ∈ D → ∀ k, r z k = 0}
      zero_mem' := ⟨rows.zero_mem, by simp⟩
      add_mem' := fun hr hs ↦ ⟨rows.add_mem hr.1 hs.1,fun z hz k ↦ by
        simp [hr.2 z hz k, hs.2 z hz k]⟩
      smul_mem' := fun c _ hr ↦ ⟨rows.smul_mem c hr.1, fun z hz k ↦ by
        simp [hr.2 z hz k]⟩ }
  let eval (s : stations) (i : I) : V →ₗ[ZMod d.radix] ZMod d.radix :=
    { toFun := fun r ↦ r.val (s,key (e i).1) (e i).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have peak (s : stations) (i : I) :
      ∃ r, eval s i r = 1 ∧ ∀ j ≠ i, eval s j r = 0 := by
    obtain ⟨f,one,zero,kill⟩ := (free s s.property).peek (e i).1
    obtain ⟨r,hr,h⟩ := rich f (e i).2
    have hr' : r ∈ V := ⟨hr,fun z hz ↦ (h z).1 (kill _ hz)⟩
    have ok := (h _).2 one
    refine ⟨⟨r,hr'⟩,ok.1,fun j ne ↦ ?_⟩
    change r (s.val,key (e j).1) (e j).2 = 0
    by_cases t : (e j).1 = (e i).1
    · rw [t]
      exact ok.2 _ (fun u ↦ ne (e.injective (Prod.ext t u)))
    · exact (h _).1 (zero _ t) _
  have hc : Fintype.card stations < Fintype.card (ZMod d.radix) := by
    rw [ZMod.card]
    exact lt_of_le_of_lt (Fintype.card_subtype_le _) card
  obtain ⟨r,bij⟩ := query hc eval peak
  choose θ cost phase using fun i ↦ read (r i).val (r i).property.1
  let row i y (z : X × d.Copy) := (r i).val (y,z.1) z.2
  have vanish (y) (w w' : d.Word) (i z) (h : w z ≠ w' z → v (y,z.1) ∈ D) :
      ((w z).val - ((w' z).val : ZMod d.radix)) * row i y z = 0 := by
    by_cases t : w z = w' z
    · rw [t,sub_self,zero_mul]
    · exact mul_eq_zero_of_right _ ((r i).property.2 _ (h t) _)
  have bound (i y) := word_bound valid (θ i) (a y) (row i y)
    (fun z ↦ phase i y z.1 z.2)
  refine ⟨θ,cost,?_,?_⟩
  · intro y w w' hw i
    have t := bound i y w w'
    rwa [sum_eq_zero (fun z _ ↦ vanish y w w' i z (hw z)),map_zero] at t
  intro y hy
  have hs : Function.Injective (slot key e) := by
    intro i j h
    have h' := congrArg Prod.snd h
    exact e.injective (Prod.ext (inj (congrArg Prod.fst h)) h')
  obtain ⟨p,p0,cell⟩ := perm_digits (fun i j ↦ row i y (slot key e j)) (bij ⟨y,hy⟩)
  refine ⟨p,p0,fun w w' hw i ↦ ?_⟩
  rw [cell,cell, ← map_sub, ← sum_sub_distrib]
  let t z := ((w z).val - ((w' z).val : ZMod d.radix)) * row i y z
  rw [Fintype.sum_of_injective (slot key e) hs _ t]
  · exact bound i y w w'
  · rintro ⟨x,k⟩ ne
    refine vanish y w w' i _ (fun h ↦ hw _ h ?_)
    rintro ⟨j,hj⟩
    change key j = x at hj
    subst x
    exact ne ⟨e.symm (j,k), by simp [slot]⟩
  · intro j
    rw [← sub_mul]; rfl

end Device
end OAI.ArithmeticGeometry.Langlands.Pack.Sim
