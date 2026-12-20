module
public import OAI.NumberTheory.BSD.RADCOM.C02.Mark
public import OAI.NumberTheory.HeckeWeil.G.Route

/-!
# Algebra of gates with extra legs

Tactics patterned after `OAI.NumberTheory.HeckeWeil.G.Route`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR Mark Layout
variable {F : Frame} {τ : Type}
local notation "𝓡" => Mark.frame F τ

abbrev rowOnly {A B : F} (g : A ⟶ᵍ B) (L : Layout τ) :=
  g ⌣ₘ Hom.refl L
abbrev bend (A : F) {L M : Layout τ} (h : Hom L M) :=
  F.id A ⌣ₘ h

section
variable {L M : Layout τ}

theorem forallAppend (p : (L ++ₗ M).idx → Prop) :
    (∀ i, p i) ↔ (∀ i, p (.inl i)) ∧ (∀ j, p (.inr j)) :=
  Sum.forall

@[simp] lemma refl_append : (Hom.refl L).append (Hom.refl M) = Hom.refl (L ++ₗ M) := by
  apply Hom.ext; rintro (_|_) <;> rfl

end

section
variable [Copies F]

theorem forallWrite (I : Slots) (ω : F.Ω) (p : F.L (F.copy I) ω → Prop) :
    (∀ a, p a) ↔ ∀ i, p (F.write I ω i) :=
  (F.write I ω).surjective.forall

lemma eval_inv_perm (I J : Slots) (e : I ≃ J) (ω : F.Ω) (j : J) :
    F.eval (F.perm I J e)⁻¹ᵍ ω (F.write J ω j) = F.write I ω (e.symm j) :=
  F.eval_inv_of _ (by simp)

lemma eval_inv_fuse (I J : Slots) (ω : F.Ω) (p : I.prod J) :
    F.eval (F.fuse I J)⁻¹ᵍ ω (F.write (I.prod J) ω p) =
      F.pack (F.write I ω p.1, F.write J ω p.2) :=
  F.eval_inv_of _ (by simp)

lemma eval_inv_ctrl (I : Slots) {A B : F} (g : I → (A ⟶ᵍ B)) (ω : F.Ω) (i : I) (b) :
    F.eval (F.ctrl I g)⁻¹ᵍ ω (F.pack (F.write I ω i, b)) =
      F.pack (F.write I ω i, F.eval (g i)⁻¹ᵍ ω b) :=
  F.eval_inv_of _ (by simp)

end

theorem equal {A B : 𝓡} (g h : A ⟶ᵍ B) (e :
    (∀ ω x, F.eval g.1 ω x = F.eval h.1 ω x) ∧
    (∀ i, g.2.e i = h.2.e i)) :
    g = h :=
  Prod.ext (F.faithful e.1) (Hom.ext _ _ e.2)

lemma reg₁ (A : F) (L : Layout τ) : (A ⌢ₘ L).1 = A := rfl
lemma reg₂ (A : F) (L : Layout τ) : (A ⌢ₘ L).2 = L := rfl
lemma gate₁ {A B : F} {L M : Layout τ} (g : A ⟶ᵍ B) (h : Hom L M) :
    (g ⌣ₘ h).1 = g := rfl
lemma gate₂ {A B : F} {L M : Layout τ} (g : A ⟶ᵍ B) (h : Hom L M) :
    (g ⌣ₘ h).2 = h := rfl
lemma unit₁ : (Mark.frame F τ).unit.1 = F.unit := rfl
lemma unit₂ : (Mark.frame F τ).unit.2 = empty := rfl

lemma array₁ [Copies F] (I : Slots) (A : 𝓡) : (I ▤ A).1 = F.copy I ▣ A.1 := rfl
lemma array₂ [Copies F] (I : Slots) (A : 𝓡) : (I ▤ A).2 = A.2 := rfl

section

open Lean

/-- Simplify label computations. -/
scoped syntax "mark_simp" (" [" Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| mark_simp $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| simp [reg₁, reg₂, gate₁, gate₂, unit₁, unit₂, array₁, array₂,
      rowOnly, bend, arrayZip, arrayMap, arrayAssoc, arrayPerm, arrayFuse,
      Frame.shuffle,
      Frame.forall_pack, Frame.forall_dot, forallWrite,
      eval_inv_perm, eval_inv_ctrl, eval_inv_fuse,
      forallAppend, $args,*])

/-- Verify a marked gate equality by chasing labels. -/
scoped syntax "mark_chase" (" [" Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| mark_chase $[[$args,*]]?) =>
    `(tactic|
      (apply equal
       mark_simp $[[$args,*]]?))

/-- Variant of HW's `reroute`. -/
scoped syntax "mark_via" (ppSpace colGt term)?
  (" using " "[" Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| mark_via $[$g]? $[using [$args,*]]?) => do
    let g ← match g with
      | some x => pure x
      | none => `(Frame.id _ _)
    `(tactic|
      refine Route.changeGate $g (by mark_chase $[[$args,*]]?) ?_)

end

/-- Swap first two factors. -/
abbrev cross (A B C : F) : (A ▣ B ▣ C) ⟶ᵍ (B ▣ A ▣ C) :=
  (F.assoc ..)⁻¹ᵍ ≫ᵍ F.swap _ _ ⊠ᵍ F.id _ ≫ᵍ F.assoc ..

section

variable [Copies F]

def arrayCross (I J : Slots) (A : 𝓡) : (I ▤ J ▤ A) ⟶ᵍ (J ▤ I ▤ A) :=
  rowOnly (cross _ _ _) _

lemma cross_gate (I J : Slots) (A : 𝓡) :
    arrayCross I J A =
      arrayFuse I J A ≫ᵍ arrayPerm _ _ A (Equiv.prodComm ..) ≫ᵍ (arrayFuse J I A)⁻¹ᵍ := by
  mark_chase [arrayCross, cross]
  intro _ _ _
  rw [Copies.eval_perm, eval_inv_fuse]
  rfl

/-- Move array to front. -/
def float (I : Slots) (A B : 𝓡) : (A ▣ I ▤ B) ⟶ᵍ (I ▤ A ▣ B) :=
  rowOnly (cross _ _ _) _

lemma float_gate (I : Slots) (A B : 𝓡) :
    float I A B =
      (Mark.frame F τ).swap _ _ ≫ᵍ arrayAssoc I B A ≫ᵍ
        arrayMap I ((Mark.frame F τ).swap _ _) := by
  mark_chase [float, cross]

open Loose Web
variable {A B : Mark.frame F τ} {W : Web (Mark.frame F τ)} [Lat W] [Loose W]

lemma cross_stack (I J : Slots) (x : I → J → W A) :
    arrayCross I J A ▷ᵍ lstk I (fun i => lstk J (x i)) =
      lstk J (fun j => lstk I (fun i => x i j)) := by
  rw [cross_gate, act_seq, act_seq, fuse_lstk, perm_lstk,
    inv_act_eq_iff, fuse_lstk]
  rfl

lemma float_stack (I : Slots) (x : W A) (y : I → W B) :
    float I A B ▷ᵍ (x ⊗ᵍ lstk I y) =
      lstk I (fun i => x ⊗ᵍ y i) := by
  rw [float_gate, act_seq, act_seq, act_swap, lstk_ten, act_lstk]
  simp

lemma float_mix (I : Slots) (g : I.GLQ) (x : W A) (y : W (I ▤ B)) :
    lmix I g (float I A B ▷ᵍ (x ⊗ᵍ y)) =
      float I A B ▷ᵍ (x ⊗ᵍ lmix I g y) := by
  rw [float_gate]
  simp only [act_seq, act_swap, lmix_act, lmix_ten]

lemma dist_lstk_le (I : Slots) (x y : I → W A) {d : ℝ}
    (h : ∀ i, dist (x i) (y i) ≤ d) :
    dist (lstk I x) (lstk I y) ≤ d := by
  have hI : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : 0 ≤ d := dist_nonneg.trans (h (Classical.choice I.ne))
  apply le_of_sq_le_sq _ hd
  rw [dist_lstk, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _i : I, d ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ dist_nonneg (h i) _
    _ = _ := by simp [mul_comm]

lemma dist_lstk_eq (I : Slots) (x y : I → W A) (d : ℝ)
    (h : ∀ i, dist (x i) (y i) = d) :
    dist (lstk I x) (lstk I y) = d := by
  have hI : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : 0 ≤ d := dist_nonneg.trans_eq (h (Classical.choice I.ne))
  apply (sq_eq_sq₀ dist_nonneg hd).mp
  rw [dist_lstk, div_eq_iff (by positivity)]
  simp [h, mul_comm]

@[fun_prop] lemma continuous_lstk (I : Slots) :
    Continuous (lstk I (W := W) (A := A)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  exact dist_lstk_le _ _ _ (dist_le_pi_dist x y)

@[fun_prop] lemma continuous_lmix (I : Slots) (g : I.GLQ) :
    Continuous (lmix I (W := W) (A := A) g) :=
  (isometry_iff_dist_eq.mpr (dist_lmix I g)).continuous

lemma lstk_mono (I : Slots) : Monotone (lstk I (W := W) (A := A)) := by
  intro x y h
  rw [← inf_eq_left, ← lstk_inf]
  simp [fun i => inf_eq_left.mpr (h i)]

lemma lstk_zero (I : Slots) : lstk I (fun _ => (0 : W A)) = 0 := by
  simp [lstk_const]

lemma lstk_anchor (I : Slots) (t : ℝ) :
    lstk I (fun _ => (anchor t : W A)) = anchor t := by
  rw [anchor, lstk_shift, lstk_zero]; rfl

def mixOrd (I : Slots) (g : I.GLQ) : W (I ▤ A) ≃o W (I ▤ A) where
  toFun := lmix I g
  invFun := lmix I g.symm
  left_inv x := by rw [← lmix_trans]; simp [lmix_id]
  right_inv x := by rw [← lmix_trans]; simp [lmix_id]
  map_rel_iff' := by
    intro x y
    change lmix I g x ≤ lmix I g y ↔ _
    rw [← inf_eq_left, ← lmix_inf, ← dist_eq_zero, dist_lmix, dist_eq_zero, inf_eq_left]

lemma lmix_sup (I : Slots) (g : I.GLQ) (x y : W (I ▤ A)) :
    lmix I g (x ⊔ y) = lmix I g x ⊔ lmix I g y :=
  map_sup (mixOrd I g) x y

lemma lmix_anchor (I : Slots) (g : I.GLQ) (t : ℝ) :
    lmix I g (anchor t : W (I ▤ A)) = anchor t := by
  rw [← lstk_anchor, lmix_const]

lemma finitely_capped {X : Type*} [ShiftLat X] {ι : Type*} [Finite ι]
    {x : ι → X} (h : ∀ i, Capped (x i)) :
    ∃ a b, (∀ i, anchor a ≤ x i) ∧ (∀ i, x i ≤ anchor b) := by
  choose lo hi hlo hhi using h
  obtain ⟨a, ha⟩ := (Set.finite_range lo).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range hi).bddAbove
  exact ⟨a, b,
    fun i => le_trans (ShiftLat.monotone_shift _ (ha ⟨i,rfl⟩)) (hlo i),
    fun i => le_trans (hhi i) (ShiftLat.monotone_shift _ (hb ⟨i,rfl⟩))⟩

lemma capped_lstk (I : Slots) {x : I → W A} (h : ∀ i, Capped (x i)) :
    Capped (lstk I x) := by
  obtain ⟨a,b,ha,hb⟩ := finitely_capped h
  refine ⟨a,b,?_,?_⟩
  · rw [← lstk_anchor]; exact lstk_mono I ha
  · rw [← lstk_anchor]; exact lstk_mono I hb

lemma capped_lmix (I : Slots) (g : I.GLQ) {x : W (I ▤ A)} (h : Capped x) :
    Capped (lmix I g x) := by
  obtain ⟨a,b,ha,hb⟩ := h
  refine ⟨a,b,?_,?_⟩
  · rw [← lmix_anchor I g]; exact (mixOrd I g).monotone ha
  · rw [← lmix_anchor I g]; exact (mixOrd I g).monotone hb

lemma mask_induction {X : Type*} [WBT X] {I : Slots}
    (p : (I → X) → Prop)
    (pc : ∀ t, p (fun _ => t))
    (pa : ∀ t : I → ℝ, p (fun i => anchor (t i)))
    (pi : ∀ x y, p x → p y → p (fun i => x i ⊓ y i))
    (ps : ∀ x y, p x → p y → p (fun i => x i ⊔ y i))
    (cl : IsClosed {x | p x})
    (x : I → X) (hx : ∀ i, Tight (x i)) : p x := by
  classical
  refine closure_minimal (s := Set.pi Set.univ (fun _ => {y | Capped y})) ?_ cl ?_
  · intro y hy
    obtain ⟨a,b,ha,hb⟩ := finitely_capped (x := y) fun i => hy i (Set.mem_univ i)
    have m (s : Finset I) : p fun i => if i ∈ s then y i else anchor a := by
      induction s using Finset.induction_on with
      | empty => simpa using pc (anchor a)
      | @insert i s his ih =>
        have h := ps _ _ ih (pi _ _ (pc (y i)) (pa (fun j => if j = i then b else a)))
        convert h using 1
        funext j
        by_cases eji : j = i
        · subst j; simp [his, ha i, hb i]
        · by_cases hj : j ∈ s <;> simp [eji, hj, ha i, ha j]
    change p y
    simpa using m Finset.univ
  · rw [closure_pi_set]
    exact fun i _ => hx i

lemma cross_const (I J : Slots) (x : W (I ▤ A)) :
    arrayCross J I A ▷ᵍ lstk J (fun _ => x) =
      arrayMap I (arrayZip J A) ▷ᵍ float I _ _ ▷ᵍ (0 ⊗ᵍ x) := by
  rw [lstk_const, ← act_seq, ← act_seq]
  congr 1
  mark_chase [arrayCross, float]

lemma cross_mix [AllTight W] (I J : Slots) (g : I.GLQ) (x : J → W (I ▤ A)) :
    lmix I g (arrayCross J I A ▷ᵍ lstk J x) =
      arrayCross J I A ▷ᵍ lstk J (fun j => lmix I g (x j)) := by
  refine mask_induction (fun z =>
    lmix I g (arrayCross J I A ▷ᵍ lstk J z) =
      arrayCross J I A ▷ᵍ lstk J (fun j => lmix I g (z j))) ?_ ?_ ?_ ?_ ?_ x
      (fun j => AllTight.tight _)
  · intro t
    rw [cross_const, cross_const, lmix_act, float_mix]
  · intro t
    simp only [lmix_anchor]
    simp_rw [← lstk_anchor (A := A), cross_stack]
    rw [lmix_const]
  · intro x y hx hy
    simp only [lmix_inf, lstk_inf, Lat.act_inf, hx, hy]
  · intro x y hx hy
    simp only [lmix_sup, lstk_sup, Lat.act_sup, hx, hy]
  · exact isClosed_eq (by fun_prop) (by fun_prop)

end

end OAI.NumberTheory.BSD.RADCOM.Enlarge
