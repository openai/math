module

public import OAI.Geometry.Langlands.EF.Splice
public import OAI.Geometry.Langlands.EF.Cheap
import OAI.NumberTheory.Langlands.Tensor.Move

/-! # Splicing through rails: identity and cost -/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Splice

variable {k q : ℕ} {A : Type}

section Identity

variable {x : Axis k → Site k q → A} {z : Hidden k q → A}

private def linked (x : Axis k → Site k q → A) (z : Hidden k q → A) : Prop :=
  ∀ s i, catalyst x z s (i,true) = catalyst x z s (i,false)

private theorem step (hz : linked x z) (i : Fin k) (t : Site k q)
    (c : ℕ) (hc : c < q) (hn : (t i).val ≠ c) :
    signal x z i t c = signal x z i t (c+1) := by
  let s := Function.update t i ⟨c,hc⟩
  have hi : (s i).val = c := by simp [s]
  have hne : t i ≠ s i := fun h => hn (h ▸ hi)
  have hrec : Function.update s i (t i) = t := by simp [s]
  have h := congrFun (hz s i) ((skip (s i)).symm ⟨t i,hne⟩)
  simpa [catalyst, cut, hi, hrec] using h

private theorem west (hz : linked x z) (i : Fin k) (t : Site k q)
    (c : ℕ) (hc : c ≤ (t i).val) :
    signal x z i t c = x (i,true) t := by
  induction c with
  | zero => simp [signal]
  | succ c ih => rw [← step hz i t c (by omega) (by omega), ih (by omega)]

private theorem east (hz : linked x z) (i : Fin k) (t : Site k q)
    (c : ℕ) (hc : (t i).val < c) (hb : c ≤ q) :
    signal x z i t c = x (i,false) t := by
  induction hb using Nat.decreasingInduction with
  | self => simp [signal, show q ≠ 0 by omega]
  | of_succ c hb ih => rw [step hz i t c (by omega) (by omega), ih (by omega)]

private theorem old_linked (hz : linked x z) (s : Site k q) :
    old x z s = fun i => x i s := by
  funext ⟨i,b⟩
  cases b
  · exact east hz i s ((s i).val+1) (by omega) (by omega)
  · exact west hz i s _ le_rfl

private theorem unique (x : Axis k → Site k q → A) : ∃! z, linked x z := by
  let z : Hidden k q → A := fun ⟨i,t,c⟩ =>
    if c.val+1 ≤ (t i).val then x (i,true) t else x (i,false) t
  have sig (i t c) : signal x z i t c =
      if c ≤ (t i).val then x (i,true) t else x (i,false) t := by
    unfold signal
    split
    · subst c; simp
    split
    · simp only [z,show c-1+1 = c by omega]
    · rw [ite_eq_right (by omega)]
  refine ⟨z, ?_, ?_⟩
  · intro s i
    funext m
    have hn := (skip (s i) m).property
    simp only [catalyst, cut, sig, Bool.false_eq_true, ↓reduceIte, Function.update_self]
    split
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega)]
  · intro z' hz
    funext ⟨i,t,c⟩
    have e : z' (i,t,c) = signal x z' i t (c.val+1) := by
      simp [signal,show c.val + 1 < q by omega]
    rw [e]
    dsimp [z]
    split
    · exact west hz i t _ (by assumption)
    · exact east hz i t _ (by omega) (by omega)

/-- Splicing with identity catalysts is exactly the product. -/
public theorem join_id [DecidableEq A] [Finite A] {R : Type} [CommSemiring R]
    (T : Site k q → (Axis k → A) → R)
    (x : Axis k → Site k q → A) :
    join (fun s cat a =>
        if ∀ i, cat (i,true) = cat (i,false) then T s a else 0) x =
      ∏ s, T s (fun i => x i s) := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨z,hz,h⟩ := unique x
  rw [join, finsum_eq_sum_of_fintype, Finset.sum_eq_single z]
  · exact Finset.prod_congr rfl fun s _ => by rw [ite_eq_left (hz s), old_linked hz]
  · intro z' _ hne
    have hfail : ¬ linked x z' := fun hz' => hne (h z' hz')
    obtain ⟨s,hs⟩ := not_forall.mp hfail
    exact Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)
  · simp

end Identity

section Geometry

/-- Placement, spacing 2θ. -/
private def center (θ : ℝ) (s : Site k q) : Flat k :=
  .toLp 2 (fun i => (2*((s i).val : ℝ) + 1 - q)*θ)

private def point (θ : ℝ) (i : Fin k) (t : Site k q) (c : ℕ) : Flat k :=
  .toLp 2 (fun j => if i = j then (2*c-q : ℝ)*θ else center θ t j)

private def cap (θ : ℝ) (a : Axis k) (t : Site k q) : Flat k :=
  point θ a.1 t (if a.2 then 0 else q)

private def side (θ : ℝ) (s : Site k q) (a : Axis k) : Flat k :=
  center θ s + θ • axisVec a

private theorem cut_point (θ : ℝ) (s : Site k q) (a : Axis k) (t : Site k q)
    (ht : ∀ j, a.1 ≠ j → t j = s j) :
    point θ a.1 t (cut s a) = side θ s a := by
  ext j
  rcases a with ⟨i,b⟩
  rcases eq_or_ne i j with rfl | hij
  · cases b <;> simp [point, side, axisVec, cut, center] <;> ring
  · simp [point, side, axisVec, center, hij, Ne.symm hij, ht _ hij]

private theorem cap_dist (θ : ℝ) (a : Axis k) (t : Site k q) :
    dist (cap θ a t) (axisVec a) ≤ 1 - q*θ + k*(q*θ)^2 := by
  have hd : dist (cap θ a t) (axisVec a) ^ 2 ≤
      ∑ j : Fin k, ((if a.1 = j then 1 - 2*(q*θ) else 0) + (q*θ)^2) := by
    rw [EuclideanSpace.dist_sq_eq]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [Real.dist_eq, sq_abs]
    rcases a with ⟨i,b⟩
    rcases eq_or_ne i j with rfl | hij
    · cases b <;> simp [cap, point, axisVec] <;> exact le_of_eq (by ring)
    · simp [cap, point, axisVec, center, hij, Ne.symm hij]
      apply sq_le_sq.mpr
      rw [abs_mul, abs_mul, Nat.abs_cast]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [abs_le]
      have h : ((t j).val : ℝ) + 1 ≤ q := by exact_mod_cast (t j).isLt
      constructor <;> linarith
  simp [Finset.sum_add_distrib] at hd
  nlinarith [sq_nonneg (dist (cap θ a t) (axisVec a) - 1),
    show (0 : ℝ) ≤ k*(q*θ)^2 by positivity]

end Geometry

section Price
open NumberTheory.Langlands.Tensor

variable {X : Type} {p : Price X ℚ}

private theorem pull (hp : p.Law .trivial)
    {α β : Type} [Finite α] [Finite β] {F : Format X α} {G : Format X β}
    (hF : F.IsFull) {g : α → β} (hg : F.Reads G g) (t : β → ℚ) :
    p.eval F (t ∘ g) ≤ p.eval G t := by
  classical
  let := Fintype.ofFinite β
  let M : Matrix α β ℚ := .of (fun a b => if g a = b then 1 else 0)
  have he : p.eval (F.prod G) (fun i => M i.1 i.2) = p.eval F (fun _ => 1) := by
    symm
    refine p.eval_pad (fun a => (a,g a)) (fun x a b =>
      ⟨And.left, fun h => ⟨h, hg x a b h⟩⟩) (fun a => by simp [M]) ?_
    rintro ⟨a,b⟩ h
    exact ite_eq_right (fun e => h ⟨a, Prod.ext rfl e⟩)
  have hm := hp.coeff_cost rfl G F M
  rw [he] at hm
  have h := (hm.mono (hp.full_one_le hF)).eval t
  rw [show onVec M t = t ∘ g by
    funext a
    simp [onVec, M, finsum_eq_sum_of_fintype]] at h
  simpa using h


private abbrev Exterior (k q : ℕ) := Axis k × Site k q
private abbrev Pins (k q : ℕ) (A : Type) :=
  (Axis k → Fin (q-1) → A) × (Axis k → A)

private def ports (f : Flat k → X) (θ : ℝ) (s : Site k q) : Format X (Pins k q A) :=
  .prod (.legs (f ∘ side θ s)) (.legs (f ∘ side θ s))

private theorem restrict [Finite A] (hp : p.Law .trivial)
    (f : Flat k → X) (θ : ℝ)
    (T : Site k q → (Axis k → Fin (q-1) → A) → (Axis k → A) → ℚ) :
    p.eval (.legs (fun i : Exterior k q => f (cap θ i.1 i.2)))
        (fun x => join T (Function.curry x)) ≤
      ∑ s, p.eval (ports f θ s) (Function.uncurry (T s)) := by
  let H : Format X (Hidden k q → A) :=
    .legs (fun ⟨i,t,c⟩ => f (point θ i t (c.val+1)))
  let E : Format X (Exterior k q → A) := .legs (fun i => f (cap θ i.1 i.2))
  let F := H.prod E
  let G : Format X (Site k q → Pins k q A) := .pi (ports f θ)
  let g := fun (b : (Hidden k q → A) × (Exterior k q → A)) s =>
    (catalyst (Function.curry b.2) b.1 s, old (Function.curry b.2) b.1 s)
  have hF : F.IsFull := by
    intro x a b
    obtain ⟨c₁,hc₁⟩ := (show H.IsFull from Format.isFull_legs _) x a.1 b.1
    obtain ⟨c₂,hc₂⟩ := (show E.IsFull from Format.isFull_legs _) x a.2 b.2
    exact ⟨(c₁,c₂),⟨hc₁.1,hc₂.1⟩,fun y hy => ⟨hc₁.2 y hy,hc₂.2 y hy⟩⟩
  have hg : F.Reads G g := by
    intro y b b' hb s
    simp only [F, H, E, ports, Format.prod_eqAt, Format.legs, Format.pi_eqAt,
      Format.single_eqAt] at hb ⊢
    have sig (a : Axis k) (t : Site k q) (ht : ∀ j, a.1 ≠ j → t j = s j)
        (hy : y = f (side θ s a)) :
        signal (Function.curry b.2) b.1 a.1 t (cut s a) =
          signal (Function.curry b'.2) b'.1 a.1 t (cut s a) := by
      rw [← cut_point θ s a t ht] at hy
      unfold signal
      split
      · next hz =>
          rw [hz] at hy
          exact hb.2 ((a.1,true),t) hy
      split
      · exact hb.1 _ (by dsimp; rwa [Nat.sub_add_cancel (by omega)])
      · have he : cut s a = q := by
          apply le_antisymm _ (by omega)
          unfold cut
          split <;> omega
        rw [he] at hy
        exact hb.2 ((a.1,false),t) hy
    exact ⟨fun a hy => funext fun m =>
      sig a _ (fun j hj => Function.update_of_ne (Ne.symm hj) _ _) hy,
      fun a hy => sig a s (fun _ _ => rfl) hy⟩
  let t := tpi (fun s => Function.uncurry (T s))
  rw [← hp.pi]
  refine le_trans ?_ (pull hp hF hg t)
  have hr := hp.toMatrixLaw.pushArray rfl
    (show F.Reads E Prod.snd from fun _ _ _ => And.right) (t ∘ g)
  have e : pushArray Prod.snd (t ∘ g) = (fun x => join T (Function.curry x)) := by
    funext x
    simp only [pushArray_snd, Function.comp_apply, t, tpi, finprod_eq_prod_of_fintype]
    rfl
  rwa [e] at hr

private theorem log_bits {u : ℕ} (h : Nat.card A = 2 ^ u) :
    Real.log (Nat.card A) = u * Real.log 2 := by simp [h, Real.log_pow]

variable [Finite A]

private theorem site_cost (hp : p.Law .trivial)
    (f : Flat k → X) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ x y, p.gap .trivial (f x) (f y) ≤ L * dist x y)
    {θ : ℝ} (hθ : 0 ≤ θ) (s : Site k q)
    {t : (Axis k → Fin (q-1) → A) → (Axis k → A) → ℚ}
    {r : ℝ} (ht : CheapCtx r t) {u : ℕ} (hu : Nat.card A = 2 ^ u) :
    p.eval (ports f θ s) (Function.uncurry t) ≤
      ↑((r + 2*k*u) * θ * L * Real.log 2) := by
  classical
  let g := fun x => f (center θ s + θ • x)
  have hg (x y) : p.gap .trivial (g x) (g y) ≤ (L*θ)*dist x y := by
    refine (hf ..).trans ?_
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hθ, ← mul_assoc]
  let z := fun i => g (axisVec i)
  let B : Format X (Axis k → Fin (q-1) → A) := .legs z
  have hc : p.eval (B.prod (.legs (fun _ => g 0))) (Function.uncurry t) ≤
       ↑(r * (L*θ) * Real.log 2) := by
    rw [show Format.legs (fun _ => g 0) = (Format.single (g 0) :
      Format X (Axis k → A)) by
        ext x a b
        simp only [Format.legs, Format.pi_eqAt, Format.single_eqAt]
        exact ⟨fun h hx => funext fun i => h i hx, fun h i hx => congrFun (h hx) i⟩]
    exact ht p hp g _ (by positivity) hg
  have swap (D : Format X (Axis k → A)) :
      p.eval (B.prod D) (Function.uncurry t) =
        p.eval (D.prod B) (fun m => t m.2 m.1) :=
    p.eval_equiv (Equiv.prodComm ..) (fun _ _ _ => and_comm) (fun _ => rfl)
  change p.eval (B.prod (.legs z)) _ ≤ _
  rw [swap]
  have h := Price.CostLE.pi (fun i => hp.move_cost (g 0) (z i) A) B (fun m => t m.2 m.1)
  rw [piM_one, act_one, ← WithBot.coe_sum] at h
  rw [swap] at hc
  refine h.trans ((add_le_add_left hc _).trans ?_)
  rw [← WithBot.coe_add, WithBot.coe_le_coe, log_bits hu]
  have hz (i) : p.gap .trivial (g 0) (z i) ≤ L*θ := by
    have hi : ‖axisVec i‖ = 1 := by
      rcases i with ⟨i,_|_⟩ <;> simp [axisVec]
    simpa [hi] using hg 0 (axisVec i)
  rw [← Finset.sum_mul]
  calc
    _ ≤ _ := add_le_add_right
      (mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun i _ => hz i)) (by positivity)) _
    _ = _ := by simp; ring

/-- Rail splicing estimate. The catalyst price deficit of each site,
relative to the standard identity price for `q-1` bundles per axis,
is multiplied by θ and subtracted from the standard price of the
exterior identity. The overhead is second order in the grid radius qθ. -/
public theorem cheap_join {u : ℕ} (hu : Nat.card A = 2 ^ u)
    {T : Site k q → (Axis k → Fin (q-1) → A) → (Axis k → A) → ℚ}
    {r : Site k q → ℝ} (h : ∀ s, CheapCtx (r s) (T s))
    {θ : ℝ} (hθ : 0 ≤ θ) :
    Cheap (∑ s, (2*k*u * (1 + k*(q*θ)^2)
      + θ * (r s - 2*k*((q:ℝ)-1)*u))) (join T) := by
  intro X p hp f L hL hf
  let c := fun i : Exterior k q => f (cap θ i.1 i.2)
  let e := fun i : Exterior k q => f (axisVec i.1)
  let t := fun x => join T (Function.curry x)
  have eq : p.eval (.pi (fun i => .single (f (axisVec i)))) (join T) =
      p.eval (.legs e) t := by
    refine p.eval_equiv (Equiv.curry _ _ _).symm ?_ ?_
    · intro x a b
      simp only [Format.legs, Format.pi_eqAt, Format.single_eqAt, e]
      exact ⟨fun h i hi => funext fun j => h (i,j) hi,
        fun h i hi => congrFun (h i.1 hi) i.2⟩
    · exact fun _ => rfl
  rw [eq]
  refine (hp.legs_move c e t).trans ?_
  have hh := (restrict hp f θ T).trans (Finset.sum_le_sum
    (fun s _ => site_cost hp f L hL hf hθ s (h s) hu))
  refine (add_le_add_left hh _).trans ?_
  rw [← WithBot.coe_sum, ← WithBot.coe_add, WithBot.coe_le_coe, log_bits hu]
  let b := L * (1 - q*θ + k*(q*θ)^2) * (u * Real.log 2)
  have bound (i) : p.gap .trivial (c i) (e i) * (u * Real.log 2) ≤ b :=
    mul_le_mul_of_nonneg_right ((hf ..).trans
      (mul_le_mul_of_nonneg_left (cap_dist _ _ _) hL)) (by positivity)
  refine (add_le_add_right (Finset.sum_le_sum (fun i _ => bound i)) _).trans ?_
  rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib,
    Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum (fun s _ => le_of_eq (by simp [b]; ring))

end Price

end OAI.Geometry.Langlands.EF.Splice
