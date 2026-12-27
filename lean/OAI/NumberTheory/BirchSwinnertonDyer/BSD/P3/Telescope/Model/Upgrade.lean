module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Model.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightRank

/-!
# Absorbing the parameter

Two ways to upgrade an estimate at constant rate but varying
parameter to one with zero parameter and linear gain:
a strong gain already, or sparse rank.

Applied to scheduled arrows, this gives an estimate that
allows summation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Model

open CategoryTheory Vol Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real ShrinkRank

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [CostCat C]
  [Linear ℝ C] [CostLinear ℝ C]
variable {I : Type}

/-- Scan either the original series (`some c`, disk test) or the
twisted chart series (`none`, bid zero). -/
def scan {X Y : Formal C} (o : Option ℝ) : (X ⟶ Y) →L[ℝ] (X ⟶ Y) :=
  match o with
  | some _ => .id ℝ _
  | none => twirl 0

lemma scan_comp {X Y Z : Formal C} (o : Option ℝ)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    scan o (f ≫ g) = scan o f ≫ scan o g := by
  cases o with
  | none => simpa [scan] using twirl_comp 0 0 f g
  | some => rfl

lemma scan_static {X Y : Formal C} (o : Option ℝ) (f : X ⟶ Y)
    (hf : ∀ n, f (n+1) = 0) :
    scan o f = f := by
  cases o with
  | some => rfl
  | none =>
    ext n
    change twirl 0 f n = f n
    have hh : twirl 0 f n = twirl 0 (𝟙 X) n ≫ f 0 := by
      rw [twirl_eq,twirl_eq,Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases i <;> simp [Formal.id_apply,hf]
    rw [hh,twirl_id]
    cases n <;> simp [Formal.id_apply,hf]

private def fee (o : Option ℝ) (n : ℕ) : ℝ :=
  match o with
  | some c => c * n
  | none => Chart.sixth.d n

private lemma twin_iff {X Y : I → Formal C} {F : ∀ i, X i ⟶ Y i} {u w} :
    (twinSys C).Good u (fun _ => 0) w F ↔
      ∀ o, Weight (fun e : I × ℕ => |u e.1| + ell e.2)
        (fun e => w e.1 - fee o e.2)
        (fun e => scan o (F e.1) e.2) := by
  change ((entireSys C).Good _ _ _ _ ∧ (Chart.sixth.sys C).Good _ _ _ _) ↔ _
  simp -proj only [map_zero,mul_zero,sub_zero]
  exact ⟨fun h o => by cases o; exact h.2; exact h.1 _, fun h => ⟨fun c => h (some c), h none⟩⟩

/-- Rank criterion for absorbing the parameter. -/
def Dark [ShrinkRank C] {X Y : Twin C} (d : I → ℝ) (f : I → (X ⟶ Y)) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ i y x n o,
    rk (scan o (f i y x) n) ≤ ENNReal.ofReal
      (B * exp (-|d i|) * (1+|((Y.d y):ℝ)|) * (n+1))

/-- High-throughput gain. -/
abbrev flare (r : ℝ) (d : I → ℝ) (i : I) : ℝ := -(2 * r * exp |d i|)

variable {r : ℝ}

section

variable {J : Type} {X Y : J → C} {f : ∀ i, X i ⟶ Y i}
    {u w d : J → ℝ} (hr : 0 < r)
include hr
omit [Linear ℝ C] [CostLinear ℝ C]

private lemma high
    (h : Weight (fun i => |u i| + |d i|) (fun i => w i + flare r d i) f) :
    Weight u (fun i => w i - r * |d i|) f := by
  refine (Weight.absorb (d := fun i => exp |d i|) (h.mono ?_) hr).of_le fun i => ?_
  swap
  · rw [abs_of_pos (exp_pos _)]
    have he := add_one_le_exp |d i|
    unfold flare
    nlinarith
  · refine (Poly.refl _).of_le' fun i => ?_
    rw [abs_of_nonneg (by positivity)]
    refine add_le_add le_rfl (exp_le_exp.mp ?_)
    rw [exp_ell, abs_of_pos (exp_pos _)]
    linarith

private lemma low [ShrinkRank C]
    (h : Weight (fun i => |u i| + |d i|) w f)
    (c : ℝ)
    (hrk : ∀ i, rk (f i) ≤ ENNReal.ofReal (exp (c - |d i| + |u i|))) :
    Weight u (fun i => w i - r * |d i|) f := by
  let p := Growth.const r * (Growth.const |c| + Growth.id)
  let v := fun i => r * |d i|
  have hm : Weight (fun i => |u i| + |v i|) w f := by
    refine h.mono (((Poly.refl _).add ((Poly.const _ r⁻¹).mul (Poly.refl _))).of_le' fun i => ?_)
    unfold v
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity : 0 ≤ r * _), mul_add, inv_mul_cancel_left₀ hr.ne']
    exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  refine (Weight.rank_gain (r := fun i => rk (f i)) hm
    (fun _ _ _ => ShrinkRank.shrink _ _) p ?_).of_le
    fun i => sub_le_sub_left (le_abs_self _) _
  intro i k hk h
  have hk' : 0 ≤ |u i| + k := by positivity
  simp [p,v,Growth.id_apply, abs_mul, abs_of_pos hr,
    max_eq_right hk', mul_lt_mul_iff_right₀ hr] at h
  exact (hrk i).trans (ENNReal.ofReal_le_ofReal
    (exp_le_exp.mpr (by linarith [le_abs_self c])))

end

lemma bill_zero (d : I → ℝ) (l : Label) : bill 0 d l = fun _ => l :=
  funext fun _ => Label.ext rfl rfl (by simp [bill,widen])

lemma paid_zero {X Y : I → Twin C} {d w : I → ℝ} {f : ∀ i, X i ⟶ Y i} :
    Paid 0 d w f ↔ ∃ l s, Trace d (fun _ => l) s w f := by
  simp only [Paid,bill_zero]

variable {X Y : Twin C}

section
variable {d : I → ℝ} {f : I → (X ⟶ Y)}

private abbrev UnitTest (I : Type) (X Y : Twin C) :=
  MEntry (fun _ : I => X.seq) (fun _ => Y.seq) × ℕ

private def base (e : UnitTest I X Y) : ℝ :=
  ell e.1.dx + ell e.1.dy + ell e.2

private lemma unit_test {w : I → ℝ} {l : Label} :
    Trace d (fun _ => l) 0 w f ↔ ∀ o : Option ℝ,
      Weight (fun e : UnitTest I X Y => |base e| + |d e.1.i|)
        (fun e => l.phi e.1.dx e.1.dy - fee o e.2 + w e.1.i)
        (fun e => scan o (f e.1.i e.1.y e.1.x) e.2) := by
  have param (e : UnitTest I X Y) :
      |base e| + |d e.1.i| = |Entry.param d e.1| + ell e.2 := by
    unfold base Entry.param
    rw [abs_of_nonneg (by positivity), abs_of_nonneg
      (by positivity : 0 ≤ _ + ell (e.1.dy:ℝ))]
    ring
  have weight (o : Option ℝ) (e : UnitTest I X Y) :
      l.phi e.1.dx e.1.dy - fee o e.2 + w e.1.i =
        w e.1.i + l.phi e.1.dx e.1.dy - fee o e.2 := by ring
  simp only [param,weight]
  exact ⟨fun h => twin_iff.mp h.entries,
      fun h => ⟨.const ..,.const ..,.const ..,twin_iff.mpr h⟩⟩

end

section

/-- Both tests, nonnegative delay, on a tail. We can even ask for
the second test with *zero* bid. -/
def Heats (d w : ℕ → ℝ) (f : ℕ → (X ⟶ Y)) : Prop :=
  ∃ m : ℕ, ∃ l : Label, 0 ≤ l.a ∧
    Trace (fun i : Set.Ici m => d i) (fun _ => l) 0 (fun i => w i) (fun i => f i)

variable {d w : ℕ → ℝ} {f g : ℕ → (X ⟶ Y)}

lemma Heats.zero : Heats d w (fun _ => (0 : X ⟶ Y)) :=
  ⟨0,.basic,le_rfl,DWt.zero (.const ..) (.const ..) (.const ..)⟩

lemma Heats.add (hf : Heats d w f) (hg : Heats d w g) :
    Heats d w (fun i => f i + g i) := by
  obtain ⟨m,l,hl,hf⟩ := hf
  obtain ⟨n,k,hk,hg⟩ := hg
  refine ⟨max m n,l ⊔ k,le_min hl hk,?_⟩
  have hs := (hf.reindex (fun i : Set.Ici (max m n) =>
    ⟨i,(le_max_left m n).trans (show max m n ≤ i.val from i.2)⟩)).add_sup
    (hg.reindex (fun i : Set.Ici (max m n) => ⟨i,(le_max_right m n).trans (show max m n ≤ i.val from i.2)⟩))
  simp only [sup_idem] at hs
  exact hs

lemma Heats.congr (hf : Heats d w f) (he : ∀ i, f i = g i) : Heats d w g := funext he ▸ hf

lemma Heats.of_le (hf : Heats d w f) {w'} (le : w ≤ w') : Heats d w' f := by
  obtain ⟨m,l,h,k⟩ := hf
  exact ⟨m,l,h,k.of_le (fun i => le i)⟩

lemma Heats.paid (hf : Heats d w f) : Paid 0 d w f := by
  obtain ⟨m,l,_,h⟩ := hf
  let On (n : ℕ) := Paid 0 (fun i : Set.Ici n => d i) (fun i => w i) (fun i => f i)
  have init : On m := paid_zero.mpr ⟨l,0,h⟩
  have step (n) (hs : On (n+1)) : On n := by
    refine Paid.cases (fun i => n = i.val) ?_ ?_
    · obtain ⟨k,s,hn⟩ := (f n).bound
      refine paid_zero.mpr ⟨k,s, ?_⟩
      refine (((hn.const _).of_le_add (.const _ (-w n)) ?_).congr ?_)
      · intro i
        simp [← i.2]
      · intro i
        simp [← i.2]
    · exact Paid.pull hs (fun i : {j : Set.Ici n // n ≠ j.val} =>
        ⟨i.1,(show n ≤ i.1 from i.1.2).lt_of_ne i.2⟩)
  have final : On 0 := by
    clear h
    induction m with
    | zero => exact init
    | succ m ih => exact ih (step m init)
  exact Paid.pull final (fun i => ⟨i,Nat.zero_le _⟩)

lemma Heats.cool (hr : 0 < r) (h : Heats d (flare r d) f) :
    Heats 0 (fun i => -(r * |d i|)) f := by
  obtain ⟨m,l,hl,h⟩ := h
  have h := unit_test.mp h
  refine ⟨m,l,hl,?_⟩
  change Trace 0 (fun _ => l) 0 _ _
  apply unit_test.mpr
  intro c
  have hh := high (d := fun e : UnitTest (Set.Ici m) X Y => d e.1.i) hr (h c)
  simp only [Pi.zero_apply,abs_zero,add_zero,← sub_eq_add_neg]
  exact hh.mono ((Poly.refl _).of_le' fun _ => le_rfl)

lemma Heats.fade [ShrinkRank C] (hr : 0 < r) (h : Heats d 0 f) (k : Dark d f) :
    Heats 0 (fun i => -(r * |d i|)) f := by
  obtain ⟨m,l,hl,h⟩ := h
  have h := unit_test.mp h
  obtain ⟨B,hB,k⟩ := k
  refine ⟨m,l,hl,?_⟩
  change Trace 0 (fun _ => l) 0 _ _
  apply unit_test.mpr
  intro c
  simp only [Pi.zero_apply,add_zero] at h
  simp only [Pi.zero_apply,abs_zero,add_zero,← sub_eq_add_neg]
  refine (low hr (h c) (log B) ?_).mono ((Poly.refl _).of_le' fun _ => le_rfl)
  intro e
  refine (k e.1.i e.1.y e.1.x e.2 _).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← exp_ell,add_comm (e.2:ℝ), ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) e.2), ← exp_ell,
    show B * exp (-|d e.1.i|) = exp (log B - |d e.1.i|) from by
      rw [sub_eq_add_neg,exp_add,exp_log hB],
    ← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  change _ + ell e.1.dy + _ ≤ _ + |base e|
  unfold base
  rw [abs_of_nonneg (by positivity : 0 ≤ _ + ell (e.2:ℝ))]
  linarith [ell_nonneg e.1.dx]

end

/-! ## Summation

We specify a sum by tails, to ease the composition laws.
-/

/-- Gain sufficient for summation. -/
abbrev Flash (f : ℕ → (X ⟶ Y)) :=
  Paid 0 0 (fun i : ℕ => -(i:ℝ)) f

private lemma flash_series {l : Label} {s : Sheet} {f : ℕ → (X ⟶ Y)}
    (h : Trace 0 (fun _ => l) s (fun i : ℕ => -(i:ℝ)) f) :
    (∀ i, Summable (fun j => (f (i+j)).mat)) ∧
      TWt 0 (fun _ => l) s (fun i : ℕ => -(i:ℝ)) (fun i => ∑' j, (f (i+j)).mat) := by
  refine DWt.series (.const ..) (.const ..) (.const ..) (fun _ j => j)
    (fun _ n => inferInstanceAs (Finite (Set.Iic n))) ?_ ?_
  · refine (Poly.refl _).exp.congr ?_
    intro p
    simp only [Pi.zero_apply,abs_zero,zero_add,exp_ell]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    change _ = (Nat.card (Set.Iic p.2):ℝ)
    rw [Nat.card_eq_fintype_card,Fintype.card_Iic,Nat.card_Iic,Nat.cast_add,Nat.cast_one,add_comm]
  · refine ((h.reindex (fun ij : Σ _ : ℕ, ℕ => ij.1 + ij.2)).mono (.const ..)).of_le ?_
    intro ij
    rw [Nat.cast_add]
    linarith

def Sizzles (f : ℕ → (X ⟶ Y)) (F : X ⟶ Y) : Prop :=
  ∃ g, Flash g ∧ g 0 = F ∧ ∀ i, g i = f i + g (i+1)

lemma Flash.sizzles {f : ℕ → (X ⟶ Y)} (h : Flash f) :
    ∃ F, Sizzles f F := by
  obtain ⟨l,r,h⟩ := paid_zero.mp h
  obtain ⟨s,k⟩ := flash_series h
  let g : ℕ → (X ⟶ Y) := fun i => ⟨_,(k.toBound i).isPropagator⟩
  refine ⟨_,g,paid_zero.mpr ⟨l,r,k⟩,rfl, fun i => MatSystem.hom_ext ?_⟩
  change ∑' j, (f (i+j)).mat = (f i).mat + ∑' j, (f (i+1+j)).mat
  simpa only [add_zero,add_comm _ 1,← add_assoc] using (s i).tsum_eq_zero_add

namespace Sizzles

variable {Z : Twin C} {f g : ℕ → (X ⟶ Y)} {F G : X ⟶ Y}

lemma add (h : Sizzles f F) (k : Sizzles g G) :
    Sizzles (fun i => f i + g i) (F + G) := by
  obtain ⟨_,a,rfl,t⟩ := h
  obtain ⟨_,b,rfl,u⟩ := k
  exact ⟨_,a.add b, rfl, fun i => (congrArg₂ _ (t i) (u i)).trans (add_add_add_comm ..)⟩

lemma sub (h : Sizzles f F) (k : Sizzles g G) :
    Sizzles (fun i => f i - g i) (F - G) := by
  obtain ⟨_,a,rfl,t⟩ := h
  obtain ⟨_,b,rfl,u⟩ := k
  exact ⟨_,a.sub b, rfl, fun i => (congrArg₂ _ (t i) (u i)).trans (add_sub_add_comm ..)⟩

lemma unique (h : Sizzles f F) (k : Sizzles f G) : F = G := by
  obtain ⟨g,a,e,t⟩ := h.sub k
  have c (i) : g i = F - G := by
    induction i with
    | zero => exact e
    | succ i ih => rw [← ih,t i]; simp
  obtain ⟨l,s,hg⟩ := paid_zero.mp a
  have s := (flash_series hg).1 0
  simp only [c,summable_const_iff] at s
  exact sub_eq_zero.mp (MatSystem.hom_ext s)

lemma post (h : Sizzles f F) (k : Y ⟶ Z) :
    Sizzles (fun i => f i ≫ k) (F ≫ k) := by
  obtain ⟨g,a,rfl,t⟩ := h
  exact ⟨_,a.comp_right (.const le_rfl _ k),rfl,
    fun i => congr($(t i) ≫ k).trans (Preadditive.add_comp ..)⟩

lemma pre (h : Sizzles f F) (k : Z ⟶ X) :
    Sizzles (fun i => k ≫ f i) (k ≫ F) := by
  obtain ⟨g,a,rfl,t⟩ := h
  exact ⟨_,(Paid.const le_rfl _ k).comp_left a,rfl,
    fun i => congr(k ≫ $(t i)).trans (Preadditive.comp_add ..)⟩

lemma tail (h : Sizzles f F) :
    Sizzles (fun i => f (i+1)) (F - f 0) := by
  obtain ⟨g,a,rfl,t⟩ := h
  exact ⟨_,(a.pull (·+1)).of_le (fun i => by simp),
    eq_sub_of_add_eq' (t 0).symm,fun i => t (i+1)⟩

end Sizzles

open SharedCat

lemma flash_lift {P Q : Theater C} {f : ℕ → (P ⟶ Q)}
    (h : Flash (fun i => ray (f i))) :
    ∃ F : P ⟶ Q, Sizzles (fun i => ray (f i)) (ray F) := by
  obtain ⟨F,h⟩ := h.sizzles
  have pre := h.pre (ray (𝟙 P))
  have post := h.post (ray (𝟙 Q))
  change Sizzles (fun i => ray (𝟙 P ≫ f i)) _ at pre
  change Sizzles (fun i => ray (f i ≫ 𝟙 Q)) _ at post
  simp only [Category.id_comp, Category.comp_id] at pre post
  exact ⟨FKar.mkHom ⟨F⟩ (ObjectProperty.hom_ext _ (pre.unique h))
    (ObjectProperty.hom_ext _ (post.unique h)),h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Model
