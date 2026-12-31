module

public import OAI.ArithmeticGeometry.Langlands.Pack.Sim.Device

/-! Integer cubes and linear images. -/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.Sim

open Finset Real
open scoped Pointwise

theorem pair_le (s : ℝ) : exp s + exp s ≤ exp (s+1) := by
  rw [exp_add]
  nlinarith [add_one_le_exp 1, exp_pos s]

variable {X K : Type}

def Narrow (v : X → ℤ) (s : ℝ) : Prop :=
  ∀ i, |(v i : ℝ)| ≤ exp s

namespace Narrow
variable {v w : X → ℤ} {s t : ℝ}

theorem zero : Narrow (0 : X → ℤ) s := by intro i; simpa using (exp_pos s).le

theorem mono (h : Narrow v s) (hs : s ≤ t) : Narrow v t :=
  fun i ↦ (h i).trans (exp_le_exp.mpr hs)

theorem neg (h : Narrow v s) : Narrow (-v) s := by intro i; simpa using h i

theorem add (h : Narrow v s) (g : Narrow w s) : Narrow (v+w) (s+1) := by
  intro i
  rw [Pi.add_apply, Int.cast_add]
  exact (abs_add_le _ _).trans ((add_le_add (h i) (g i)).trans (pair_le s))

theorem sub (h : Narrow v s) (g : Narrow w s) : Narrow (v-w) (s+1) :=
  sub_eq_add_neg v w ▸ h.add g.neg
end Narrow

open Classical in
def cube (X : Type) [Fintype X] (s : ℝ) : Finset (X → ℤ) :=
  Fintype.piFinset (fun _ ↦ Icc (-⌊exp s⌋) ⌊exp s⌋)

variable [Fintype X]

@[simp]
theorem mem_cube {s : ℝ} {v : X → ℤ} : v ∈ cube X s ↔ Narrow v s := by
  classical
  simp_rw [cube, Fintype.mem_piFinset, mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs, Narrow]

theorem card_cube (s : ℝ) :
    ((cube X s).card : ℝ) = (2*(⌊exp s⌋ : ℝ) + 1)^Fintype.card X := by
  classical
  rw [cube,Fintype.card_piFinset,prod_const,card_univ,Nat.cast_pow]
  congr 1
  exact_mod_cast (show ((Icc (-⌊exp s⌋) ⌊exp s⌋).card : ℤ) = 2*⌊exp s⌋+1 by
    rw [Int.card_Icc]; have := Int.floor_nonneg.mpr (exp_pos s).le; omega)

theorem card_cube_lower (s : ℝ) :
    exp (Fintype.card X * s) ≤ (cube X s).card := by
  rw [card_cube, exp_nat_mul]
  have h : (0 : ℝ) ≤ (⌊exp s⌋ : ℝ) := by positivity
  gcongr
  linarith [Int.lt_floor_add_one (exp s)]

theorem card_cube_upper {s : ℝ} (hs : 0 ≤ s) :
    ((cube X s).card : ℝ) ≤ exp (Fintype.card X * (s+2)) := by
  rw [card_cube, exp_nat_mul, exp_add]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [one_le_exp hs, Int.floor_le (exp s), add_one_le_exp 2]

variable [NormedField K]

def dot (x : X → K) : (X → ℤ) →+ K where
  toFun v := ∑ i, (v i : K) * x i
  map_zero' := by simp
  map_add' _ _ := by simp [add_mul,sum_add_distrib]

theorem dot_eq (x : X → K) (v : X → ℤ) :
    dot x v = ∑ i, (v i : K) * x i := rfl

theorem dot_norm {x : X → K} {v : X → ℤ} {g h d : ℝ}
    (hv : Narrow v g) (hx : ∀ i, ‖x i‖ ≤ exp h)
    (hc : (Fintype.card X : ℝ) ≤ exp d) :
    ‖dot x v‖ ≤ exp (d + (g+h)) := by
  rw [dot_eq,exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply norm_sum_le_of_le
  intro i _
  rw [← zsmul_eq_mul, exp_add]
  exact (norm_zsmul_le ..).trans (mul_le_mul (hv i) (hx i) (norm_nonneg _) (exp_pos _).le)

open Classical in
def sheet (x : X → K) (s : ℝ) : Finset K :=
  (cube X s).image (dot x)

def plate (x : X → K) (s : ℝ) : Set K := sheet x s

theorem mem_plate {x : X → K} {s : ℝ} {p : K} :
    p ∈ plate x s ↔ ∃ v, Narrow v s ∧ dot x v = p := by
  simp [plate,sheet]

open Classical in
theorem card_sheet (x : X → K) {s : ℝ} (hs : 0 ≤ s) :
    ((sheet x s).card : ℝ) ≤ exp (Fintype.card X * (s+2)) :=
  (Nat.cast_le.mpr card_image_le).trans (card_cube_upper hs)

def Girth (x : X → K) (s D : ℝ) : Prop :=
  ∀ v : X → ℤ, Narrow v s → v ≠ 0 → exp (-D) ≤ ‖dot x v‖

namespace Girth
variable {x : X → K} {s D : ℝ}

theorem mono (h : Girth x s D) {t E : ℝ} (w : t ≤ s) (d : D ≤ E) : Girth x t E :=
  fun _ hv ne ↦ (exp_le_exp.mpr (neg_le_neg d)).trans (h _ (hv.mono w) ne)

theorem dist_dot (h : Girth x (s+1) D) {v w : X → ℤ}
    (hv : Narrow v s) (hw : Narrow w s) (ne : v ≠ w) :
    exp (-D) ≤ dist (dot x v) (dot x w) := by
  rw [dist_eq_norm, ← map_sub]
  exact h _ (hv.sub hw) (sub_ne_zero.mpr ne)

theorem size (h : Girth x (s+1) D) :
    exp (Fintype.card X * s) ≤ (sheet x s).card := by
  have inj : Set.InjOn (dot x) (cube X s : Set (X → ℤ)) := by
    intro v hv w hw e
    by_contra ne
    have l := h.dist_dot (mem_cube.mp hv) (mem_cube.mp hw) ne
    rw [e,dist_self] at l
    exact not_le_of_gt (exp_pos _) l
  classical
  rw [sheet, card_image_iff.mpr inj]
  exact card_cube_lower s

theorem sep (h : Girth x (s+1) D) : Sep D (plate x s) := by
  intro p hp q hq ne
  obtain ⟨v,hv,rfl⟩ := mem_plate.mp hp
  obtain ⟨w,hw,rfl⟩ := mem_plate.mp hq
  exact h.dist_dot hv hw (fun e ↦ ne (by rw [e]))
end Girth

theorem zero_plate (x : X → K) (s : ℝ) : 0 ∈ plate x s :=
  mem_plate.mpr ⟨_,Narrow.zero,map_zero _⟩

theorem neg_plate (x : X → K) (s : ℝ) : -plate x s = plate x s := by
  have h (p) (hp : p ∈ plate x s) : -p ∈ plate x s := by
    obtain ⟨v,hv,rfl⟩ := mem_plate.mp hp
    exact mem_plate.mpr ⟨_,hv.neg,map_neg _ _⟩
  ext p
  exact ⟨fun t ↦ neg_neg p ▸ h (-p) t, h p⟩

theorem mono_plate (x : X → K) {s t : ℝ} (h : s ≤ t) : plate x s ⊆ plate x t := by
  intro p hp
  obtain ⟨v,hv,rfl⟩ := mem_plate.mp hp
  exact mem_plate.mpr ⟨_,hv.mono h,rfl⟩

theorem add_plate (x : X → K) (s : ℝ) :
    plate x s + plate x s ⊆ plate x (s+1) := by
  rintro _ ⟨p,hp,q,hq,rfl⟩
  obtain ⟨v,hv,rfl⟩ := mem_plate.mp hp
  obtain ⟨w,hw,rfl⟩ := mem_plate.mp hq
  exact mem_plate.mpr ⟨_,hv.add hw,map_add ..⟩

theorem pow_plate (x : X → K) (s : ℝ) (n : ℕ) :
    (2^n : ℕ) • plate x s ⊆ plate x (s+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_two,add_nsmul,Nat.cast_succ, ← add_assoc]
    exact (Set.add_subset_add ih ih).trans (add_plate x _)

variable {Y : Type} [Fintype Y]

theorem dot_extend (x : X → K) {f : Y → X} (hf : Function.Injective f)
    {v : Y → ℤ} {s : ℝ} (hv : Narrow v s) :
    ∃ w, w ∘ f = v ∧ Narrow w s ∧ dot x w = dot (x ∘ f) v := by
  classical
  let w := Function.extend f v (0 : X → ℤ)
  have pos (i) : w (f i) = v i := hf.extend_apply _ _ _
  have zero (i) (hi : i ∉ Set.range f) : w i = 0 := dite_eq_right hi
  refine ⟨w,funext pos,fun i ↦ ?_,?_⟩
  · by_cases hi : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hi
      rw [pos]
      exact hv _
    · simpa [zero i hi] using (exp_pos s).le
  · symm
    rw [dot_eq,dot_eq]
    exact Fintype.sum_of_injective f hf _ _
      (fun i hi ↦ by simp [zero i hi]) (fun i ↦ by rw [pos]; rfl)

theorem comp_plate (x : X → K) (s : ℝ) {f : Y → X} (hf : Function.Injective f) :
    plate (x ∘ f) s ⊆ plate x s := by
  intro p hp
  obtain ⟨v,hv,rfl⟩ := mem_plate.mp hp
  obtain ⟨w,-,hw,e⟩ := dot_extend x hf hv
  exact mem_plate.mpr ⟨_,hw,e⟩

theorem equiv_plate (x : X → K) (s : ℝ) (e : Y ≃ X) :
    plate (x ∘ e) s = plate x s := by
  refine Set.Subset.antisymm (comp_plate _ _ e.injective) ?_
  simpa [Function.comp_assoc] using comp_plate (x ∘ e) s e.symm.injective

theorem Girth.comp {x : X → K} {s D : ℝ} (h : Girth x s D)
    {f : Y → X} (hf : Function.Injective f) : Girth (x ∘ f) s D := by
  intro v hv ne
  obtain ⟨w,rfl,hw,e⟩ := dot_extend x hf hv
  rw [← e]
  exact h _ hw (fun hw ↦ ne (by rw [hw]; rfl))

theorem plate_plus (x : X → K) (f : Y → X) (z : K) (s : ℝ) :
    plate (plus x f z) s = plate x s + (z * ·) '' plate (x ∘ f) s := by
  have e (v) : dot (plus x f z) v =
      dot x (v ∘ Sum.inl) + z * dot (x ∘ f) (v ∘ Sum.inr) := by
    rw [dot_eq,dot_eq,dot_eq,Fintype.sum_sum_type,mul_sum]
    refine congrArg (_ + ·) (sum_congr rfl ?_)
    intro i _
    exact mul_left_comm _ _ _
  ext p
  rw [mem_plate]
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [e]
    exact Set.add_mem_add (mem_plate.mpr ⟨_,fun i ↦ hv _,rfl⟩)
      (Set.mem_image_of_mem _ (mem_plate.mpr ⟨_,fun i ↦ hv _,rfl⟩))
  · rintro ⟨q,hq,_,⟨r,hr,rfl⟩,rfl⟩
    obtain ⟨v,hv,rfl⟩ := mem_plate.mp hq
    obtain ⟨w,hw,rfl⟩ := mem_plate.mp hr
    refine ⟨Sum.elim v w,?_,e _⟩
    rintro (i|i)
    · exact hv i
    · exact hw i

end OAI.ArithmeticGeometry.Langlands.Pack.Sim

/-! A simulation device from slots and copy slopes, with a box on
their digit cube. -/

namespace OAI.ArithmeticGeometry.Langlands.Pack.Sim
open Real
open scoped Pointwise

variable {K B X J : Type} [NormedField K]

/-- Replicate the slots. -/
def many (u : B → K) (w : X → K) (i : X × B) : K :=
  u i.2 * w i.1

theorem plus_many (u : B → K) (w : X → K) (h : J → X) (z : K) :
    plus (many u w) (Prod.map h id) z =
      many u (plus w h z) ∘ (Equiv.sumProdDistrib _ _ _).symm := by
  ext (i|j)
  · rfl
  · exact mul_left_comm _ _ _

variable [Fintype B] [Nonempty B] [Fintype X] [Fintype J]

/-- Device using `B` copies, with tolerance `η`. -/
def seed (p : ℕ) [Fact p.Prime] (g η : ℝ) (u : B → K) (w : X → K) :
    Device K X where
  radix := p
  Copy := B
  coef := many u w
  box := ⟨sheet (many u w) g, (Fintype.card X + η)*(Fintype.card B * g),
    η * (Fintype.card B * g)⟩

variable {p : ℕ} [Fact p.Prime] {g η : ℝ} {u : B → K} {w : X → K}

theorem seed_unit (hg : g = log p) :
    (seed p g η u w).unit = Fintype.card B * g := by subst g; rfl

theorem seed_valid [Nonempty X] {G : ℝ} (hg : g = log p) (big : G ≤ g)
    (cap : (Fintype.card X : ℝ) * Fintype.card B ≤ g)
    (slack : 8 * Fintype.card X ≤ η*g)
    (tiny : ∀ i, ‖many u w i‖ ≤ exp (-20*g))
    (c : Girth (many u w) (g+1) ((Fintype.card X + η)*(Fintype.card B*g))) :
    (seed p g η u w).Valid η G := by
  let d := seed p g η u w
  have logd : d.g = g := hg.symm
  have expg : exp g = p := by
    rw [hg,exp_log (by exact_mod_cast (Fact.out : p.Prime).pos)]
  have x1 : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
  have b1 : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos
  have g1 : 1 ≤ g := (one_le_mul_of_one_le_of_one_le x1 b1).trans cap
  have err : 1 ≤ η * (Fintype.card B*g) := by
    rw [mul_left_comm]
    exact one_le_mul_of_one_le_of_one_le b1 (by linarith)
  have scale : Fintype.card X * (Fintype.card B*g) ≤ d.box.m := by
    change _ ≤ (Fintype.card X + η)*_
    rw [add_mul]
    linarith
  have mem (t : d.Word) : d.shift t ∈ d.box.pts := by
    refine mem_plate.mpr ⟨fun i ↦ (t i).val,?_,?_⟩
    · intro i
      rw [Int.cast_natCast,Nat.abs_cast,expg]
      exact_mod_cast (t i).isLt.le
    · rw [dot_eq]
      simp only [Int.cast_natCast]; rfl
  have bound : ∀ x ∈ plate (many u w) g, ‖x‖ ≤ exp (-10*g) := by
    have cap' : (Fintype.card (X × B) : ℝ) ≤ exp g := by
      rw [Fintype.card_prod,Nat.cast_mul]
      linarith [add_one_le_exp g]
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_plate.mp hx
    exact (dot_norm hv tiny cap').trans (exp_le_exp.mpr (by linarith))
  change d.Valid _ _
  have unit : d.unit = Fintype.card B * g := seed_unit hg
  refine {
    big := logd.symm ▸ big
    cap := by rw [logd]; exact cap
    coef := fun i ↦ by rw [logd]; exact tiny i
    shifts := fun t ↦ by rw [logd]; exact bound _ (mem t)
    mem := mem
    scale := by rw [unit]; exact scale
    upper := by rw [unit]; exact le_rfl
    err := by rw [unit]; exact le_rfl
    box := {
      pos := lt_of_lt_of_le (by positivity) scale
      slack := err
      zero := zero_plate _ _
      symm := neg_plate _ _
      bound := fun x hx ↦ (bound x hx).trans (exp_le_one_iff.mpr (by linarith))
      sep := c.sep
      size := ?_
      double := ?_ } }
  · have s := c.size
    rw [Fintype.card_prod,Nat.cast_mul,mul_assoc] at s
    change exp ((Fintype.card X + η)*(Fintype.card B * g) - η * _) ≤ _
    rw [add_mul, add_sub_cancel_right]
    exact s
  · refine ⟨sheet (many u w) (g+6),?_,?_⟩
    · apply (card_sheet _ (by linarith)).trans
      rw [Fintype.card_prod,Nat.cast_mul,exp_le_exp]
      have t := mul_le_mul_of_nonneg_right slack (by positivity : (0 : ℝ) ≤ Fintype.card B)
      change _ ≤ (Fintype.card X + η)*(Fintype.card B * g) + η * _
      linarith
    · simpa only [Nat.cast_ofNat] using! pow_plate (many u w) g 6

theorem seed_lower (hg : g = log p) {h : J → X} (hh : Function.Injective h)
    {z : K} (girth : Girth (many u (plus w h z)) (g+1)
      (4*((Fintype.card X + η)*(Fintype.card B*g)))) :
    (seed p g η u w).Lower (Fintype.card J - η) z := by
  intro cost thin
  have e : exp (Fintype.card ((X ⊕ J) × B)*g) ≤
      exp ((Fintype.card X + η)*(Fintype.card B*g) + cost) := by
    apply girth.size.trans
    refine thin _ ?_ girth.sep
    change plate _ g ⊆ _
    rw [← equiv_plate _ _ (Equiv.sumProdDistrib _ _ _).symm, ← plus_many, plate_plus]
    apply Set.add_subset_add Set.Subset.rfl
    apply Set.image_mono
    exact comp_plate _ _ (hh.prodMap Function.injective_id)
  rw [Fintype.card_prod,Fintype.card_sum,Nat.cast_mul,Nat.cast_add,exp_le_exp] at e
  rw [seed_unit hg]
  linarith

theorem seed_friendly {D r : ℝ} {z : K} (hg : g = log p)
    (cover : Cover (D*(Fintype.card B*g))
      ((Fintype.card X + η + r)*(Fintype.card B*g))
      (plate (many u (plus w id z)) (g+3))) :
    (seed p g η u w).Friendly r D z := by
  rw [← equiv_plate _ _ (Equiv.sumProdDistrib _ _ _).symm, ← plus_many,
    Prod.map_id, plate_plus] at cover
  intro prec hp cost hc
  rw [seed_unit hg] at hp hc
  obtain ⟨t,card,h⟩ := cover
  refine ⟨t,card.trans ?_,fun x hx ↦ ?_⟩
  · rw [exp_le_exp,add_mul]
    exact add_le_add le_rfl hc
  · have pow : (8 : ℕ) • plate (many u w) g ⊆ plate (many u w) (g+3) := by
      simpa only [Nat.cast_ofNat] using! pow_plate (many u w) g 3
    have sub : plate (many u w) g - plate (many u w) g ⊆ plate (many u w) (g+3) := by
      rw [sub_eq_add_neg,neg_plate]
      exact (add_plate _ _).trans (mono_plate _ (by linarith))
    obtain ⟨y,hy,d⟩ := h x (Set.add_subset_add pow (Set.image_mono sub) hx)
    exact ⟨y,hy,d.trans (exp_le_exp.mpr (neg_le_neg hp))⟩

end OAI.ArithmeticGeometry.Langlands.Pack.Sim
