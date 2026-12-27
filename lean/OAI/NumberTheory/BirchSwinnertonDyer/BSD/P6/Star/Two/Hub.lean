module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Root.Sel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Wheel

/-!
# Nonsplit cubic descent as signs at embeddings
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two
open Common Common.Cubic Function IntermediateField

variable {K : Type} [Field K]

/-- The cubic root field of a Weierstrass curve. -/
structure Hub (W : WeierstrassCurve K) (L : Type) [Field L] [Algebra K L] where
  r : Root (W.map (algebraMap K L))
  degree : Module.finrank K L = 3
  gen : K⟮r.a⟯ = ⊤

namespace Hub
open Wheel

/-! ## Even sign vectors -/

-- With three bits and any two determining, this is necessarily the even code.
lemma code {T I : Type} [AddCommGroup T] [Finite T] [Fintype I]
    (f : I → T →+ ZMod 2)
    (hT : Nat.card T = 4) (hI : Fintype.card I = 3)
    (h : ∀ i j, i ≠ j → ∀ t, f i t = 0 → f j t = 0 → t = 0) :
    Injective (fun t i => f i t) ∧
    ∀ s : I → ZMod 2, (∃ t, ∀ i, f i t = s i) ↔ ∑ i, s i = 0 := by
  classical
  rw [← Finset.card_univ] at hI
  obtain ⟨i,j,k,hij,hik,hjk,all⟩ := Finset.card_eq_three.mp hI
  have pair : Bijective ((f i).prod (f j)) := by
    rw [Nat.bijective_iff_injective_and_card, injective_iff_map_eq_zero, Nat.card_prod]
    exact ⟨fun t ht => h i j hij t (congrArg Prod.fst ht) (congrArg Prod.snd ht),
      by simp [hT, Nat.card_eq_fintype_card, ZMod.card]⟩
  have ker (a b : I) (ak : a ≠ k) (ab : a ≠ b) (t) (ht : f a t = 0) :
      f b t + f k t = 0 := by
    have he : f b t = 0 ↔ f k t = 0 :=
      ⟨fun hb => by rw [h a b ab t ht hb, map_zero],
       fun hk => by rw [h a k ak t ht hk, map_zero]⟩
    exact (show ∀ x y : ZMod 2, (x = 0 ↔ y = 0) → x + y = 0 by decide) _ _ he
  have sum (t) : f i t + (f j t + f k t) = 0 := by
    obtain ⟨u,hu⟩ := pair.surjective (f i t,0)
    obtain ⟨hi,hj⟩ := Prod.mk.inj hu
    have e := ker i j hik hij (t-u) (by rw [map_sub, hi, sub_self])
    rw [map_sub, hj, sub_zero, map_sub, ← add_sub_assoc, sub_eq_zero] at e
    rw [e, ← hi]
    exact ker j i hjk hij.symm u hj
  refine ⟨fun t u e => pair.injective (Prod.ext (congrFun e i) (congrFun e j)), fun s => ?_⟩
  rw [all, Finset.sum_insert (by simp [hij,hik]), Finset.sum_insert (by simp [hjk]),
    Finset.sum_singleton]
  constructor
  · rintro ⟨t,e⟩; simp_rw [← e]; exact sum t
  · intro hs
    obtain ⟨t,e⟩ := pair.surjective (s i,s j)
    obtain ⟨hi,hj⟩ := Prod.mk.inj e
    rw [← hi, ← hj, ← sum t, add_right_inj, add_right_inj] at hs
    refine ⟨t,fun a => ?_⟩
    have : a = i ∨ a = j ∨ a = k := by simpa [all] using (Finset.mem_univ a)
    rcases this with rfl|rfl|rfl
    exacts [hi, hj, hs.symm]

variable {W : WeierstrassCurve K} {L : Type} [Field L] [Algebra K L]
  (d : Hub W L)
variable {F E : Type} [Field F] [Algebra K F] [Field E] [Algebra K E]

def root (j : L →ₐ[K] F) : Root (W.map (algebraMap K F)) := ⟨j d.r.a, by
  change rhs (W.map (algebraMap K F)) ((j : L →+* F) d.r.a) = 0
  rw [← map_triangle W j.comp_algebraMap, ← map_rhs, d.r.eq_zero, map_zero]⟩

variable [W.IsElliptic]

section

variable [CharZero K]

/-- Sign as a bit. -/
def shift [IsAlgClosed F] (j : L →ₐ[K] F) :
    {s : ntors ((ec W).pts F) 2 →+ ZMod 2 //
      ∀ [CharZero F] (t), ε (s t) = (d.root j).sign t.val} := by
  have := charZero_of_injective_algebraMap (algebraMap K F).injective
  let r := d.root j
  choose s hs using fun t : ntors ((ec W).pts F) 2 =>
    exists_ε (x := r.sign t.val) (y := 1) (by rw [Root.sign_sq, one_pow])
  simp only [mul_one] at hs
  refine ⟨⟨⟨s,?_⟩, ?_⟩, fun t => (hs t).symm⟩
  · apply ε_injective (R := F)
    rw [← hs, ε_zero]
    exact r.sign_zero
  · intro t u
    apply ε_injective (R := F)
    rw [ε_add]
    change ε (s (t+u)) = ε (s t) * ε (s u)
    rw [← hs, ← hs, ← hs]
    obtain ⟨P,hp⟩ := (ec W).surjective_nsmul (algebraMap K F) 2 r.point
    exact r.sign_add (P := P) (fun e => r.point_ne_zero (hp.symm.trans e)) t.property u.property

lemma natural [IsAlgClosed F] [IsAlgClosed E] (i : F →ₐ[K] E) (j : L →ₐ[K] F) (t) :
    (d.shift (i.comp j)).val (ntors.map 2 ((ec W).mapPts i) t) =
      (d.shift j).val t := by
  have := charZero_of_injective_algebraMap (algebraMap K F).injective
  have := charZero_of_injective_algebraMap (algebraMap K E).injective
  apply ε_injective (R := E)
  rw [(d.shift _).property, ← ε_map _ i, (d.shift j).property]
  exact ((d.root j).map_sign _ (map_triangle W i.comp_algebraMap) (d.root _) rfl t.val).symm

lemma apart [IsAlgClosed F] (i j : L →ₐ[K] F) (hne : i ≠ j) (t)
    (hi : (d.shift i).val t = 0) (hj : (d.shift j).val t = 0) : t = 0 := by
  have := charZero_of_injective_algebraMap (algebraMap K F).injective
  have sep : (d.root i).a ≠ (d.root j).a := by
    intro he
    let f := (⊤ : IntermediateField K L).val
    have : i.comp f = j.comp f :=
      algHom_ext_of_eq_adjoin K d.gen.symm (by rintro _ rfl; exact he)
    exact hne (AlgHom.ext fun x => DFunLike.congr_fun this ⟨x,trivial⟩)
  exact Subtype.ext ((d.root i).sign_detect (d.root j) sep _
    (by rw [← (d.shift i).property, hi, ε_zero])
    (by rw [← (d.shift j).property, hj, ε_zero]))

variable [FiniteDimensional K L]

def wheel : Wheel (ec W).toAV L := by
  have cs := code (fun i : L →ₐ[K] AlgebraicClosure K => (d.shift i).val)
    Root.tors_card (by rw [AlgHom.card, d.degree]) d.apart
  exact ⟨fun i => (d.shift i).val, d.natural, cs.1, cs.2, d.degree.symm ▸ (by decide : Odd 3)⟩

/-! ## Evaluation -/

variable [CharZero F]

lemma character_eq (j : L →ₐ[K] F) :
    d.wheel.character j = (d.root j).character := by
  ext t
  exact muRep.ext ((d.shift (leaf j)).property t)

lemma eval_eq (j : L →ₐ[K] F) (P : (ec W).pts F) :
    d.wheel.eval j P = (d.root j).eval P := by
  unfold Wheel.eval Wheel.vk
  rw [character_eq]
  exact (d.root j).read_kummer P

variable [CharZero L]

lemma read_eval (P : (ec W).pts K) :
    d.wheel.read ((ec W).kummerMod 2 P) = d.r.eval ((ec W).extend K L P) := by
  rw [d.wheel.read_kummer, eval_eq]; rfl

/-- Kummer image as square classes. -/
def image : AddSubgroup (Sq L) :=
  ((ec W).kummerMod 2).range.map d.wheel.read

lemma mem_image_of_rhs (x y : K) (h : y^2 = rhs W x) :
    sc (algebraMap K L x - d.r.a) ∈ d.image := by
  let P : Point W := .affine x (y - shear W x) (by rwa [equation_iff, sub_add_cancel])
  have hp : 2 • P ≠ 0 := by
    intro e
    have : P = 0 := congrArg Subtype.val (d.wheel.tors_eq_zero ⟨P,e⟩)
    rw [Point.zero_eq_origin] at this
    exact Point.affine_ne_origin _ _ _ this
  refine ⟨_, ⟨P,rfl⟩, (d.read_eval P).trans ?_⟩
  change d.r.eval (push (algebraMap K L) rfl P) = _
  rw [d.r.eval_off (by rwa [← map_nsmul, Ne, push_eq_zero]), x_push, x_affine]

end

/-! ## Local images -/

section

variable [CharZero E] (i : F →ₐ[K] E) (j : L →ₐ[K] E)

def localMap : Point (W.map (algebraMap K F)) →+ Sq E :=
  (d.root j).eval.comp (push _ (map_triangle W i.comp_algebraMap))

def localImage : AddSubgroup (Sq E) := (d.localMap i j).range

lemma mem_localImage_of_rhs [CharZero F] (x y : F)
    (h : y^2 = rhs (W.map (algebraMap K F)) x) (hy : y ≠ 0) :
    sc (i x - j d.r.a) ∈ d.localImage i j := by
  let V := W.map (algebraMap K F)
  let P : Point V := .affine x (y - shear V x) (by rwa [equation_iff, sub_add_cancel])
  have e : P ≠ 0 := by rw [Point.zero_eq_origin]; exact Point.affine_ne_origin _ _ _
  refine ⟨P, ?_⟩
  rw [localMap, AddMonoidHom.comp_apply, Root.eval_off, x_push, x_affine]
  · rfl
  · rw [← map_nsmul, Ne, push_eq_zero, dup_eq_zero e]
    simpa [ordinate,P]

lemma dvd_localImage [CharZero F] :
    Nat.card (d.localImage i j) ∣
      Nat.card ((ec (W.map (algebraMap K F))).kummerMod 2).range := by
  rw [localImage, ← AddSubgroup.index_ker, ← AddSubgroup.index_ker]
  apply AddSubgroup.index_dvd_of_le
  intro P h
  obtain ⟨Q,rfl⟩ := ((ec (W.map (algebraMap K F))).kummerMod_eq_zero_iff 2 P).mp h
  exact (map_nsmul (d.localMap i j) 2 Q).trans (Sq.two_nsmul _)

lemma card_localImage (p : Nat.Primes) [Algebra K ℚ_[p]] (k : ℚ_[p] →ₐ[K] E)
    (h : ∀ x, rhs (W.map (algebraMap K ℚ_[p])) x ≠ 0) :
    Finite (d.localImage k j) ∧ Nat.card (d.localImage k j) ≤ 2 := by
  let V := W.map (algebraMap K ℚ_[p])
  have all (P : ntors (Point V) 2) : P = 0 := by
    apply Subtype.ext
    by_contra hP
    obtain ⟨r,-⟩ := Root.exists_point hP P.property
    exact h _ r.eq_zero
  have one : Nat.card (ntors ((ec V).pts ℚ_[p]) 2) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => (all x).trans (all y).symm⟩, ⟨0⟩⟩
  have hd : Nat.card (d.localImage k j) ∣ 2 := by
    refine (d.dvd_localImage k j).trans ?_
    rw [Classes.card_kummer_padic p (ec V).toAV (Cubic.dim V), one, mul_one]
    split <;> decide
  exact ⟨Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero (by decide) hd),
    Nat.le_of_dvd (by decide) hd⟩

end

/-- A local witness (one x-coordinate simultaneously). -/
def Witness (B : Type) [Field B] [Algebra K B] (ξ : Sq L) : Prop :=
  ∃ x y, y^2 = rhs (W.map (algebraMap K B)) x ∧ y ≠ 0 ∧
  ∀ {C : Type} [Field C] [Algebra K C] (i : B →ₐ[K] C) (j : L →ₐ[K] C),
    i x ≠ j d.r.a ∧ Sq.map j.toRingHom ξ = sc (i x - j d.r.a)

variable {d} in
lemma Witness.mem [CharZero F] [CharZero E] {ξ} (h : d.Witness F ξ)
    (i : F →ₐ[K] E) (j : L →ₐ[K] E) :
    Sq.map j.toRingHom ξ ∈ d.localImage i j := by
  obtain ⟨x,y,he,hy,pass⟩ := h
  rw [(pass i j).2]
  exact d.mem_localImage_of_rhs i j x y he hy

/-! ## Selmer group -/

variable [FiniteDimensional K L] [CharZero L] [NumberField K]

lemma card_image_eq :
    Nat.card d.image = Nat.card ((ec W).kummerMod 2).range :=
  AddSubgroup.card_map_of_injective d.wheel.injective_read

lemma card_image :
    Nat.card d.image = 2^(ec W).rank := by
  rw [card_image_eq, Classes.card_kummer, d.wheel.card_ntors, mul_one]

instance : Finite d.image :=
  Nat.finite_of_card_ne_zero (by rw [card_image]; positivity)

variable [Places K]

/-- Two-Selmer image as square classes. -/
def sel : AddSubgroup (Sq L) :=
  (Classes.sel (ec W).toAV).map d.wheel.read

lemma image_le_sel : d.image ≤ d.sel := by
  rintro _ ⟨_,⟨P,rfl⟩,rfl⟩
  exact ⟨_, Classes.kummer_mem_sel _ P, rfl⟩

lemma norm_sel {ξ} (h : ξ ∈ d.sel) :
    Sq.norm K ξ = 0 := by
  obtain ⟨c,-,rfl⟩ := h
  exact d.wheel.norm_read c

lemma card_sel_eq :
    Nat.card d.sel = Nat.card (Classes.sel (ec W).toAV) :=
  AddSubgroup.card_map_of_injective d.wheel.injective_read

lemma card_sel :
    Nat.card d.sel = Nat.card d.image * Nat.card (ntors (ec W).Sha 2) := by
  rw [card_sel_eq, Classes.card_sel, card_image_eq]

instance : Finite d.sel := by
  apply Nat.finite_of_card_ne_zero
  rw [card_sel_eq]
  have := Classes.finite_sel (ec W).toAV
  exact Nat.card_pos.ne'

lemma clear (h : d.image = d.sel) (n : ℕ) (e : Nat.card d.image = 2^n) :
    (ec W).rank = n ∧ ∀ c : (ec W).Sha, 2 • c = 0 → c = 0 := by
  rw [card_image] at e
  refine ⟨(pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective e, ?_⟩
  have a := d.card_sel.symm
  rw [← h, mul_eq_left₀ Nat.card_pos.ne', Nat.card_eq_one_iff_unique] at a
  exact fun c hc => congrArg Subtype.val (a.1.elim ⟨c,hc⟩ 0)

lemma witness (v : Place K) {ξ} (h : ξ ∈ d.sel) :
    d.Witness v.Completion ξ := by
  obtain ⟨c,hc,rfl⟩ := h
  let V := W.map (algebraMap K v.Completion)
  have := Classes.infinite_points (ec V).toAV (Cubic.dim V)
  obtain ⟨P,hp,e⟩ := Classes.off_two (ec V).toAV _
    ((Classes.obs_eq_zero ..).mpr ((Classes.mem_sel ..).mp hc v))
  change Point V at P
  change 2 • P ≠ 0 at hp
  refine ⟨_,_, ordinate_sq (ne_zero_of_dup hp), ordinate_ne hp, ?_⟩
  intro C _ _ i j
  have := charZero_of_injective_algebraMap (algebraMap K C).injective
  rw [← d.wheel.eval_local c v.prolong P e i j, eval_eq]
  let Q := push _ (map_triangle W i.comp_algebraMap) P
  have hq : 2 • Q ≠ 0 := by
    unfold Q; rwa [← map_nsmul, Ne, push_eq_zero]
  rw [← show x Q = i (x P) from x_push ..]
  exact ⟨(d.root j).x_ne hq, (d.root j).eval_off hq⟩

end Hub

namespace Hub

variable {V : WeierstrassCurve ℚ} [V.IsElliptic] {L : Type} [Field L] [NumberField L]
  (d : Hub V L)

lemma padic (p : Nat.Primes) {ξ} (h : ξ ∈ d.sel) :
    d.Witness ℚ_[p] ξ :=
  d.witness (.finite p) h

lemma real {ξ} (h : ξ ∈ d.sel) : d.Witness ℝ ξ :=
  d.witness (.infinite ratInf) h

end Hub
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two
