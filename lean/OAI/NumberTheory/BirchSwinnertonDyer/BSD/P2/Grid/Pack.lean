module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Leading

/-!
# Packing by generic sharp tags

Auxiliary leading-position count. Given differences in an integral
pure list and a target cut receiving images under T(difference,r),
we pack from a small source wire via a set of tags. Arithmetic
coefficients are expanded in product adapted basis. For independence:
a kernel relation would give ties of leading scores for all choices
of weights, but the tags are robustly separated.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Subobject

universe v u

namespace BSD.P2.Grid

open SharedCat Ops

open CategoryTheory.Limits Filter
open scoped ENNReal

/-! ## A direct sum criterion -/

section
variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X : C}

omit [LengthInf C] in
private lemma image_le_proj {Y : C} (f : Y ⟶ X) (T : Subobject X) :
    imageSubobject f ≤ T ↔ f ≫ T.proj = 0 := by
  rw [← image_le_kernel_iff, ← pull_bot,pull_proj_bot]

lemma sum_bound {ι : Type*} [Fintype ι] {f : ι → (X ⟶ X)} {S T : Subobject X}
    (h : ∀ j, push (f j) S ≤ T)
    (sep : ∀ R : ι → Subobject X, (∀ j, R j ≤ S) → (∃ j, R j ≠ ⊥) →
      ∃ j B, (¬ push (f j) (R j) ≤ B) ∧ ∀ k ≠ j, push (f k) (R k) ≤ B) :
    Fintype.card ι • esize S ≤ esize T := by
  let A (j : ι) : C := S
  let g : ⨁ A ⟶ X := ∑ j, biproduct.π A j ≫ S.arrow ≫ f j
  have ht : imageSubobject g ≤ T := by
    rw [image_le_proj]
    simp only [g,Preadditive.sum_comp,Category.assoc]
    exact Finset.sum_eq_zero (fun j _ ↦ by rw [push_le_iff.mp (h j),comp_zero])
  suffices Mono g by
    have e := esize_mono ht
    rw [esize_imageSubobject,erk_of_mono,elen_biproduct] at e
    simp only [A,Finset.sum_const,Finset.card_univ] at e; exact e
  refine Preadditive.mono_of_cancel_zero g fun {Y} l hl ↦ ?_
  let u (j) := l ≫ biproduct.π A j ≫ S.arrow
  have eq : ∑ j, u j ≫ f j = 0 := by
    simpa [g,u,Preadditive.comp_sum] using hl
  let R j := imageSubobject (u j)
  have hR (j) : R j ≤ S := by
    unfold R
    rw [show u j = (l ≫ biproduct.π A j) ≫ S.arrow from (Category.assoc ..).symm,
      image_comp]
    exact (push_mono _ le_top).trans (push_arrow_top S).le
  suffices ∀ j, R j = ⊥ by
    refine biproduct.hom_ext _ _ (fun j ↦ ?_)
    rw [zero_comp,← cancel_mono S.arrow,zero_comp,Category.assoc]
    exact image_eq_bot_iff.mp (this j)
  by_contra! ne
  obtain ⟨j,B,bad,good⟩ := sep R hR ne
  have e (k) : push (f k) (R k) ≤ B ↔ (u k ≫ f k) ≫ B.proj = 0 := by
    rw [← image_le_proj,image_comp]
  apply bad
  rw [e]
  have hz : (∑ k, u k ≫ f k) ≫ B.proj = 0 := by rw [eq,zero_comp]
  rwa [Preadditive.sum_comp, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun k _ hk ↦ (e k).mp (good k hk))] at hz

end

/-! ## Small-wire errors and tag separation -/


def plusTilt {K : Type} (β : K → ℝ) : Tilt K :=
  ⟨fun k ↦ (β k)⁺,fun _ ↦ posPart_nonneg _⟩
namespace Engine
open Chassis

variable {K : Type} [Fintype K] {pens : K → Pencil}
  {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X Y : C}
  (G : Engine pens X)

variable [SubobjectComplete C] [SubobjectUpper C] [DecidableEq K]
  {F : Level} (L : Site F pens)
  {p : Pole} {a : K → ℚ} {r d : ℚ}

lemma wire_error {R : Subobject X} (hp : L.S.Touch p 0) (hd : 0 ≤ d)
    (hw : p.width ≤ L.S.mass * (d*L.S.step))
    (hR : R ≤ G.W p (fun _ ↦ d)) (hr : R ≠ ⊥) :
    ∃ f, Position.Error L.S.step d f ∧
      ∀ β : K → ℝ, G.Tight L (plusTilt β) R (fun _ ↦ d) (f β) := by
  have hs : 0 ≤ d * L.S.step := mul_nonneg (by positivity) L.S.digits.pos.le
  choose f low tight using fun β ↦ G.exists_tight L (plusTilt β) hp hs hw hR hr
  refine ⟨f,⟨by simpa [plusTilt,Tilt.cap] using low 0,?_⟩,tight⟩
  intro β γ h
  have ⟨lo,hi⟩ := (tight β).tilt_diff (tight γ) (fun k ↦ posPart_mono (h k))
  refine ⟨lo,hi.trans ?_⟩
  simp only [Tilt.cap,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun k _ ↦ ?_)
  rw [← sub_mul]
  refine mul_le_mul_of_nonneg_right (show (γ k)⁺ - (β k)⁺ ≤ γ k - β k from ?_) (by positivity)
  have := h k
  grind [posPart_def]

lemma packed_tags {ι : Type*} [Fintype ι] {s : ι → Sec pens} (tag : ι → Position K)
    (apart : ∀ j k, j ≠ k → Position.Apart L.S.step (tag j) (tag k))
    (V : Position.Vista K)
    (sharp : ∀ j, ∀ β ∈ V.window,
      G.Sharp L (plusTilt β) (s j) a ((tag j).value β))
    (hd : 0 ≤ d) (hr : d < r) (hp : L.S.Touch p 0)
    (hw : p.width ≤ L.S.mass * (d*L.S.step))
    {T : Subobject X}
    (target : ∀ j, (G.T (s j) r).act (G.W p (fun _ ↦ d)) ≤ T) :
    Fintype.card ι • esize (G.W p (fun _ ↦ d)) ≤ esize T := by
  classical
  refine sum_bound (f := fun j ↦ (G.T (s j) r).arr) target ?_
  intro R hR ne
  choose! f err tight using fun j ↦ G.wire_error L hp hd hw (hR j)
  let y β j := f j β + r * (tag j).value β
  have pos := hd.trans_lt hr
  obtain ⟨β,h,inj⟩ := Position.separate (I := {j // R j ≠ ⊥}) V L.S.digits.pos
    (Rat.cast_pos.mpr pos) (Rat.cast_lt.mpr hr) (fun j ↦ tag j.val)
    (fun _ _ ne ↦ apart _ _ (Subtype.val_injective.ne ne))
    (fun j ↦ f j.val) (fun j ↦ err j j.prop)
  have hsep (i) (hi : R i ≠ ⊥) (j) (hj : R j ≠ ⊥) (n : i ≠ j) : y β i ≠ y β j :=
    inj.ne (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) (fun e ↦ n (congrArg Subtype.val e))
  have ht (j) (hj : R j ≠ ⊥) :
      G.Tight L (plusTilt β) ((G.T (s j) r).act (R j)) ((fun _ ↦ d)+r • a) (y β j) :=
    (sharp j β h).echo pos.le (tight j hj β)
  let u := Finset.univ.filter fun j ↦ R j ≠ ⊥
  have hu (j) : j ∈ u ↔ R j ≠ ⊥ := by simp [u]
  obtain ⟨j,hj,hmin⟩ := u.exists_min_image (y β)
    (ne.imp (fun j ↦ (hu j).mpr))
  rw [hu] at hj
  open Topology in
    have ev : ∀ᶠ z in 𝓝[>] (y β j), ∀ k, R k ≠ ⊥ → k ≠ j → z < y β k := by
      simp only [eventually_all]
      exact fun k hk hk' ↦ eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (lt_of_le_of_ne (hmin k ((hu k).mpr hk)) (hsep j hj k hk hk'.symm)))
  obtain ⟨z,hz,hz'⟩ := (eventually_mem_nhdsWithin.and ev).exists
  refine ⟨j, G.band L (plusTilt β) (_+r • a) z, fun bad ↦
    (show y β j < z from hz).not_ge ((ht j hj).max bad), fun k hk ↦ ?_⟩
  by_cases he : R k = ⊥
  · simp [he]
  exact (ht k he).le.trans (G.band_anti L _ (hz' k he hk).le)

end Engine


namespace Position

variable {K I A : Type} [Fintype K] [Finite I] [Finite A]
  {F : Level} {S : Spot F}

/-- Read the valuation, then the lexicographic index.
On one vista (patch of weight space) these positions are least. -/
lemma harvest_lex (D : Digits S) {J : I → K → ℕ} (inj : Function.Injective J)
    (x : A → I → Qbar) (hx : Function.Injective x)
    (fx : ∀ a i, x a i ∈ F.toIntermediateField) :
    ∃ (V : Vista K) (T : Finset (Position K)),
      (∀ p ∈ T, ∃ a b i, x a i - x b i ≠ 0 ∧
        p = ⟨S.depth (x a i - x b i), J i⟩ ∧
        ∀ β ∈ V.window, ∀ j ≠ i, x a j - x b j ≠ 0 →
          p.value β < (mk (S.depth (x a j - x b j)) (J j)).value β) ∧
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → Apart S.step p q) ∧ Nat.card A ≤ S.v.q ^ T.card := by
  classical
  let : LinearOrder K := WellOrderingRel.isWellOrder.linearOrder
  let pos a b i := mk (S.depth (x a i - x b i)) (J i)
  let B := {u : A × A × I × I //
    (pos u.1 u.2.1 u.2.2.1).key < (pos u.1 u.2.1 u.2.2.2).key}
  obtain ⟨V,h⟩ := view _ _ (fun u : B ↦ u.prop)
  refine ⟨V, harvest D inj x fx _ ?_⟩
  intro a b n
  let s := {i | x a i - x b i ≠ 0}
  have sn : s.Nonempty := by
    by_contra e
    exact n (hx (funext fun i ↦ sub_eq_zero.mp (not_not.mp (fun h ↦ e ⟨i,h⟩))))
  obtain ⟨i,hi,min⟩ := s.exists_min_image (fun i ↦ (pos a b i).key) s.toFinite sn
  exact ⟨i,hi,i,hi,rfl, fun β hb j ne hj ↦
    h β hb ⟨(a,b,i,j), lt_of_le_of_ne (min j hj)
      (fun eq ↦ ne.symm (inj (congrArg index (key_inj eq))))⟩⟩

end Position

lemma Spot.mass_step {F : Level} (S : Spot F) :
    S.mass * S.step = Real.log S.v.q / F.degree := by
  have he : S.mass = (S.v.localDegree:ℝ) / F.degree := rfl
  have hp : (S.v.localDegree : ℝ) ≠ 0 := by
    intro e; rw [e,zero_div] at he; exact S.mass_pos.ne' he
  rw [he,step]
  field_simp
namespace Engine
open Chassis

variable {K : Type} [Fintype K] {pens : K → Pencil}
  {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X Y : C}
  (G : Engine pens X)

open Matrix Canvas Position Real

variable [SubobjectComplete C] [SubobjectUpper C] [DecidableEq K]
  {F : Level} (L : Site F pens)

/-- Packing bound for a finite list. The target contains images of
a source wire under operators for all pair differences. We pack using
a smaller, narrow wire contained in that source. -/
theorem pack {ι : Type} [Finite ι] {n : K → ℕ} {x : ι → Frame pens n → Qbar}
    (hinj : Function.Injective x) (hn : L.Gears n)
    (entire : ∀ i j, (inflate pens n (x i-x j)).Entire)
    (level : ∀ i j, (inflate pens n (x i-x j)).AtLevel F)
    {d r : ℚ} (hd : 0 ≤ d) (hr : d < r)
    {p : Pole} (low : Low p) (hp : L.S.Touch p 0)
    (hw : L.S.mass * (d*L.S.step) ≤ p.width)
    {a : K → ℚ} (ha : ∀ k, d ≤ a k)
    {T} (fin : esize T ≠ ⊤)
    (target : ∀ i j, (G.T (inflate pens n (x i-x j)) r).act (G.W p a) ≤ T) :
    G.density * (d:ℝ)^(Fintype.card K + 1) * log (Nat.card ι) / F.degree ≤ rsize T := by
  rcases isEmpty_or_nonempty ι with h|h
  · simpa using rsize_nonneg T
  let o : ι := Classical.choice inferInstance
  let y (i) := L.encode n *ᵥ (x i-x o)
  have iy : Function.Injective y := by
    intro i j e
    have v := congrArg (fun z ↦ L.decode n *ᵥ z) e
    simp [y,mulVec_mulVec,Site.decode_encode hn] at v
    exact hinj v
  have ok (i k) : L.S.OK (y i k) := by
    refine Site.encode_vec_ok hn (fun j ↦ L.S.int_ok ?_) k
    rw [← restrict_inflate pens n (x i-x o)]
    exact ⟨level i o _,entire i o _⟩
  obtain ⟨V,A,lead,sep,card⟩ := harvest_lex L.S.digits (Site.num_injective hn) y iy
    (fun i k ↦ (ok i k).1)
  choose l m k ne win using fun b : A ↦ lead b b.property
  obtain ⟨q,hqp,hq,qw⟩ := hp.narrow hw
  let W := G.W q (fun _ ↦ d)
  have bound : Fintype.card A • esize W ≤ esize T := by
    refine G.packed_tags L (s := fun b ↦ inflate pens n (x (l b)-x (m b)))
      (a := breadth pens n) Subtype.val
      (fun j k ne ↦ sep j j.property k k.property (Subtype.val_injective.ne ne))
      V (fun b β hb ↦ ?_) hd hr hq qw.le
      (fun j ↦ (Op.mono _ (G.W_mono hqp ha)).trans (target _ _))
    have pos (i) := V.pos hb i
    have v (i) : plusTilt β i = β i := posPart_eq_self.mpr (pos i).le
    have sm : (plusTilt β).Small := fun i ↦ by rw [v]; exact V.small hb i
    have p' : (plusTilt β).Positive := fun i ↦ by rw [v]; exact pos i
    apply G.sharp_peak L _ sm p' (.of (pure_inflate _ _ _) (entire _ _)) (level _ _)
      (Site.adapted_peak hn sm p' _ _ (k b) _ _)
    all_goals
      rw [show _ *ᵥ _ = y (l b) - y (m b) by
        simp [y,← mulVec_sub]]
      simp only [Pi.sub_apply,Tilt.dot,v]
    · rw [(win b).1, L.S.abs_eq (ne b)]
      simp [value]
    · intro j h
      by_cases hz : y (l b) j - y (m b) j = 0
      · rw [hz,map_zero]; positivity
      rw [L.S.abs_eq hz,exp_lt_exp]
      exact neg_lt_sub_iff_lt_add.mpr (by simpa [value] using (win b).2 β hb j h hz)
  rw [nsmul_eq_mul,Fintype.card_coe] at bound
  replace bound := ENNReal.toReal_mono fin bound
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at bound
  refine le_trans ?_ (show (A.card:ℝ) * rsize W ≤ rsize T from bound)
  have l : Real.log (Nat.card ι) ≤ A.card * Real.log L.S.v.q := by
    rw [← Real.log_pow]
    exact Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (by exact_mod_cast card)
  have den := G.density_nonneg
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left l (by positivity)) (Nat.cast_nonneg F.degree)) ?_
  have e : area (fun _ : K ↦ d) = (d:ℝ)^(Fintype.card K) := by
    simp [area_eq (a := fun _ : K ↦ d) (fun _ ↦ hd)]
  unfold W
  have mass := L.S.mass_pos
  have pos := L.S.digits.pos
  rw [G.W_rsize (low.mono hqp),e,qw,posPart_eq_self.mpr (by positivity),mul_left_comm L.S.mass,L.S.mass_step,pow_succ]
  exact le_of_eq (by ring)

end Engine

end BSD.P2.Grid

end OAI.NumberTheory.BirchSwinnertonDyer
