module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.EnvScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Relax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Into
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Cyl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum.BinSum

/-!
# Relaxation for degree schemes
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open SharedCat _root_.CategoryTheory CategoryTheory Limits Filter Topology

variable {I : Type u}

section

variable {R : Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  {D : Decoration R} {X Y : R}

section Sum

variable {G : Type u} [SmallCategory G] [Abelian G] [Length G]
    {F : R ⥤ G} [F.Additive]

lemma Scheme.degree_le_sum (s : Scheme D F) (x : D.Mark X) (y : D.Mark Y)
    (S : Subobject (F.obj (X ⊞ Y))) :
    s.degree (D.add x y) S ≤
      s.degree x (S.pull (F.map biprod.inl)) + s.degree y (S.push (F.map biprod.snd)) := by
  let b := (BinSum.std X Y).image F
  have h₁ :
      sumCut F (S.pull (F.map biprod.inl)) (⊥ : Subobject (F.obj Y)) =
      sumCut F ⊤ ⊥ ⊓ S := by
    simp only [sumCut, Subobject.push_bot, sup_bot_eq, Subobject.push_pull,
      Subobject.push_top]
  have h₂ :
      sumCut F (⊤ : Subobject (F.obj X)) (S.push (F.map biprod.snd)) =
      sumCut F ⊤ ⊥ ⊔ S := by
    change b.subobj ⊤ (S.push b.snd) = b.subobj ⊤ ⊥ ⊔ S
    simp only [BinSum.subobj_eq_pull, Subobject.pull_top, top_inf_eq, Subobject.pull_push,
      Subobject.pull_bot]
  have h := (s.degree (D.add x y)).supermodular (sumCut F ⊤ ⊥) S
  rw [← h₁, ← h₂, s.sum, s.sum, s.sum, Degree.bot, add_zero, add_zero,
    add_left_comm _ ((s.degree x) ⊤)] at h
  exact (WithBot.add_le_add_iff_left (s.degree x).top).mp h

end Sum

variable {C : I → Type u} [∀ i, SmallCategory (C i)] [∀ i, Abelian (C i)]
    [∀ i, Length (C i)] {U : Ultra C} {F : ∀ i, R ⥤ C i}
    (hF : U.Lands F)

omit [∀ i, Length (C i)] [SymmetricCategory R] [MonoidalPreadditive R]
  [MonoidalCategory R] in
lemma sumCut_into (A : ∀ i, Subobject ((F i).obj X)) (B : ∀ i, Subobject ((F i).obj Y)) :
    U.cut ((U.into F hF).obj (X ⊞ Y)) (fun i => sumCut (F i) (A i) (B i)) =
    sumCut (U.into F hF)
      (U.cut ((U.into F hF).obj X) A)
      (U.cut ((U.into F hF).obj Y) B) := by
  rw [sumCut, Ultra.into_map, Ultra.into_map, ← Ultra.cut_push, ← Ultra.cut_push,
    ← Ultra.cut_sup]
  rfl

namespace Scheme

variable [∀ i, (F i).Additive] (s : ∀ i, Scheme D (F i))

private lemma relaxed_sum {w : I → ℝ} {x : D.Mark X} {y : D.Mark Y}
    {a b c}
    (ha : Relaxed w ((U.into F hF).obj X) (fun i => (s i).degree x) a)
    (hb : Relaxed w ((U.into F hF).obj Y) (fun i => (s i).degree y) b)
    (hc : Relaxed w ((U.into F hF).obj (X ⊞ Y)) (fun i => (s i).degree (D.add x y)) c)
    (A B) :
    c (sumCut (U.into F hF) A B) = a A + b B := by
  apply le_antisymm
  · by_cases h : c (sumCut (U.into F hF) A B) = ⊥
    · exact h ▸ bot_le
    have hr : c.Rat (sumCut (U.into F hF) A B) := h
    obtain ⟨S, e, rat, k⟩ := hc.recover hr
    let T (i) := (S i).pull ((F i).map biprod.inl)
    let V (i) := (S i).push ((F i).map biprod.snd)
    let frame := (BinSum.std X Y).image (U.into F hF)
    have et : U.cut ((U.into F hF).obj X) T = A := by
      refine (U.cut_pull ((U.into F hF).obj X) ((U.into F hF).obj (X ⊞ Y))
        (fun i => (F i).map biprod.inl) S).trans ?_
      rw [e]
      exact frame.pull_inl A B
    have ev : U.cut ((U.into F hF).obj Y) V = B := by
      refine (U.cut_push ((U.into F hF).obj (X ⊞ Y)) ((U.into F hF).obj Y)
        (fun i => (F i).map biprod.snd) S).trans ?_
      rw [e]
      exact frame.push_snd A B
    have hi : ∀ᶠ i in U.u,
        ((s i).degree x).Rat (T i) ∧ ((s i).degree y).Rat (V i) ∧
        ((s i).degree (D.add x y)).val (S i) ≤
          ((s i).degree x).val (T i) + ((s i).degree y).val (V i) := by
      filter_upwards [rat] with i hi
      have hz : _ ≤ (s i).degree x (T i) + (s i).degree y (V i) :=
        (s i).degree_le_sum x y (S i)
      have hn := WithBot.add_ne_bot.mp (ne_bot_of_le_ne_bot hi hz)
      refine ⟨hn.1, hn.2, ?_⟩
      rw [← WithBot.coe_le_coe, WithBot.coe_add, hi.coe, Degree.Rat.coe hn.1, Degree.Rat.coe hn.2]
      exact hz
    have ka := ha.below (hi.mono fun _ => And.left)
    have kb := hb.below (hi.mono fun _ hi => hi.2.1)
    rw [et] at ka
    rw [ev] at kb
    rw [← hr.coe]
    refine (ka.add kb).le k ?_
    filter_upwards [hi, ha.scaled] with i hi wi
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hi.2.2 wi.1
  · by_cases ka : a A = ⊥
    · simp [ka]
    by_cases kb : b B = ⊥
    · simp [kb]
    have ra : a.Rat A := ka
    have rb : b.Rat B := kb
    obtain ⟨T, rfl, hr, k⟩ := ha.recover ra
    obtain ⟨V, rfl, hr', k'⟩ := hb.recover rb
    rw [← ra.coe, ← rb.coe, ← WithBot.coe_add, ← sumCut_into]
    refine hc.le _ (k.add k') ?_
    filter_upwards [hr, hr'] with i ri ri'
    have hz := (s i).sum x y (T i) (V i)
    rw [← ri.coe, ← ri'.coe, ← WithBot.coe_add] at hz
    have hr := Degree.rat_of_le hz.ge
    refine ⟨hr, ?_⟩
    have e := WithBot.coe_eq_coe.mp (hr.coe.trans hz)
    rw [e, mul_add]

private lemma relaxed_le {w : I → ℝ} {x : D.Mark X} {y : D.Mark Y} (f : X ⟶ Y)
    {a b}
    (ha : Relaxed w ((U.into F hF).obj X) (fun i => (s i).degree x) a)
    (hb : Relaxed w ((U.into F hF).obj Y) (fun i => (s i).degree y) b)
    (hf : ∀ i S, (s i).degree y (S.push ((F i).map f)) = (s i).degree x S)
    (A) : a A ≤ b (A.push ((U.into F hF).map f)) := by
  by_cases h : a A = ⊥
  · exact h ▸ bot_le
  have hr : a.Rat A := h
  obtain ⟨S, rfl, rat, k⟩ := ha.recover hr
  rw [← hr.coe, Ultra.into_map, ← Ultra.cut_push]
  refine hb.le _ k ?_
  filter_upwards [rat] with i hi
  have eq := (hf i (S i)).trans hi.coe.symm
  have hr' := Degree.rat_of_le eq.ge
  exact ⟨hr', by rw [WithBot.coe_eq_coe.mp (hr'.coe.trans eq)]⟩

/-- Relaxation again gives a degree scheme. -/
lemma exists_relaxed [CountablyIncomplete U.u]
    {w : I → ℝ} (hw : U.ScaledBy w)
    (ht : ∀ {X} (x : D.Mark X), SlopeUI U.u w (fun i => (s i).degree x)) :
    ∃ t : Scheme D (U.into F hF), ∀ {X} (x : D.Mark X),
      Relaxed w ((U.into F hF).obj X) (fun i => (s i).degree x) (t.degree x) := by
  choose d hd using fun X (x : D.Mark X) =>
    Bundles.exists_relaxed w ((U.into F hF).obj X) (fun i => (s i).degree x) hw (ht x)
  refine ⟨{ degree := fun x => d _ x
            sum := fun x y => relaxed_sum hF s (hd _ x) (hd _ y) (hd _ (D.add x y))
            invariant := ?_ }, fun x => hd _ x⟩
  intros X Y x y e he A
  refine le_antisymm ?_ (relaxed_le hF s _ (hd _ x) (hd _ y)
    (fun i => (s i).invariant he) _)
  have k := relaxed_le hF s e.inv (hd _ y) (hd _ x)
    (by
      intro i S
      rw [← (s i).invariant he, ← Subobject.push_comp, ← Functor.map_comp, e.inv_hom_id,
        CategoryTheory.Functor.map_id, Subobject.push_id])
    (A.push ((U.into F hF).map e.hom))
  rwa [← Subobject.push_comp, ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id,
    Subobject.push_id] at k

end Scheme
end

/-! ### Also taking limits of cylinder systems -/

namespace Cyl

open MonoidalCategory

variable {R : Type u} [SmallCategory R] [MonoidalCategory R] {X Y : R}
variable {C : I → Type u} [∀ i, SmallCategory (C i)] [∀ i, Abelian (C i)]
    {U : Ultra C} {F : ∀ i, R ⥤ C i}
    (hF : U.Lands F) (c : ∀ i, Cyl (F i))

/-- Cylinders on the limit are computed on representatives. -/
structure IsUltra (c : ∀ i, Cyl (F i)) (z : Cyl (U.into F hF)) : Prop where
  left {X : R} (Y : R) (S : ∀ i, Subobject ((F i).obj X)) :
    z.left Y (U.cut ((U.into F hF).obj X) S) =
      U.cut ((U.into F hF).obj (X ⊗ Y)) (fun i => (c i).left Y (S i))

lemma IsUltra.right [SymmetricCategory R] {hF : U.Lands F} {c z}
    (h : IsUltra hF c z) (X : R) (S : ∀ i, Subobject ((F i).obj Y)) :
    z.right X (U.cut ((U.into F hF).obj Y) S) =
      U.cut ((U.into F hF).obj (X ⊗ Y)) (fun i => (c i).right X (S i)) := by
  rw [Cyl.right, h.left, Ultra.into_map, ← Ultra.cut_push]
  rfl

private lemma exists_of_left
    (l : ∀ X Y : R, Subobject ((U.into F hF).obj X) →
      Subobject ((U.into F hF).obj (X ⊗ Y)))
    (hl : ∀ X Y (S : ∀ i, Subobject ((F i).obj X)),
      l X Y (U.cut ((U.into F hF).obj X) S) =
        U.cut ((U.into F hF).obj (X ⊗ Y)) (fun i => (c i).left Y (S i))) :
    ∃ z, IsUltra hF c z := by
  refine ⟨{
    left := fun Y => l _ Y
    left_bot := ?_
    left_top := ?_
    left_inf := ?_
    left_sup := ?_
    left_maps := ?_
    left_unit := ?_
    left_assoc := ?_ }, ⟨fun Y => hl _ Y⟩⟩
  · intro X Y
    simpa only [Ultra.cut_bot, left_bot] using hl X Y (fun _ => ⊥)
  · intro X Y
    simpa only [Ultra.cut_top, left_top] using hl X Y (fun _ => ⊤)
  · intro X Y a b
    obtain ⟨S, rfl⟩ := U.cut_surjective _ a
    obtain ⟨T, rfl⟩ := U.cut_surjective _ b
    rw [← Ultra.cut_inf, hl, hl, hl, ← Ultra.cut_inf]
    exact congrArg _ (funext fun i => (c i).left_inf Y (S i) (T i))
  · intro X Y a b
    obtain ⟨S, rfl⟩ := U.cut_surjective _ a
    obtain ⟨T, rfl⟩ := U.cut_surjective _ b
    rw [← Ultra.cut_sup, hl, hl, hl, ← Ultra.cut_sup]
    exact congrArg _ (funext fun i => (c i).left_sup Y (S i) (T i))
  · intro X Y X' Y' f g a b hab
    obtain ⟨S, rfl⟩ := U.cut_surjective _ a
    obtain ⟨T, hT⟩ := U.cut_surjective _ b
    let T' (i) := (S i).push ((F i).map f) ⊔ T i
    have e : U.cut ((U.into F hF).obj X') T' = b := by
      unfold T'
      rw [Ultra.cut_sup, hT]
      exact congrArg (· ⊔ b) (U.cut_push ((U.into F hF).obj X) ((U.into F hF).obj X')
        (fun i => (F i).map f) S) |>.trans (sup_eq_right.mpr hab)
    rw [← e, hl, hl, Subobject.MapsTo, Ultra.into_map, ← Ultra.cut_push]
    exact U.cut_le _ (.of_forall fun i =>
      ((c i).left_maps g (show Subobject.MapsTo ((F i).map f) (S i) (T' i)
        from le_sup_left)).push_le)
  · intro X a
    obtain ⟨S, rfl⟩ := U.cut_surjective _ a
    rw [hl, Ultra.into_map, ← Ultra.cut_push]
    exact congrArg _ (funext fun i => (c i).left_unit (S i))
  · intro X Y Z a
    obtain ⟨S, rfl⟩ := U.cut_surjective _ a
    rw [hl, hl, hl, Ultra.into_map, ← Ultra.cut_push]
    exact congrArg _ (funext fun i => (c i).left_assoc Y Z (S i))

/-- Cylinder systems also pass to the limit when they scale size by
constants. -/
lemma exists_ultra [∀ i, Length (C i)]
    {w : I → ℝ} (hw : U.ScaledBy w)
    (r : R → ℝ)
    (hc : ∀ i {X} (Y : R) (S : Subobject ((F i).obj X)),
      size ((c i).left Y S) = size S * r Y) :
    ∃ z, IsUltra hF c z ∧
      (∀ {X} (Y : R) (A : Subobject ((U.into F hF).obj X)),
        size (z.left Y A) = size A * r Y) := by
  let q (X) := U.cut ((U.into F hF).obj X)
  let k (X Y) (S : ∀ i, Subobject ((F i).obj X)) :=
    q (X ⊗ Y) (fun i => (c i).left Y (S i))
  have hs (X Y S) : size (k X Y S) = size (q X S) * r Y := by
    refine tendsto_nhds_unique
      (hw.tendsto_size ((U.into F hF).obj (X ⊗ Y)) (fun i => (c i).left Y (S i))) ?_
    exact ((hw.tendsto_size ((U.into F hF).obj X) S).mul_const (r Y)).congr fun i => by
      rw [hc, mul_assoc]
  have hd (X Y S T) : dist (k X Y S) (k X Y T) =
      dist (q X S) (q X T) * r Y := by
    refine tendsto_nhds_unique
      (hw.tendsto_dist ((U.into F hF).obj (X ⊗ Y))
        (fun i => (c i).left Y (S i)) (fun i => (c i).left Y (T i))) ?_
    exact ((hw.tendsto_dist ((U.into F hF).obj X) S T).mul_const (r Y)).congr fun i => by
      rw [LengthLattice.dist_eq, LengthLattice.dist_eq, ← left_sup, ← left_inf, hc, hc,
        mul_assoc, sub_mul]
  choose t ht using show ∀ X A, ∃ S, q X S = A from fun X => U.cut_surjective _
  obtain ⟨z, hz⟩ := exists_of_left hF c (fun X Y A => k X Y (t X A)) (by
    intro X Y S
    change k X Y (t X (q X S)) = k X Y S
    rw [← dist_eq_zero, hd, ht, dist_self, zero_mul])
  refine ⟨z, hz, ?_⟩
  intro X Y A
  obtain ⟨S, rfl⟩ := U.cut_surjective _ A
  rw [hz.left]
  exact hs X Y S

end Cyl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
