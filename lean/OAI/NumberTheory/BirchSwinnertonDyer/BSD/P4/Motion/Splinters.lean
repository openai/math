module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Exhibit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.ProtoQ


/-! ## The fleet of relations

For recovering the mobile envelope of a packet it suffices to provide
finitely many rows mapping to the slot over packet dresses, each in
the image of the envelope, exhibiting the packet as a supported
split cokernel at each test. No uniformity on the splitting is required
(in contrast to the placement and mobility of the row generators).
This is used to deal with a plateau involving more than one leg; or
to recover a step using a single relation.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log
open scoped Entries

variable {I : Type} [Fintype I]

/-- Supported right resolution, in over-ring coordinates. -/
def Flock {R : Type} [Ring R] {X : I → Raw R} {Y Z : Raw R}
    (a : ∀ i, X i ⟶ Y) (q : Y ⟶ Z) (S : Subring R) : Prop :=
  q.over S ∧ (∀ i, a i ≫ q = 0) ∧
  ∃ (s : Z ⟶ Y) (t : ∀ i, Y ⟶ X i),
    s.over S ∧ (∀ i, (t i).over S) ∧
    s ≫ q = 𝟙 _ ∧ q ≫ s + ∑ i, t i ≫ a i = 𝟙 _

namespace Flock

variable {R : Type} [Ring R] {S : Subring R} {X : I → Raw R} {Y Z : Raw R}
  {a : ∀ i, X i ⟶ Y} {q : Y ⟶ Z}

lemma cod (h : Flock a q S) : Z.over S := by
  obtain ⟨s, _, hs, _, e, _⟩ := h.2.2
  change Proj.Hom.over (𝟙 Z) S
  rw [← e]; exact hs.comp h.1

lemma mono (h : Flock a q S) {T} (k : S ≤ T) : Flock a q T := by
  obtain ⟨s, t, hs, ht, j⟩ := h.2.2
  exact ⟨Proj.Hom.overMono k h.1, h.2.1, s, t, Proj.Hom.overMono k hs,
    fun i => Proj.Hom.overMono k (ht i), j⟩

attribute [local instance] Abelian.hasFiniteBiproducts

lemma maps {x : I → RawOver S} {y z : RawOver S}
    (f : ∀ i, x i ⟶ y) (g : y ⟶ z) (h : Flock (fun i => (f i).raw) g.raw S)
    {C : Type*} [Category* C] [Abelian C] (F : RawOver S ⥤ C) [F.Additive] :
    Epi (F.map g) ∧ ExactPair (biproduct.desc (fun i => F.map (f i))) (F.map g) := by
  let U := RawOver.forget S
  obtain ⟨s, t, hs, ht, e, k⟩ := h.2.2
  let s' : z ⟶ y := RawOver.liftHom _ hs
  let t' (i) : y ⟶ x i := RawOver.liftHom _ (ht i)

  constructor
  · have : IsSplitEpi (F.map g) := by
      refine ⟨⟨F.map s', ?_⟩⟩
      rw [← F.map_comp, ← F.map_id]
      exact congrArg _ (U.map_injective e)
    infer_instance
  have w : biproduct.desc (fun i => F.map (f i)) ≫ F.map g = 0 := by
    refine biproduct.hom_ext' _ _ (fun i => ?_)
    rw [biproduct.ι_desc_assoc, ← F.map_comp, comp_zero]
    have : f i ≫ g = 0 := by
      apply U.map_injective
      rw [U.map_zero]; exact h.2.1 i
    rw [this, F.map_zero]
  refine ⟨w, ContractsMiddle.exact ⟨biproduct.lift (fun i => F.map (t' i)), F.map s', ?_⟩⟩
  change _ ≫ biproduct.desc _ + F.map g ≫ F.map s' = _
  rw [add_comm, biproduct.lift_desc]
  simp only [← F.map_comp, ← F.map_sum, ← F.map_add]
  rw [← F.map_id]
  congr 1
  apply U.map_injective
  rw [U.map_add, U.map_sum]
  exact k

end Flock

variable {C : Context} {d J : Type} [Fintype d] [LinearOrder d]
    {z : Plot C d J} {p : Pen z}

lemma Touch.cokernel {Y Z : Sheets C J} {y : Touch p Y} {q : Y ⟶ Z}
    {X : I → Sheets C J} {a : ∀ i, X i ⟶ Y} (x : ∀ i, Touch p (X i))
    (ha : ∀ i, (x i).OK y (a i))
    (h : ∀ j, Flock (fun i => a i j) (q j) z.R) :
    ∃ t, y.OK t q := by
  let Y' (j) := RawOver.lift _ (y.over j)
  let X' (i j) := RawOver.lift _ ((x i).over j)
  let Z' (j) := RawOver.lift _ (h j).cod
  let s (j i) : X' i j ⟶ Y' j := RawOver.liftHom _ ((ha i).over j)
  let t (j) : Y' j ⟶ Z' j := RawOver.liftHom _ (h j).1
  have r (j) := Flock.maps (s j) (t j) (h j) z.listen
  have : Rep (z.roll Z (fun j => (h j).cod)) :=
    fun j => (P2.reps _).obj_mem_essImage _
  obtain ⟨k, ok⟩ := exists_seal_cokernel (f := z.hear q _ _ (fun j => (h j).1)) p.mirror
    (fun i => (x i).wax) (fun i => (ha i).wax)
    this (fun j => (r j).1) (fun j => (r j).2)
  exact ⟨⟨_, k⟩, ⟨_, ok⟩⟩

lemma Touch.OK.drop {X Y Z : Sheets C J} {x : Touch p X} {y : Touch p Y} {w : Touch p Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (k : x.OK y f) (a : x.OK w h) (e : ∀ j, f j ≫ g j = h j)
    (r : ∀ j, ∃ s : Y j ⟶ X j, s.over z.R ∧ s ≫ f j = 𝟙 _) :
    y.OK w g := by
  let s : Y ⟶ X := fun j => (r j).choose
  have rs : ∀ j, (s j).over z.R := fun j => (r j).choose_spec.1
  have i (j) : s j ≫ f j = 𝟙 _ := (r j).choose_spec.2
  have over (j) : (g j).over z.R := by
    rw [← Category.id_comp (g j), ← i, Category.assoc, e]
    exact (rs j).comp (a.over j)
  refine ⟨over, k.wax.cancel_pre p.mirror.toScene ?_ ?_⟩
  · refine ⟨⟨z.hear s _ _ rs, ?_⟩⟩
    rw [z.hear_comp, ← z.hear_id]
    congr 1
    exact funext i
  · rw [z.hear_comp]
    refine a.wax.of_eq ?_
    congr 1
    exact (funext e).symm

end BSD.P4.Motion

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log

variable {R : Type} [Ring R] {S : Subring R} {I : Type} [Fintype I]
    {X Y : Raw R} {U V : I → Raw R}

/-- Kernel decomposition. Useful also with a partial identity into the
target (grade projection). -/
def Splinters (q : X ⟶ Y) (p : ∀ i, U i ⟶ V i) (a : ∀ i, U i ⟶ X)
    (S : Subring R) (e : X ⟶ X) : Prop :=
  ∃ (s : Y ⟶ X) (t : ∀ i, X ⟶ U i),
    s.over S ∧ (∀ i, (t i).over S) ∧
    (∀ i, t i ≫ p i = 0) ∧ q ≫ s + ∑ i, t i ≫ a i = e

namespace Splinters

variable {q : X ⟶ Y} {p : ∀ i, U i ⟶ V i} {a : ∀ i, U i ⟶ X}

lemma zero : Splinters q p a S 0 :=
  ⟨0, fun _ => 0, .zero, fun _ => .zero, fun _ => zero_comp, by simp⟩

lemma add {e f} (h : Splinters q p a S e) (k : Splinters q p a S f) :
    Splinters q p a S (e + f) := by
  obtain ⟨s, t, hs, ht, hw, rfl⟩ := h
  obtain ⟨s', t', hs', ht', hw', rfl⟩ := k
  refine ⟨s + s', fun i => t i + t' i, hs.add hs', fun i => (ht i).add (ht' i), ?_, ?_⟩
  · intro i
    rw [Preadditive.add_comp, hw i, hw' i, add_zero]
  · simp only [Preadditive.comp_add, Preadditive.add_comp, Finset.sum_add_distrib]
    exact add_add_add_comm ..

lemma sum {J : Type} (l : Finset J) {e : J → (X ⟶ X)}
    (h : ∀ j ∈ l, Splinters q p a S (e j)) :
    Splinters q p a S (∑ j ∈ l, e j) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma mono {e} (h : Splinters q p a S e) {T} (g : S ≤ T) :
    Splinters q p a T e := by
  obtain ⟨s, t, hs, ht, hw⟩ := h
  exact ⟨s, t, Proj.Hom.overMono g hs, fun i => Proj.Hom.overMono g (ht i), hw⟩

lemma transport {e} (h : Splinters q p a S e)
    {X' Y' : Raw R} {U' V' : I → Raw R}
    {q' : X' ⟶ Y'} {p' : ∀ i, U' i ⟶ V' i} {a' : ∀ i, U' i ⟶ X'}
    (l : X' ⟶ X) (r : X ⟶ X') (b : ∀ i, U i ⟶ U' i)
    (c : ∀ i, V i ⟶ V' i) (d : Y' ⟶ Y)
    (hl : l.over S) (hr : r.over S) (hb : ∀ i, (b i).over S) (hd : d.over S)
    (eq : l ≫ q = q' ≫ d)
    (ea : ∀ i, a i ≫ r = b i ≫ a' i)
    (ep : ∀ i, b i ≫ p' i = p i ≫ c i) :
    Splinters q' p' a' S (l ≫ e ≫ r) := by
  obtain ⟨s, t, hs, ht, hw, rfl⟩ := h
  refine ⟨d ≫ s ≫ r, fun i => l ≫ t i ≫ b i, hd.comp (hs.comp hr),
    fun i => hl.comp ((ht i).comp (hb i)), ?_, ?_⟩
  · intro i
    rw [Category.assoc, Category.assoc, ep, ← Category.assoc (t i), hw, zero_comp, comp_zero]
  · simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
      Preadditive.comp_sum, Category.assoc, ea, reassoc_of% eq]

lemma flock (h : Splinters q p a S (𝟙 _)) [Epi q] (hq : q.over S)
    {W : I → Raw R} (g : ∀ i, W i ⟶ U i)
    (hz : ∀ i, g i ≫ a i ≫ q = 0)
    (hs : ∀ i, ∃ (σ : V i ⟶ U i) (t : U i ⟶ W i),
      p i ≫ σ + t ≫ g i = 𝟙 _ ∧ t.over S) :
    Flock (fun i => g i ≫ a i) q S := by
  choose σ r w hr using hs
  obtain ⟨s, t, hs, ht, hw, d⟩ := h
  have e (i) : (t i ≫ r i) ≫ g i = t i := by
    have k := congrArg ((t i) ≫ ·) (w i)
    rw [Preadditive.comp_add, ← Category.assoc, hw, zero_comp, zero_add,
      Category.comp_id] at k
    rw [Category.assoc, k]
  have rel : q ≫ s + ∑ i, (t i ≫ r i) ≫ g i ≫ a i = 𝟙 _ := by
    simpa only [Category.assoc, reassoc_of% e] using d
  refine ⟨hq, fun i => (Category.assoc ..).trans (hz i), s, fun i => t i ≫ r i,
    hs, fun i => (ht i).comp (hr i), ?_, rel⟩
  rw [← cancel_epi q]
  simpa only [Preadditive.add_comp, Preadditive.sum_comp,
    Category.assoc, hz, comp_zero, Finset.sum_const_zero, add_zero,
    Category.id_comp, Category.comp_id] using congrArg (· ≫ q) rel

end Splinters
end BSD.P4.Motion

end

/-! ## Splinter criterion in horizontal coordinates

Each tower (indexed by scalars of thickness n) yields a simultaneous jet
prototype, and shot from the full horizontal slot in thickness n.
We want to decompose its kernel by a finite family of towers mapping to it.
Here is a scalar criterion: decomposition of the kernel of scalar
restriction n → k, at each grade k (including zero, at which restriction
must vanish).
-/

@[expose] public noncomputable section

namespace BSD.P4.Motion.Splinters

open _root_.CategoryTheory CategoryTheory Limits Rect Rect.Stem Log

variable {C : Context} {P : Pool C} {s : Set ℝ} {B : Set ℝ} {Y : Primary} {S : Stem C}
    {n k : ℕ} {X : Raw C.R.AQ} {H : Knot (S.q n) (P.D Y).rational X}

lemma chip_return (z : FreshZone P s) (a : S.Alive s) (le : s ∪ P.active ⊆ B)
    (h : H.Over (C.inBlockQ B))
    (zero : S.down n 0 = 0) (high : k ≤ Y.height)
    {f : S.q k ⟶ S.q n} (hv : f.over (C.inBlockQ s)) :
    ∃ g : S.prototype P Y ⟶ X, g.over (C.inBlockQ B) ∧
      S.shot P Y H ≫ g = H.map H (S.down n k ≫ f) (P.chip Y k).rational := by
  by_cases e : k = 0
  · subst k
    exact ⟨0, .zero, by rw [zero, zero_comp, Knot.map_zero₁, comp_zero]⟩
  let i : Rect.Stem.Index Y := ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero e, high⟩⟩
  have b := z.blades a Y
  refine ⟨(S.blade P Y i).map H f (𝟙 _), ?_, ?_⟩
  · exact ((a.blade_over P Y i).mono (C.inBlockQ_mono le)).map h
      (widen (Set.subset_union_left.trans le) hv)
      (widen (Set.subset_union_right.trans le) b.right.id)
  unfold shot pour
  rw [Preadditive.sum_comp, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun _ _ n => b.miss _ _ n ..)]
  rw [b.chain _ _ _ (a.down_over n (pos i)) _ _ b.right.id,
      Category.id_comp, Category.comp_id]

lemma chip_stuck (z : FreshZone P s) {T : Stem C} (a : T.Alive s) (k : ℕ)
    {M : Raw C.R.AQ} {G : Knot (T.q n) (P.D Y).rational M} (t : G.Tight)
    {f : S.q n ⟶ T.q n} (hf : f.over (C.inBlockQ s)) (e : f ≫ T.down n k = 0) :
    H.map G f (P.chip Y k).rational ≫ T.shot P Y G = 0 := by
  have b := z.blades a Y
  unfold shot pour
  rw [Preadditive.comp_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [t.map_comp' _ _ z.crossQ b.right hf b.right.id, Category.comp_id]
  by_cases j : k = (i : ℕ)
  · subst k; rw [e, Knot.map_zero₁]
  rw [b.enter _ _ (hf.comp (a.down_over n (pos i))), chipQ_ne _ _ j, Knot.map_zero₂]

variable {I : Type} [Fintype I] {T : I → Stem C} {U : I → Raw C.R.AQ}
    {G : ∀ i, Knot ((T i).q n) (P.D Y).rational (U i)}
    (z : FreshZone P s) (le : s ∪ P.active ⊆ B)
    (a : S.Alive s) (h : H.Over (C.inBlockQ B)) (bottom : S.down n 0 = 0)
    (b : ∀ i, (T i).Alive s) (t : ∀ i, (G i).Tight ∧ (G i).Over (C.inBlockQ B))
    (u : ∀ i, (T i).q n ⟶ S.q n)
    (d : ∀ k, k ≤ Y.height →
       Splinters (S.down n k) (fun i => (T i).down n k) u (C.inBlockQ s) (𝟙 _))
include z le a h bottom b t d

lemma shot_part (k : ℕ) (high : k ≤ Y.height) :
    Splinters (S.shot P Y H) (fun i => (T i).shot P Y (G i))
      (fun i => (G i).map H (u i) (𝟙 _)) (C.inBlockQ B)
      (H.map H (𝟙 _) (P.chip Y k).rational) := by
  obtain ⟨σ, τ, hσ, hτ, e, w⟩ := d k high
  obtain ⟨g, hg, r⟩ := chip_return z a le h bottom high hσ
  refine ⟨g, fun i => H.map (G i) (τ i) _, hg, ?_,
    fun i => chip_stuck z (b i) k (t i).1 (hτ i) (e i), ?_⟩
  · exact fun i => h.map (t i).2 (widen (Set.subset_union_left.trans le) (hτ i))
      (widen (Set.subset_union_right.trans le) (chipQ_over P Y k))
  let m : (S.q n ⟶ S.q n) →+ (X ⟶ X) :=
    ⟨⟨fun f => H.map H f (P.chip Y k).rational, H.map_zero₁ ..⟩,
      fun _ _ => H.map_add₁ ..⟩
  rw [r]
  change m _ + _ = m (𝟙 _)
  rw [← w, map_add, map_sum]
  congr 1
  have o := D_over P Y
  exact Finset.sum_congr rfl (fun i _ => by
    rw [(t i).1.map_comp' _ _ z.crossQ o (hτ i) o.id, Category.comp_id]; rfl)

/-- Horizontal splinter criterion. -/
theorem of_shot (tight : H.Tight) :
    Splinters (S.shot P Y H) (fun i => (T i).shot P Y (G i))
      (fun i => (G i).map H (u i) (𝟙 _)) (C.inBlockQ B) (𝟙 _) := by
  let m : ((P.D Y).rational ⟶ (P.D Y).rational) →+ (X ⟶ X) :=
    ⟨⟨H.map H (𝟙 _), H.map_zero₂ ..⟩, fun _ _ => H.map_add₂ ..⟩
  have chips : (P.chip Y 0).rational + ∑ i : Rect.Stem.Index Y, (P.chip Y i).rational = 𝟙 _ := by
    unfold Proj.Hom.rational
    rw [← Functor.map_sum, ← Functor.map_add, chip_sum_index, CategoryTheory.Functor.map_id]
  have part := shot_part z le a h bottom b t u d
  rw [← tight.map_id]
  change Splinters _ _ _ _ (m (𝟙 _))
  rw [← congrArg m chips, map_add, map_sum]
  apply add
  · exact part 0 (Nat.zero_le _)
  · apply sum
    exact fun i _ => part i (high i)

end BSD.P4.Motion.Splinters

end
end OAI.NumberTheory.BirchSwinnertonDyer
