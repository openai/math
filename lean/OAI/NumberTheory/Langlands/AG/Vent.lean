module

public import OAI.NumberTheory.Langlands.AG.FrameMass

/-! # Integrating through a frame fibre -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
  {L A C X Y : Space k} {z : pt k ⟶ L} {c : C ⟶ L} {b : A ⟶ L} {f : A ⟶ C}

structure Vent (z : pt k ⟶ L) (c : C ⟶ L) (b : A ⟶ L) (φ : Op f) : Prop where
  over : f ≫ c = b
  proper : BProper c
  rep : BRep f
  fiber : FiberHomotopy z c φ

namespace Vent
variable {φ : Op f}

lemma top (h : Vent z c b φ) : BRep b :=
  h.over ▸ h.rep.comp h.proper.rep

variable {i : X ⟶ C} {j : Y ⟶ A} {e : Y ⟶ X}
  (p : IsPullback i X.toPt c z) (q : IsPullback j e f i)

omit [BM (Space k)] [Biv (Space k)] in
include p q in
lemma top_square (hb : f ≫ c = b) :
    IsPullback j Y.toPt b z :=
  hb ▸ q.paste_vert p

def ascend (h : Vent z c b φ) : Op X.toPt ≃ₗ[ℚ] Op Y.toPt :=
  LinearEquiv.ofBijective ((Op.thenAsₗ rfl).flip (φ.base q))
    ((h.fiber p q).right_bijective (h.proper.base p).rep (h.rep.base q) _)

def read (h : Vent z c b φ) : Op b →ₗ[ℚ] Op (𝟙 (pt k)) :=
  Op.postₗ _ (Category.comp_id _) ∘ₗ
    (ascend p q h).symm.toLinearMap ∘ₗ
    Op.baseₗ (top_square p q h.over)

lemma peel (h : Vent z c b φ) (μ : Op b) :
    ∃ α : Op X.toPt, (α.thenAs (φ.base q) rfl : Op Y.toPt) = μ.base (top_square p q h.over) :=
  (ascend p q h).surjective _

lemma read_eq (h : Vent z c b φ) {μ : Op b} {α : Op X.toPt}
    (g : (α.thenAs (φ.base q) rfl : Op Y.toPt) = μ.base (top_square p q h.over)) :
    read p q h μ = α.post _ (Category.comp_id _) := by
  change ((ascend p q h).symm (μ.base _)).post _ _ = _
  change ascend p q h α = _ at g
  rw [← g,LinearEquiv.symm_apply_apply]

open Classical in
def mass (z : pt k ⟶ L) (c : C ⟶ L) (φ : Op f) : Op b →ₗ[ℚ] Op (𝟙 (pt k)) :=
  if h : Vent z c b φ then
    read (pb.isPullback c z) (pb.isPullback ..) h else 0

section Cart

variable {A' C' X' Y' : Space k} {a : A' ⟶ A} {d : C' ⟶ C} {f' : A' ⟶ C'}
  {c' : C' ⟶ L} {b' : A' ⟶ L} {φ' : Op f'}
  {i' : X' ⟶ C'} {j' : Y' ⟶ A'} {e' : Y' ⟶ X'}
  (p' : IsPullback i' X'.toPt c' z) (q' : IsPullback j' e' f' i')

omit [BM (Space k)] [Biv (Space k)] in
include p q p' q' in
private lemma box (s : IsPullback a f' f d) (hd : d ≫ c = c') :
    ∃ (x : X' ⟶ X) (y : Y' ⟶ Y), IsPullback i' x d i ∧ IsPullback j' y a j ∧
      IsPullback y e' e x := by
  subst c'
  obtain ⟨x,sx,-⟩ := split_pb p' p
  have r := q'.paste_horiz s
  rw [sx.w] at r
  -- r: j'≫a e' f x≫i. split horizontal using q.
  obtain ⟨y,sy,hy⟩ := split_pb r.flip q.flip
  refine ⟨x,y,sx,.of_bot ?_ hy.symm q,sy.flip⟩
  rw [← sy.w,s.w]
  exact q'.paste_vert sx

lemma read_post (h : Vent z c b φ) (h' : Vent z c' b' φ')
    (s : IsPullback a f' f d) (hd : d ≫ c = c') (ha : a ≫ b = b')
    (bd : BProper d) (base : φ.base s = φ') (μ : Op b') :
    read p q h (μ.post a ha) = read p' q' h' μ := by
  obtain ⟨x,y,sx,sy,t⟩ := box p q p' q' s hd
  obtain ⟨α,r⟩ := h'.peel p' q' μ
  have bx := bd.base sx
  have cx := h.proper.base p
  rw [h'.read_eq _ _ r]
  have w : (φ.base q).base t = φ'.base q' := by
    rw [← base]
    rw [Op.base_base,Op.base_base]
    congr 1
    all_goals first | exact sx.w.symm | exact sy.w.symm
  refine (h.read_eq p q (α := α.post x rfl) ?_).trans
    (Op.post_post _ bx cx (.id _) ..)
  erw [Op.post_thenAs _ _ bx cx.rep (h.rep.base q) t (d := Y'.toPt) _ _ rfl rfl,w,r]
  exact (Op.post_base _ (bd.base s.flip) h.top (e := ha) (top_square p q h.over)
    sy rfl (top_square p' q' h'.over)).symm


lemma mass_post (h : Vent z c b φ) (h' : Vent z c' b' φ')
    (s : IsPullback a f' f d) (hd : d ≫ c = c') (ha : a ≫ b = b')
    (bd : BProper d) (base : φ.base s = φ') (μ : Op b') :
    mass z c φ (μ.post a ha) = mass z c' φ' μ := by
  unfold mass
  rw [dite_eq_left h,dite_eq_left h']
  exact read_post _ _ _ _ _ _ s hd _ bd base _

lemma base (h : Vent z c b φ)
    (s : IsPullback a f' f d) (hd : d ≫ c = c') (ha : a ≫ b = b') (bd : BProper d) :
    Vent z c' b' (φ.base s) where
  over := by rw [← hd, ← s.w_assoc,h.over,ha]
  proper := hd ▸ bd.comp h.proper
  rep := h.rep.base s
  fiber := by
    intro X Y i j e p q
    have g := pb.isPullback c z
    have k := pb.isPullback f (pb.fst c z)
    obtain ⟨x,y,sx,sy,t⟩ := box g k p q s hd
    convert (h.fiber g k).base t using 1
    rw [Op.base_base,Op.base_base]
    congr 1
    all_goals first | exact sx.w | exact sy.w

end Cart

lemma mass_eq (h : Vent z c b φ) {μ : Op b} {α : Op X.toPt}
    (g : (α.thenAs (φ.base q) rfl : Op Y.toPt) = μ.base (top_square p q h.over)) :
    mass z c φ μ = α.post _ (Category.comp_id _) := by
  rw [mass,dite_eq_left h, ← h.read_eq p q g]
  conv => lhs; rw [← μ.post_id h.top]
  exact read_post _ _ _ _ _ _ (.id_horiz _) (by simp) _ (.id _) (Op.base_id _) _

lemma mass_then {A' : Space k} {b' : A' ⟶ L} {f' : A' ⟶ C} {φ' : Op f'}
    (h : Vent z c b φ) (h' : Vent z c b' φ')
    {a : A' ⟶ A} {u : Op a} (ra : BRep a) (fa : a ≫ f = f') (ba : a ≫ b = b')
    (v : φ.thenAs u fa = φ') (μ : Op b) :
    mass z c φ' (μ.thenAs u ba) = mass z c φ μ := by
  subst φ'; subst b'; subst f'
  have p := pb.isPullback c z
  have q := pb.isPullback f (pb.fst c z)
  have s := pb.isPullback a (pb.fst f (pb.fst c z))
  obtain ⟨α,g⟩ := h.peel p q μ
  rw [h.mass_eq p q g]
  refine h'.mass_eq p (s.paste_vert q) ?_
  rw [Op.thenAs_base _ _ h.rep ra q s rfl, Op.thenAs_base _ _ h.top ra
      (top_square p q h.over) s (r := toPt _) rfl, ← g]
  exact (Op.assoc _ _ _ (h.proper.base p).rep (h.rep.base q) (ra.base s)
    _ _ _ _).symm

lemma hasFiberMass (h : Vent z c b φ)
    {D : Space k} {d : D ⟶ L} {b₀ : D ⟶ pt k ×ₛ L} {β : Op b₀}
    (sq : IsPullback (𝟙 D) d b₀ (prod.lift (toPt _) (𝟙 _)))
    {g : D ⟶ A} (bg : BProper g) (eg : g ≫ b = d) {m : ℚ}
    (hm : mass z c φ ((β.base sq).post g eg) = m • Op.unit _) :
    HasFiberMass z c φ g β m := by
  intro X Y Z i j e r s p q u t
  obtain ⟨α,x⟩ := h.peel p q ((β.base sq).post g eg)
  refine ⟨α, x.trans ?_, (h.mass_eq p q x).symm.trans hm⟩
  have v : IsPullback r Z.toPt d z := eg ▸ u.paste_vert (top_square p q h.over)
  erw [Op.post_base _ bg h.top (top_square p q h.over) u rfl v, Op.base_base]
  rfl

end Vent
end OAI.NumberTheory.Langlands.AG

