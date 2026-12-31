module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Clothes
public import OAI.NumberTheory.Langlands.DG.Mist
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Plug
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Bulk
import OAI.NumberTheory.Langlands.Price.RCost
import OAI.NumberTheory.Langlands.DG.GermTransfer
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Scaling along an interval of actors

When actors of equal length become isomorphic upon passing to mist,
an actor acts as its length on rank readings like
`rk (bow.act (actor.map f))`. Indeed:

* two actors equal length: output agrees up to arrow isomorphism,
  even before passing to mist;
* adding actors adds ranks (biproducts);
* additive and nonnegative => linear.

Same argument for charges bounded by mass, if actors scale mass.
Thus `Scalary`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open DG _root_.CategoryTheory Detect.Signal
open scoped Ac

namespace Scalary

/-- Additive earnings, invariant at equal length and bounded below by
a multiple of length, are linear in length. Bounds needed only at
strictly positive length. -/
lemma linearFee {A : Type*} (l f : A → ℝ) (k : ℝ)
    (nn : ∀ a, 0 ≤ l a) (all : ∀ r, 0 < r → ∃ a, l a = r)
    (inv : ∀ a b, l a = l b → f a = f b)
    (plus : ∀ a b, ∃ c, l c = l a + l b ∧ f c = f a + f b)
    (low : ∀ a, 0 < l a → l a * k ≤ f a)
    (e : A) (unit : l e = 1)
    (a : A) : f a = l a * f e := by
  let g b := f b - l b * k
  have mono b c (h : l b ≤ l c) : g b ≤ g c := by
    rcases h.eq_or_lt with h | h
    · unfold g; rw [inv b c h, h]
    obtain ⟨r, lr⟩ := all _ (sub_pos.mpr h)
    obtain ⟨d, ld, fd⟩ := plus b r
    have eq : l c = l d := by rw [ld, lr]; ring
    unfold g
    rw [inv c d eq, eq, ld, fd, add_mul]
    linarith [low r (lr.symm ▸ sub_pos.mpr h)]
  have rep b (n : ℕ) : ∃ c, l c = n*l b + 1 ∧ g c = n*g b + g e := by
    induction n with
    | zero => exact ⟨e, by simp [unit], by simp⟩
    | succ n ih =>
      obtain ⟨c, lc, gc⟩ := ih
      obtain ⟨d, ld, fd⟩ := plus c b
      have gd : g d = g c + g b := by unfold g; rw [fd, ld]; ring
      rw [Nat.cast_succ]
      exact ⟨d, by rw [ld, lc]; ring, by rw [gd, gc]; ring⟩
  have cmp b c (n m : ℕ) (h : n*l b ≤ m*l c) : n*g b ≤ m*g c := by
    obtain ⟨r, lr, gr⟩ := rep b n
    obtain ⟨s, ls, gs⟩ := rep c m
    simpa only [gr, gs, add_le_add_iff_right] using
      mono r s (by simpa only [lr, ls, add_le_add_iff_right])
  have bound (n : ℕ) : n * |g a - l a * g e| ≤ g e := by
    have p := nn a
    let m := ⌊n*l a⌋₊
    have x : (m:ℝ) ≤ n*l a := Nat.floor_le (by positivity)
    have y : n*l a ≤ (m:ℝ)+1 := (Nat.lt_floor_add_one _).le
    have s := cmp e a m n (by simpa [unit])
    have t := cmp a e n (m+1) (by simpa [unit])
    push_cast at t
    have z : 0 ≤ g e := sub_nonneg.mpr (low e (unit.symm ▸ one_pos))
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← abs_mul, abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right x z, mul_le_mul_of_nonneg_right y z]
  have eq : g a = l a * g e := by
    by_contra h
    have p := abs_pos.mpr (sub_ne_zero.mpr h)
    obtain ⟨n, lt⟩ := exists_nat_gt (g e / |g a - l a * g e|)
    exact (bound n).not_gt ((div_lt_iff₀ p).mp lt)
  unfold g at eq
  rw [unit, one_mul, mul_sub] at eq
  exact sub_left_inj.mp eq

section
open Preadditive Limits
variable {C : TriCat.{0}} (P : Price C) (p : ℝ)

private theorem rk_block {X Y Z X' Y' Z' : C}
    (i : X ⟶ Z) (j : Y ⟶ Z) (a : Z ⟶ X) (b : Z ⟶ Y)
    (i' : X' ⟶ Z') (j' : Y' ⟶ Z') (a' : Z' ⟶ X') (b' : Z' ⟶ Y')
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (fst : i' ≫ a' = 𝟙 _) (snd : j' ≫ b' = 𝟙 _) (off : i' ≫ b' = 0)
    (total : a ≫ i + b ≫ j = 𝟙 _)
    (diag : i ≫ h = f ≫ i') (diag' : j ≫ h = g ≫ j') :
    P.rk p h = P.rk p f + P.rk p g := by
  apply le_antisymm
  · -- Any loss of rank composing with k is paid for by f.
    obtain ⟨_, k, t⟩ := C.cone (i ≫ h)
    have kill : i ≫ h ≫ k = 0 := by rw [← Category.assoc, t.comp]
    have pass : h ≫ k = b ≫ g ≫ j' ≫ k := by
      calc
        h ≫ k = (a ≫ i + b ≫ j) ≫ h ≫ k := by rw [total, Category.id_comp]
        _ = _ := by
          rw [add_comp, Category.assoc, kill, comp_zero, zero_add, Category.assoc,
            ← Category.assoc j, diag', Category.assoc]
    have hg : P.rk p (h ≫ k) ≤ P.rk p g := by
      rw [pass]
      exact (P.rk_comp_le_right ..).trans (P.rk_comp_le_left ..)
    have add := P.rk_add p t
    rw [diag] at add
    linarith [P.rk_le_comp_add p h k, P.rk_comp_le_left p f i']
  · have zero : i ≫ h ≫ b' = 0 := by
      rw [← Category.assoc, diag, Category.assoc, off, comp_zero]
    have r := P.rk_comp_le_left p (i ≫ h) a'
    have s := P.rk_comp_le_right p j (h ≫ b')
    apply le_trans _ (P.rk_frob_zero p zero)
    refine add_le_add (le_trans ?_ r) (le_trans ?_ s)
    · rw [diag, Category.assoc, fst, Category.comp_id]
    · rw [← Category.assoc, diag', Category.assoc, snd, Category.comp_id]

private theorem rk_bip {X Y X' Y' : C.ac} (f : Mor X X') (g : Mor Y Y') :
    P.rk p (bip.map f g).untri = P.rk p f.untri + P.rk p g.untri := by
  apply rk_block P p bip.inl.untri bip.inr.untri bip.fst.untri bip.snd.untri
    bip.inl.untri bip.inr.untri bip.fst.untri bip.snd.untri
  · exact bip.inl_fst X' Y'
  · exact bip.inr_snd X' Y'
  · exact bip.inl_snd X' Y'
  · exact bip.total X Y
  · exact bip.inl_map f g
  · exact bip.inr_map f g

variable {A : Ac.{0}}

private theorem rk_AT {F G : AF A C.ac} (η : AT F G) (x y : A) :
    P.rk p (η.app (bip x y)).untri = P.rk p (η.app x).untri + P.rk p (η.app y).untri := by
  rw [← rk_bip]
  have e : EqArrow (η.app (bip x y)).untri (bip.map (η.app x) (η.app y)).untri :=
    ⟨(F.bipIso x y).untri, (G.bipIso x y).untri, η.app_bip x y⟩
  exact e.rk P p

private theorem charge_AF {f : C → ℝ} (h : IsCharge f) (F : AF A C.ac) (x y : A) :
    f (C.unpack (F (bip x y))) = f (C.unpack (F x)) + f (C.unpack (F y)) :=
  (h.iso (F.bipIso x y).untri).trans (h (C.biprod_tri _ _).ext)

private def bowAT {F G : AF A C.ac} (η : AT F G) (b : Bow C) :
    AT (F.seq b.exactA.af) (G.seq b.exactT.af) where
  app x := C.packMor (b.act (η.app x).untri)
  natural {x y} f := by
    have n : (F.map f).untri ≫ (η.app y).untri = (η.app x).untri ≫ (G.map f).untri :=
      η.natural f
    change b.A.map (F.map f).untri ≫ b.act (η.app y).untri =
      b.act (η.app x).untri ≫ b.T.map (G.map f).untri
    rw [Bow.act, Bow.act, ← b.A.map_comp_assoc, n, b.A.map_comp, Category.assoc,
      b.β.naturality, Category.assoc]

private theorem rk_act_AT {F G : AF A C.ac} (η : AT F G) (b : Bow C) (x y : A) :
    P.rk p (b.act (η.app (bip x y)).untri) =
    P.rk p (b.act (η.app x).untri) + P.rk p (b.act (η.app y).untri) :=
  rk_AT P p (bowAT η b) x y

end

section
open Filter

private lemma reflect_q {s : GermFamily} {x y z w : s.P.Obj} {f : x ⟶ y} {g : z ⟶ w}
    (h : EqArrow (s.q.h.map f) (s.q.h.map g)) :
    ∀ᶠ i in s.l, EqArrow ((s.p i).h.map f) ((s.p i).h.map g) := by
  obtain ⟨a, b, c⟩ := h
  obtain ⟨u, hu⟩ := s.q_h_surjective _ _ a.hom
  obtain ⟨v, hv⟩ := s.q_h_surjective _ _ b.hom
  rw [← hu, ← hv, ← s.q.h.map_comp, ← s.q.h.map_comp] at c
  filter_upwards [s.of_q_h c,
    s.reflect_iso u (by rw [hu]; infer_instance),
    s.reflect_iso v (by rw [hv]; infer_instance)] with i ci hi ki
  rw [Functor.map_comp, Functor.map_comp] at ci
  exact ⟨asIso _, asIso _, ci⟩

variable {D : DGCat.{0}} {m : Mist}

private lemma reflect_mist {x y z w : D.Obj} {f : x ⟶ y} {g : z ⟶ w}
    (h : EqArrow ((m.melt D).h.map f) ((m.melt D).h.map g)) :
    EqArrow f g := by
  unfold Mist.melt at h
  rw [Strict.enh_h_map, Strict.enh_h_map, m.blend_const, m.blend_const] at h
  unfold Mist.blend at h
  obtain ⟨i, hi⟩ := (reflect_q h).exists
  rw [m.peek, m.peek] at hi
  exact hi

private lemma arrow_mist {F G : Enh D D} (h : m.Like F G)
    {X Y : D.Obj} (f : X ⟶ Y) :
    EqArrow (F.h.map f) (G.h.map f) := by
  apply reflect_mist (m := m)
  rw [← DGCat.Obj.comp_h_map, ← DGCat.Obj.comp_h_map]
  obtain ⟨e⟩ := h
  exact ⟨(underlyingIso e).app X, (underlyingIso e).app Y, (underlyingIso e).hom.naturality f⟩

end

section

variable {D : DGCat.{0}} [Stable D] {A : Ac.{0}} [Tensor A]
  (S : Performance D A)

private def actorAT {X Y : D.Obj} (f : X ⟶ Y) :
    AT (S.action.left (D.triCat.pack X)) (S.action.left (D.triCat.pack Y)) :=
  S.action.leftAT (D.triCat.packMor f)

private theorem actor_map {X Y : D.Obj} (f : X ⟶ Y) (a : A) :
    (S.actor a).h.map f = ((actorAT S f).app a).untri :=
  (S.actor_map a (D.triCat.packMor f)).symm

private theorem actor_unit {X Y : D.Obj} (f : X ⟶ Y) :
    EqArrow ((S.actor (tUnit A)).h.map f) f := by
  rw [actor_map]
  exact ⟨(S.action.unit _).untri, (S.action.unit _).untri,
    S.action.unit_nat (D.triCat.packMor f)⟩


variable {w : A → ℝ} {m : Mist}
  (nn : ∀ a, 0 ≤ w a)
  (additive : ∀ a b, w (bip a b) = w a + w b)
  (unit : w (tUnit A) = 1)
  (full : ∀ r, 0 < r → ∃ a, w a = r)
  (cloud : ∀ a b, w a = w b → m.Like (S.actor a) (S.actor b))

include nn additive unit full cloud

theorem actor_rank
    (Q : Price D.triCat) (p : ℝ) (b : Bow D.triCat)
    {X Y : D.Obj} (f : X ⟶ Y) (a : A) :
    Q.rk p (b.act ((S.actor a).h.map f)) = w a * Q.rk p (b.act f) := by
  rw [← ((actor_unit S f).act b).rk]
  refine linearFee w (fun x => Q.rk p (b.act ((S.actor x).h.map f))) 0
    nn full ?_ ?_ ?_ _ unit a
  · exact fun x y e => ((arrow_mist (cloud _ _ e) f).act b).rk Q p
  · intro x y
    refine ⟨bip x y, additive x y, ?_⟩
    rw [actor_map, actor_map, actor_map]
    exact rk_act_AT Q p (actorAT S f) b x y
  · intro x _
    rw [mul_zero]
    exact Q.rk_nonneg ..

theorem actor_charge (Q : Price D.triCat)
    (pay : ∀ a, 0 < w a → ∀ X, Q.mass ((S.actor a).ob X) = w a * Q.mass X)
    {f : D.triCat → ℝ} (hf : IsCharge f)
    {M : ℝ} (bound : ∀ X, |f X| ≤ M * Q.mass X)
    (a : A) (X : D.Obj) :
    f ((S.actor a).ob X) = w a * f X := by
  have e : (S.actor (tUnit A)).ob X ≅ X :=
    (S.action.unit (D.triCat.pack X)).untri
  rw [← hf.iso e]
  refine linearFee w (fun x => f ((S.actor x).ob X)) (-(M * Q.mass X))
    nn full ?_ ?_ ?_ _ unit a
  · intro x y h
    obtain ⟨i⟩ := m.same (cloud _ _ h) X
    exact hf.iso i
  · intro x y
    exact ⟨bip x y, additive x y, charge_AF hf (S.action.left (D.triCat.pack X)) x y⟩
  · intro x pos
    refine le_trans ?_ (abs_le.mp (bound _)).1
    rw [pay x pos]
    exact (by ring : _ = _).le

variable (P : ℝ → Price D.triCat)
  (bill : ∀ u, 1 ≤ u → ∀ a, 0 < w a →
    Show (P u) (P u) (S.actor a).h (w a))

include bill

theorem actor {a : A} (ha : 0 < w a) :
    Scalary P (S.actor a).h (w a) where
  pos := ha
  exact := (S.actor a).exact
  showAt u hu := bill u hu a ha
  charge hf _ bound := actor_charge S nn additive unit full cloud (P 1)
    (fun x h X => (bill 1 le_rfl x h).mass X) hf bound a
  rank Q p b _ _ f := actor_rank S nn additive unit full cloud Q p b f a

theorem actor_pocket {a : A} (ha : 0 < w a) {b : Bow D.triCat}
    (src : ∀ X, Nonempty (b.A.obj X ≅ (S.actor a).ob X)) :
    Pocket P b (w a) where
  source := ⟨_, actor S nn additive unit full cloud P bill ha, src⟩
  wear r h :=
    let ⟨_, e⟩ := full r h
    e ▸ ⟨_, actor S nn additive unit full cloud P bill (e.symm ▸ h)⟩

end

end Scalary

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
