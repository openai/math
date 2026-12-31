module

public import OAI.NumberTheory.Langlands.AddEnv.Patch.Patches
import OAI.NumberTheory.Langlands.Sb.Prod
import OAI.NumberTheory.Langlands.AR.Determinant

/-! # Proto-system of finite modifications (patterned after `AR.Proto`) -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddEnv

open scoped Ac

set_option autoImplicit false

section
open bip

variable {I : Type} {n : I → ℝ} {R : AR n} (S : R.Stationary) {A B C : R.G}

/-- Symbol over a generic object. -/
structure Scroll (A : R.G) where
  row : R.C
  e : IsoA (R.gen row) A
  patch : Patch S row

namespace Scroll

variable {S} (x : Scroll S A) (y : Scroll S B) (z : Scroll S C)

@[implicit_reducible]
def plus : Scroll S (bip A B) where
  row := bip x.row y.row
  e := (R.gen.bipIso x.row y.row).trans (bip.iso x.e y.e)
  patch := x.patch.plus y.patch

def d (U : Sb A) : EReal := x.patch.d (x.e.hom.pull U)

theorem d_top : x.d ⊤ = x.patch.d ⊤ := by rw [d, Mor.pull_top]

theorem d_plus (U : Sb A) (V : Sb B) :
    (x.plus y).d (U.prod V) = x.d U + y.d V := by
  change (x.patch.plus y.patch).d
    (((R.gen.bipIso x.row y.row).hom ≫ₐ map x.e.hom y.e.hom).pull _) = _
  rw [Mor.seq_pull, Sb.pull_map_prod, IsoA.pull_eq_push, ← AF.prodSb_eq, Patch.d_plus]
  rfl

theorem d_graph (f : Mor A B) (g : Mor (R.gen x.row) (R.gen y.row))
    (h : x.e.hom ≫ₐ f = g ≫ₐ y.e.hom) :
    (x.plus y).d f.graph = (x.patch.plus y.patch).d (R.gen.graphSb g) := by
  have : (map x.e.hom y.e.hom).pull f.graph = g.graph := by
    ext p
    simp only [Mor.mem_pull, Mor.mem_graph, map_apply, fst_pair, snd_pair]
    rw [← Mor.seq_apply, h, Mor.seq_apply]
    exact ⟨fun h => y.e.hom_monic h, congrArg _⟩
  change (x.patch.plus y.patch).d
    (((R.gen.bipIso x.row y.row).hom ≫ₐ map x.e.hom y.e.hom).pull _) = _
  rw [Mor.seq_pull, this, AF.graphSb_eq, IsoA.pull_eq_push]

lemma fee_graph (f : Mor A B) (g : Mor x.row y.row)
    (h : x.e.hom ≫ₐ f = R.gen.map g ≫ₐ y.e.hom) :
    x.d ⊤ ≤ (x.plus y).d f.graph ↔ ∀ v, Pad.Allows (x.patch v) (y.patch v) g := by
  rw [d_top, x.d_graph y f (R.gen.map g) h]
  exact Patch.graph_iff ..

theorem d_diag : x.d ⊤ ≤ (x.plus x).d (aid A).graph :=
  (x.fee_graph x _ (aid _) (by simp)).mpr fun _ => (Pad.allows_aid ..).mpr le_rfl

theorem d_iso (e : IsoA A B) (i : IsoA x.row y.row)
    (h : x.e.hom ≫ₐ e.hom = R.gen.map i.hom ≫ₐ y.e.hom) (U : Sb A)
    (d_eq : ∀ V, y.patch.d ((R.gen.map i.hom).push V) = x.patch.d V) :
    y.d (e.hom.push U) = x.d U := by
  have he : y.e.hom.pull (e.hom.push U) = (R.gen.map i.hom).push (x.e.hom.pull U) := by
    apply y.e.hom_monic.push_injective
    rw [y.e.hom_epic.push_pull, ← Mor.seq_push, ← h, Mor.seq_push, x.e.hom_epic.push_pull]
  rw [d, he, d_eq]
  rfl

theorem plus_apply (p : El (R.gen (bip x.row y.row))) :
    (x.plus y).e.hom p =
      pair (x.e.hom (R.gen.map fst p)) (y.e.hom (R.gen.map snd p)) := by
  simp [plus, IsoA.trans, bip.iso, AF.bipIso]

theorem d_swap (U : Sb (bip A B)) :
    (y.plus x).d ((swap A B).hom.push U) = (x.plus y).d U := by
  refine d_iso (x.plus y) (y.plus x) (swap A B) (swap x.row y.row) (Mor.ext ?_) U (Patch.d_swap x.patch y.patch)
  intro p
  simp [plus_apply, swap, AF.map_lift_apply]

theorem d_assoc (U : Sb (bip (bip A B) C)) :
    (x.plus (y.plus z)).d ((assoc A B C).hom.push U) = ((x.plus y).plus z).d U := by
  refine d_iso ((x.plus y).plus z) (x.plus (y.plus z)) (assoc A B C) (assoc x.row y.row z.row) (Mor.ext ?_) U
    (Patch.d_assoc x.patch y.patch z.patch)
  intro p
  simp [plus_apply, assoc, AF.map_lift_apply]

end Scroll

/-- Generic degree proto-system. -/
@[implicit_reducible]
def proto : ProtoAdd R.G where
  Sym := Scroll S
  nil := ⟨0, R.gen.zeroIso, 0⟩
  plus := Scroll.plus
  d := Scroll.d
  d_ne_top _ _ := Patch.d_ne_top _ _
  d_bot x := by rw [Scroll.d, Mor.pull_bot, x.e.hom_monic.ker, Patch.d_bot]
  d_top_ne_bot x := x.d_top.trans_ne (Patch.d_top_ne_bot _)
  d_super x U V := by
    unfold Scroll.d
    rw [x.e.hom_epic.pull_sup, Mor.pull_inf]
    exact Patch.d_super ..
  d_plus := Scroll.d_plus
  d_swap := Scroll.d_swap
  d_assoc := Scroll.d_assoc
  d_diag x := x.d_diag

variable {S}
open Filter Topology

variable (x : (proto S).Sym A) (y : (proto S).Sym B)

lemma scroll_bdd : ∃ c : ℝ, ∀ U, (proto S).d x U ≤ c :=
  let ⟨c,h⟩ := x.patch.d_bdd
  ⟨c, fun _ => h _⟩

lemma scroll_usc (U : Sb A) (r : ℝ) (h : (proto S).d x U < r) : ∀ᶠ V in 𝓝 U, (proto S).d x V < r :=
  x.e.hom.continuous_pull.continuousAt.eventually (x.patch.d_usc _ r h)

@[implicit_reducible]
def turn (a : I →₀ ℝ) : (proto S).Sym A :=
  { x with patch := x.patch.turn a }

lemma turn_plus (a : I →₀ ℝ) :
    turn ((proto S).plus x y) a = (proto S).plus (turn x a) (turn y a) :=
  congrArg (Scroll.mk _ _) (Patch.turn_plus ..)

lemma turn_zero : turn x 0 = x := congrArg (Scroll.mk _ _) (Patch.turn_zero _)

lemma turn_add (a b : I →₀ ℝ) : turn (turn x a) b = turn x (a+b) :=
  congrArg (Scroll.mk _ _) (Patch.turn_add ..).symm

lemma turn_grows {a b : I →₀ ℝ} (h : a ≤ b) :
    (proto S).Intg (turn x a) (turn x b) (aid _) := by
  apply (Scroll.fee_graph (turn x a) (turn x b) (aid _) (aid x.row) (by simp [turn])).mpr
  exact fun v => (Pad.allows_aid ..).mpr (x.patch.turn_mono h v)

lemma d_turn (a : I →₀ ℝ) (U : Sb A) :
    (proto S).d (turn x a) U = (proto S).d x U + (weight n a * rk U : ℝ) := by
  change (x.patch.turn a).d (x.e.hom.pull U) = x.patch.d _ + _
  rw [Patch.d_turn, x.e.pull_eq_push]
  simp only [Sb.rk_eq, Length.sb_push_monic _ x.e.inv_monic]

lemma d_order (a b : I →₀ ℝ) (U : Sb (bip A B)) :
    (proto S).d ((proto S).plus x (turn y a)) U +
      (proto S).d ((proto S).plus x (turn y b)) U =
    (proto S).d ((proto S).plus x (turn y (a ⊓ b))) U +
      (proto S).d ((proto S).plus x (turn y (a ⊔ b))) U :=
  Patch.d_order x.patch y.patch a b ((Scroll.plus x y).e.hom.pull U)

variable {X Y : R.C} (p : Patch S X) (q : Patch S Y)

@[implicit_reducible]
def mark : (proto S).Sym (R.gen X) := ⟨X, .refl _, p⟩

lemma d_mark (U : Sb (R.gen X)) : (proto S).d (mark p) U = p.d U := by
  change p.d ((aid _).pull U) = _
  rw [Mor.aid_pull]

lemma mark_intg (f : Mor X Y) :
    (proto S).Intg (mark p) (mark q) (R.gen.map f) ↔
      ∀ v, Pad.Allows (p v) (q v) f :=
  Scroll.fee_graph (mark p) (mark q) _ f (by simp [mark])

lemma mark_aid (p' : Patch S X) :
    (proto S).Intg (mark p) (mark p') (aid _) ↔ p ≤ p' := by
  rw [← R.gen.map_aid, mark_intg]
  exact forall_congr' fun _ => Pad.allows_aid ..

variable (S)

lemma proto_regular : Regular (proto S) where
  bdd := scroll_bdd
  usc := scroll_usc

@[implicit_reducible]
def stamp : Stamp n (proto S) where
  t := turn
  zero := turn_zero
  add := turn_add
  plus := turn_plus
  d := d_turn
  grows := turn_grows
  sort := d_order

end

/-! ## Window blueprint in modifications -/

variable {I : Type} {n : I → ℝ} {R : AR n}
variable (S : R.Stationary) (v : I)
variable {X Y : R.C} {a b : ℝ}

open scoped Classical
open Win Win.Stage

def localize (z : Sb (R.win v X a b)) : Patch S X :=
  DFinsupp.single v ((stage S v X).send z)

variable (z : Sb (R.win v X a b))

lemma d_localize (U : Sb (R.gen X)) :
    (localize S v z).d U =
      R.d X U + (n v * (a * rk U + rk (z ⊓ R.sp v U a b)) : ℝ) := by
  have e : (localize S v z).fees U =
      Finsupp.single v (Pad.fee U ((stage S v X).send z)) := by
    ext w
    rw [Patch.fees_val, localize]
    rcases eq_or_ne w v with rfl | h
    · simp
    · simp [h, Ne.symm h]
  rw [Patch.d, e, weight_single, Pad.fee_send]

lemma localize_move (t : ℝ) :
    localize S v ((S.clock v X).move t z) = (localize S v z).turn (Finsupp.single v t) := by
  ext w
  rw [Patch.turn_val, localize, localize]
  rcases eq_or_ne w v with rfl | h
  · rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same, Finsupp.single_eq_same, shift_send]
    rfl
  · simp [h, Ne.symm h]

lemma localize_edge {t : ℝ} (e : (stage S v X).send z = (stage S v X).scalar t) :
    localize S v z = Patch.turn 0 (Finsupp.single v t) := by
  ext w
  rw [Patch.turn_val, localize, e]
  rcases eq_or_ne w v with rfl | h
  · rw [DFinsupp.single_eq_same, Finsupp.single_eq_same]
    change _ = (stage S w X).translate t ((stage S w X).scalar 0)
    rw [translate_scalar, zero_add]
  · simp [h, Ne.symm h]

lemma localize_change {c d : ℝ} (y : Sb (R.win v X c d)) (h : a ≤ c) (k : b ≤ d) :
    localize S v z ≤ localize S v y ↔ ((R.win v X).ch a b c d).push z ≤ y := by
  have low : (stage S v X).scalar c ≤ (stage S v X).send y := by
    simpa only [send_bot] using ((stage S v X).send_le.mpr (bot_le (a := y)))
  rw [← (stage S v X).send_le, send_push _ h k, sup_le_iff, and_iff_left low]
  exact DFinsupp.single_le_single

lemma localize_push (y : Sb (R.win v Y a b)) (f : Mor X Y) :
    (∀ w, Pad.Allows (localize S v z w) (localize S v y w) f) ↔
      (((R.win v).map f).seg a b).push z ≤ y := by
  change _ ↔ ((R.winAt v a b).map f).push z ≤ y
  rw [← Pad.allows_send (S := S)]
  constructor
  · intro h
    simpa [localize] using h v
  · intro h w
    rcases eq_or_ne w v with rfl | k
    · simpa [localize]
    · simp [localize, Ne.symm k, Pad.allows_zero]

lemma localize_vary (q : Patch S Y) (U : Sb (R.gen (bip X Y))) :
    ∃ w, ∀ z : Sb (R.win v X a b),
      ((localize S v z).plus q).d U =
        ((localize S v (⊥ : Sb (R.win v X a b))).plus q).d U + (n v * rk (z ⊓ w) : ℝ) := by
  obtain ⟨w,h⟩ := Pad.fee_vary (a := a) (b := b) (q v) U
  refine ⟨w,fun z => ?_⟩
  have e : ((localize S v z).plus q).fees U =
      ((localize S v (⊥ : Sb (R.win v X a b))).plus q).fees U + Finsupp.single v (rk (z ⊓ w)) := by
    ext i
    simp only [Finsupp.add_apply, Patch.fees_val, Patch.plus_val, localize]
    rcases eq_or_ne i v with rfl | k
    · rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same, Finsupp.single_eq_same, send_bot]
      exact h z
    · simp [k, Ne.symm k]
  rw [Patch.d, Patch.d, e, map_add, weight_single, EReal.coe_add, add_assoc]

def design : Plan S (stamp S) where
  core _ := mark 0
  draw v _ _ _ z := mark (localize S v z)
  arrow f := (mark_intg ..).mpr (fun _ => Pad.allows_zero _)
  d_core X U := (d_mark ..).trans (Patch.d_zero _)
  draw_bot v X a b :=
    congrArg mark (localize_edge S v _ (send_bot ..))
  draw_top v X a b h :=
    congrArg mark (localize_edge S v _ (by rw [send_top, max_eq_right h]))
  move v t X a b z := congrArg mark (localize_move S v z t)
  push v X Y f a b z w := (mark_intg ..).trans (localize_push ..)
  change v X a b c d h k z w := (mark_aid ..).trans (localize_change S v _ _ h k)
  d_draw v X a b z U := (d_mark ..).trans (d_localize ..)
  vary v X Y a b y U :=
    localize_vary S v y.patch
      ((Scroll.plus (mark (0 : Patch S X)) y).e.hom.pull U)

end OAI.NumberTheory.Langlands.AddEnv
