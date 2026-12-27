module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Inj

/-!
# Degreewise locally finite countable products
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y Z : Land}

/-- For a countable family bounded below and locally finite per degree,
take the product *stalkwise*. The generating sections have finite column
support (sep needs this restriction) and are sections in each coordinate. -/
structure LocallyFinite (A : ℕ → Box X) : Prop where
  bdd : ∃ i, ∀ n, (A n).RawGE i
  van (i) : ∃ m, ∀ n, m ≤ n → (A n).RawVanishes i

namespace LocallyFinite

open DG prodAll

variable {A : ℕ → Box X} (l : LocallyFinite A)

abbrev stalk (A : ℕ → Box X) (x : X.Pt) : DG :=
  prodAll fun n => (A n).stalk x

/-- No support in columns `≥ m`. -/
def Short (m : ℕ) {x} (a : stalk A x) : Prop := ∀ n, m ≤ n → a n = 0

include l in
theorem short_deg (i) : ∃ m, ∀ x a, (stalk A x).Deg i a → Short m a := by
  obtain ⟨m,h⟩ := l.van i
  exact ⟨m, fun x a da n hm => h n hm x ((deg_iff a).mp da n)⟩

include l in
theorem short {x} (a : stalk A x) : ∃ m, Short m a := by
  induction a using DG.induction with
  | deg i a da =>
    obtain ⟨m,h⟩ := l.short_deg i
    exact ⟨m,h x a da⟩
  | add _ _ a b =>
    obtain ⟨m,h⟩ := a
    obtain ⟨n,k⟩ := b
    exact ⟨max m n,fun r e => by rw [add_apply,h r (by omega),k r (by omega),add_zero]⟩

structure Generates (A : ℕ → Box X) (f : Y ⟶ X) (s : ∀ y, stalk A (f y)) : Prop where
  gl (n) : (A n).Gl f (fun y => s y n)
  bound : ∃ m, ∀ y, Short m (s y)

variable {f : Y ⟶ X} {s t : ∀ y, stalk A (f y)}

theorem gen_zero (A : ℕ → Box X) (f : Y ⟶ X) :
    Generates A f (fun _ => 0) :=
  ⟨fun n => (A n).gl_zero _,0, fun _ _ _ => rfl⟩

theorem Generates.add (h : Generates A f s) (k : Generates A f t) :
    Generates A f (fun y => s y + t y) := by
  obtain ⟨m,h'⟩ := h.bound
  obtain ⟨n,k'⟩ := k.bound
  exact ⟨fun n => (h.gl n).add (k.gl n),max m n,fun y r e =>
    by rw [add_apply,h' y r (by omega),k' y r (by omega),add_zero]⟩

theorem Generates.res (h : Generates A f s) (g : Z ⟶ Y) :
    Generates A (g ≫ f) (fun z => s (g z)) :=
  ⟨fun n => (h.gl n).res g, h.bound.imp fun _ k z => k (g z)⟩

abbrev one (A : ℕ → Box X) (n : ℕ) {x} :
    ((A n).stalk x).Hom (stalk A x) := prodAll.single (fun r => (A r).stalk x) n

theorem gen_one {n} {s} (h : (A n).Gl f s) :
    Generates A f (fun y => one A n (s y)) where
  gl m := by
    by_cases e : m = n
    · subst m; exact h.congr fun _ => by rw [one,single_same]
    exact ((A m).gl_zero _).congr fun _ => by rw [one,single_ne e]
  bound := ⟨n+1, fun _ m e => single_ne (by omega) _⟩

theorem realize (P : ∀ y, stalk A (f y) → Prop)
    (k : ∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → ∀ s, Generates A (g ≫ f) s → ∀ z, P (g z) (s z))
    (m : ℕ) : ∀ y a, Short m a → P y a := by
  induction m generalizing P with
  | zero =>
    intro y a h
    rw [show a = 0 from prodAll.ext fun n => h n (by omega)]
    exact k (𝟙 _) (.id _) _ (gen_zero ..) y
  | succ m ih =>
    intro y a h
    refine sub_add_cancel a (one A m (a m)) ▸
      ih (fun y a => ∀ b, P y (a + one A m (x:=f y) b)) ?_ y (a - one A m (a m)) ?_ (a m)
    · intro Z g eg s hs
      exact (A m).realize (g ≫ f) _ fun _ i ei _ ht =>
        k (i ≫ g) (ei.comp eg) _ ((hs.res i).add (gen_one ht))
    · intro n e
      rw [sub_apply]
      rcases e.eq_or_lt with rfl|e
      · rw [one,single_same,sub_self]
      rw [one,single_ne e.ne',h n e,sub_self]

theorem Generates.sep (h : Generates A f s) (P : Y.Pt → Prop)
    (k : ∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → (∀ z, s (g z) = 0) → ∀ z, P (g z)) :
    ∀ y, s y = 0 → P y := by
  obtain ⟨m,b⟩ := h.bound
  induction m generalizing Y with
  | zero =>
    exact fun y _ => k (𝟙 _) (.id _) (fun z => prodAll.ext fun n => b z n (by omega)) y
  | succ m ih =>
    intro y e
    refine (h.gl m).sep (fun y => s y = 0 → P y) ?_ y (by rw [e]; rfl) e
    intro Z g eg z
    apply ih (h.res g) (fun w => P (g w)) (fun _ i ei => k (i ≫ g) (ei.comp eg))
    intro w n le
    rcases le.eq_or_lt with rfl | le
    · exact z w
    exact b (g w) n le

include l in
theorem gen : Gen (stalk A) (fun _ => Generates A) where
  bdd := l.bdd.imp fun _ h x => prodAll.ge fun n => h n x
  gl_zero _ := gen_zero A
  gl_add _ _ _ _ := Generates.add
  gl_neg _ _ _ h :=
    ⟨fun n => (h.gl n).neg, h.bound.imp fun _ b y n e => by rw [neg_apply,b y n e,neg_zero]⟩
  gl_d _ _ _ h :=
    ⟨fun n => (h.gl n).d, h.bound.imp fun _ b y n e => by rw [d_apply,b y n e,map_zero]⟩
  gl_part _ _ _ h i :=
    ⟨fun n => (h.gl n).part i, h.bound.imp fun _ b y n e => by rw [part_apply,b y n e,map_zero]⟩
  gl_res _ _ _ h _ := h.res
  realize _ _ P k y a := (l.short a).elim fun m => realize P k m y a
  sep _ _ _ := Generates.sep

/-- Restricted product: stalkwise product. -/
@[instance_reducible] def box : Box X := l.gen.box

theorem ge {i} (a : ∀ n, (A n).RawGE i) : l.box.RawGE i :=
  fun x => prodAll.ge fun n => a n x

def proj (n) : l.box.raw (A n) :=
  raw.ofHom (fun x => prodAll.eval (fun m => (A m).stalk x) n)
    (l.gen.passes fun _ _ _ h => h.gl n)

theorem closed_proj (n) : (l.proj n).Closed 0 := raw.closed_ofHom ..

theorem proj_apply (n x) (a : stalk A x) : l.proj n x a = a n := rfl

def inc (n) : (A n).raw l.box :=
  raw.ofHom (fun _ => one A n) (fun _ _ _ h => l.gen.gl (gen_one h))

theorem closed_inc (n) : (l.inc n).Closed 0 := raw.closed_ofHom ..

theorem inc_apply (n x a) : l.inc n x a = one A n a := rfl

@[simp] theorem proj_inc (n x a) : l.proj n x (l.inc n x a) = a := by
  rw [inc_apply,proj_apply,one,single_same]

theorem proj_inc_ne {n m} (e : m ≠ n) (x a) : l.proj m x (l.inc n x a) = 0 := by
  rw [inc_apply,proj_apply,one,single_ne e]

variable {B : Box X}

def liftPair (x : X.Pt) :
    (prodAll fun n => B.raw (A n)).Pair (B.stalk x) (stalk A x) :=
  prodAll.liftPair fun n =>
    ((germ x).comp (prodAll.eval (fun n => B.raw (A n)) n)).uncurry

theorem lift_gl (u : prodAll fun n => B.raw (A n)) :
    GlMap B l.box (fun x => (liftPair x).curry u) := by
  intro Y f s hs
  change l.box.Gl f (fun y => liftPair (f y) u (s y))
  induction u using DG.induction with
  | add _ _ a b => exact (a.add b).congr fun _ => by rw [map_add]; rfl
  | deg i u du =>
    apply hs.induction (fun s => l.box.Gl f (fun y => liftPair (f y) u (s y)))
    · intro j t ht dt
      obtain ⟨m,b⟩ := l.short_deg (i+j)
      exact l.gen.gl ⟨fun n => (u n).gl ht, m, fun y => b _ _ ((liftPair _).deg du (dt y))⟩
    · intro a b ha hb
      exact (ha.add hb).congr fun _ => by rw [map_add]

/-- Assemble a family of maps. -/
def lift : (prodAll fun n => B.raw (A n)).Hom (B.raw l.box) :=
  raw.assemble _ l.lift_gl

@[simp] theorem proj_lift (u : prodAll fun n => B.raw (A n)) (n x a) :
    l.proj n x (l.lift u x a) = u n x a := rfl

theorem inj (h : ∀ n, (A n).Inj) : l.box.Inj := by
  apply Inj.of_deg
  intro B C u du mu k t dt
  choose s ds es using fun n => (h n).extend_deg du mu (raw.deg_comp (l.closed_proj n).deg dt)
  refine ⟨l.lift ⟨s,joint_of_deg _ ds⟩, raw.ext' fun x a => prodAll.ext fun n => ?_⟩
  exact DFunLike.congr_fun (DFunLike.congr_fun (es n) x) a

end LocallyFinite

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
