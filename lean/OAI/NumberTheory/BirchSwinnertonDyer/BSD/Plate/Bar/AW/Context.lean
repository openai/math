module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Bar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ProdTop

/-!
# Syntax for a generic space with three points

Use definitional pointwise semantics in the spirit of QP itself. This lets
endpoint substitutions, products and readings often commute strictly; also
reading in QP and TopCat will give strictly product-preserving functors.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.AW
open CategoryTheory ProdCat

/-- Objects are built of variables by products. -/
structure Kind where
  obj : Type → Type
  map {S T : Type} (f : S → T) : obj S → obj T
  top (S : Type) [TopologicalSpace S] : TopologicalSpace (obj S)

attribute [instance] Kind.top

namespace Kind

abbrev unit : Kind :=
  ⟨fun _ => Unit, fun _ _ => (), fun _ _ => inferInstance⟩

abbrev arg : Kind :=
  ⟨fun S => S, fun f => f, fun _ t => t⟩

abbrev prod (A B : Kind) : Kind :=
  ⟨fun S => A.obj S × B.obj S, fun f => Prod.map (A.map f) (B.map f),
    fun _ _ => inferInstance⟩

/-- Finitary product kinds. -/
inductive Poly : Kind → Prop
  | unit : Poly unit
  | arg : Poly arg
  | prod {A B} : Poly A → Poly B → Poly (prod A B)

end Kind

structure Ctx extends Kind where
  poly : toKind.Poly

abbrev One : Ctx := ⟨.unit, .unit⟩
abbrev Space : Ctx := ⟨.arg, .arg⟩

/-- Arrows depend naturally on the space, jointly continuously on three
points a, b, z and their arguments. -/
@[ext] structure Ctx.Hom (A B : Ctx) where
  fn {S : Type} (a b z : S) : A.obj S → B.obj S
  nat {S T : Type} (f : S → T) (a b z : S) (x : A.obj S) :
    B.map f (fn a b z x) = fn (f a) (f b) (f z) (A.map f x)
  continuous {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
    {a b z : T → S} {u : T → A.obj S} (ha : Continuous a) (hb : Continuous b)
    (hz : Continuous z) (hu : Continuous u) : Continuous fun t => fn (a t) (b t) (z t) (u t)

instance : Category Ctx where
  Hom := Ctx.Hom
  id _ := ⟨fun _ _ _ x => x, fun _ _ _ _ _ => rfl, fun _ _ _ hu => hu⟩
  comp f g := ⟨fun a b z x => g.fn a b z (f.fn a b z x),
    fun k a b z x => by rw [g.nat, f.nat],
    fun ha hb hz hu => g.continuous ha hb hz (f.continuous ha hb hz hu)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {A B : Ctx}

instance : Unique (A ⟶ One) :=
  ⟨⟨⟨fun _ _ _ _ => (), fun _ _ _ _ _ => rfl,
    fun _ _ _ _ => continuous_const⟩⟩, fun _ => rfl⟩

instance : ProdCat Ctx where
  prod A B := ⟨.prod A.toKind B.toKind, A.poly.prod B.poly⟩
  fst _ _ := ⟨fun _ _ _ x => x.1, fun _ _ _ _ _ => rfl, fun _ _ _ hu => hu.fst⟩
  snd _ _ := ⟨fun _ _ _ x => x.2, fun _ _ _ _ _ => rfl, fun _ _ _ hu => hu.snd⟩
  fork f g := ⟨fun a b z x => (f.fn a b z x, g.fn a b z x),
    fun k a b z x => Prod.ext (f.nat k a b z x) (g.nat k a b z x),
    fun ha hb hz hu => (f.continuous ha hb hz hu).prodMk (g.continuous ha hb hz hu)⟩
  fork_fst _ _ := rfl
  fork_snd _ _ := rfl
  ext h k := Ctx.Hom.ext (by
    funext S a b z x
    exact Prod.ext (congrArg (fun f => f.fn a b z x) h)
      (congrArg (fun f => f.fn a b z x) k))

abbrev start : One ⟶ Space :=
  ⟨fun a _ _ _ => a, fun _ _ _ _ _ => rfl, fun ha _ _ _ => ha⟩
abbrev mid : One ⟶ Space :=
  ⟨fun _ b _ _ => b, fun _ _ _ _ _ => rfl, fun _ hb _ _ => hb⟩
abbrev last : One ⟶ Space :=
  ⟨fun _ _ z _ => z, fun _ _ _ _ _ => rfl, fun _ _ hz _ => hz⟩

/-- Replace z by b. -/
@[instance_reducible] def reset : Ctx ⥤ Ctx where
  obj A := A
  map f := ⟨fun a b _ => f.fn a b b, fun k a b _ x => f.nat k a b b x,
    fun ha hb _ hu => f.continuous ha hb hb hu⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma preserves_reset : Preserves reset :=
  fun A B => inferInstanceAs (IsIso (𝟙 (A ×ᶜ B)))

/-- Introduce a new slot and use it in place of z. -/
@[instance_reducible] def fresh : Ctx ⥤ Ctx where
  obj A := A ×ᶜ Space
  map f := ⟨fun a b _ x => (f.fn a b x.2 x.1, x.2),
    fun k a b _ x => Prod.ext (f.nat k a b x.2 x.1) rfl,
    fun ha hb _ hu => (f.continuous ha hb hu.snd hu.fst).prodMk hu.snd⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Set the new slot to z. -/
@[instance_reducible] def η : 𝟭 Ctx ⟶ fresh where
  app A := fork (𝟙 A) (default ≫ last)
  naturality _ _ _ := rfl

abbrev BZ : Reader One Space := Reader.std mid last
abbrev ZB : Reader One Space := Reader.std last mid
abbrev AZ : Reader One Space := Reader.std start last
abbrev AB : Reader One Space := AZ.map _ preserves_reset

/-! ### Slot calculations

The two fresh-variable operations (and the two resets) agree on reading
the contexts of Span. For this we verify equality on all projections; the
ordering of factors already matches strictly. -/

variable {n m : Ar}

private lemma reset_q (n : Ar) (i) : reset.map (BZ.q n i) = BZ.q n i := by
  obtain ⟨n⟩ := n
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change fst _ _ ≫ reset.map (BZ.q ⟨n⟩ i) = fst _ _ ≫ BZ.q ⟨n⟩ i
      rw [ih]
      rfl

private lemma fresh_q (n : Ar) (i) :
    fresh.map (BZ.q n i) = pm (BZ.q n i) (𝟙 _) := by
  rw [← reset_q]
  rfl

lemma reset_read (u : n ⟶ m) :
    reset.map (BZ.read.map u) = BZ.read.map (Ar.reset.map u) := by
  apply BZ.ext
  · exact Subsingleton.elim ..
  intro i
  erw [BZ.map_q (Ar.reset.map u)]
  erw [← reset_q, ← reset.map_comp, BZ.map_q]
  dsimp [Ar.reset]
  rcases u.at_ i with (_|j)|_
  · rfl
  · exact reset_q n j
  · rfl

private lemma fresh_slot (n : Ar) (i : Fin n.n) :
    fresh.map (BZ.q n i) ≫ fst _ _ = BZ.q n.succ i.succ := by
  rw [fresh_q]
  rfl

lemma fresh_read (u : n ⟶ m) :
    fresh.map (BZ.read.map u) = BZ.read.map (Ar.fresh.map u) := by
  apply BZ.ext m.succ
  · exact Subsingleton.elim ..
  intro i
  erw [BZ.map_q (Ar.fresh.map u)]
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    erw [← fresh_slot m i, ← Category.assoc, ← fresh.map_comp, BZ.map_q]
    dsimp [Ar.fresh]
    rcases u.at_ i with (_|j)|_
    · rfl
    · exact fresh_slot n j
    · rfl

lemma η_read (n : Ar) :
    η.app (BZ.read.obj n) = BZ.read.map (Ar.η.app n) := by
  apply BZ.ext n.succ
  · exact Subsingleton.elim ..
  intro i
  erw [BZ.map_q (Ar.η.app n)]
  cases i using Fin.cases <;> rfl

/-! ### Consequences on the bar diagrams -/

open Dia

private lemma reset_mat {I J : Type} {X : I → Ar} {Y : J → Ar}
    (m : DMat X Y) :
    (m.map BZ.read).map reset = m.map BZ.reset.read := by
  change m.map (Reader.seq BZ.read reset) = _
  funext i
  simp [DMat.map_apply, Reader.seq, reset_read]
  rfl

lemma δ_reset (d : ℕ) :
    ((BZ.W d).map reset).δ = (BZ.reset.W d).δ :=
  reset_mat _

lemma δ_fresh (d : ℕ) :
    ((BZ.W d).map fresh).δ = (BZ.Z d).δ := by
  change (spans d).D.δ.map (Reader.seq BZ.read fresh) =
    (spans d).D.δ.map (Reader.seq Ar.fresh BZ.read)
  funext i
  simp [DMat.map_apply, Reader.seq, fresh_read]

lemma f_η (d : ℕ) :
    (BZ.f d).mat = DMat.nat (BZ.W d).X η := by
  funext i
  unfold DMat.nat
  erw [DMat.diag_apply]
  erw [η_read ((spans d).D.X i)]
  rfl

/-- Unit path in the reset fiber. -/
@[instance_reducible] def unitPath (d : ℕ) :
    of One ⟶ᵈ (BZ.W d).map reset :=
  .quick (BZ.e d).mat (BZ.e d).deg (by erw [δ_reset]; exact (BZ.e d).closed)

lemma unit_i (d : ℕ) :
    unitPath (d+1) ≫ᵈ (BZ.i d).map reset = unitPath d := by
  apply Hom.ext
  change (BZ.e (d+1)).mat ≫ₘ ((spans d).step.i.mat.map BZ.read).map reset = _
  erw [reset_mat]
  exact congrArg Hom.mat (BZ.e_i d)

lemma g_unit (d : ℕ) :
    (BZ.g d).mat = (unitPath d).mat ≫ₘ (BZ.f d).mat.map reset := by
  erw [BZ.g_def]
  erw [reset_mat (spans d).f.mat]
  rfl

lemma deg_span (d : ℕ) (i) :
    -(d:ℤ) ≤ (spans d).D.deg i ∧ (spans d).D.deg i ≤ 0 := by
  induction d with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ d ih =>
    revert i
    change ∀ i, _ ≤ (spans d).step.tip.D.deg i ∧ (spans d).step.tip.D.deg i ≤ 0
    rw [Span.step_eq]
    rintro (i|(_|i))
    · let t := (spans d).D.deg i + 1 + -1
      change _ ≤ t ∧ t ≤ 0
      specialize ih i
      omega
    · change -(d.succ:ℤ) ≤ 0 ∧ (0:ℤ) ≤ 0
      omega
    · let t := (spans d).D.deg i + -1
      change _ ≤ t ∧ t ≤ 0
      specialize ih i
      omega

lemma unit_k (d : ℕ) :
    (unitPath (d+1)).mat ≫ₘ (BZ.k d).map reset = 0 := by
  funext i
  have h := (unitPath (d+1)).deg.seq ((BZ.kdeg d).map reset) i
  refine h.eq_zero ?_
  rintro ⟨j, _⟩ e
  change 0 = (spans d).D.deg j + (0 + -1) at e
  have := deg_span d j
  omega

lemma unit_zero : unitPath 0 = (of One).id := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.AW
