module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Visor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Runoff

/-!

# Perches: finite high profiles on a mesh

We pass to g by a single filtered colimit using a cofinal set
of these. We include two pro/ind presentation lemmas for
use in the Laurent and residue reductions later.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope
open SharedCat Rect P3.Stars

variable {n : ℕ} {K : Ridge n} {p : Cfg} {C : Type*} [Category* C] [Abelian C]
variable {r : Rate p}

/-- Root profiles on all axes; only finitely many of interest. -/
abbrev Line := ℝ → ℝ
abbrev Staff (p) := ℝ → PVec p

variable (Q : Quilt K p)
abbrev Quilt.root (s : Q.Part) : ℝ := (Q.star s).val.root

/-- Profile of cutoffs and poles that pays all the trips on a quilt. -/
structure Perch (r : Rate p) (c : Line) (A : Staff p) : Prop where
  trip {s t} : s ≤ t → r.Trip (Q.star s) (Q.star t)
    (c (Q.root s)) (A (Q.root s)) (c (Q.root t)) (A (Q.root t))

abbrev vertex (c : Line) (A : Staff p) (s : Q.Part) : Frame p :=
  .high (Q.star s) (c (Q.root s)) (A (Q.root s))

namespace Perch
variable {Q} {c d : Line} {A B : Staff p}
  (X : Perch Q r c A) (Y : Perch Q r d B) (P : Parade K C r)

include X in
lemma high (s : Q.Part) : r.High (Q.star s) (c (Q.root s)) (A (Q.root s)) :=
  (X.trip le_rfl).src

include X Y in
lemma move (cd : c ≤ d) (ab : A ≤ B) {s t} (st : s ≤ t) :
    r.Trip (Q.star s) (Q.star t)
      (c (Q.root s)) (A (Q.root s)) (d (Q.root t)) (B (Q.root t)) :=
  let j := X.trip st
  ⟨j.le, j.cut.mono le_rfl (cd _), j.src, Y.high t, j.pay.trans (ab _)⟩

@[instance_reducible]
def sweep : Sweep Q C :=
  P.sweep Q (vertex Q c A) (fun u => Frame.Edge.carry (X.trip u.le).le ..)
   (fun i _ => (P.strong i).carry_id ..)
   (fun i _ _ _ u v => (P.strong i).carry_carry (X.trip u.le)
     (X.trip v.le) (X.trip (u.le.trans v.le)))

abbrev pan := (X.sweep P).pan

@[instance_reducible]
def carry (cd : c ≤ d) (ab : A ≤ B) : X.pan P ⟶ Y.pan P :=
  Sweep.map (X.sweep P) (Y.sweep P)
    (fun i s => (P.raw.obj i).carry (le_refl (Q.star s)) ..)
    (fun i _ _ u =>
      let f := X.move Y cd ab u.le
      ((P.strong i).carry_carry (X.trip u.le) (X.move Y cd ab le_rfl) f).trans
        ((P.strong i).carry_carry (X.move Y cd ab le_rfl) (Y.trip u.le) f).symm)
    (fun a _ => ((P.raw.map a).naturality (Frame.Edge.carry le_rfl ..)).symm)

lemma jump {i j} (a : i ⟶ j) (s c A) :
    IP.const.map ((P.raw.map a).app (.high s c A)) ≫ (P.x j).highG s c A =
    (P.x i).highG s c A ≫ (P.link a).gMap.app s := by
  erw [← (P.x i).hom_hereIP (P.x j)]
  exact ((P.link a).highG_Map ..).symm

@[instance_reducible]
def enter : (X.pan P).post IP.const ⟶ (P.g Q).pan :=
  Sweep.map ((X.sweep P).post IP.const) (P.g Q) (fun i _ => (P.x i).highG ..)
    (fun i _ _ u => ((P.x i).highG_map (P.strong i) (X.trip u.le)).symm)
    (fun a _ => jump P a ..)

end Perch

/-- A predicate holding cofinally, ordered on the nose (not eventually). -/
def Often {I : Type} [LE I] (p : I → Prop) : Prop :=
  ∀ a, ∃ b, a ≤ b ∧ p b

lemma Often.filtered {I : Type} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {p : I → Prop} (h : Often p) : IsFiltered (Subtype p) :=
  haveI : Nonempty (Subtype p) := (h (Classical.ofNonempty)).elim fun i e => ⟨⟨i, e.2⟩⟩
  haveI : IsDirectedOrder (Subtype p) := ⟨fun x y => by
    obtain ⟨a, x', y'⟩ := exists_ge_ge x.val y.val
    obtain ⟨b, le, p⟩ := h a
    exact ⟨⟨b, p⟩, x'.trans le, y'.trans le⟩⟩
  inferInstance

variable (P : Parade K C r)

theorem meromorphic {d : ℕ} {m : ℤ}
    (h : Often (fun z : Line × Staff p =>
      ∃ X : Perch Q r z.1 z.2, Snow d m (X.pan P))) :
    Snow d m (P.g Q).pan := by
  have := h.filtered
  let I := {z : Line × Staff p // ∃ X : Perch Q r z.1 z.2, Snow d m (X.pan P)}
  let X (j : I) := j.property.choose
  refine Snow.of_colimit (fun j => ((X j).pan P).post IP.const)
    (fun f => ((X _).carry (X _) P f.le.1 f.le.2).post IP.const)
    (fun j => (X j).enter P) ?_
    (fun j => j.property.choose_spec.post IP.const)

  intro i s
  let t := (Q.lift i).obj s
  refine ExhibitsColimit.of ((P.x i).profileColimit (Q.star t) (P.strong i)
    (fun j : I => j.val.1 (Q.root t)) (fun j => j.val.2 (Q.root t))
    (fun f => (X _).move (X _) f.le.1 f.le.2 (le_refl t)) ?_)
  intro c a
  obtain ⟨j, le, q⟩ := h (fun _ => c, fun _ => a)
  exact ⟨⟨j, q⟩, le.1 _, le.2 _⟩

/-! ## The inner pro-limit

The other presentations below (Laurent, residue) use an inner
limit, exact because formed in Pro. The following rule allows
staying in IP while giving such a presentation. -/

section
open Category
variable {A B : Type*} [Category* A] [Category* B] {J : Type*} [Category* J]

private lemma produces [HasLimitsOfShape J A]
    (X : J → Pan K A) (t : ∀ {i j}, (i ⟶ j) → (X i ⟶ X j))
    (id : ∀ i, t (𝟙 i) = 𝟙 _)
    (comp : ∀ {i j k} (u : i ⟶ j) (v : j ⟶ k), t (u ≫ v) = t u ≫ t v) :
    ∃ x : Pan K A, ∃ p : ∀ i, x ⟶ X i, ∀ q s,
      ExhibitsLimit (fun i => ((X i).node q).obj s)
        (fun a => (t a).app s) (fun i => (p i).app s) := by
  let F q (s : K.Look q) : J ⥤ A :=
    ⟨_, fun a => (t a).app s, by intro; rw [id]; rfl, by intros; rw [comp]; rfl⟩
  let m q {s r : K.Look q} (u : s ⟶ r) : F q s ⟶ F q r :=
    ⟨fun i => ((X i).node q).map u, fun _ _ a => ((t a).commute u).symm⟩
  let a {q h} (u : q ⟶ h) (s : K.Look h) : F q ((K.lift u).obj s) ⟶ F h s :=
    ⟨fun i => (X i).drop u s, fun _ _ f => ((t f).jump u s).symm⟩

  let w : Pan K (J ⥤ A) := {
    node q := ⟨F q, fun u => m q u,
      fun _ => NatTrans.ext (funext fun i => ((X i).node q).map_id _),
      fun u v => NatTrans.ext (funext fun i => ((X i).node q).map_comp u v)⟩
    edge u := ⟨a u, fun _ _ v => NatTrans.ext (funext fun i => (X i).move u v)⟩ }
  refine ⟨w.post lim, fun i => ⟨fun _ => limit.π _ i,
    fun u => limMap_π (m _ u) _, fun u s => limMap_π (a u s) _⟩,
    fun q s => ExhibitsLimit.of (limit.isLimit (F q s))⟩

namespace ExhibitsLimit
variable {X : J → A} {t : ∀ {i j}, (i ⟶ j) → (X i ⟶ X j)}
    {x y : A} {p : ∀ i, x ⟶ X i} {q : ∀ i, y ⟶ X i}

private lemma unique (h : ExhibitsLimit X t p) (k : ExhibitsLimit X t q) :
    ∃ e : x ≅ y, ∀ i, e.hom ≫ q i = p i :=
  ⟨h.limit.some.conePointUniqueUpToIso k.limit.some, fun _ => k.limit.some.fac ..⟩

private lemma ext (h : ExhibitsLimit X t p) {f g : y ⟶ x} (w : ∀ i, f ≫ p i = g ≫ p i) :
    f = g :=
  h.limit.some.hom_ext w
end ExhibitsLimit

variable [Abelian B] {m : ℤ} {d : ℕ}

private lemma two_cones
    (X : J → Pan K B) (t : ∀ {i j}, (i ⟶ j) → (X i ⟶ X j))
    {x y : Pan K B} (p : ∀ i, x ⟶ X i) (q : ∀ i, y ⟶ X i)
    (h : ∀ z s, ExhibitsLimit (fun i => ((X i).node z).obj s)
        (fun u => (t u).app s) (fun i => (p i).app s))
    (k : ∀ z s, ExhibitsLimit (fun i => ((X i).node z).obj s)
        (fun u => (t u).app s) (fun i => (q i).app s))
    (hx : Snow d m x) : Snow d m y := by
  choose e he using fun z s => (h z s).unique (k z s)
  refine hx.push ⟨fun s => (e _ s).hom, ?_, ?_⟩ (fun s => (e _ s).isIso_hom)
  · intro _ _ _ u
    exact (k _ _).ext fun i => by
      rw [assoc, he, assoc, (q i).commute u, ← assoc, he, (p i).commute]
  · intro _ _ a s
    exact (k _ _).ext fun i => by
      rw [assoc, he, assoc, (q i).jump, ← assoc, he, (p i).jump]

variable [Abelian A] [HasLimitsOfShape J A] [HasExactLimitsOfShape J A]

private lemma Snow.via_limit (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.Faithful] [PreservesLimitsOfShape J F]
    (X : J → Pan K A) (t : ∀ {i j}, (i ⟶ j) → (X i ⟶ X j))
    {x : Pan K B} (p : ∀ i, x ⟶ (X i).post F)
    (h : ∀ z s, ExhibitsLimit (fun i => F.obj (((X i).node z).obj s))
        (fun u => F.map ((t u).app s)) (fun i => (p i).app s))
    (hs : ∀ i, Snow d m (X i)) :
    Snow d m x := by
  have id i : t (𝟙 i) = 𝟙 _ :=
    Pan.hom_ext fun s => F.map_injective (((h _ s).id i).trans (F.map_id _).symm)
  have comp {i j k} (u : i ⟶ j) (v : j ⟶ k) : t (u ≫ v) = t u ≫ t v :=
    Pan.hom_ext fun s => F.map_injective (((h _ s).comp u v).trans (F.map_comp ..).symm)
  obtain ⟨y, q, k⟩ := produces X t id comp
  exact two_cones _ (fun a => (t a).post F) (fun i => (q i).post F)
    p (fun z s => (k z s).post F) h ((Snow.of_limit X t q k hs).post F)

end

lemma Snow.incoming {J : Type} [SmallCategory J] [IsCofiltered J] {m : ℤ} {d : ℕ}
    (X : J → Pan K C) (t : ∀ {i j}, (i ⟶ j) → (X i ⟶ X j))
    {x : Pan K (IP C)} (p : ∀ i, x ⟶ (X i).post IP.const)
    (h : ∀ z s, ExhibitsLimit (fun i => IP.const.obj (((X i).node z).obj s))
        (fun u => IP.const.map ((t u).app s)) (fun i => (p i).app s))
    (hs : ∀ i, Snow d m (X i)) :
    Snow d m x :=
  Snow.via_limit Ind.yoneda (fun i => (X i).post Pro.const)
    (fun u => (t u).post Pro.const) p h (fun i => (hs i).post Pro.const)

section
variable {I J : Type} [SmallCategory I] [SmallCategory J] [Quiver.IsThin J]
  {A : Type*} [Category* A] {X : J ⥤ A}

lemma last [IsFiltered I] {c : Cocone X} (h : IsColimit c) (f : I ⥤ J)
    (w : ∀ j, ∃ i, Nonempty (j ⟶ f.obj i)) :
    ExhibitsColimit (fun i => X.obj (f.obj i))
      (fun u => X.map (f.map u)) (fun i => c.ι.app (f.obj i)) :=
  have : f.Final := f.final_of_exists_of_isFiltered w
    (fun _ _ => ⟨_, 𝟙 _, Subsingleton.elim ..⟩)
  .of ((Functor.Final.isColimitWhiskerEquiv f c).symm h)

lemma first [IsCofiltered I] {c : Cone X} (h : IsLimit c) (f : I ⥤ J)
    (w : ∀ j, ∃ i, Nonempty (f.obj i ⟶ j)) :
    ExhibitsLimit (fun i => X.obj (f.obj i))
      (fun u => X.map (f.map u)) (fun i => c.π.app (f.obj i)) :=
  have : f.Initial := f.initial_of_exists_of_isCofiltered w
    (fun _ _ => ⟨_, 𝟙 _, Subsingleton.elim ..⟩)
  .of ((Functor.Initial.isLimitWhiskerEquiv f c).symm h)

def Often.rising (p : Line → Prop) (x : ℝ) : Subtype p ⥤ ℝ :=
  ⟨fun i => i.val x, fun f => homOfLE (f.le _), by intros; rfl, by intros; rfl⟩

def Often.falling (p : Line → Prop) (x : ℝ) : Subtype p ⥤ ℝᵒᵖ :=
  ⟨fun i => .op (-i.val x), fun f => (homOfLE (neg_le_neg (f.le _))).op, by intros; rfl, by intros; rfl⟩

namespace Often
variable {p : Line → Prop}

lemma up (h : Often p) (x j) : ∃ i, Nonempty (j ⟶ (rising p x).obj i) := by
  obtain ⟨i, l, e⟩ := h (fun _ => j)
  exact ⟨⟨i, e⟩, ⟨homOfLE (l x)⟩⟩

lemma high (h : Often p) (x j) : ∃ i, Nonempty ((rising p x).op.obj i ⟶ j) := by
  obtain ⟨i, ⟨f⟩⟩ := h.up x j.unop
  exact ⟨.op i, ⟨f.op⟩⟩

lemma low (h : Often p) (x) (j : ℝᵒᵖ) : ∃ i, Nonempty (j ⟶ (falling p x).obj i) := by
  obtain ⟨i, l, e⟩ := h (fun _ => -j.unop)
  exact ⟨⟨i, e⟩, ⟨(homOfLE (neg_le.mpr (l x))).op⟩⟩

end Often
end
end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer
