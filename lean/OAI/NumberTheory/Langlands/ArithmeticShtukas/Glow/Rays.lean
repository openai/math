module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox.Platform
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Piano
public import OAI.NumberTheory.Langlands.Probe.Stack
public import OAI.NumberTheory.Langlands.Probe.CurryAPI
import OAI.NumberTheory.Langlands.Price.Display
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Prism
import OAI.NumberTheory.Langlands.DG.Quot

/-!
# Curl up the stencil

A probe diagram on two groups of axes at the tester. Entering the tube,
one can use the stacked prices via axis currying. Objectwise comparisons
at all paired corners suffice.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox

open _root_.CategoryTheory DG LatticeModifications Collapse Probe Lab

variable {ι κ σ : Type}

/-- If two probes report the same at all corners and
one displays a complete price rule, so does the other. -/
private lemma compare [ComparisonAPI] [Fintype σ] {d : σ → ℕ} {A B D : DGCat.{0}}
    [Stable A] [Stable B] [Stable D] {C : TriCat.{0}}
    {Γ : (σ → ℚ) → A.triCat ⥤ C} {Λ : (σ → ℚ) → B.triCat ⥤ C}
    {P : Price C} {V W} (h : View d Γ P V) (m : Model d Λ P W)
    (F : D.triCat ⥤ A.triCat) (G : Strict D B)
    (matchup : ∀ x X, Nonempty ((Γ x).obj (F.obj X) ≅ (Λ x).obj (G.obj X)))
    (L : (σ → ℂ) → Price D.triCat)
    (full : ∀ z ∈ upper, (L z).Complete ∧ (L z).Display (V z) F) :
    ∀ z ∈ upper, (L z).Display (W z) G.h := by
  classical
  intro z hz
  let Q (x) := if x ∈ upper then L x else L z
  have a : View d (fun x => F ⋙ Γ x) P Q := by
    refine h.tuned F.obj ?_ (fun _ _ => Tuned.refl ..)
      (fun x => (full z hz).2.exact.comp (h.exact x)) ?_
    · intro y hy X
      rw [show Q y = L y from ite_eq_left hy]
      exact Tuned.display (full y hy).2 X
    · intro y; unfold Q; split
      · exact (full y (by assumption)).1
      · exact (full z hz).1
  rw [← show Q z = L z from ite_eq_left hz]
  exact a.display m G.h ⟨G.enh,⟨eqToIso G.enh_h⟩⟩
    (fun x X => Tuned.of_iso (matchup x X)) hz

section
variable {K L : DG.Shape} {A C : DGCat.{0}}
    (F : Diag L (K ⤇ A)) (X : Enh A C)

lemma field_unit (x) :
    ((field F C).obj X).ob x = ((F.ob x).pre C).obj X := by
  rw [field_obj]
  rfl

lemma field_either (x y) :
    (((field F C).obj X).ob x).ob y = X.ob ((F.ob x).ob y) :=
  (congrArg (fun p : Diag K C => p.ob y) (field_unit ..)).trans (by rfl)

end

variable {A : DGCat.{0}} {d : ι → ℕ} {e : κ → ℕ}
    {P : Diag (shape ℚ (Sum.elim d e)) A}
    {F : Diag (shape ℚ d) (cat ℚ e A)}
    {C : DGCat.{0}}

/-- Reports all paired readings. -/
def Curl (F : Diag (shape ℚ d) (cat ℚ e A)) (P : Diag (shape ℚ (Sum.elim d e)) A) :=
  ∀ x y, Nonempty ((F.ob (corner d x)).ob (corner e y) ≅
    P.ob (corner _ (Sum.elim x y)))

lemma curled [CurryAPI.{0}] [Stable A] (P : Diag (shape ℚ (Sum.elim d e)) A) :
    ∃ F : Diag (shape ℚ d) (cat ℚ e A), Curl F P := by
  let k := axisCurry ℚ d e A
  exact ⟨k.cur.obj P,fun x y => ⟨(k.corner x y).some.app P⟩⟩

private lemma matchup [Stable C] (h : Curl F P)
    (x) (X : Enh A C) :
    Nonempty ((tests ℚ _ C x).obj ((P.pre C).obj X) ≅
      (stack (tests ℚ d (cat ℚ e C)) (tests ℚ e C) x).obj
        ((field F C).obj X)) := by
  change Nonempty (X.ob (P.ob (corner _ x)) ≅
    (((field F C).obj X).ob (corner _ (x ∘ Sum.inl))).ob (corner _ (x ∘ Sum.inr)))
  rw [field_either]
  have i := h (x ∘ Sum.inl) (x ∘ Sum.inr)
  rw [show Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x from
    funext fun a => by cases a <;> rfl] at i
  exact ⟨X.h.mapIso i.some.symm⟩

variable [Stable C] [Fintype ι] [Fintype κ] [PricingAPI] [ComparisonAPI]
    [Test.TariffLaw] [Test.PianoLaw]

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
set_option backward.isDefEq.lazyProjDelta false

theorem Curl.display {S : Test σ}
    {P : Diag (shape ℚ (Sum.elim d e)) S.T} {F : Diag (shape ℚ d) (cat ℚ e S.T)}
    {s : Stencil (ι ⊕ κ) σ} {n : ℕ}
    (h : Curl F P)
    (a : S.Staged P s) (r : S.Rich n)
    (p : {p : Price C.triCat // p.Complete}) {i}
    (g : ∀ z ∈ upper, s.route z ∈ S.cone.tube)
    {x y} (hx : x ∈ upper) (hy : y ∈ upper) :
    ((S.venue p.val i).P.price (s.route (Sum.elim x y))).Display
      (price d ⟨price e p y,complete ..⟩ x) (field F C).h := by
  exact compare (model _ p).toView
    ((priced e C).stack_model (priced d _) p) (P.pre C).h _
    (matchup h)
    (fun z => (S.venue p.val i).P.price (s.route z))
    (fun z hz => ⟨(r.priced p.property).complete (g z hz),
      a.display r p hz (g z hz)⟩)
    (Sum.elim x y)
    (by rintro (i|i); exact hx _; exact hy _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox
end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox

open _root_.CategoryTheory DG LatticeModifications Collapse Probe Lab

variable {ι : Type} {d : ι → ℕ} {K : DG.Shape} {A B C : DGCat.{0}}

@[instance_reducible]
def cut (F : Diag (shape ℚ d) A) : Diag (shape ℤ d) A :=
  ((Probe.Affine.ints ι).res d A).obj F

lemma cut_corner (F : Diag (shape ℚ d) A) (x) :
    (cut F).ob (corner d x) = F.ob (corner d (fun i => (x i : ℚ))) := by
  change F.ob (((Probe.Affine.ints ι).map d).obj (corner d x)) = _
  rw [Probe.Affine.map_corner,Probe.Affine.ints_level]

variable (F : Diag (shape ℚ d) (K ⤇ A))

lemma field_cut :
    (field (cut F) C).h = (field F C).h ⋙ ((Probe.Affine.ints ι).res d (K ⤇ C)).h := by
  rw [cut,field,Probe.Affine.res,DGCat.Obj.pull_pre,Strict.comp_assoc,Strict.comp_h,field]

variable [Fintype ι] [Stable C] [PricingAPI] [MeshAPI]

theorem meshed {p : {p : Price (K ⤇ C).triCat // p.Complete}}
    {T : Price (A ⇉ C).triCat} {z}
    (h : T.Display (price d p z) (field F C).h)
    (hi : ∀ i, (table d).height 0.001 ≤ (z i).im) :
    ∃ P, MeshAccuracy d (tests ℤ d (K ⤇ C)) p.val P z 0.001 ((table d).cost 0.001)
      ∧ T.Sends P (field (cut F) C).h 0.005 := by
  obtain ⟨_,m,g⟩ := meshes d p _ (by norm_num) _ hi
  rw [field_cut]
  exact ⟨_,m,(h.sends.trans g.sends).mono (by norm_num)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox

end

/-!
# Rays to a player

Combine an entering stencil, joint curl and flattened audit to
get an actual shot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox

open _root_.CategoryTheory DG LatticeModifications Collapse Probe Lab

variable {ι : Type} {S : Test ι}

/-- A unit packet with given label. -/
def ChipAt (X : S.T.Obj) (x : ι → ℚ) :=
  ∃ a, S.rank a = 1 ∧ S.label a = x ∧ Nonempty (X ≅ S.gen.obj a)

lemma ChipAt.iso {X Y : S.T.Obj} {x} (h : ChipAt X x) (e : Y ≅ X) :
    ChipAt Y x :=
  let ⟨_,r,l,i⟩ := h
  ⟨_,r,l,⟨e ≪≫ i.some⟩⟩

variable {C : DGCat.{0}} [Stable C]

lemma ChipAt.read [Test.TariffLaw] {Y : S.T.Obj} {x} (h : ChipAt Y x)
    {n} (r : S.Rich n) (P : Backdrop.Base C)
    (X : (S.Rep C).Obj) :
    P.val.Z (X.ob Y) = MvPolynomial.eval (rc (qr x)) (S.euler P.val X) := by
  obtain ⟨a,f,rfl,i⟩ := h
  refine (P.val.Z_iso (X.h.mapIso i.some)).trans ?_
  simpa [f] using! (r.priced P.property).represents X a

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj Strict.h
set_option backward.isDefEq.lazyProjDelta false

omit [Stable C] in
lemma Platform.presents [Test.PushLaw]
    {d : Unit → ℕ} {K : DG.Shape}
    {P : Diag (Mill d) (K ⤇ S.T)} {F}
    {m : S.Push}
    (h : Platform (m.core.rows K) P F) :
    Auditor (m.mark C) (field P C).h (field F C).h := by
  refine h.audit _ fun X => Like.aligned
    ((Aligned.of_eq (m.arrow_mark C X)).trans (((Aligned.eqToHom _).comp ?_).trans
      ((Aligned.of_eq (Category.id_comp _)).trans (m.core.before_aligned X).symm)))
  exact .of_eq rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x}

open Probe Lightbox

namespace Pose

variable {e : d.Q.E} (v : d.Pose e)
abbrev wall := shape ℚ v.backdrop.inner
abbrev rack (p) := v.wall ⤇ (d.tester p).T
abbrev aperture (p) := Diag (Mill v.backdrop.outer) (v.rack p)
abbrev shadow (p) := Enh (Rod v.backdrop.outer) (v.rack p)

/-- Tilted row readings. -/
def Painted {p} (P : v.aperture p) :=
  ∀ x : Row, ∀ y : Bands d.F → ℚ,
    ChipAt ((P.ob (corner _ x)).ob (corner _ y))
      (v.joint.label (Sum.elim (fun _ => x ()) y))

/-- Flat row readings. -/
def Sheet {p} (F : v.shadow p) :=
  ∀ x : Row, (d.tester p).Staged (F.ob (node _ x)) (v.pane (x ()))

abbrev foil (p) := (d.Relief p v.backdrop.fee).core.rows v.wall

def Rollout (p) :=
  ∀ P : v.aperture p, v.Painted P →
    ∃ F, Platform (v.foil p) P F ∧ v.Sheet F

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
set_option backward.isDefEq.lazyProjDelta false

variable {v} {P : v.aperture p} {F : v.shadow p}
    {R : Diag (shape ℚ v.sizes) (d.tester p).T}
    {G : Diag (shape ℚ v.backdrop.outer) (v.rack p)}

omit [Serre.Available] in
private lemma paint
    (a : (d.tester p).Staged R v.joint) (b : Curl G R) :
    v.Painted (cut G) := by
  intro x y
  rw [cut_corner]
  exact ChipAt.iso (a _) (b _ _).some

variable [MintLaw] [PricingAPI] [MeshAPI] [Teller.DepositLaw]
    (u : d.Ready p) (i : d.feasible p)

include u

section

omit [PricingAPI] [MeshAPI]

variable [Test.TariffLaw]

private lemma rich (l : v.Painted P) :
    v.backdrop.Literate (d.home p i) d.base v.backdrop.pitch
      (fun X => v.backdrop.shot ((field P d.core.C).obj X)) := by
  constructor
  intro X x y
  erw [Backdrop.spot,Backdrop.shot,field_either,(l x y).read u.richStroke,
    v.joint_label,Rat.cast_intCast]
  rfl

private lemma blank (l : v.Sheet F) :
    v.backdrop.Literate (d.home p i) d.base v.backdrop.stripe
      (v.backdrop.tile (field F d.core.C).h) := by
  constructor
  intro X x y
  erw [Backdrop.spot,Backdrop.tile]
  erw [show (field F d.core.C).h.obj X = _ from
      (rfl : _ = (field F d.core.C).obj X),
    field_either,ChipAt.read (l x y) u.richStroke, v.pane_label]
  rfl

end

variable (h : v.Lit)
include h

omit [MeshAPI] in
private lemma window [Test.RFLaw] (l : v.Sheet F)
    {s ε} (ps : 0 < s) (t : 0 < ε) (X) (x : Row) :
    (v.backdrop.play d.base s ε).val.fare
      (((field F d.core.C).obj X).ob (node _ x)) =
      (d.home p i).P.fare (v.backdrop.shade (x ()) s ε) X := by
  have g := h.fresh.colors ps t
  rw [field_unit,← pane_route]
  exact (l x).fare (h := i) u.richStroke d.base g
    (((orthant _).open_tube.eventually_mem g).mono
      (fun _ hz => tube_subset_ctube _ (h.pane_enters _ hz))) X

variable [Test.PianoLaw] [ComparisonAPI] [Test.TariffLaw]

attribute [local irreducible] field

private lemma play [Test.PushLaw] [Test.RFLaw]
    (a : (d.tester p).Staged R v.joint) (b : Curl G R) (g : v.Rollout p) :
    v.Player p i := by
  have l := paint a b
  obtain ⟨F,f,k⟩ := g _ l
  exact ⟨(field (cut G) d.core.C).h, (field F d.core.C).h, {
    audit := f.presents
    exact := Strict.exact _
    raw := Strict.exact _
    rich := rich u i l
    blank := blank u i k
    window := window u i h k
    color := by
      intro c s ε l ps t
      have hi : ∀ i, v.backdrop.height ≤ (Lightbox.noon c i).im :=
        fun _ => by simpa [Lightbox.noon]
      have hc (i) := ((Probe.table _).height_pos _).trans_le (hi i)
      refine meshed G ?_ hi
      rw [← v.joint_route]
      exact b.display (i := i) a u.richStroke d.base (fun _ => h.enters) hc
        (h.fresh.colors ps t) }⟩

theorem player [Test.PushLaw] [Test.RFLaw] [Forge.DialLaw] [RoofLaw] [CurryAPI.{0}]
    (g : v.Rollout p) : v.Player p i := by
  obtain ⟨P⟩ := Lit.pencil v h u
  obtain ⟨_,f⟩ := curled P.arm
  exact play u i h P.staged f g

end Pose
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

/-!
# Rollout
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox

open _root_.CategoryTheory DG LatticeModifications Collapse Probe Lab

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj Strict.h
set_option backward.isDefEq.lazyProjDelta false

variable {ι κ : Type} {S : Test ι}

lemma ChipAt.noNeg (z : Still S)
    {X Y : S.T.Obj} {x y} (a : ChipAt X x) (b : ChipAt Y y) :
    S.T.NoNeg X Y :=
  let ⟨_,_,_,i⟩ := a
  let ⟨_,_,_,j⟩ := b
  (z _ _).of_iso i.some.symm j.some.symm

lemma silent [MoritaLaw] {C : DGCat.{0}} [Stable C] {d : κ → ℕ}
    {F G : Diag (shape ℚ d) C}
    (k : ∀ x y, C.NoNeg (F.ob (corner d x)) (G.ob (corner d y))) :
    (shape ℚ d ⤇ C).NoNeg F G := by
  have m : ((Probe.spec ℚ d).incl.pull C).QFF := Shape.Marks.qff _ _
  exact m.noNeg.mpr ((cpx.control C).noNeg (fun x y => k x.level y.level))

lemma grad_row (G : Gradient S.T) {K : DG.Shape} (P : Diag K S.T)
    (u : ℚ) (x) :
    ((G.rows K).ob u P).ob x = (G.act u).ob (P.ob x) := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox
end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x}

open Probe Lightbox Collapse

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj Strict.h
set_option backward.isDefEq.lazyProjDelta false

namespace Pose

variable {e : d.Q.E} {v : d.Pose e} {P : v.aperture p}
    [ReliefAPI] {u : d.Ready p}
    {G : Gradient (d.tester p).T}
    (l : (u.incline e).warp.Loft G)

omit [Serre.Available]

include l

private theorem flatten (a : v.Painted P)
    (x : Row) (y : Bands d.F → ℚ) (s : ℚ) :
    ChipAt (((G.rows v.wall).ob s (P.ob (corner _ x))).ob (corner _ y))
      (v.joint.label (Sum.elim (fun _ => x ()) y) + s • d.Q.relax e) := by
  rw [grad_row]
  obtain ⟨X,r,b,i⟩ := a x y
  refine ⟨_,?_,?_,⟨(G.act s).h.mapIso i.some ≪≫ (l.eye s).app X⟩⟩
  · exact r
  rw [← b,← d.Q.label_relax]
  change d.Q.ledger.label (_ + 0) (_ + -_) = d.Q.ledger.label _ _ + _
  rw [← Ledger.label_smul,smul_zero,smul_neg,← Ledger.label_add]
  rfl

private lemma clear [MoritaLaw] (z : Still (d.tester p)) (a : v.Painted P) :
    (G.rows v.wall).Clear (((route _).pull _).obj P) :=
  fun x y _ _ => silent fun _ _ =>
    ChipAt.noNeg z (flatten l a x.level _ _) (flatten l a y.level _ _)

omit l [ReliefAPI] in
private lemma flip (x : Row) (y : Bands d.F → ℚ) :
    (v.pane (x ())).label y =
      v.joint.label (Sum.elim (fun _ => x ()) y) +
        rise v.k (x ()) • d.Q.relax e := by
  suffices ∀ a b : d.Q.ι → ℚ, qr a = qr b → a = b by
    apply this
    rw [map_add,twist_step]
    change _ = _ + qr (((x ():ℚ) * _) • _)
    rw [NNRat.coe_natCast,mul_smul,Int.cast_smul_eq_zsmul,Nat.cast_smul_eq_nsmul,
      Int.cast_smul_eq_zsmul,map_zsmul,map_nsmul]
    rfl
  exact fun a b h => funext fun i => Rat.cast_injective (α := ℝ) (congr_fun h i)

variable [MoritaLaw] [Test.PushLaw]

private lemma embossed (z : Still (d.tester p)) :
    (G.rows v.wall).After (v.foil p) (rise v.k (Lightbox.top v.backdrop.outer)) := by
  have cost : rise v.k (Lightbox.top v.backdrop.outer) = (v.backdrop.rate : ℚ≥0) := by
    change (((v.backdrop.n:ℤ)+1 : ℤ):ℚ) * _ = _
    rw [Backdrop.rate,NNRat.coe_natCast,NNRat.coe_natCast]
    push_cast
    rfl
  rw [cost,foil]
  have price : (v.backdrop.rate : ℚ≥0) • e = v.backdrop.fee := Nat.cast_smul_eq_nsmul ..
  rw [← price]
  apply Gradient.rows_after
  exact l.after z ((u.incline e).after (v.backdrop.rate : ℚ≥0).property)

omit l

theorem rollout (u : d.Ready p) (z : Still (d.tester p)) :
    v.Rollout p := by
  obtain ⟨G,⟨l⟩⟩ := (u.incline e).warp.loft z
  intro P a
  obtain ⟨F,p,i⟩ := platform P _ (embossed l z) (clear l z a)
  refine ⟨F,p,fun x y => ?_⟩
  rw [flip]
  exact (flatten l a x y _).iso (isoV (i x).some _)

end Pose
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end
