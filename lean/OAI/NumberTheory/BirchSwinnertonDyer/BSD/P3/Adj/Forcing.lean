module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adj.EdgeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.MotionDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Sat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.SatAdd

/-!
# Forcing by diagonals on edge sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Adj
open SharedCat P2 Marker
open scoped NNReal

/-- Reading at two centers. -/
def row {p : Nat.Primes} {R : Type*} [Ring R] (L H : WindowActions p R)
    (o : Ori) (d : ℝ) {F : Profile} (u : Pair F) : R :=
  H.marker.tay o u.b d * L.marker.tay o u.a d

section Abstract

variable {T C A : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] [Category* A]
  {X : T ⥤ C} {ps : List (Cut T)} {d e : T}

open TowerEnd

/-- Increase invertible throughout live slots. -/
structure Refundable (X : T ⥤ C) (ps : List (Cut T)) (d : T) : Prop where
  nonneg : 0 ≤ d
  iso : IsoFee X ps d

namespace Refundable

lemma iso_of_eq (h : Refundable X ps d) {qs} (hq : QSlot.Live X ps qs)
    {x y : T} (he : x+d = y) (u : x ⟶ y) : IsIso ((QSlot X qs).map u) := by
  subst y
  exact h.iso qs hq x u.le

lemma zero : Refundable X ps 0 := by
  refine ⟨le_rfl,fun _ _ x h => ?_⟩
  have : IsIso (homOfLE h) := (eqToIso (add_zero _).symm).isIso_hom
  infer_instance

lemma add (h : Refundable X ps d) (k : Refundable X ps e) : Refundable X ps (d+e) := by
  refine ⟨add_nonneg h.nonneg k.nonneg,fun _ hq x hxe => ?_⟩
  have h₁ : x ≤ x+d := le_add_of_nonneg_right h.nonneg
  have h₂ : x+d ≤ x+(d+e) := by rw [← add_assoc]; exact le_add_of_nonneg_right k.nonneg
  have := h.iso_of_eq hq rfl (homOfLE h₁)
  have := k.iso_of_eq hq (add_assoc ..) (homOfLE h₂)
  rw [show homOfLE hxe = homOfLE h₁ ≫ homOfLE h₂ from rfl, Functor.map_comp]
  infer_instance

end Refundable

variable (M : C ⥤ A) (qs : List (Cut T)) {x y : T}

/-- Operate at sections of a slot. -/
def run (f : Sat X X d) (h : x+d ≤ y) :
    (QSlot X qs ⋙ M).obj x ⟶ (QSlot X qs ⋙ M).obj y :=
  M.map ((f.qslot qs).app x y h)

private lemma run_comp (f : Sat X X d) (g : Sat X X e) {z : T}
    (h : x+d ≤ y) (k : y+e ≤ z) (l) :
    run M qs (f.comp g) l = run M qs f h ≫ run M qs g k := by
  unfold run; rw [Sat.comp_qslot, Sat.comp_app _ _ h k, M.map_comp]

private lemma run_add [Abelian A] [M.Additive] (f g : Sat X X d) (h : x+d ≤ y) :
    run M qs (f+g) h = run M qs f h + run M qs g h := by
  unfold run; rw [Sat.add_qslot, Sat.add_app, M.map_add]

private lemma run_relax (f : Sat X X d) (k : d ≤ e) (h : x+e ≤ y) :
    run M qs (f.relax k) h = run M qs f ((by gcongr : x+d ≤ x+e).trans h) := by
  unfold run; rw [Sat.relax_qslot, Sat.relax_app]

private lemma run_through {l : Cut T} (f : Sat X X (d - l.val))
    {Z : A} (s : Z ⟶ (QSlot X qs ⋙ M).obj x) (h : x+d ≤ y) :
    Through (QSlot X qs ⋙ M) l
      (s ≫ run M qs (f.relax (sub_le_self d l.property)) h) := by
  have k : x + (d-l.val) ≤ y-l.val := by rw [← add_sub_assoc]; gcongr
  refine ⟨s ≫ run M qs f k, ?_⟩
  rw [Category.assoc, run_relax]
  exact congrArg (s ≫ ·) ((M.map_comp ((f.qslot qs).app _ _ k) _).symm.trans
    (congrArg M.map ((f.qslot qs).post k _)))

private lemma run_compare [Abelian A] [M.Additive] [IsDirectedOrder T] [Sat.Monic X]
    (f : Sat X X d) (g : Sat X X e) (he : 0 ≤ e)
    {l r : Cut T} {L R : Motion X X}
    (eqn : f.motion = f.motion * g.motion + (L + R))
    (hl : L.Admits (e+d - l.val)) (hr : R.Admits (e+d - r.val))
    {z : T} (h : x+e ≤ y) (k : y+d ≤ z)
    {Z : A} (s : Z ⟶ (QSlot X qs ⋙ M).obj x)
    (guard : ∀ t : Z ⟶ (QSlot X qs ⋙ M).obj z,
      Through (QSlot X qs ⋙ M) r t → Through (QSlot X qs ⋙ M) l t)
    (hg : s ≫ run M qs g h = 0)
    (i : x+d ≤ z) :
    Through (QSlot X qs ⋙ M) l (s ≫ run M qs f i) := by
  obtain ⟨a,rfl⟩ := hl
  obtain ⟨b,rfl⟩ := hr
  have hd : d ≤ e+d := le_add_of_nonneg_left he
  have ez : x+(e+d) ≤ z := by rw [← add_assoc]; exact (add_le_add_left h _).trans k
  have e : f.relax hd = g.comp f +
      (a.relax (sub_le_self _ l.property) + b.relax (sub_le_self _ r.property)) :=
    Sat.motion_injective (by simpa)
  rw [← run_relax M qs f hd ez, e, run_add, run_add, Preadditive.comp_add, Preadditive.comp_add,
    run_comp M qs g f h k, ← Category.assoc, hg, zero_comp, zero_add]
  exact (run_through M qs a s ez).add (guard _ (run_through M qs b s ez))

variable [Abelian A] {rs : List (Cut T)} {Z : A}
  (hr : ∀ p ∈ qs, QSlot.Killed (QSlot X rs) p)

private lemma through_res [M.Additive] {l : Cut T} (hl : l ∈ rs)
    (s : Z ⟶ (QSlot X qs ⋙ M).obj y)
    (h : Through (QSlot X qs ⋙ M) l s) :
    s ≫ M.map ((QSlot.res X qs rs hr).app y) = 0 := by
  obtain ⟨g,rfl⟩ := h
  rw [Category.assoc]
  have w := (QSlot.res X qs rs hr).naturality (homOfLE (sub_le_self y l.property))
  rw [(QSlot.killed X hl).eq_zero _ (sub_add_cancel ..).le, comp_zero] at w
  exact (congrArg (g ≫ ·) (((M.map_comp ..).symm.trans (congrArg M.map w)).trans
    (M.map_zero ..))).trans (comp_zero ..)

private lemma run_res_zero {f : Sat X X d} {a : TowerEnd X ps}
    (ha : Simulates a f) (hl : QSlot.Live X ps rs)
    (he : Refundable X ps e)
    (s : Z ⟶ (QSlot X qs ⋙ M).obj x) (i : x+d ≤ y) (hy : x+e=y) :
    s ≫ run M qs f i ≫ M.map ((QSlot.res X qs rs hr).app y) = 0 ↔
    s ≫ M.map ((QSlot.res X qs rs hr).app x) ≫ M.map ((slot rs hl a).app x) = 0 := by
  let t := homOfLE ((le_add_of_nonneg_right ha.nonneg).trans i)
  have := he.iso_of_eq hl hy t
  change Z ⟶ M.obj ((QSlot X qs).obj x) at s
  change s ≫ M.map ((f.qslot qs).app x y i) ≫ M.map _ = 0 ↔ s ≫ M.map _ ≫ M.map _ = 0
  conv_rhs => rw [← cancel_mono (M.map ((QSlot X rs).map t)), zero_comp]
  rw [Category.assoc, Category.assoc, ← M.map_comp, ← f.res_qslot _ _ hr hr, ha.app hl,
    M.map_comp, M.map_comp]

end Abstract

-- Keep a common ambient context (e.g. pole hypotheses) on auxiliary lemmas

variable {p : Nat.Primes}
variable {I P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
  [Finite I] [LinearOrder I]
  [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

local notation "T" => Twist I P Seam
variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A}
  [Q.Additive] [PreservesFiniteLimits Q]
  {c : ℝ} (S : Sounder X Q c)
  {i j : I} (ij : i ≠ j) {E : Cut Seam}

local notation "Op" => TowerEnd X (pairAxes p i j)
variable {L H : WindowActions p (TowerEnd X (pairAxes p i j))}

open TowerEnd

/-- Unary Taylor available as motion, with saving fee for failure of
right-absorption. Simulates the marker, basic fee refundable. -/
structure Ink (L : WindowActions p Op) (o : Ori) (k : I) where
  val : Qbar → ℝ → Motion X X
  rep {a} (ha : IsIntegral ℤ a) (d : ℝ) :
    ∃ f : Sat X X (fee P k (o.basic a)), f.motion = val a d ∧
      Simulates (L.marker.tay o a d) f
  refundable {a} (ha : IsIntegral ℤ a) : Refundable X (pairAxes p i j) (fee P k (o.basic a))
  saving (a b : Qbar) (d e : ℝ) :
    (val a d * (1 - val b e)).Admits
      (fee P k (o.basic a + o.basic b - (o.clip e - o.clip d)⁺ • saving a b))

structure InkPair (L H : WindowActions p Op) (o : Ori) where
  left : Ink L o i
  right : Ink H o j
  comm (a b : Qbar) (d e : ℝ) : Commute (left.val a d) (right.val b e)

variable {o : Ori} {d e : ℝ}

namespace Ink

variable {k : I} (R : Ink L o k)

lemma admits
    {I P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
    [Finite I] [LinearOrder I] [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C} {i j : I}
    {L : WindowActions p (TowerEnd X (pairAxes p i j))} {o : Ori}
    {k : I} (R : Ink L o k)
    {a : Qbar} (ha : IsIntegral ℤ a) (d : ℝ) :
    (R.val a d).Admits (fee P k (o.basic a)) :=
  (R.rep ha d).imp (fun _ h => h.1)

lemma admits_compare
    {I P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
    [Finite I] [LinearOrder I] [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C} {i j : I}
    {L : WindowActions p (TowerEnd X (pairAxes p i j))} {o : Ori}
    {d e : ℝ} {k : I} (R : Ink L o k)
    {a b : Qbar} {F : Pole}
    (hd : 0 ≤ d) (he : e ≤ o.aperture)
    (h : F ≤ (e-d) • Marker.saving a b) :
    (R.val a d * (1 - R.val b e)).Admits
      (fee P k (o.basic a) + fee P k (o.basic b) - fee P k F) := by
  rw [← map_add, ← map_sub]
  apply (R.saving ..).mono
  apply OrderHomClass.monotone
  refine sub_le_sub le_rfl (h.trans (smul_le_smul_of_nonneg_right ?_ (saving_nonneg _ _)))
  apply le_trans _ (le_posPart _)
  simp [Ori.clip]
  grind

end Ink

private lemma split {R : Type*} [Ring R] (x y x' y' : R) (h : Commute x y') :
    y*x = y*x * (y'*x') + (y * (x*(1-x')) + (y*(1-y')) * (x*x')) := by
  rw [← mul_assoc (y*x), mul_assoc y, h.eq]
  noncomm_ring

namespace InkPair

variable (R : InkPair L H o) {F : Profile} (u v : Pair F)

def mark (d : ℝ) : Motion X X :=
  R.right.val u.b d * R.left.val u.a d

lemma exists_sat
    {I P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
    [Finite I] [LinearOrder I] [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C} {i j : I}
    {L H : WindowActions p (TowerEnd X (pairAxes p i j))} {o : Ori}
    (R : InkPair L H o) {F : Profile} (u : Pair F)
    (d : ℝ) :
    ∃ f : Sat X X (price P i j o u),
      f.motion = R.mark u d ∧ Simulates (row L H o d u) f := by
  obtain ⟨f,hf,hf'⟩ := R.left.rep u.ha d
  obtain ⟨g,hg,hg'⟩ := R.right.rep u.hb d
  exact ⟨f.comp g, by simp [price,hf,hg,mark], hf'.comp hg'⟩

def stroke (d : ℝ) : Sat X X (price P i j o u) :=
  (R.exists_sat u d).choose

lemma stroke_motion (d : ℝ) : (R.stroke u d).motion = R.mark u d :=
  (R.exists_sat u d).choose_spec.1

lemma stroke_simulates (d : ℝ) : Simulates (row L H o d u) (R.stroke u d) :=
  (R.exists_sat u d).choose_spec.2

lemma stroke_refundable
    {I P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
    [Finite I] [LinearOrder I] [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {C : Type*} [Category* C] [Abelian C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C} {i j : I}
    {L H : WindowActions p (TowerEnd X (pairAxes p i j))} {o : Ori}
    (R : InkPair L H o) {F : Profile} (u : Pair F)
    : Refundable X (pairAxes p i j) (price P i j o u) :=
  (R.left.refundable u.ha).add (R.right.refundable u.hb)

private lemma stroke_saves {f g} (h : u.Compares v (e-d) f g)
    (hd : 0 ≤ d) (he : e ≤ o.aperture) :
    ∃ x y : Motion X X,
      (R.stroke u d).motion = (R.stroke u d).motion * (R.stroke v e).motion + (x+y) ∧
      x.Admits (price P i j o v + price P i j o u - fee P i f) ∧
      y.Admits (price P i j o v + price P i j o u - fee P j g) := by
  rw [stroke_motion, stroke_motion]
  refine ⟨_,_,split _ _ _ _ (R.comm ..), ?_, ?_⟩
  · refine ((R.right.admits u.hb d).mul (R.left.admits_compare hd he h.left)).mono ?_
    unfold price
    rw [← add_sub_assoc]
    refine sub_le_sub ?_ le_rfl
    exact le_trans (le_add_of_nonneg_right
      (map_nonneg (fee P j) (o.basic_nonneg v.b))) (le_of_eq (by abel))
  · refine ((R.right.admits_compare hd he h.right).mul
      ((R.left.admits u.ha d).mul (R.left.admits v.ha e))).mono (le_of_eq ?_)
    unfold price; abel

end InkPair

/-- Common diagonal fee. -/
def rent (P : Type) [AddCommGroup P] [Lattice P] [HasOrdinary P]
    (i j : I) (o : Ori) (F : Profile) (J : ℕ) : Twist I P Seam :=
  ∑ k : Fin J, price P i j o (Pair.diag F k.val)

namespace InkPair

variable (R : InkPair L H o) {x y : Twist I P Seam}
  {Z : A} {J : ℕ}

include R in
lemma rent_refundable (F : Profile) (J : ℕ) :
    Refundable X (pairAxes p i j) (rent P i j o F J) :=
  Finset.sum_induction _ (Refundable _ _) (fun _ _ => Refundable.add)
    Refundable.zero (fun _ _ => R.stroke_refundable _)

lemma rent_le (F : Profile) (k : Fin J) :
    price P i j o (Pair.diag F k.val) ≤ rent P i j o F J := by
  unfold rent
  exact Finset.single_le_sum (f := fun k : Fin J => price P i j o (Pair.diag F k.val))
    (fun k (_ : k ∈ Finset.univ) => price_nonneg o (Pair.diag F (k : Fin J).val))
    (Finset.mem_univ k)

/-- Operate the pair on measured edge sections. -/
def read (Q : C ⥤ A) (u : Pair E.val) (d : ℝ)
    (h : x + price P i j o u ≤ y) :
    (edge X Q i j E).obj x ⟶ (edge X Q i j E).obj y :=
  run (sections I C ⋙ Q) _ (R.stroke u d) h

include S ij in
private lemma compare {u v : Pair E.val} {z : T} {f g} (h : u.Compares v (e-d) f g)
    (hd : 0 ≤ d) (he : e ≤ o.aperture)
    {t : Z ⟶ (edge X Q i j E).obj x}
    {hxy : x + price P i j o v ≤ y}
    (ht : t ≫ R.read Q v e hxy = 0)
    (hyz : y + price P i j o u ≤ z)
    (hxz : x + price P i j o u ≤ z) :
    Through (edge X Q i j E) (pin P i f h.nonneg) (t ≫ R.read Q u d hxz) := by
  have : Sat.Monic X := ⟨fun _ _ => S.frame.mono_map S.sheaf⟩
  obtain ⟨_,_,eqn,hl,hr⟩ := R.stroke_saves u v h hd he
  exact run_compare (r := pin P j g h.guards.nonneg) _ _ _ _
    (price_nonneg _ _) eqn hl hr hxy hyz t
    (fun _ hk => hk.rule S (h.rule ij)) ht hxz

private lemma projection_zero
    {Q : C ⥤ A} [Q.Additive] [PreservesFiniteLimits Q] {c : ℝ} (S : Sounder X Q c)
    {i j : I} (ij : i ≠ j) {E : Cut Seam}
    {L H : WindowActions p (TowerEnd X (pairAxes p i j))} {o : Ori}
    (R : InkPair L H o) {x y : Twist I P Seam} {Z : A}
    (u : Pair E.val) (d : ℝ)
    (hE : E.val.Compact) (s : ℝ≥0)
    (t : Z ⟶ (edge X Q i j E).obj x)
    (hxy : x + price P i j o u ≤ y)
    {D} (hD : Refundable X (pairAxes p i j) D) (h : x + D = y) :
    t ≫ R.read Q u d hxy ≫ (S.fromEdge p ij E s y).hom = 0 ↔
    t ≫ (S.fromEdge p ij E s x).hom ≫
      (S.wire p ij hE s x (row L H o d u)).coeHom.hom = 0 := by
  exact run_res_zero (x := x) (y := y) (X := X) (Z := Z) (sections I C ⋙ Q) [seamCut i j E]
    (by simpa only [List.mem_singleton, forall_eq] using
      QSlot.killed X (show seamCut i j E ∈ contactCuts p i j E s by simp [contactCuts]))
    (R.stroke_simulates u d) (S.live_contact p ij hE s) hD t hxy h

private lemma through_zero
    {Q : C ⥤ A} [Q.Additive] [PreservesFiniteLimits Q] {c : ℝ} (S : Sounder X Q c)
    {i j : I} (ij : i ≠ j) {E : Cut Seam}
    {y : Twist I P Seam} {Z : A} (s : ℝ≥0) (t : Z ⟶ (edge X Q i j E).obj y)
    (h : Through (edge X Q i j E) (window p i s) t) :
    t ≫ (S.fromEdge p ij E s y).hom = 0 := by
  exact through_res (X := X) (Z := Z) (y := y) (rs := contactCuts p i j E s)
    (sections I C ⋙ Q) [seamCut i j E]
    (by simpa only [List.mem_singleton, forall_eq] using
      QSlot.killed X (show seamCut i j E ∈ contactCuts p i j E s by simp [contactCuts]))
    (by simp [contactCuts]) t h

local notation "ρ" => rent P i j o E.val J

include S ij in
private lemma raw_forcing (b : ℝ) (hf : Funding b d o.aperture J)
    (hb : Bounded E.val b) (hE : E.val.Compact) (s : ℝ≥0)
    (t : Z ⟶ (edge X Q i j E).obj x)
    (ht : ∀ k : Fin J,
      t ≫ R.read Q (E := E) (y := x + ρ) (Pair.diag E.val k.val) (4*d)
        (add_le_add le_rfl (rent_le E.val k)) = 0)
    (u : Pair E.val) :
    t ≫ (S.fromEdge p ij E s x).hom ≫
      (S.wire p ij hE s x (row L H o d u)).coeHom.hom = 0 := by
  have := hb.pos
  have hd : 0 ≤ d := le_trans (by positivity) hf.depth
  obtain ⟨v,⟨G,hG⟩,kill⟩ := hf.bridge S ij hb u p s (x+ρ)
  have h₁ := R.rent_refundable E.val J
  have h₂ := h₁.add (R.stroke_refundable v)
  have h₃ := h₂.add (R.stroke_refundable u)
  let y := x+ρ + price P i j o v
  let z := y + price P i j o u
  have hxy : x + price P i j o v ≤ y :=
    add_le_add (le_add_of_nonneg_right h₁.nonneg) le_rfl
  have vt : t ≫ R.read Q v (2*d) hxy = 0 := by
    apply kill
    intro k A D hk
    exact R.compare S ij (by rwa [show 4*d-2*d = 2*d by ring]) (by positivity)
      hf.room (ht k) le_rfl hxy
  have hxz : x + price P i j o u ≤ z :=
    add_le_add ((le_add_of_nonneg_right (price_nonneg _ _)).trans hxy) le_rfl
  have hG' : u.Compares v (2*d-d) (Pole.window p s) G := by simpa [two_mul] using hG
  have w := R.compare S ij hG' hd (by linarith [hf.room]) vt le_rfl hxz
  rw [← R.projection_zero S ij u d hE s t hxz h₃ (by simp [z,y,add_assoc]),
    ← Category.assoc]
  exact through_zero S ij s _ w

include R in
/-- Finite measured edge claim. The diagonal map goes to edge with
common rent paid; projecting its result tests exactly diagonal on
contact. If all its outputs vanish, all matched readings vanish on
contact. -/
lemma forcing (b : ℝ) (hf : Funding b d o.aperture J)
    (hb : Bounded E.val b) (hE : E.val.Compact) (s : ℝ≥0) (x : T) :
    let edgeAt := S.read [seamCut i j E] (S.regular _)
    let pi := S.fromEdge p ij E s
    let atRow (d) (u : Pair E.val) := (S.wire p ij hE s x (row L H o d u)).coeHom
    ∃ g : Fin J → (edgeAt x ⟶ edgeAt (x+ρ)),
      ∀ (Z : LengthInf.Fin A) (t : Z ⟶ edgeAt x),
        (∀ k, t ≫ g k ≫ pi (x+ρ) = 0 ↔
          t ≫ pi x ≫ atRow (4*d) (Pair.diag _ k.val) = 0) ∧
        ((∀ k, t ≫ g k = 0) → ∀ u, t ≫ pi x ≫ atRow d u = 0) := by
  intro edgeAt pi atRow
  refine ⟨fun k => ObjectProperty.homMk
    (R.read (x := x) (y := x+ρ) (E := E) Q (Pair.diag E.val k.val) (4*d)
      (add_le_add le_rfl (rent_le E.val k))),
    fun Z t => ⟨fun k => ?_, fun ht u => ?_⟩⟩
  · rw [ObjectProperty.hom_ext_iff, ObjectProperty.hom_ext_iff]
    exact R.projection_zero (Z := Z.obj) (x := x) (y := x+ρ)
      S ij (Pair.diag _ k.val) (4*d) hE s t.hom
      (add_le_add le_rfl (rent_le E.val k)) (R.rent_refundable ..) rfl
  · rw [ObjectProperty.hom_ext_iff]
    exact R.raw_forcing (Z := Z.obj) (x := x) S ij b hf hb hE s t.hom
      (fun k => ObjectProperty.hom_ext_iff.mp (ht k)) u

end InkPair
end BSD.P3.Adj

end OAI.NumberTheory.BirchSwinnertonDyer
