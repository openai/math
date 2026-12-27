module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Crossings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.SoundG.Repr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesUniversal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameGrid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG

/-!
# Testing the seam slot

First, testing by mark. Also set up two abstractions on the seam
slot for working behind an edge: splitting (`Fork`), and testing
errors (`Float`). The mark test is high
twist first, then sufficiently deep mark. In the pair-of-axes case,
the twist is allowed arbitrary if the original sections are represented.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
open P2 SharedCat _root_.CategoryTheory CategoryTheory Filter

variable {C : Context} {W : WX C}


namespace Crossing
variable (e : Crossing W) {w : W.α → Wrd W.I} (hw : W.Valid w)

private lemma rootedCut : W.Rooted false [e.cut] [e.y] := by
  rw [← e.rev_cut]
  exact Rooted.edge e.rev.ne (.seam _ (Ctrl.Capped.of_edge e.rev.short))

lemma bump_fat (c) (t : Ctrl W.b.u ℝ) (ht : 0 ≤ t) :
    ∃ p : W.I → W.P, W.rays.bump c t = LegTwist.rectangle p ∧ ∀ i, t ≤ mass (p i) := by
  let A := atlas W.P
  let x := (A.rays W.I W.S).bump c t
  have eq : x.seam = 0 := A.seam_bump ..
  have z : x = Twist.rectangle x.pole := Twist.ext rfl eq
  refine ⟨x.pole, (LegTwist.bump_rays ..).trans ?_, fun i => ?_⟩
  · exact congrArg LegTwist.plain z
  · have h : t ≤ x.width i := A.le_width_bump _ ht _
    rwa [z,Twist.width_rectangle] at h

include hw

private lemma free : FreePoles LegTwist.rectangle (RΓ (W.XG (.clear _) w)) :=
  fun _ _ => (W.flex_ord (.clear _) hw).allows.free (.pin _)

private lemma eventually_upper :
    ∀ᶠ d in W.rays.high, UpperBand LegTwist.rectangle (RΓ (W.XG (.clear _) w))
      [e.cut] [e.y] d Set.univ 0 := by
  refine (W.rays.eventually_high).mpr (fun d c => ?_)
  let k := W.flex_ord (.clear _) hw
  obtain ⟨b,h⟩ := k.eventual.upperBand k.allows e.rootedCut d
  filter_upwards [eventually_ge_atTop 0,
    eventually_all.mpr (fun i => eventually_ge_atTop (b i))] with t ht hb
  obtain ⟨p,z,hp⟩ := bump_fat c t ht
  intro q hq U n hU
  rw [z,add_assoc,← map_add]
  refine h _ (fun i hi => ?_) U n (fun i hi => ⟨Set.mem_univ i, ?_⟩)
  · rw [Pi.add_apply, map_add]
    exact add_nonneg (ht.trans (hp i)) (hq i hi)
  · rw [Pi.add_apply, map_add]
    exact (hb i).trans ((hp i).trans (le_add_of_nonneg_right (hU i hi).2))


omit hw
section
variable {P T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* P] [Preadditive P] {J : Type*} [Finite J] [LinearOrder J]
  {X Y : Sh J T (Obj P)}

/-- Testing a represented object monomorphically in another represented object. -/
structure Post (d : T) (f : X ⟶ Y) : Prop where
  repr : (reps _).essImage ((Γ Y).obj d)
  split : IsSplitMono ((Γmap f).app d)

private lemma post_π {I A : Type*} {Z : Type}
    [Limits.HasFiniteBiproducts P] [IsIdempotentComplete P]
    [Finite I] [AddCommGroup A] [PartialOrder A]
    [AddCommGroup Z] [PartialOrder Z] [Mass A Z] [IsOrderedAddMonoid Z] [IsDirectedOrder Z]
    {e : (I → A) →+o T} {ps : List (Cut T)} {vs : List I} {q} {d : T} {i} {b}
    (h : LowerBand e (RΓ X) ps vs d Set.univ b)
    (n : (i :: vs).Nodup) (tol : Toll e Set.univ b i q)
    (reg : QSlot.Regular X (q::ps))
    (src : (reps _).essImage ((Γ (QSlot X ps)).obj d))
    {r : RayData J Z T}
    (pm : IsPMat r (QSlot X (q::ps)))
    (f : FreePoles e (RΓ X))
    {c} (k : UpperBand e (RΓ X) ps vs d Set.univ c)
    (bound : ∀ j, j ∉ i::vs → c j ≤ 0) :
    Post d (QSlot.π (QSlot X ps) [q]) := by
  have tgt := pm.repr (reg.concentrated_iff.mpr ((k.cons f tol.1 tol.gate).le_zero n
    (fun j hj => ⟨Set.mem_univ _,bound j hj⟩)))
  have := h.detect_π tol n reg
  exact ⟨tgt, Obj.splitMono src (show (reps _).essImage ((Γ (QSlot (QSlot X ps) [q])).obj d)
    from tgt) _⟩

end
include hw

private lemma eventually_post (d)
    (h : (reps _).essImage ((e.tray w).box d).sec)
    (b) (k : UpperBand LegTwist.rectangle (RΓ (W.XG (.clear _) w))
      [e.cut] [e.y] d Set.univ b)
    (bound : ∀ i, i ∉ [e.x,e.y] → b i ≤ 0) :
    ∀ᶠ a in Marker.far W.b.u, Post d (e.markG w (.clear _) a) := by
  obtain ⟨l,hl⟩ := (W.flex_ord (.clear _) hw).eventual.lowerBand
    (W.flex_ord (.clear _) hw).allows e.rootedCut d
  refine Marker.eventually_far.mpr ⟨l e.x,fun a ha => ?_⟩
  exact post_π (q := a.atCut e.x) hl (i := e.x) (by simp [e.ne])
    ⟨Set.mem_univ _,_,rfl,ha⟩ (e.blank_at hw a).regular h (e.blank_at hw a).pm
    (free hw) k bound

lemma two_post (cover : ∀ i, i = e.x ∨ i = e.y) (d)
    (h : (reps _).essImage ((e.tray w).box d).sec) :
    ∀ᶠ a in Marker.far W.b.u, Post d (e.markG w (.clear _) a) := by
  let k := W.flex_ord (.clear _) hw
  obtain ⟨b,hb⟩ := k.eventual.upperBand k.allows e.rootedCut d
  exact e.eventually_post hw d h b hb fun i hi => False.elim (hi (by simpa using cover i))

lemma high_post :
    ∀ᶠ d in W.rays.high, ∀ᶠ a in Marker.far W.b.u,
      Post d (e.markG w (.clear _) a) :=
  ((e.blank hw).pm.repr_high.and (e.eventually_upper hw)).mono
    (fun _ h => e.eventually_post hw _ h.1 0 h.2 (fun _ _ => le_rfl))

end Crossing

/-! ## Block calculus

On exact slots, everything works at a single twist. A block for a cut
is an arrow out killing the cut increase. Thus a dual analogue of
`Dark`, somewhat easier to use with guard relations.

A generalized element of sections is behind a cut if it dies in the
corresponding slot (we can take a further slot by this cut anywhere,
whether regular or not); equivalently if it dies against all blocks.
-/

open QSlot Limits
open scoped Cut

variable {D T : Type*} [Category* D] [Abelian D]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {F G : T ⥤ D} {p q r : Cut T} {A B : D} {d b : T} {k : F.obj d ⟶ B}

/-- A dual vector annihilating a cut. -/
def Block (F : T ⥤ D) (p : Cut T) (k : F.obj d ⟶ B) : Prop :=
  inc F p d ≫ k = 0

namespace Block

lemma killed (h : Killed F p) : Block F p k := by
  rw [Block,h,zero_comp]

lemma post (h : Block F p k) (a : B ⟶ A) : Block F p (k ≫ a) := by
  rw [Block,← Category.assoc,h,zero_comp]

@[reassoc] lemma zero (h : Block F p k) (a : b ⟶ d) (hs : b + p ≤ d) :
    F.map a ≫ k = 0 := by
  have eq : F.map a = F.map (homOfLE (le_sub_iff_add_le.mpr hs)) ≫ inc F p d :=
    F.map_comp _ _
  rw [eq,Category.assoc,h,comp_zero]

lemma mono (h : Block F p k) (e : p ≤ q) : Block F q k :=
  h.zero _ (by rw [← le_sub_iff_add_le]; exact sub_le_sub_left (show p.val ≤ q.val from e) _)

lemma pre (h : Block F p k) (α : G ⟶ F) : Block G p (α.app d ≫ k) := by
  rw [Block,← Category.assoc,α.naturality,Category.assoc,h,comp_zero]

lemma pre_inc (h : Block F p k) (q : Cut T) :
    Block F p (inc F q d ≫ k) := by
  rw [Block,← Category.assoc,← F.map_comp]
  apply h.zero
  rw [sub_add_cancel]
  exact sub_le_self _ q.2

lemma drop (h : Block F p k) (e : p ≤ q+r) :
    Block F q (inc F r d ≫ k) := by
  rw [Block,← Category.assoc,← F.map_comp]
  refine (h.mono e).zero _ ?_
  change _ + (q.val + r.val) ≤ _
  rw [← add_assoc,sub_add_cancel,sub_add_cancel]

lemma hom (α : F ⟶ G) (h : ∀ d, Dark G p (α.app d)) :
    Block F p (α.app d) := by
  rw [Block,α.naturality]
  exact (h _).eq_of_le _ (by rw [sub_add_cancel])

lemma hom_of_killed (α : F ⟶ G) (h : Killed G p) : Block F p (α.app d) :=
  hom _ (fun _ => Dark.of_killed h _)

lemma toKilled (h : ∀ d, Block F p (𝟙 (F.obj d))) : Killed F p := by
  intro d
  simpa [Block] using h d

lemma of_zero (h : Block F 0 k) : k = 0 := by
  simpa using h.zero (𝟙 d) (by simp)

end Block

/-- Guard obligation on dual vectors. -/
def Bond (F : T ⥤ D) (p q r : Cut T) : Prop :=
  ∀ ⦃d B⦄ ⦃k : F.obj d ⟶ B⦄, Block F p k → Block F q k → Block F r k

lemma Bond.of_killed (h : Killed (QSlot F [p,q]) r) : Bond F p q r := by
  intro d B k hk lk
  have g : Kills F [p,q] k := by
    rintro a ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hk
    · exact lk
  rw [← π_desc F _ k g]
  exact (Block.hom_of_killed _ h).post _

lemma Bond.of_epi (h : Bond F p q r) (α : F ⟶ G) [∀ d, Epi (α.app d)] :
    Bond G p q r := by
  intro d B k hk lk
  rw [Block, ← cancel_epi (α.app _), ← Category.assoc,← α.naturality,comp_zero,Category.assoc]
  exact h (hk.pre α) (lk.pre α)


variable {I : Type*} [Finite I]

/-- An element of sections vanishing against all blocks for a cut. -/
def Behind (X : Sh I T D) (p : Cut T) (x : A ⟶ (Γ X).obj d) : Prop :=
  ∀ ⦃B⦄ (k : X.obj d ⟶ B), Block X p k → x ≫ (sections I D).map k = 0

variable {X Y : Sh I T D} {x : A ⟶ (Γ X).obj d}

namespace Behind

lemma mono (h : Behind X p x) (e : q ≤ p) : Behind X q x :=
  fun _ k hk => h k (hk.mono e)

@[reassoc] lemma hom (h : Behind X p x) (α : X ⟶ Y) (hk : Block X p (α.app d)) :
    x ≫ (Γmap α).app d = 0 :=
  h _ hk

lemma zero (h : Behind X p x) (k : Killed X p) : x = 0 := by
  simpa using h.hom (𝟙 X) (.killed k)

@[reassoc] lemma hom_of_killed (h : Behind X p x) (α : X ⟶ Y) (k : Killed Y p) :
    x ≫ (Γmap α).app d = 0 :=
  h.hom _ (.hom_of_killed _ k)

lemma post (h : Behind X p x) (α : X ⟶ Y) : Behind Y p (x ≫ (Γmap α).app d) := by
  intro _ k hk
  have z := h _ (hk.pre α)
  erw [Functor.map_comp, ← Category.assoc] at z
  exact z

lemma of_shrink {x : A ⟶ (Γ (QSlot X [p])).obj d} (le : q ≤ p)
    (h : x ≫ (Γmap (shrink X le)).app d = 0) :
    Behind (QSlot X [p]) q x := by
  intro B k hk
  have s : Kills X [q] ((π X [p]).app d ≫ k) := by
    intro _ hr
    obtain rfl := List.mem_singleton.mp hr
    exact hk.pre _
  have e : k = (shrink X le).app d ≫ desc X [q] _ s := by
    rw [← cancel_epi ((π X [p]).app d), π_res_app_assoc, π_desc]
  erw [e,Functor.map_comp,← Category.assoc,h,zero_comp]

end Behind

/-- Binary splitting on sections behind a common cut. -/
def Fork (X : Sh I T D) (g q r f : Cut T) : Prop :=
  ∀ ⦃d A⦄ (x : A ⟶ (Γ X).obj d), Behind X g x →
  ∀ ⦃b⦄ (a : d ⟶ b), d + f ≤ b →
    ∃ y z, Behind X (q+g) y ∧ Behind X (r+g) z ∧ x ≫ (Γ X).map a = y + z

section
set_option backward.isDefEq.respectTransparency false

private lemma tail_block {g : Cut T} {k : (QSlot F [p+g]).obj b ⟶ B}
    (h : Block (QSlot F [p+g]) (q+g) k) (he : d + g ≤ b) :
    Block (QSlot F [p]) q ((tail F p g).app d b he ≫ k) := by
  rw [Block,← cancel_epi ((π F [p]).app _),comp_zero,← Category.assoc,
    ← (π F [p]).naturality,Category.assoc,π_tailTo_assoc,← Category.assoc,
    ← F.map_comp, ← Category.assoc,(π F [p+g]).naturality,Category.assoc]
  exact (congrArg (_ ≫ ·) (h.zero _ (by change _ + (q.val + g.val) ≤ _; rwa [← add_assoc,sub_add_cancel]))).trans (comp_zero)

private lemma behind_tail {g : Cut T} {x : A ⟶ (Γ (QSlot X [p])).obj d}
    (h : Behind (QSlot X [p]) q x) (he : d + g ≤ b) :
    Behind (QSlot X [p+g]) (q+g)
      (x ≫ (sections I D).map ((tail X p g).app d b he)) := by
  intro E k hk
  rw [Category.assoc, ← Functor.map_comp]
  exact h _ (tail_block hk he)

private lemma behind_lift {g : Cut T} {x : A ⟶ (Γ (QSlot X [p+g])).obj b}
    (h : Behind (QSlot X [p+g]) g x) (r : Reg X g)
    (he : d + g = b) :
    ∃ y : A ⟶ (Γ (QSlot X [p])).obj d,
      y ≫ (sections I D).map ((tail X p g).app d b he.le) = x := by
  have z := h.hom_of_killed (shrink X (show g ≤ p+g from le_add_self))
    (killed _ List.mem_cons_self)
  obtain ⟨y,hy⟩ := KernelFork.IsLimit.lift'
    (isLimitForkMapOfIsLimit' (sections I D) _ (r.ses_tail_shrink_app p he.le he.ge).isKernel)
    x z
  exact ⟨y,hy⟩

private lemma from_crt {X Y Z L : Sh I T D}
    {u : X ⟶ Y} {v : X ⟶ Z} {r : Y ⟶ L} {s : Z ⟶ L}
    (h : IsPullback u v r s) {f : Cut T} (k : Killed L f)
    (x : A ⟶ (Γ X).obj d) (a : d ⟶ b) (e : d + f ≤ b) :
    ∃ y z : A ⟶ (Γ X).obj b,
      y ≫ (Γmap u).app b = 0 ∧ z ≫ (Γmap v).app b = 0 ∧ x ≫ (Γ X).map a = y+z := by
  have H : IsPullback ((Γmap u).app b) ((Γmap v).app b)
      ((Γmap r).app b) ((Γmap s).app b) :=
    h.map ((evaluation T (Chart I ⥤ D)).obj b ⋙ sections I D)
  have kill : (Γ L).map a = 0 := (congrArg (sections I D).map (k.eq_zero _ e)).trans
    ((sections I D).map_zero _ _)
  obtain ⟨y, hy, hy'⟩ := H.exists_lift 0 ((x ≫ (Γ X).map a) ≫ (Γmap v).app b) (by
    rw [zero_comp,Category.assoc x,(Γmap v).naturality,Category.assoc,Category.assoc,
      (Γmap s).naturality,kill,comp_zero,comp_zero,comp_zero])
  exact ⟨y,_,hy,by rw [Preadditive.sub_comp,hy',sub_self],(add_sub_cancel ..).symm⟩

private lemma simple_fork {f : Cut T}
    (m : Reg (QSlot X [q]) r) (k : Killed (QSlot X [r,q]) f)
    (x : A ⟶ (Γ (QSlot X [q+r])).obj d)
    (a : d ⟶ b) (e : d + f ≤ b) :
    ∃ y z, Behind (QSlot X [q+r]) q y ∧ Behind (QSlot X [q+r]) r z ∧
      x ≫ (Γ (QSlot X [q+r])).map a = y+z :=
  let ⟨y,z,h₁,h₂,h₃⟩ := from_crt (isPullback_shrink X m) k x a e
  ⟨y,z,.of_shrink _ h₁,.of_shrink _ h₂,h₃⟩

lemma Fork.of_reg {f g : Cut T} (l : Reg X g)
    (m : Reg (QSlot X [q]) r) (k : Killed (QSlot X [r,q]) f)
    (hp : p = q+r+g) :
    Fork (QSlot X [p]) g q r f := by
  subst p
  intro d A x h b a e
  have i := sub_add_cancel d (g:T)
  have j := sub_add_cancel b (g:T)
  let c := homOfLE (sub_le_sub_right a.le (g:T))
  obtain ⟨u,rfl⟩ := behind_lift h l i
  obtain ⟨y,z,hy,hz,eq⟩ := simple_fork m k u c (by
    rw [sub_add_eq_add_sub]; exact sub_le_sub_right e _)
  refine ⟨_,_,behind_tail hy j.le,behind_tail hz j.le,?_⟩
  rw [Category.assoc, ← Preadditive.add_comp,← eq,Category.assoc]
  congr 1
  simp only [Γ,Functor.comp_map]
  rw [← Functor.map_comp, ← Functor.map_comp, Sat.post, Sat.pre]

end

section
variable {P : Type*} [Category* P] [Preadditive P] {R S Z : P}
    {U : Sh I T (Obj P)} {K L : Obj P}

/-- A small test against which errors can be measured. -/
structure Float (U : Sh I T (Obj P)) (d : T) (g : Cut T) (Z : P) where
  δ : (Γ U).obj d ⟶ (reps P).obj Z
  behind : Behind U g (kernel.ι δ)

private lemma factor {f : R ⟶ Z} {a : K ⟶ (reps P).obj R} {e : R ⟶ S}
    (h : ExactPair a ((reps P).map f)) (k : a ≫ (reps P).map e = 0) :
    ∃ b, f ≫ b = e := by
  let ev := Obj.eval (AdditiveFunctor.of (Probe.tester f))
  have he := h.map ev
  obtain ⟨x,hx⟩ := (ShortComplex.ab_exact_iff he.sc).mp he.exact _ (Probe.map_id_z f)
  change (ev.map a) x = Probe.π f (𝟙 R) at hx
  apply (Probe.zero_iff f e).mp
  have z : (Probe.tester f).map e (Probe.π f (𝟙 R)) = 0 := by
    change (ev.map ((reps P).map e)) _ = 0
    rw [← hx,← ConcreteCategory.comp_apply,← ev.map_comp,k,ev.map_zero]
    rfl
  rwa [Probe.map_π,Category.id_comp] at z

private lemma factor' (k : (reps P).essImage K) (l : (reps P).essImage L)
    (f : K ⟶ (reps P).obj Z) (e : K ⟶ L)
    (h : kernel.ι f ≫ e = 0) :
    ∃ b, f ≫ b = e := by
  obtain ⟨R,⟨i⟩⟩ := k
  obtain ⟨S,⟨j⟩⟩ := l
  obtain ⟨g,eg⟩ := (reps P).map_surjective (i.hom ≫ f)
  obtain ⟨a,ea⟩ := (reps P).map_surjective (i.hom ≫ e ≫ j.inv)
  have ex : ExactPair (kernel.ι f ≫ i.inv) ((reps P).map g) :=
    (ExactPair.kernel f).of_iso (.refl _) i.symm (.refl _) (by simp) (by simp [eg])
  obtain ⟨b,rfl⟩ := factor ex (e := a) (by
    rw [ea,Category.assoc,i.inv_hom_id_assoc,← Category.assoc,h,zero_comp])
  exact ⟨(reps P).map b ≫ j.hom,by
    rw [← cancel_epi i.hom,← Category.assoc,← eg,← Category.assoc,← Functor.map_comp,ea]
    simp⟩

/-- A discrepancy vanishing on sections behind g factors through
the float. -/
lemma Float.factors (a : Float U d p Z)
    (k : (reps P).essImage ((Γ U).obj d)) (l : (reps P).essImage L)
    (e : (Γ U).obj d ⟶ L)
    (h : ∀ ⦃K⦄ (x : K ⟶ (Γ U).obj d), Behind U p x → x ≫ e = 0) :
    ∃ b, a.δ ≫ b = e :=
  factor' k l _ _ (h _ a.behind)

lemma Float.of_shrink (le : q ≤ p)
    (f : (Γ (QSlot U [q])).obj d ⟶ (reps P).obj Z) [Mono f] :
    Nonempty (Float (QSlot U [p]) d q Z) :=
  ⟨⟨(Γmap (shrink U le)).app d ≫ f,
    .of_shrink le (by rw [← cancel_mono f,Category.assoc,kernel.condition,zero_comp])⟩⟩

/-- Sections embed. -/
def Floats (U : Sh I T (Obj P)) (d : T) (Z : P) : Prop :=
  ∃ f : (Γ U).obj d ⟶ (reps P).obj Z, Mono f

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
lemma Floats.of_mono (f : d ⟶ b) (m : Mono ((Γ U).map f))
    (k : RepBy ((Γ U).obj b) Z) : Floats U d Z :=
  ⟨(Γ U).map f ≫ k.iso.hom, inferInstance⟩

lemma Floats.float (h : Floats (QSlot U [q]) d Z) (le : q ≤ p) :
    Nonempty (Float (QSlot U [p]) d q Z) :=
  let ⟨f,_⟩ := h
  Float.of_shrink le f

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
