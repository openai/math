module
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Plug

/-!
# Carry-free operations and the two leg actions
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

variable {O : Type} [CommRing O] {A : Site O}
variable {D : Deck A} {M : Dock D}
variable {p q r p' q' r' : D.C}

/-! Colimit along supports -/

section
variable {U V : Type} [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]
    (S : D.C → Submodule O U)

theorem liftWires (f : ∀ p, S p →ₗ[O] V) (cover : ∀ x : U, ∃ p, x ∈ S p)
    (up : ∀ {p q}, Below p q → ∀ x : S p,
      ∃ y : S q, x.val = y.val ∧ f p x = f q y) :
    ∃ g : U →ₗ[O] V, ∀ p (x : S p), g x.val = f p x := by
  let g := fun x => f (cover x).choose ⟨x, (cover x).choose_spec⟩
  have eq p (x : S p) : g x.val = f p x := by
    obtain ⟨q,h,k⟩ := together (cover x.val).choose p
    obtain ⟨u,hu,ee⟩ := up h ⟨x.val,(cover x.val).choose_spec⟩
    obtain ⟨v,hv,e⟩ := up k x
    exact ee.trans ((congrArg (f q) (Subtype.ext (hu.symm.trans hv))).trans e.symm)
  refine ⟨byAxpy g ?_,eq⟩
  intro c x y
  obtain ⟨p,hx⟩ := cover x
  obtain ⟨q,hy⟩ := cover y
  obtain ⟨r,h,k⟩ := together p q
  obtain ⟨u,hu,_⟩ := up h ⟨x,hx⟩
  obtain ⟨v,hv,_⟩ := up k ⟨y,hy⟩
  change x = _ at hu
  change y = _ at hv
  rw [hu,hv,eq,eq]
  exact (eq r (c • u + v)).trans (by rw [map_add,map_smul])

theorem liftOut (f : ∀ p, Out M p →ₗ[O] V)
    (up : ∀ {p q} (i : Mor p q), Enter i → ∀ x, f p x = f q (post i x)) :
    ∃ g : M.V →ₗ[O] V, ∀ p (x : Out M p), g x.val = f p x :=
  liftWires _ f M.supp (fun h x => by
    obtain ⟨i,hi⟩ := h.enter
    exact ⟨_,(hi.val x).symm,up i hi x⟩)

theorem liftIn (f : ∀ p : D.C, In p →ₗ[O] V)
    (up : ∀ {p q} (j : Mor q p), Exit j → ∀ y, f p y = f q (pre j y)) :
    ∃ g : A.R →ₗ[O] V, ∀ p (y : In p), g y.val = f p y :=
  liftWires _ f (fun x => (D.units x).imp (fun _ => And.right)) (fun h x => by
    obtain ⟨j,hj⟩ := h.exit
    exact ⟨_,(hj.val x).symm,up j hj x⟩)
end

@[elab_as_elim]
lemma ending (x : M.V) {motive : M.V → Prop}
    (step : ∀ p (x : Out M p), motive x.val) : motive x := by
  obtain ⟨p,h⟩ := M.supp x
  exact step p ⟨x,h⟩

@[elab_as_elim]
lemma starting (D : Deck A) (y : A.R) {motive : A.R → Prop}
    (step : ∀ (q : D.C) (y : In q), motive y.val) : motive y := by
  obtain ⟨q,_,h⟩ := D.units y
  exact step q ⟨y,h⟩

theorem plain_exists (M : Dock D) :
    ∃ g : M.V →ₗ[O] A.R →ₗ[O] Break M,
      ∀ p q (x : Out M p) (y : In q), g x.val y.val = flat x y := by
  have first p :
      ∃ f : A.R →ₗ[O] Out M p →ₗ[O] Break M,
        ∀ q (y : In q), f y.val = flat.flip y :=
    liftIn _ (fun _ hj y => LinearMap.ext (fun x => flat_exit hj x y))
  choose f hf using first
  obtain ⟨g,hg⟩ := liftOut (fun p => (f p).flip) (by
    intro p r i hi x
    apply LinearMap.ext
    intro y
    refine starting D y (fun q v => ?_)
    rw [LinearMap.flip_apply,LinearMap.flip_apply,hf,hf]
    exact flat_enter hi x v)
  exact ⟨g,fun p q x y => by rw [hg,LinearMap.flip_apply,hf,LinearMap.flip_apply]⟩

def plain (M : Dock D) := (plain_exists M).choose

lemma plain_flat (x : Out M p) (y : In q) : plain M x.val y.val = flat x y :=
  (plain_exists M).choose_spec _ _ x y

lemma weave_plain (x u : M.V) (y v : A.R) :
    weave (plain M x y) (plain M u v) =
      plain M (M.t x u) (A.t y v) := by
  refine ending x (fun _ a => ending u (fun _ b =>
    starting D y (fun _ c => starting D v (fun _ d => ?_))))
  rw [plain_flat,plain_flat,weave_flat]
  exact (plain_flat (side a b) (pair c d)).symm

/-- Two straight wires as an optic. -/
def twin (D : Deck A) : A.R →ₗ[O] A.R →ₗ[O] Opt D := plain (reg D)

lemma twin_weave (D : Deck A) (a b c d) :
    weave (twin D a b) (twin D c d) = twin D (A.t a c) (A.t b d) :=
  weave_plain (M:=reg D) a c b d

lemma plug_twin_plain (a b : A.R) (x : M.V) (y : A.R) :
    plug (twin D a b) (plain M x y) =
      plain M (M.act a x) (y*b) := by
  refine ending (M:=reg D) a (fun p w => starting D b (fun q z =>
    ending x (fun i u => starting D y (fun j v => ?_))))
  rw [twin,plain_flat,plain_flat,plug_flat_flat,← plain_flat]
  rw [post_val,see_val,pre_val,peek_val,← M.law,fixed,← mul_assoc,starts]

lemma twin_plug (D : Deck A) (a b c d) :
    plug (twin D a b) (twin D c d) = twin D (a*c) (d*b) :=
  plug_twin_plain (M:=reg D) a b c d

def toOut (f : Mor p q) : Out (reg D) q := ⟨D.val f,peb_l f⟩
def toIn (f : Mor p q) : In p := ⟨D.val f,peb_r f⟩

lemma see_toOut (f : Mor p q) : see (toOut f) p = f :=
  D.inj ((see_val ..).trans (peb_r f))

lemma peek_toIn (f : Mor p q) : peek (toIn f) q = f :=
  D.inj ((peek_val ..).trans (peb_l f))

lemma plug_twin_box (f : Mor p p') (g : Mor q' q)
    (x : Out M (p ⊗ₒ r)) (y : In (q ⊗ₒ r)) :
    plug (twin D (D.val f) (D.val g)) (box x y) =
      box (post (f ▷ₐ r) x) (pre (g ▷ₐ r) y) := by
  change plug (plain _ (toOut f).val (toIn g).val) _ = _
  rw [plain_flat,plug_flat_box,see_toOut,peek_toIn]

lemma plug_fix {z : Break M} (h : Shape z p q) :
    plug (twin D (peb p) (peb q)) z = z := by
  obtain ⟨_,_,_,rfl⟩ := h
  rw [peb,peb,plug_twin_box,tMap_aid,tMap_aid,post_id,pre_id]

lemma shape_plug (z : Break M) (p q : D.C) :
    Shape (plug (twin D (peb p) (peb q)) z) p q := by
  refine atom z (fun _ _ _ x y => ?_)
  change Shape (plug (plain _ (toOut (aid p)).val (toIn (aid q)).val) _) _ _
  rw [plain_flat,plug_flat_box]
  exact ⟨_,_,_,rfl⟩

/-- Compose at far output. -/
def after : A.R →ₗ[O] Module.End O (In p) :=
  byAxpy
    (fun a => LinearMap.codRestrict _
      ((LinearMap.mul O A.R a).comp (In p).subtype)
      (fun y => (mul_assoc a y.val _).trans (congrArg _ (starts y))))
    (fun c a b => LinearMap.ext (fun y => Subtype.ext (by
      change (c • a + b) * y.val = c • (a * y.val) + (b * y.val)
      rw [add_mul,smul_mul_assoc])))

lemma after_val (a : A.R) (y : In p) :
    (after a y).val = a * y.val := rfl

def before (a : A.R) (x : Out (reg D) p) : Out (reg D) p :=
  ⟨raw x * a, show peb p * _ = _ by rw [← mul_assoc,ends]⟩

lemma before_val (a : A.R) (x : Out (reg D) p) :
    raw (before a x) = raw x * a := rfl

lemma out_ext {x y : Out (reg D) p} (h : raw x = raw y) : x = y := Subtype.ext h

lemma plug_box_twin (x : Out (reg D) (p ⊗ₒ r)) (y : In (q ⊗ₒ r)) (a b : A.R) :
    plug (box x y) (twin D a b) = box (before a x) (after b y) := by
  refine ending (M:=reg D) a (fun i u => starting D b (fun j v => ?_))
  rw [twin,plain_flat,plug_box_flat]
  have h : post (see x i) u = before (raw u) x :=
    out_ext (by rw [post_reg,see_val,mul_assoc,ends,before_val])
  have k : pre (peek y j) v = after v.val y :=
    Subtype.ext (by rw [pre_val,peek_val,← mul_assoc,starts,after_val])
  rw [h,k]

lemma after_pre (a : A.R) (f : Mor p q) (y : In q) :
    after a (pre f y) = pre f (after a y) :=
  Subtype.ext (mul_assoc ..).symm

lemma pair_after (a b : A.R) (x : In p) (y : In q) :
    pair (after a x) (after b y) = after (A.t a b) (pair x y) :=
  Subtype.ext (A.tt ..).symm

def finish₁ (a : A.R) : Module.End O (Break M) :=
  lift (fun b => box b.x (after a b.y)) {
    fst := by intros; simp
    snd := by intros; simp
    slide := by
      intro _ _ _ _ _ _ i j k hi hj x y
      change box _ (after a (pre (j ⊗ₐ k) y)) = _
      rw [after_pre,slide hi hj]
  }

def finish : A.R →ₗ[O] Module.End O (Break M) :=
  byAxpy finish₁ (by
    intro c a b
    apply LinearMap.ext
    intro z
    refine atom z ?_
    intros
    simp [finish₁,lift_box])

lemma finish_box (a : A.R) (x : Out M (p ⊗ₒ r)) (y : In (q ⊗ₒ r)) :
    finish a (box x y) = box x (after a y) := by
  change finish₁ a (box x y) = _
  rw [finish₁,lift_box]

lemma finish_plain (a : A.R) (x : M.V) (y : A.R) :
    finish a (plain M x y) = plain M x (a*y) := by
  refine ending x (fun _ u => starting D y (fun _ v => ?_))
  rw [plain_flat,← after_val a v,plain_flat,flat,
    LinearMap.compl₁₂_apply,LinearMap.compl₁₂_apply,finish_box,after_pre]

lemma finish_plug (a : A.R) (o : Opt D) (z : Break M) :
    finish a (plug o z) = plug o (finish a z) := by
  refine atom o (fun _ _ _ _ _ => atom z (fun _ _ _ _ _ => ?_))
  rw [plug_box,finish_box,finish_box,plug_box,after_pre]

@[instance_reducible]
def extend (M : Dock D) : Dock D where
  V := Break M
  act := finish
  law a b z := by
    refine atom z (fun _ _ _ x y => ?_)
    rw [finish_box,finish_box,finish_box]
    exact congrArg _ (Subtype.ext (mul_assoc ..).symm)
  supp z := by
    refine atom z (fun _ _ _ x y => ?_)
    obtain ⟨i,h,_⟩ := D.units y.val
    exact ⟨i,by rw [finish_box,show after (peb i) y = y from Subtype.ext h]⟩
  t := weave
  nat a b z w := by
    refine atom z (fun _ _ _ _ _ => atom w (fun _ _ _ _ _ => ?_))
    rw [weave_box,finish_box,finish_box,finish_box,weave_box,after_pre,pair_after]
  u := plain M M.u A.e
  eu := by rw [finish_plain,A.idem A.obj_e]

/-! Away from the break -/

def Away (M : Dock D) :=
  Subalgebra.centralizer O (Set.range M.act)

lemma away_act (f : Away M) (a : A.R) (x : M.V) :
    f.val (M.act a x) = M.act a (f.val x) :=
  DFunLike.congr_fun (f.property _ ⟨a,rfl⟩).symm x

lemma mk_away {f : Module.End O M.V}
    (h : ∀ a x, f (M.act a x) = M.act a (f x)) : f ∈ Away M :=
  fun _ ⟨a,hg⟩ => hg ▸ (LinearMap.ext (fun x => h a x)).symm

def near (f : Away M) : Out M p →ₗ[O] Out M p :=
  LinearMap.codRestrict _ (f.val.comp (Out M p).subtype)
    (fun x => (away_act ..).symm.trans (congrArg _ (fixed x)))

lemma near_val (f : Away M) (x : Out M p) :
    (near f x).val = f.val x.val := rfl

lemma near_post (f : Away M) (i : Mor p q) (x : Out M p) :
    near f (post i x) = post i (near f x) :=
  Subtype.ext (away_act ..)

def far (f : Away M) : Module.End O (Break M) :=
  lift (fun a => box (near f a.x) a.y) {
    fst := by intros; simp
    snd := by intros; simp
    slide := by
      intro _ _ _ _ _ _ i j k hi hj x y
      change box (near f x) _ = box (near f (post (i ⊗ₐ k) x)) y
      rw [near_post,slide hi hj]
  }

lemma far_box (f : Away M) (x : Out M (p ⊗ₒ r)) (y : In (q ⊗ₒ r)) :
    far f (box x y) = box (near f x) y := by
  rw [far,lift_box]

lemma far_finish (f : Away M) (a : A.R) (z : Break M) :
    far f (finish a z) = finish a (far f z) := by
  refine atom z (fun _ _ _ _ _ => ?_)
  rw [finish_box,far_box,far_box,finish_box]

lemma far_plug (f : Away M) (o : Opt D) (z : Break M) :
    far f (plug o z) = plug o (far f z) := by
  refine atom o (fun _ _ _ _ _ => atom z (fun _ _ _ _ _ => ?_))
  rw [plug_box,far_box,far_box,plug_box,near_post]

lemma far_plain (f : Away M) (x : M.V) (y : A.R) :
    far f (plain M x y) = plain M (f.val x) y := by
  refine ending x (fun _ u => starting D y (fun _ v => ?_))
  rw [plain_flat,← near_val,plain_flat,flat,LinearMap.compl₁₂_apply,
    LinearMap.compl₁₂_apply,far_box,near_post]

lemma far_weave (f g h : Away M)
    (e : ∀ x y, f.val (M.t x y) = M.t (g.val x) (h.val y))
    (z w : Break M) :
    far f (weave z w) = weave (far g z) (far h w) := by
  refine atom z (fun _ _ _ x y => atom w (fun _ _ _ u v => ?_))
  rw [weave_box,far_box,far_box,far_box,weave_box,near_post,
    show near f (side x u) = side (near g x) (near h u) from Subtype.ext (e ..)]

def farther : Away M →ₐ[O] Away (extend M) := by
  refine AlgHom.ofLinearMap
    (byAxpy (fun f => ⟨far f, mk_away (far_finish f)⟩) ?_) ?_ ?_
  · intro c f g
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    change far (c • f + g) z = c • far f z + far g z
    refine atom z (fun _ _ _ _ _ => ?_)
    rw [far_box,far_box,far_box]
    exact box_first (Subtype.ext rfl)
  · apply Subtype.ext
    apply LinearMap.ext
    intro z
    change far (M:=M) 1 z = z
    refine atom z (fun _ _ _ _ _ => ?_)
    rw [far_box]; rfl
  · intro f g
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    change far (f*g) z = far f (far g z)
    refine atom z (fun _ _ _ _ _ => ?_)
    rw [far_box,far_box,far_box]; rfl

def back (D : Deck A) : A.R →ₗ[O] Away (reg D) :=
  LinearMap.codRestrict (Away (reg D)).toSubmodule (LinearMap.mul O A.R).flip
    (fun a => mk_away (fun x y => mul_assoc x y a))

lemma plug_twin_far (o : Opt D) (a b : A.R) :
    plug o (twin D a b) = far (back D a) (finish b o) := by
  refine atom o (fun _ _ _ _ _ => ?_)
  rw [plug_box_twin,finish_box,far_box]
  rfl
