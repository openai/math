module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
# Reading and building operators via graphs

`f.Writes d e x y` computes the operator on vectors in the ambient
spaces. This can simplify bookkeeping when feeding large families of
operators with common test vectors.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

open DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G H : Fabric R D} {K L : Set D} {a b c d e r s : D}

/-- Computation rule with ambient vectors. -/
structure Writes (f : Op F G K r) (d e : D) (x : F.A) (y : G.A) : Prop where
  fits : d+r ≤ e
  src : x ∈ (F.w d).space
  tgt : y ∈ (G.w e).space
  eqn : (f.map fits).f ((F.rf K d).f ⟨x,src⟩) = (G.rf K e).f ⟨y,tgt⟩

namespace Writes

variable {f f' : Op F G K r} {x x' : F.A} {y y' : G.A}

theorem exists_of (f : Op F G K r) (h : d+r ≤ e) (hx : x ∈ (F.w d).space) :
    ∃ y, f.Writes d e x y := by
  obtain ⟨y,hy⟩ := G.rf_surj K e ((f.map h).f ((F.rf K d).f ⟨x,hx⟩))
  exact ⟨y,h,hx,y.2,hy.symm⟩

theorem inc (p : f.Writes a b x y) (h : a ≤ d) (k : b ≤ e) (v : d+r ≤ e) :
    f.Writes d e x y := by
  refine ⟨v,F.mono h p.src,G.mono k p.tgt,?_⟩
  have eq := f.pre_apply h v ((F.rf K a).f ⟨x,p.src⟩)
  rw [← f.post_apply p.fits k, p.eqn] at eq
  exact eq

theorem post (p : f.Writes d b x y) (k : b ≤ e) : f.Writes d e x y :=
  p.inc le_rfl k (p.fits.trans k)

theorem pay (p : f.Writes d e x y) (v : r ≤ s) (h : d+s ≤ e) :
    (f.pay v).Writes d e x y :=
  ⟨h,p.src,p.tgt,p.eqn⟩

theorem restrict (p : f.Writes d e x y) (v : G.Covers K L) :
    (f.restrict v).Writes d e x y := by
  refine ⟨p.fits,p.src,p.tgt,?_⟩
  change ((f.restrict v).map p.fits |>.comp (F.rf L d)).f ⟨x,p.src⟩ = _
  rw [restrict_rf]
  have eq := congrArg (v.map e).f p.eqn
  exact eq

theorem comp {g : Op G H K s} {z : H.A}
    (q : g.Writes b c y z) (p : f.Writes a b x y) :
    (g.comp f).Writes a c x z := by
  refine ⟨(add_assoc ..).symm.le.trans ((add_le_add_left p.fits _).trans q.fits),p.src,q.tgt,?_⟩
  rw [comp_map g f p.fits q.fits, Hom.comp_f, LinearMap.comp_apply, p.eqn, q.eqn]

theorem id (K : Set D) (hx : x ∈ (F.w d).space) : (id F K).Writes d d x x :=
  ⟨(add_zero d).le,hx,hx,F.up_self ..⟩

theorem zero (f : Op F G K r) (h : d+r ≤ e) : f.Writes d e 0 0 := by
  refine ⟨h,zero_mem _,zero_mem _,?_⟩
  change (f.map h).f ((F.rf K d).f 0) = (G.rf K e).f 0
  rw [map_zero, map_zero, map_zero]

theorem add_op (p : f.Writes d e x y) (q : f'.Writes d e x y') :
    (f+f').Writes d e x (y+y') := by
  refine ⟨p.fits,p.src,add_mem p.tgt q.tgt,?_⟩
  suffices (f.map p.fits).f ((F.rf K d).f ⟨x,p.src⟩) +
      (f'.map p.fits).f ((F.rf K d).f ⟨x,p.src⟩) =
      (G.rf K e).f (⟨y,p.tgt⟩ + ⟨y',q.tgt⟩) from this
  rw [p.eqn,q.eqn,map_add]

theorem add (p : f.Writes d e x y) (q : f.Writes d e x' y') :
    f.Writes d e (x+x') (y+y') := by
  refine ⟨p.fits,add_mem p.src q.src,add_mem p.tgt q.tgt,?_⟩
  suffices (f.map p.fits).f ((F.rf K d).f (⟨x,p.src⟩ + ⟨x',q.src⟩)) =
      (G.rf K e).f (⟨y,p.tgt⟩ + ⟨y',q.tgt⟩) from this
  rw [map_add,map_add,p.eqn,q.eqn,map_add]

theorem smul (p : f.Writes d e x y) (k : R) :
    f.Writes d e (k • x) (k • y) := by
  refine ⟨p.fits,Submodule.smul_mem _ _ p.src,Submodule.smul_mem _ _ p.tgt,?_⟩
  suffices (f.map p.fits).f ((F.rf K d).f (k • ⟨x,p.src⟩)) =
      (G.rf K e).f (k • ⟨y,p.tgt⟩) from this
  rw [map_smul,map_smul,p.eqn,map_smul]

theorem diff (h : f.Writes d e x y) : f.Writes d e (F.A.d x) (G.A.d y) := by
  refine ⟨h.fits,(F.w d).d_mem h.src,(G.w e).d_mem h.tgt,?_⟩
  have eq := congrArg (G.slot K e).d h.eqn
  rw [Hom.d_f, Hom.d_f, Hom.d_f] at eq
  exact eq

theorem grade (h : f.Writes d e x y) (i) : f.Writes d e (F.A.p i x) (G.A.p i y) := by
  refine ⟨h.fits,(F.w d).p_mem i h.src,(G.w e).p_mem i h.tgt,?_⟩
  have eq := congrArg ((G.slot K e).p i) h.eqn
  rw [Hom.p_f, Hom.p_f, Hom.p_f] at eq
  exact eq

theorem at_zero (h : f.Writes d e 0 y) : y ∈ (G.den K e).space := by
  apply (G.rf_zero K e ⟨y,h.tgt⟩).mp
  rw [← h.eqn]
  change (f.map _).f ((F.rf K d).f 0) = 0
  rw [map_zero,map_zero]

end Writes

/-- A linear correspondence between spaces of two fabrics at specified
endpoint levels `v`. -/
structure Story (F G : Fabric R D) (v : D → D) where
  reads : D → F.A → G.A → Prop
  src {d x y} : reads d x y → x ∈ (F.w d).space
  tgt {d x y} : reads d x y → y ∈ (G.w (v d)).space
  post {a b x y} : reads a x y → a ≤ b → reads b x y
  zero (d : D) : reads d 0 0
  add {d x x' y y'} : reads d x y → reads d x' y' → reads d (x+x') (y+y')
  smul {d x y} (k : R) : reads d x y → reads d (k • x) (k • y)
  diff {d x y} : reads d x y → reads d (F.A.d x) (G.A.d y)
  grade {d x y} (i) : reads d x y → reads d (F.A.p i x) (G.A.p i y)

variable {v : D → D}
namespace Story
variable (S : Story F G v)

def dom (d : D) : Submodule R F.A where
  carrier := {x | ∃ y, S.reads d x y}
  zero_mem' := ⟨_, S.zero _⟩
  add_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_, S.add h k⟩
  smul_mem' := by rintro a _ ⟨_,h⟩; exact ⟨_, S.smul a h⟩

def Full : Prop := ∀ d, (F.w d).space ≤ S.dom d

def Exact (K : Set D) : Prop :=
  ∀ ⦃d y⦄, S.reads d 0 y → y ∈ (G.den K (v d)).space

omit [AddCommGroup D] [IsOrderedAddMonoid D] in
theorem mono_dom : Monotone S.dom := by
  rintro a b e _ ⟨y,h⟩
  exact ⟨y,S.post h e⟩

theorem realize (hv : ∀ d, v d = d+r) (h : S.Full) (hn : S.Exact K) :
    ∃ f : Op F G K r, ∀ ⦃d x y⦄, S.reads d x y → f.Writes d (v d) x y := by
  have up {d e} (i : d+r ≤ e) : v d ≤ e := (hv d).le.trans i
  -- pick a representative in each target slot
  have choose_one (d e) (i : d+r ≤ e) (x : (F.w d).space) :
      ∃ z : G.slot K e, ∀ y (t : S.reads d x y),
        z = (G.rf K e).f ⟨y,G.mono (up i) (S.tgt t)⟩ := by
    obtain ⟨y,t⟩ := h d x.2
    refine ⟨(G.rf K e).f ⟨y,G.mono (up i) (S.tgt t)⟩, fun y' t' => ?_⟩
    rw [← sub_eq_zero, ← map_sub, G.rf_zero]
    have j : S.reads d 0 (y - y') := by
      simpa only [neg_one_smul, ← sub_eq_add_neg, sub_self] using S.add t (S.smul (-1) t')
    exact G.den_mono K (up i) (hn j)
  choose g hg using choose_one

  let op (d e : D) (i : d+r ≤ e) : (F.w d).cx ⟶d G.slot K e := by
    refine ⟨⟨⟨g d e i, ?_⟩, ?_⟩, ?_, ?_⟩
    · intro x x'
      obtain ⟨_,t⟩ := h d x.2
      obtain ⟨_,t'⟩ := h d x'.2
      rw [hg _ _ _ (x+x') _ (S.add t t'), hg _ _ _ _ _ t, hg _ _ _ _ _ t', ← map_add]; rfl
    · intro a x
      change g _ _ _ (a • x) = a • g _ _ _ x
      obtain ⟨_,t⟩ := h d x.2
      rw [hg _ _ _ (a • x) _ (S.smul a t), hg _ _ _ _ _ t, ← map_smul]; rfl
    · intro x
      change (G.slot K e).d (g _ _ _ x) = g _ _ _ ((F.w d).cx.d x)
      obtain ⟨_,t⟩ := h d x.2
      rw [hg _ _ _ _ _ t, hg _ _ _ ((F.w d).cx.d x) _ (S.diff t), Hom.d_f]; rfl
    · intro n x
      change (G.slot K e).p n (g _ _ _ x) = g _ _ _ ((F.w d).cx.p n x)
      obtain ⟨_,t⟩ := h d x.2
      rw [hg _ _ _ _ _ t, hg _ _ _ ((F.w d).cx.p n x) _ (S.grade n t), Hom.p_f]; rfl
  let draft : Draft F G K r := by
    refine ⟨op _ _,?_,?_⟩
    · intro a d e ha k x
      obtain ⟨_,t⟩ := h a x.2
      exact (hg _ _ k ⟨_, F.mono ha x.2⟩ _ (S.post t ha)).trans (hg _ _ _ _ _ t).symm
    · intro d e b hi k x
      obtain ⟨_,t⟩ := h d x.2
      change (G.up K k).f (g _ _ hi x) = g _ _ (hi.trans k) x
      rw [hg _ _ hi _ _ t,hg _ _ (hi.trans k) _ _ t]
      rfl
  refine ⟨draft.op, fun d x y t => ⟨(hv d).ge,S.src t,S.tgt t,?_⟩⟩
  rw [Draft.op_rf]
  exact hg d _ _ ⟨x, S.src t⟩ _ t

end Story
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op
