module

public import OAI.NumberTheory.Langlands.AG.Descent.DescentCH
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Gluing operations: local actions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Descent

open _root_.CategoryTheory Space

variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable [ChowBM k] [Biv (Space k)]
variable {T U V W : Space k} {f : Y ⟶ X} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
variable {a : V ⟶ T} {b : W ⟶ U} {r : W ⟶ V}
variable {d : ℤ}

/-- A compatible collection of local prescriptions for an operation.
A prescription over `u` itself is an operation (already valid on all tests). -/
structure Quilt (f : Y ⟶ X) (d : ℤ) where
  rep : BRep f
  patch {T U : Space k} (u : T ⟶ X) (v : U ⟶ Y) {p : U ⟶ T} (α : Op p) : Prop
  square {T U : Space k} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T} {α : Op p} : patch u v α → IsPullback v p f u
  degree {T U : Space k} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T} {α : Op p} : patch u v α → α.HasDegree d
  base {T U : Space k} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T} {α : Op p} : patch u v α →
    ∀ {V W a b} {r : W ⟶ V} (s : IsPullback b r p a), patch (a ≫ u) (b ≫ v) (α.base s)
  sep {T U : Space k} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T} {α β : Op p} : patch u v α → patch u v β → α = β
  cover (x : X.Pt) : ∃ T U u v p α, @patch T U u v p α ∧ BProper u ∧ x ∈ Set.range (ptMap u)

omit [ChowBM k] [Biv (Space k)] in
/-- Complete faces over two lower legs, given agreement over X. -/
lemma fork {e : T ⟶ X} {e' : V ⟶ X} {v' : W ⟶ Y}
    (s : IsPullback v p f e) (t : IsPullback v' r f e')
    {A : Space k} {a : A ⟶ T} {a' : A ⟶ V} (h : a ≫ e = a' ≫ e') :
    ∃ (B : Space k) (c : B ⟶ A) (b : B ⟶ U) (b' : B ⟶ W),
      IsPullback b c p a ∧ IsPullback b' c r a' ∧ b ≫ v = b' ≫ v' := by
  have sa := pb.isPullback p a
  obtain ⟨_,sa',eq⟩ := map_pb (sa.paste_horiz s) t h.symm
  exact ⟨_,_,_,_,sa,sa',eq.symm⟩

namespace Quilt

open Langlands

variable (Q : Quilt f d)

structure Piece (s : IsPullback v p f u) where
  V : Space k
  W : Space k
  a : V ⟶ T
  b : W ⟶ U
  r : W ⟶ V
  α : Op r
  sq : IsPullback b r p a
  prop : BProper a
  h : Q.patch (a ≫ u) (b ≫ v) α

def tiles (s : IsPullback v p f u) : Cover (Q.Piece s) T where
  src := Piece.V
  map := Piece.a
  prop := Piece.prop
  hit x := by
    obtain ⟨_,_,i,_,_,_,h,pi,y,e⟩ := Q.cover (ptMap u x)
    have t := pb.isPullback u i
    obtain ⟨z,rfl,_⟩ := t.exists_pt x y e.symm
    obtain ⟨_,_,_,_,sa,sa',eq⟩ := fork s (Q.square h) t.w
    have h' := Q.base h sa'
    rw [← t.w, ← eq] at h'
    exact ⟨⟨_,_,_,_,_,_,sa,pi.base t.flip,h'⟩,z,rfl⟩

variable {Q} {s : IsPullback v p f u}

instance [Good T] (i : Q.Piece s) : Good i.V := i.prop.rep.source
instance [Good T] (i : Q.Piece s) : Good i.W := Q.rep (Q.square i.h)

def value [Good T] (i : Q.Piece s) : CH i.V →ₗ[ℚ] CH U :=
  push i.b ∘ₗ i.α.eval

lemma value_push [Good T] (i : Q.Piece s) {a : V ⟶ i.V} {b : W ⟶ i.W}
    (t : IsPullback b r i.r a) (ha : BProper a) (c : CH V) :
    value i (push a c) = letI := ha.rep.source; push (b ≫ i.b) ((i.α.base t).eval c) := by
  have := Q.rep s
  have := ha.rep.source
  have := (ha.base t.flip).rep.source
  rw [value,LinearMap.comp_apply,Op.eval,Op.natural _ t _ ha (Category.comp_id _)
    (Category.comp_id _) t.w, ← push_comp (ha.base t.flip) (i.prop.base i.sq.flip),
    ← Op.base_eval]

lemma value_matches [Good T] : Matches (Q.tiles s) value := by
  change ∀ i j : Q.Piece s, ∀ c, value i (push (pb.fst i.a j.a) c) = value j (push (pb.snd ..) c)
  intro i j c
  have t := pb.isPullback i.a j.a
  obtain ⟨_,_,_,_,sa,sb,e⟩ := fork i.sq j.sq t.w
  have h := Q.base i.h sa
  rw [← Category.assoc, ← Category.assoc, e, t.w, Category.assoc, Category.assoc] at h
  have eq := Q.sep h (Q.base j.h sb)
  rw [value_push i sa (j.prop.base t.flip), value_push j sb (i.prop.base t)]
  simp only [eq,e]

variable (Q)

/-- Choose the extension given by the cocone. -/
def raw : Raw f :=
  fun t => letI := t.good; Classical.epsilon fun F =>
    ∀ i : Q.Piece t.pb, ∀ c, F (push i.a c) = value i c

variable [CycleAPI k] [DimLift k]

lemma test [Good T] (s : IsPullback v p f u) {N : Type*} [AddCommGroup N] [Module ℚ N]
    (F G : CH T →ₗ[ℚ] N)
    (h : ∀ (i : Q.Piece s) (c : CH i.V), F (push i.a c) = G (push i.a c)) :
    ∀ x, F x = G x := by
  have eq : LinearMap.ker (F-G) = ⊤ := by
    refine full_of_cl _ fun x => ?_
    obtain ⟨i,hi⟩ := (Q.tiles s).hit x
    obtain ⟨c,_,e⟩ := lift_cl i.prop hi
    rw [← e]; exact sub_eq_zero.mpr (h i c)
  exact fun x => sub_eq_zero.mp (eq.ge (Submodule.mem_top (x := x)))

variable [Orientation k] [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k]

variable {Q}

lemma piece_eval [Good T] (i : Q.Piece s) (c : CH i.V) :
    Q.raw.act s (push i.a c) = push i.b (i.α.eval c) :=
  Classical.epsilon_spec (cocone (Q.tiles s) value value_matches) i c

lemma patch_eval [Good T] (s : IsPullback v p f u)
    (t : IsPullback b r p a) (pa : BProper a) {α : Op r}
    (h : Q.patch (a ≫ u) (b ≫ v) α) (c : CH V) :
    Q.raw.act s (push a c) = letI := pa.rep.source; push b (α.eval c) :=
  piece_eval (Q := Q) (s := s) ⟨_,_,_,_,_,_,t,pa,h⟩ c

variable (Q)

lemma grade_eval [Good T] (s : IsPullback v p f u) (n : ℤ) :
    grade T n ≤ (grade U (n-d)).comap (Q.raw.act s) := by
  have := Q.rep s
  rw [ch_grade_span,Submodule.span_le]
  rintro _ ⟨x,rfl,rfl⟩
  obtain ⟨i,hi⟩ := (Q.tiles s).hit x
  obtain ⟨c,hc,e⟩ := lift_cl i.prop hi
  change Q.raw.act s (cl _ x) ∈ grade _ _
  rw [← e, piece_eval]
  exact push_grade (i.prop.base i.sq.flip) ((Q.degree i.h).eval hc)

lemma natural : Q.raw.Natural := by
  intro T U T' U' _ _ u v p u' v' p' s t a b ha eu ev ep
  refine Q.test s (Q.raw.act t ∘ₗ push a) (push b ∘ₗ Q.raw.act s) (fun i c => ?_)
  have m : IsPullback b p p' a := .of_right (by rw [eu,ev]; exact s) ep t
  have h : Q.patch ((i.a ≫ a) ≫ u') ((i.b ≫ b) ≫ v') i.α := by
    rw [Category.assoc,Category.assoc,eu,ev]; exact i.h
  have := Q.rep s
  have := Q.rep t
  rw [LinearMap.comp_apply, LinearMap.comp_apply, piece_eval,
    ← push_comp i.prop ha, ← push_comp (i.prop.base i.sq.flip) (ha.base m.flip)]
  exact patch_eval t (i.sq.paste_horiz m) (i.prop.comp ha) h c

lemma valid : Q.raw.Valid where
  natural := Q.natural
  central := by
    intro Z L g β rep nat ok T U V W _ _ _ u v p u' v' q a b s t h
    refine Q.test s (Q.raw.act (h.paste_horiz s) ∘ₗ β.act t)
      (β.act (h.flip.paste_horiz t) ∘ₗ Q.raw.act s) (fun i c => ?_)
    have m := pb.isPullback q i.a
    have pr := i.prop.base m.flip
    have := pr.rep.source
    have t0 := m.paste_horiz t
    obtain ⟨W0,b0,k,a0,hk,h0,ka⟩ := fork h i.sq m.w
    have hp := Q.base i.h h0
    rw [← Category.assoc, ← Category.assoc, ← ka, ← m.w,
      Category.assoc, Category.assoc] at hp
    rw [LinearMap.comp_apply, LinearMap.comp_apply, piece_eval,
      nat t0 t i.prop rfl rfl m.w, patch_eval _ hk pr hp,
      nat (h0.flip.paste_horiz t0) _ (i.prop.base i.sq.flip)
        (by rw [← Category.assoc,i.sq.w,Category.assoc])
        (by rw [← Category.assoc,hk.w,Category.assoc]) ka]
    have e := i.α.valid.central rep nat ok (.id_horiz _) t0 h0 c
    simpa only [Op.base_eval,Category.comp_id] using! congrArg (push k) e

lemma self_eval [Good T] {α : Op p} (h : Q.patch u v α) (c : CH T) :
    Q.raw.act (Q.square h) c = α.eval c := by
  have := Q.rep (Q.square h)
  have h' : Q.patch (𝟙 _ ≫ u) (𝟙 _ ≫ v) α := by simpa
  simpa only [push_id] using patch_eval (Q.square h) (.id_horiz _) (.id _) h' c

lemma glue : ∃ γ : Op f, γ.HasDegree d ∧
    ∀ {T U} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T} {α : Op p}
      (h : Q.patch u v α), γ.base (Q.square h) = α := by
  refine ⟨Op.mk _ Q.valid, ?_, ?_⟩
  · intro _ _ _ _ _ _ s _ _ hx
    rw [Op.mk_act]
    exact Q.grade_eval s _ hx
  intro T U u v p α h
  apply Op.ext
  intro _ _ _ _ _ _ s x
  rw [Op.base_act,Op.mk_act,Q.self_eval (Q.base h s),Op.base_eval]

end Quilt

end OAI.NumberTheory.Langlands.AG.Descent
