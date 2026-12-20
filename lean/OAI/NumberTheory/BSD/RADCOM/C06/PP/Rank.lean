module
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.Grid

/-!
# Cylinder rank test for lifted PP tensors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.PP

open OAI.NumberTheory.HeckeWeil.AR Sheet

variable {Q : Shape} {C D R : Sheet} {c : Rep Q C}

def Bi.rect (b : Bi D C R) (X : D.Ob) (Y : C.Ob) (U : D.Cut) (V : C.Cut) : R.Cut :=
  (b.R Y).cut U ⊓ (b.L X).cut V

lemma Bi.inner {b : Bi D C R} {X : D.Ob} {Y : C.Ob} {U V} (hv : V ≤ Y.full) :
    b.rect X Y U V ≤ ((b.L X).ob Y).full :=
  inf_le_right.trans ((b.L X).cut_le_fullT hv)

lemma Generated.carry_eq (g : Generated c) {F G : Fun C R} {m n}
    (h : Natural F G m) (i : Natural G F n) {X : C.Ob} {U} (hu : U ≤ X.full)
    (right : m X ⊚ n X = (G.ob X).id) :
    (m X).map (F.cut U) = G.cut U := by
  refine le_antisymm (g.carry h hu) (le_trans ?_ ((m X).map_mono (g.carry i hu)))
  rw [← Arr.map_comp, right, Ob.map_id, inf_eq_left.mpr (G.cut_le_fullT hu)]

variable [R.Length]

section Compare

variable [Monoid Q.Lane] {M : Braid Q} {e : Rep Q R}
    {b b' : Bi C C R} (g : Generated c)
    (s : Models M c c e b) (t : Models M c c e b')

include g s t

omit [R.Length] in
lemma comparison : ∃ m, b.Nat b' m ∧
    ∀ x y, m (c.ob x) (c.ob y) = (e.ob (x*y)).id := by
  refine Bi.extend g g _ (by simp [s.mul,t.mul]) ?_ ?_
  · intro x x' f y
    rw [Arr.comp_id,Arr.id_comp,s.right,t.right]
    · rw [Map.tgt_arr,(g.valid _).tgt,b.ob,s.mul]
    · rw [Map.src_arr,(g.valid _).src,b'.ob,t.mul]
  · intro x y y' f
    rw [Arr.comp_id,Arr.id_comp,s.left,t.left]
    · rw [Map.tgt_arr,(g.valid _).tgt,s.mul]
    · rw [Map.src_arr,(g.valid _).src,t.mul]

lemma rect_le {X Y : C.Ob} {U V} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (b.rect X Y U V) ≤ len (b'.rect X Y U V) := by
  obtain ⟨m,h,a⟩ := comparison g s t
  obtain ⟨n,i,l⟩ := comparison g t s
  have src := ((h.right X).on Y).src
  have mono : (m X Y).Mono := by
    apply Arr.mono_of_left_inv (g := n X Y)
    rw [src]
    exact Bi.unique g g (i.comp h) b.refl
      (fun x y => by rw [a,l,s.mul,Arr.id_comp (by simp)]) X Y
  rw [← mono.len_map (src ▸ (b.inner hv))]
  exact len_mono (le_inf (((m X Y).map_mono inf_le_left).trans (g.carry (h.left Y) hu))
    (((m X Y).map_mono inf_le_right).trans (g.carry (h.right X) hv)))

end Compare

variable [D.Length] [C.Length]

namespace Scale
variable {b : Bi D C R} (s : Scale b)
    {A B S : D.Ob} {i p} (hi : i :ₒ A ⟶ S) (hp : p :ₒ S ⟶ B)
    (ex : ShortExact i p)
include s hi hp ex

/-- Rank balance between the two pieces of the grading. -/
lemma balance {X : C.Ob} {U} (hu : U ≤ X.full) :
    len (((b.R X).arr i).im ⊓ (b.L S).cut U) = A.rk * len U ↔
    len (((b.R X).arr p).map ((b.L S).cut U)) = B.rk * len U := by
  have k := ex.rk_eq
  rw [hi.src,hi.tgt,hp.tgt] at k
  rw [Arr.len_map (by rw [Map.src_arr,hp.src,b.ob]; exact (b.L S).cut_le_fullT hu),
    gap, ← ((b.R X).shortExact_arrT ex).eq, inf_comm, s S hu, k, add_mul]
  constructor <;> intro h <;> linarith only [h]

variable [R.Ranked] (g : Generated c)
include g

lemma proj_ker {X : C.Ob} {f : C.Arr} (hx : f.src = X) :
    ((b.R X).arr p).map ((b.L S).cut f.ker) = (b.L B).cut f.ker := by
  subst X
  have l := g.carry (b.natR hp) f.ker_le_full
  by_contra ne
  apply (Ranked.strict (lt_of_le_of_ne l ne)).ne
  rw [s B f.ker_le_full]
  apply (s.balance hi hp ex f.ker_le_full).mp
  have m Y := ((b.R Y).shortExact_arrT ex).mono
  have co : ((b.R f.src).arr i).comap ((b.L S).cut f.ker) = (b.L A).cut f.ker := by
    rw [(b.L S).cut_kerT,(b.L A).cut_kerT, ← Arr.ker_comp, b.sq hi f.on_self,
      (m _).ker_comp] <;> simp [hi.src,hi.tgt,b.ob]
  rw [← Arr.map_comap, co, (m _).len_map, s _ f.ker_le_full]
  rw [Map.src_arr,hi.src,b.ob]
  exact (b.L A).cut_le_fullT f.ker_le_full

lemma proj {X : C.Ob} {U} (hu : U ≤ X.full) :
    ((b.R X).arr p).map ((b.L S).cut U) = (b.L B).cut U := by
  obtain ⟨X,rfl⟩ := g.bij.2 X
  obtain ⟨u,rfl⟩ := g.formula hu
  have hv : (c.eval u.eqn).ker ≤ (c.eval u.out).src.full := by
    rw [(g.valid.eval _).src, ← (g.valid.eval u.eqn).src]
    exact Arr.ker_le_full _
  rw [Formula.val,(b.L S).cut_mapT hv,(b.L B).cut_mapT hv, ← Arr.map_comp,
    ← b.sq hp (g.valid.eval _), Arr.map_comp, s.proj_ker hi hp ex g (g.valid.eval _).src]

lemma grade {X : C.Ob} {U} (hu : U ≤ X.full) :
    len (b.rect S X i.im U) = A.rk * len U := by
  rw [Bi.rect,(b.R X).cut_imT, s.balance hi hp ex hu, s.proj hi hp ex g hu, s B hu]

end Scale

/-- Rank test. -/
def Pure (b : Bi D C R) : Prop :=
  ∀ ⦃S : D.Ob⦄ ⦃X : C.Ob⦄ ⦃U V⦄, U ≤ S.full → V ≤ X.full →
    len (b.rect S X U V) = len U * len V

lemma Scale.pure [R.Ranked] [D.Ab] (g : Generated c) {b : Bi D C R} (s : Scale b) :
    Pure b := by
  intro S X U V hu hv
  have l := s.grade (S := S) (A := S.sub U) (B := S.quot U)
    (by simp) (by simp) (S.shortExact U) g hv
  rw [Ob.im_incl hu, Ob.rk_sub hu] at l
  exact l

lemma Pure.pre {E : Sheet} [E.Length] {b : Bi D C R} (p : Pure b)
    (j : Fun E D) [j.LengthPreserving] : Pure (b.pre j) := by
  intro S X U V hu hv
  exact (p (j.cut_le_fullT hu) hv).trans (by rw [j.len_cut (by simp) hu])

lemma Pure.of_post {E : Sheet} [E.Length] {b : Bi D C R} (F : Fun R E)
    [F.LengthPreserving] (p : Pure (b.post F)) : Pure b := by
  intro S X U V hu hv
  rw [← F.len_cut (by simp) (b.inner hv), Bi.rect, F.cut_infT
    (by rw [← b.ob]; exact (b.R X).cut_le_fullT hu) ((b.L S).cut_le_fullT hv)]
  exact p hu hv

variable [Monoid Q.Lane] {M : Braid Q}

lemma Pure.transfer (g : Generated c) {b b' : Bi C C R} {e : Rep Q R}
    (s : Models M c c e b) (t : Models M c c e b') (p : Pure b') :
    Pure b :=
  fun _ _ _ _ hu hv => ((rect_le g s t hu hv).antisymm (rect_le g t s hu hv)).trans (p hu hv)

/-- Everything needed from rank and PP machinery for imposing a tensor product on
the raw sheet. -/
structure Data (M : Braid Q) (c : Rep Q C) (b : Bi C C C) : Prop
    extends Setup M c b where
  gen : Generated c
  pure : Pure b
  unit : (c.ob 1).rk = 1

lemma Raw.data [C.Ranked] [R.Ranked] [AbelTheory] {e : Rep Q R}
    (h : Raw e c) (co : M.Coherent e) (unit : (e.ob 1).rk = 1)
    (grid : ∀ {B : Sheet} [B.Ab] [B.Length] [B.Ranked] {d : Rep Q B},
      Free e d → M.Grid e d) :
    ∃ b, Data M c b := by
  obtain ⟨F,_,rfl⟩ := h.reference
  obtain ⟨B,_,_,_,j,_,_,lp,f⟩ := h.abel
  let J : Fun C B := ⟨j⟩
  have : J.LengthPreserving := lp
  obtain ⟨⟨b,s⟩,d,t,l⟩ := from_grid F h J co (grid f)
  have m₁ : Models M c c (c.map F.toMap) (b.post F) :=
    ⟨fun x y => congrArg F.ob (s.mul x y), fun _ _ _ _ => congrArg F.arr (s.left ..),
      fun _ _ => congrArg F.arr (s.right ..)⟩
  have m₂ : Models M c c (c.map F.toMap) (d.pre J) :=
    ⟨t.mul,t.left,t.right⟩
  rw [Rep.map_ob,F.rk_ob (by simp)] at unit
  exact ⟨b,s,h.toGenerated,Pure.of_post F (Pure.transfer h.toGenerated m₁ m₂
    ((l.pure h.toGenerated).pre J)),unit⟩

end OAI.NumberTheory.BSD.RADCOM.C06.PP
