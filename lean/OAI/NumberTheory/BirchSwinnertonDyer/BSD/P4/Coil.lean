module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Winding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Layers

/-!
# Slot windings and the sheared volume comparison

We fold terms and their sum legs as well as lanes. The slot shear
comparison then works directly on these folds here, passing back to
the paired picture to use the dyadic results of Motion.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Fold
open P3 Paired Vol Dyad Depth Rec

/-! ## Folding frames -/

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]
  {s : Speed} {X Y Z : ℤ → PropCat (Ban 𝕜 P)}

lemma Folds.post {k : Offset} {a : ∀ n, X n ⟶ Y (k.l n)} {a'} {b : ∀ n, Y n ⟶ Z n} {b'}
    (ha : Folds X Y s s k a a') (hb : Folds Y Z s s .id b b') :
    Folds X Z s s k (fun n => a n ≫ b _) (fun i => a' i ≫ b' _) :=
  ha.comp hb

private lemma to_lift {C : Type*} [Category* C] [Preadditive C] {x y z w : C}
    (f : SumFrame x y z) (a : w ⟶ x) (b : w ⟶ y) :
    a ≫ f.inl + b ≫ f.inr = f.bin.lift a b := rfl

structure Fan (s : Speed) (f : ∀ n, SumFrame (X n) (Y n) (Z n))
    (g : ∀ i, SumFrame (stacked X i) (stacked Y i) (stacked Z i)) : Prop where
  inl : Folds X Z s s .id (fun n => (f n).inl) (fun i => (g i).inl)
  inr : Folds Y Z s s .id (fun n => (f n).inr) (fun i => (g i).inr)
  fst : Folds Z X s s .id (fun n => (f n).fst) (fun i => (g i).fst)
  snd : Folds Z Y s s .id (fun n => (f n).snd) (fun i => (g i).snd)


namespace Fan

variable {f : ∀ n, SumFrame (X n) (Y n) (Z n)}
  {g : ∀ i, SumFrame (stacked X i) (stacked Y i) (stacked Z i)}

lemma mk_of (l : Foldable X Z s s .id (fun n => (f n).inl))
    (r : Foldable Y Z s s .id (fun n => (f n).inr))
    (a : Foldable Z X s s .id (fun n => (f n).fst))
    (b : Foldable Z Y s s .id (fun n => (f n).snd)) :
    ∃ g, Fan s f g :=
  ⟨fun i => {
    inl_fst := (l.comp a).transfer (.id ..) (fun n => (f n).inl_fst) i
    inl_snd := (l.comp b).transfer_zero (fun n => (f n).inl_snd) i
    inr_fst := (r.comp a).transfer_zero (fun n => (f n).inr_fst) i
    inr_snd := (r.comp b).transfer (.id ..) (fun n => (f n).inr_snd) i
    total := ((a.comp l).add (b.comp r)).transfer (.id ..) (fun n => (f n).total) i
    fst := _
    snd := _
    inl := _
    inr := _
  }, l,r,a,b⟩

variable (h : Fan s f g)
include h

lemma swap : Fan s (fun n => (f n).swap) (fun i => (g i).swap) :=
  ⟨h.inr,h.inl,h.snd,h.fst⟩

lemma shear {a : ∀ n, Y n ⟶ X n} {b}
    (p : Folds Y X s s .id a b) :
    Fan s (fun n => (f n).shear (a n)) (fun i => (g i).shear (b i)) where
  inl := h.inl
  inr := h.inr.add (p.comp h.inl)
  fst := h.fst.sub (h.snd.comp p)
  snd := h.snd

variable {A B C : ℤ → PropCat (Ban 𝕜 P)} {k : Offset}

lemma lift {a : ∀ n, A n ⟶ X (k.l n)} {a'} {b : ∀ n, A n ⟶ Y (k.l n)} {b'}
    (ha : Folds A X s s k a a') (hb : Folds A Y s s k b b') :
    Folds A Z s s k
      (fun n => (f (k.l n)).bin.lift (a n) (b n))
      (fun i => (g (k.p i)).bin.lift (a' i) (b' i)) :=
  ((ha.post h.inl).add (hb.post h.inr)).congr
    (fun _ => to_lift ..) (fun _ => to_lift ..)

lemma desc {a : ∀ n, X n ⟶ A (k.l n)} {a'} {b : ∀ n, Y n ⟶ A (k.l n)} {b'}
    (ha : Folds X A s s k a a') (hb : Folds Y A s s k b b') :
    Folds Z A s s k
      (fun n => (f n).bin.desc (a n) (b n))
      (fun i => (g i).bin.desc (a' i) (b' i)) :=
  (h.fst.comp ha).add (h.snd.comp hb)

lemma map {t : ∀ n, SumFrame (A n) (B n) (C n)} {u}
    {a : ∀ n, X n ⟶ A (k.l n)} {a'} {b : ∀ n, Y n ⟶ B (k.l n)} {b'}
    (p : Fan s t u)
    (ha : Folds X A s s k a a') (hb : Folds Y B s s k b b') :
    Folds Z C s s k
      (fun n => (f n).bin.map (t _).bin (a n) (b n))
      (fun i => (g i).bin.map (u _).bin (a' i) (b' i)) :=
  p.lift (h.desc ha (.zero ..)) (h.desc (.zero ..) hb)

lemma assoc {l : ∀ n, SumFrame (A n) (B n) (X n)} {l'}
    {r : ∀ n, SumFrame (B n) (Y n) (C n)} {r'}
    (p : Fan s l l') (q : Fan s r r') :
    Fan s (fun n => (f n).assoc (l n) (r n)) (fun i => (g i).assoc (l' i) (r' i)) where
  inl := p.inl.comp h.inl
  inr := q.desc (p.inr.comp h.inl) h.inr
  fst := h.fst.comp p.fst
  snd := q.lift (h.fst.comp p.snd) h.snd

end Fan


/-! ## Two legs displaced by one -/

section

variable {C : Type*} [Category C] [Preadditive C]
  {I : Type*} [AddCommGroup I] [One I] {A B : I → C}

def prev (f : ∀ i, A i ⟶ B (i+1)) (i) : A (i-1) ⟶ B i :=
  f _ ≫ eqToHom (by simp)

def nxt (f : ∀ i, A i ⟶ B (i-1)) (i) : A (i+1) ⟶ B i :=
  f _ ≫ eqToHom (by simp)

variable (f : ∀ i, A i ⟶ B (i+1))

omit [Preadditive C] in
lemma next_prev (i) : eqToHom (by simp) ≫ prev f (i+1) = f i := by
  simp [prev]

lemma prev_echo (t : Sums A) (i) : prev (B := fun i => (t i).pt) (echo t) i = (t i).inl := by
  simp [prev, echo, shift_cast_assoc (fun j => (t j).inl) (sub_add_cancel ..).symm]

omit [AddCommGroup I] [One I] in
lemma next_ind {K : Type*} [AddCommGroup K] [One K] {m : K → Prop}
    (w : ∀ i, m (i+1)) (j) : m j := sub_add_cancel j 1 ▸ w (j-1)

omit [Preadditive C] in
lemma prev_fst {g : ∀ i, B i ⟶ A (i-1)}
    (h : ∀ i, f i ≫ nxt g i = 𝟙 _) (i) :
    prev f i ≫ g i = 𝟙 _ := by
  induction i using next_ind with
  | w i =>
    have e := h i
    rw [← next_prev f, nxt, Category.assoc, ← Category.assoc (prev ..)] at e
    have e' := eqToHom (congrArg A (add_sub_cancel_right i 1)) ≫= e
      =≫ eqToHom (congrArg A (add_sub_cancel_right i 1).symm)
    simpa using e'

lemma prev_snd (g : ∀ i, B i ⟶ A i)
    (h : ∀ i, f i ≫ g (i+1) = 0) (i) : prev f i ≫ g i = 0 := by
  induction i using next_ind with
  | w i =>
    have e := h i
    rw [← next_prev f, Category.assoc] at e
    simpa using eqToHom (congrArg A (add_sub_cancel_right i 1)) ≫= e

end


lemma Folds.prev {f : ∀ n, X n ⟶ Y (n-1)} {g : ∀ n, Y n ⟶ Z (n+1)} {f' g'}
    (hf : Folds X Y s s .pred f f') (hg : Folds Y Z s s .suc g g') :
    Folds X Z s s .id (fun n => f n ≫ prev g n) (fun i => f' i ≫ prev g' i) := by
  simpa only [Category.assoc] using!
    (hf.comp hg).cast (l := .id) (Offset.ext (by decide))

lemma Folds.nxt {f : ∀ n, X n ⟶ Y (n+1)} {g : ∀ n, Y n ⟶ Z (n-1)} {f' g'}
    (hf : Folds X Y s s .suc f f') (hg : Folds Y Z s s .pred g g') :
    Folds X Z s s .id (fun n => f n ≫ nxt g n) (fun i => f' i ≫ nxt g' i) := by
  simpa only [Category.assoc] using!
    (hf.comp hg).cast (l := .id) (Offset.ext (by decide))

variable {A B : Slots (PropCat (Ban 𝕜 P))}

structure Coil (s : Speed) (A : Slots (PropCat (Ban 𝕜 P))) where
  frame : ∀ i, SumFrame (stacked A.lane (i-1)) (stacked A.lane i) (stacked A.term i)
  fst : Folds A.term A.lane s s .pred (fun n => (A.sum n).fst) (fun i => (frame i).fst)
  snd : Folds A.term A.lane s s .id (fun n => (A.sum n).snd) (fun i => (frame i).snd)
  inr : Folds A.lane A.term s s .id (fun n => (A.sum n).inr) (fun i => (frame i).inr)
  echoF : Folds A.lane A.term s s .suc (echo A.sum)
    (echo (R := stacked A.lane) fun i => (frame i).bin)

namespace Coil

lemma mk_of {L R F S}
    (l : Folds A.lane A.term s s .suc (echo A.sum) L)
    (r : Folds A.lane A.term s s .id (fun n => (A.sum n).inr) R)
    (a : Folds A.term A.lane s s .pred (fun n => (A.sum n).fst) F)
    (b : Folds A.term A.lane s s .id (fun n => (A.sum n).snd) S) :
    Nonempty (Coil s A) :=
  ⟨(fun i => {
    fst := F i
    snd := S i
    inl := prev L i
    inr := R i
    inl_fst := prev_fst L ((l.nxt a).transfer (.id ..) (echo_πecho _)) i
    inl_snd := prev_snd L S ((l.comp b).transfer_zero (echo_snd _)) i
    inr_fst := (r.comp a).transfer_zero (fun n => (A.sum n).inr_fst) i
    inr_snd := (r.comp b).transfer (.id ..) (fun n => (A.sum n).inr_snd) i
    total := ((a.prev l).add (b.comp r)).transfer (.id ..)
      (fun n => by rw [prev_echo]; exact (A.sum n).total) i
  }), a,b,r,l.congr (fun _ => rfl) (fun i => (next_prev L i).symm)⟩


variable (a : Coil s A) (b : Coil s B)

abbrev sum : Sums (stacked A.lane) := fun i => (a.frame i).bin

private lemma bin_map {C : Type*} [Category C] [Preadditive C]
    {I : Type*} [AddCommGroup I] [One I] {M N : I → C}
    (s : Sums M) (t : Sums N) (f : ∀ i, M i ⟶ N i) (i) :
    ((s i).fst ≫ f _) ≫ prev (B := fun i => (t i).pt) (echo t) i +
      (s i).snd ≫ f _ ≫ (t i).inr =
    (s i).map (t i) (f _) (f _) := by
  rw [prev_echo]
  apply (s i).hom_ext' <;> simp

lemma dia {f : ∀ n, A.lane n ⟶ B.lane n} {f'}
    (h : Folds A.lane B.lane s s .id f f') :
    Folds A.term B.term s s .id (A.dia B f)
      (fun i => (a.sum i).map (b.sum i) (f' _) (f' _)) :=
  (((a.fst.post h).prev b.echoF).add (a.snd.comp (h.comp b.inr))).congr
    (bin_map _ _ f) (bin_map a.sum b.sum f')

variable {d : ∀ n, A.term n ⟶ A.term (n+1)} {d'}

lemma wraps (h : Folds A.term A.term s s .suc d d') :
    Wraps s (.ofD A.sum d) (.ofD a.sum d') := by
  rintro (_|_|_|_)
  · exact a.echoF.comp (h.nxt a.fst)
  · exact a.echoF.comp (h.post a.snd)
  · exact a.inr.comp (h.post a.snd)
  · exact a.inr.comp (h.nxt a.fst)


include a in
lemma foldable0 : Foldable A.term A.term s s .suc A.d0 :=
  ((a.snd.comp a.echoF).congr (fun n => (A.d0_eq n).symm) (fun _ => rfl)).foldable

end Coil

/-! ## Slot criterion for winding -/

variable (s A) in
structure Warm (d : ∀ n, A.term n ⟶ A.term (n+1)) : Prop where
  coil : Nonempty (Coil s A)
  sparse : Sparse A.lane
  dev : Fleeting A.term A.term s .suc (fun n => d n - A.d0 n)

namespace Warm

variable {d : ∀ n, A.term n ⟶ A.term (n+1)} (h : Warm s A d)
include h

lemma foldable : Foldable A.term A.term s s .suc d :=
  ((h.dev.foldable.add h.coil.some.foldable0).congr
    (fun _ => sub_add_cancel ..) (fun _ => rfl)).foldable

lemma fleeting (t) :
    Fleeting A.lane A.lane s (.tag t) (((Blocks.ofD A.sum d) - .basic _).get t) := by
  obtain ⟨c⟩ := h.coil
  have e : Blocks.ofD A.sum d - .basic _ =
      Blocks.ofD A.sum (fun n => d n - A.d0 n) := by
    apply Blocks.ext_d A.sum
    intro n
    rw [Blocks.sub_d, Blocks.d_ofD, Blocks.d_ofD]
    rfl
  obtain ⟨_,p,m⟩ := h.dev
  rw [e]
  refine ⟨_, c.wraps p t, fun i => ?_⟩
  cases t <;> exact ((m _).comp_right _).comp_left _

variable (sq : ∀ n, d n ≫ d (n+1) = 0)

lemma winding : Nonempty (Winding (A.pair d sq) s) :=
  Winding.of_fleeting h.sparse h.fleeting

lemma folds (a : Coil s A) (w : Winding (A.pair d sq) s) :
    Folds A.term A.term s s .suc d (w.blocks.d a.sum) := by
  have e : w.blocks = _ := w.wraps.unique (a.wraps h.foldable)
  rw [e, funext (Blocks.d_ofD _ _)]
  exact h.foldable

end Warm

section

variable {D : Type*} [Category* D] [Preadditive D]
  {I : Type*} [AddCommGroup I] [One I] {A B C : I → D}
  (f : ∀ i, SumFrame (A i) (B i) (C i))
  (a : Sums A) (b : Sums B) (c : Sums C)

private lemma chair_inl (i) : (Graph.chair f a b c i).inl =
    (a i).map (c i) (f _).inl (f _).inl := rfl

private lemma chair_inr (i) : (Graph.chair f a b c i).inr =
    (b i).map (c i) (f _).inr (f _).inr := rfl

private lemma chair_fst (i) : (Graph.chair f a b c i).fst =
    (c i).map (a i) (f _).fst (f _).fst := rfl

private lemma chair_snd (i) : (Graph.chair f a b c i).snd =
    (c i).map (b i) (f _).snd (f _).snd := rfl

end

lemma Fan.terms {C : Slots (PropCat (Ban 𝕜 P))} {L : Layers A B C} {g}
    (h : Fan s L.lane g) (a : Coil s A) (b : Coil s B) (c : Coil s C) :
    Fan s L.seat (Graph.chair g a.sum b.sum c.sum) where
  inl := (a.dia c h.inl).congr
    (fun n => (L.seat_inl n).symm) (fun _ => (chair_inl ..).symm)
  inr := (b.dia c h.inr).congr
    (fun n => (L.seat_inr n).symm) (fun _ => (chair_inr ..).symm)
  fst := (c.dia a h.fst).congr
    (fun n => (L.seat_fst n).symm) (fun _ => (chair_fst ..).symm)
  snd := (c.dia b h.snd).congr
    (fun n => (L.seat_snd n).symm) (fun _ => (chair_snd ..).symm)

end BSD.P4.Fold

/-! ## Shear presentation -/

namespace BSD.P4.Graph
open P3 Paired Rec

variable {C : Type*} [Category* C] [Preadditive C]
  {D R X : Slots C}

abbrev Rising (X : Slots C) := ∀ n, X.term n ⟶ X.term (n+1)

/-- Shear presentation at the level of terms, before or after augmenting. -/
structure Skew (L : Layers D R X) (x : Rising X) where
  m : ∀ n, D.term n ⟶ R.term n
  d : Rising D
  r : Rising R
  kernel n : d n ≫ (steer (L.seat _) (m _)).inl = (steer (L.seat n) (m n)).inl ≫ x n
  proj n : x n ≫ (steer (L.seat _) (m _)).snd = (steer (L.seat n) (m n)).snd ≫ r n

namespace Skew

variable {L : Layers D R X} {x : Rising X}
  (k : Skew L x)

abbrev seat (n) := steer (L.seat n) (k.m n)

lemma left (n) : (k.seat n).inl ≫ x n = k.d n ≫ (k.seat _).inl :=
  (k.kernel n).symm

lemma right (n) : x n ≫ (k.seat _).snd = (k.seat n).snd ≫ k.r n :=
  k.proj n

variable (hx : ∀ n, x n ≫ x (n+1) = 0)
include hx

lemma d_sq (n) : k.d n ≫ k.d (n+1) = 0 := by
  have q := (k.seat n).inl ≫= hx n =≫ (k.seat _).fst
  simpa [left, reassoc_of% k.left] using q

lemma r_sq (n) : k.r n ≫ k.r (n+1) = 0 := by
  have q := (k.seat n).inr ≫= hx n =≫ (k.seat _).snd
  simpa [right, reassoc_of% k.right] using q

abbrev port := D.pair k.d (k.d_sq hx)

abbrev resi := R.pair k.r (k.r_sq hx)

omit hx

lemma left_dev (n) :
    (k.seat n).inl ≫ (x n - X.d0 n) ≫ (k.seat _).fst = k.d n - D.d0 n := by
  have e : X.d0 n ≫ (k.seat _).fst = (k.seat n).fst ≫ D.d0 n := (L.d0_fst n).symm
  simp [e,reassoc_of% k.left]

lemma right_dev (n) :
    (k.seat n).inr ≫ (x n - X.d0 n) ≫ (k.seat _).snd = k.r n - R.d0 n := by
  have e : (k.seat n).inr ≫ X.d0 n = R.d0 n ≫ (k.seat _).inr := L.d0_inr n
  simp [k.right,reassoc_of% e]


lemma r_exp (n) :
    (k.seat n).inr ≫ x n ≫ (k.seat _).snd = k.r n := by
  simp [k.right]

variable {x' : Rising X}
  (agree : ∀ n, n ≠ 0 → x' n = x n)
  (low : Limits.IsZero (D.term 0))

@[instance_reducible]
def change (agree : ∀ n, n ≠ 0 → x' n = x n)
    (low : Limits.IsZero (D.term 0)) : Skew L x' where
  m := k.m
  d := k.d
  r n := (k.seat n).inr ≫ x' n ≫ (k.seat _).snd
  kernel n := by
    by_cases e : n = 0
    · subst n; exact low.eq_of_src _ _
    · rw [agree _ e]; exact k.kernel n
  proj n := by
    change x' n ≫ (k.seat _).snd = (k.seat n).snd ≫ _
    by_cases e : n = 0
    · subst n
      apply (k.seat 0).hom_ext'
      · exact low.eq_of_src _ _
      · simp
    · rw [agree _ e, r_exp]
      exact k.right n

lemma change_r {n} (h : n ≠ 0) :
    (k.change agree low).r n = k.r n := by
  dsimp only [change]
  rw [agree _ h, r_exp]

variable {E : Type*} [Category* E] [Preadditive E]
  (F : C ⥤ E) [F.Additive]

lemma image_steer {A B T : C} (f : SumFrame A B T) (m : A ⟶ B) :
    (steer f m).image F = steer (f.image F) (F.map m) := by
  refine Rec.Layers.frame_ext rfl ?_ ?_ rfl
  · change F.map (f.snd - f.fst ≫ m) = _
    rw [Functor.map_sub, Functor.map_comp]
    rfl
  · change F.map (f.inl + m ≫ f.inr) = _
    rw [Functor.map_add, Functor.map_comp]
    rfl

lemma send (n) :
    (k.seat n).image F = steer ((L.image F).seat n) (F.map (k.m n)) := by
  rw [seat,image_steer,L.image_seat]

@[instance_reducible]
def image : Skew (L.image F) (fun n => F.map (x n)) where
  m n := F.map (k.m n)
  d n := F.map (k.d n)
  r n := F.map (k.r n)
  kernel n := by
    rw [← send, ← send]
    have h := congrArg F.map (k.left n).symm
    rw [F.map_comp,F.map_comp] at h
    exact h
  proj n := by
    rw [← send, ← send]
    have h := congrArg F.map (k.right n)
    rw [F.map_comp,F.map_comp] at h
    exact h

end Skew
end BSD.P4.Graph


namespace BSD.P4.Graph.Skew
open P3 Paired Rec Vol Fold Depth Dyad

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]
  {D R X : Slots (PropCat (Ban 𝕜 P))}
  {L : Layers D R X} {x : Rising X}

/-- Hypotheses for folding the sheared volume comparison. -/
structure Weathervane (k : Skew L x) (s : Speed) : Prop where
  total : Warm s X x
  shear : Fleeting D.term R.term s .id k.m
  fan : ∃ g, Fan s L.lane g
  left : Nonempty (Coil s D)
  right : Nonempty (Coil s R)
  port : Sparse D.lane
  resi : Sparse R.lane

namespace Weathervane

variable {k : Skew L x} {s : Speed} (h : Weathervane k s)
include h

lemma shorn : ∃ g, Fan s k.seat g := by
  obtain ⟨_,p⟩ := h.fan
  exact ⟨_,((p.terms h.left.some h.right.some h.total.coil.some).swap.shear h.shear.foldable).swap⟩

lemma port_warm : Warm s D k.d :=
  let ⟨_,p⟩ := h.shorn
  ⟨h.left,h.port,((h.total.dev.comp p.fst.foldable).pre p.inl.foldable).congr k.left_dev⟩

lemma resi_warm : Warm s R k.r :=
  let ⟨_,p⟩ := h.shorn
  ⟨h.right,h.resi,((h.total.dev.comp p.snd.foldable).pre p.inr.foldable).congr k.right_dev⟩

theorem shear_volume {c e : ℝ} (hx : ∀ n, x n ≫ x (n+1) = 0)
    (w : Winding (X.pair x hx) s)
    (d : Winding (k.port hx) s) (r : Winding (k.resi hx) s)
    (hv : Volume r.pair e) :
    Volume w.pair c ↔ Volume d.pair (c - e) := by
  obtain ⟨g,p⟩ := h.fan
  obtain ⟨a⟩ := h.left
  obtain ⟨b⟩ := h.right
  obtain ⟨t⟩ := h.total.coil
  obtain ⟨m,f,u⟩ := h.shear
  have q : Fan s k.seat (fun i => steer (chair g a.sum b.sum t.sum i) (m i)) :=
    ((p.terms a b t).swap.shear f).swap
  have da := h.port_warm.folds _ a d
  have db := h.resi_warm.folds _ b r
  have dt := h.total.folds _ t w
  exact Graph.shear_volume g a.sum b.sum t.sum m
    ((q.inl.comp dt).transfer (da.post q.inl) k.left)
    ((dt.post q.snd).transfer (q.snd.comp db) k.right)
    w.fastPair u hv

end Weathervane
end BSD.P4.Graph.Skew

end OAI.NumberTheory.BirchSwinnertonDyer
