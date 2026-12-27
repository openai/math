module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonar

/-!
# Slot presentations at all precisions

A realized window cell, with integral viewer, presents the
evaluation of its arithmetic raw object at a word-slot
address over a fixed coefficient prime.

Compatibility of arrows in reduction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Opposite P2 SharedCat Log

variable {C : Context} {W : WX C} {i : W.α}
variable {p : Nat.Primes} {m n : ℕ}

abbrev probe (W : WX C) (i : W.α) (p : Nat.Primes) (n : ℕ) : W.Probe :=
  ⟨i,p,n⟩

abbrev mic (W : WX C) (i : W.α) (p : Nat.Primes) (n : ℕ) :=
  (probe W i p n).sense

abbrev channel (C : Context) (p : Nat.Primes) (n : ℕ) :=
  C.R.eval.obj ((powerTower p).obj (op n))

structure Beat (I : Type) (p : Nat.Primes) where
  word : Wrd I
  cuts : List (Cut (STw p I))
  twist : STw p I

abbrev Beat.on (a : Beat W.I p) (i : W.α) (n : ℕ) : Diagram (probe W i p n) :=
  ((mic W i p n).slot a.word a.cuts).obj a.twist

@[instance_reducible] def beat (x : W.Box) (i : W.α) (p : Nat.Primes) : Beat W.I p :=
  let s := probe W i p 0
  ⟨x.w i, s.cuts W.dial x.ps, s.tw W.dial x.d⟩

structure Album (W : WX C) (i : W.α) (p : Nat.Primes) (a : Beat W.I p) (X : Raw C.R.A) where
  box : W.Box
  solid : box.Solid
  view : Viewer (VP.eval i) box.sec X
  address : beat box i p = a

namespace Album

variable {X Y : Raw C.R.A} {a b : Beat W.I p}
variable (r : Album W i p a X)

abbrev straight (p : Nat.Primes) {x : W.Box} (h : x.Solid) (v : Viewer (VP.eval i) x.sec X) :
    Album W i p (beat x i p) X := ⟨x,h,v,rfl⟩

abbrev rerun : Album W i p (beat r.box i p) X :=
  straight p r.solid r.view

abbrev listen (n : ℕ) := WX.Box.sonar (probe W i p n) r.solid r.view

abbrev rough (n : ℕ) :
    Tape (probe W i p n) ((beat r.box i p).on i n) ((channel C p n).obj X) :=
  Tape.basic (r.listen n)

def tape (n : ℕ) : Tape (probe W i p n) (a.on i n) ((channel C p n).obj X) :=
  (r.rough n).slide (congrArg (fun z => Beat.on z i n) r.address)

lemma rerun_tape (n) : r.rerun.tape n = r.rough n := rfl

lemma snap (n) :
    (r.rough n).Says (r.tape n)
      (eqToHom (congrArg (fun z => Beat.on z i n) r.address)) (𝟙 _) :=
  Tape.says_slide ..

variable (q : Album W i p b Y)

lemma says_of_rough
    {f : a.on i n ⟶ b.on i n} {g}
    (h : (r.rough n).Says (q.rough n)
      (eqToHom (congrArg (fun z => Beat.on z i n) r.address) ≫ f ≫
        eqToHom (congrArg (fun z => Beat.on z i n) q.address).symm) g) :
    (r.tape n).Says (q.tape n) f g := by
  obtain ⟨_,_,_,rfl⟩ := r
  obtain ⟨_,_,_,rfl⟩ := q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact h

lemma says_peer
    {f : (beat r.box i p).on i n ⟶ (beat q.box i p).on i n} {g : X ⟶ Y}
    (h : (r.listen n).peer (q.listen n) ((audio _).map f) = (probe W i p n).raw.map g) :
    (r.rough n).Says (q.rough n) f ((channel C p n).map g) :=
  Tape.basic_says h

lemma says_tracks
    {f : (beat r.box i p).on i n ⟶ (beat q.box i p).on i n} {g : X ⟶ Y}
    {k : r.box.sec ⟶ q.box.sec} (peer : r.view.peer q.view k = g)
    (h : WX.Box.Tracks (probe W i p n) r.solid q.solid k ((audio _).map f)) :
    (r.rough n).Says (q.rough n) f ((channel C p n).map g) := by
  subst g
  exact r.says_peer q (WX.Box.peer_sonar_tracks _ _ _ _ _ h)

/-! ### Reduction -/

include r in
lemma red_descends (h : m ≤ n) :
    ((mic W i p n).red h a.word).Descends a.cuts a.cuts := by
  rw [← r.address]
  exact r.solid.red_descends (probe W i p n) h

abbrev txn (h : m ≤ n) :=
  ((mic W i p n).red h a.word).qslot (r.red_descends h)

private abbrev frame (p : Nat.Primes) (n : ℕ) (X : Raw C.R.A) :=
  C.R.evalFrame ((powerTower p).obj (op n)) X

abbrev reduce (C : Context) (p : Nat.Primes) (u : op n ⟶ op m) :
    channel C p n ⟶ channel C p m :=
  C.R.eval.map ((powerTower p).map u)

private lemma reduce_square {D : Type*} [Category* D] {A B X Y Z L : D}
    {a : A ⟶ B} {i : A ⟶ X} {j : B ⟶ Y} {c : X ⟶ Y} {d : Z ⟶ L}
    {π : Z ⟶ A} {τ : L ⟶ B} {f : X ⟶ Z} {g : Y ⟶ L}
    (h : i ≫ c = a ≫ j) (k : d ≫ τ = π ≫ a)
    (e : (i ≫ f ≫ π) ≫ a = a ≫ j ≫ g ≫ τ) :
    i ≫ (f ≫ d) ≫ τ = i ≫ (c ≫ g) ≫ τ := by
  rw [Category.assoc,Category.assoc,k,← Category.assoc _ c,h,
      ← Category.assoc _ π, ← Category.assoc, e, Category.assoc]

private lemma incl_run_proj
    (f : (beat r.box i p).on i n ⟶ (beat q.box i p).on i n) (j k) :
    (frame p n X).incl j ≫ (r.rough n).run (q.rough n) f ≫ (frame p n Y).proj k =
      (((r.listen n).peer (q.listen n) ((audio _).map f)).matrix k j).coeHom :=
  (Raw.evaluateFrame _).incl_map_proj _ ((r.listen n).peer (q.listen n) _) j k

/-- Reduction compatibility for arbitrary sensor arrows respecting
the slot reduction. -/
lemma run_reduce (u : op n ⟶ op m)
    {f : a.on i n ⟶ b.on i n} {g : a.on i m ⟶ b.on i m}
    (square :
      let h := leOfHom u.unop
      (Obj.change ((mic W i p n).redOver h)).map ((audio _).map f) ≫
          ((q.txn h).app b.twist).hom =
        ((r.txn h).app a.twist).hom ≫ (audio (probe W i p m)).map g) :
    (r.tape n).run (q.tape n) f ≫ (reduce C p u).app Y =
      (reduce C p u).app X ≫ (r.tape m).run (q.tape m) g := by
  obtain ⟨s,h,v,rfl⟩ := r
  obtain ⟨t,j,w,rfl⟩ := q
  let r := straight p h v
  let q := straight p j w
  let d := pow_dvd_pow p.val (leOfHom u.unop)
  have mat :
      ((r.listen m).peer (q.listen m) ((audio _).map g)).matrix =
      ((r.listen n).peer (q.listen n) ((audio _).map f)).matrix.map (C.R.red d) :=
    WX.Box.peer_sonar_red (probe W i p n) h j v w (leOfHom u.unop) square
  change (r.rough n).run (q.rough n) f ≫ _ = _ ≫ (r.rough m).run (q.rough m) g
  refine (frame p m Y).proj_ext (fun k => (frame p n X).incl_ext fun l => ?_)
  have ei : (frame p n X).incl l ≫ (reduce C p u).app X =
      C.R.trans d ≫ (frame p m X).incl l := C.R.eval_incl_map _ _
  have ep : (reduce C p u).app Y ≫ (frame p m Y).proj k =
      (frame p n Y).proj k ≫ C.R.trans d := C.R.eval_map_proj _ _
  refine reduce_square ei ep ?_
  rw [incl_run_proj,incl_run_proj,mat]
  exact (C.R.trans_red d _).symm

end Album
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin
