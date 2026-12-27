module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Album
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sem

/-!
# Slot arrows carrying one word operation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log

namespace Tape
variable {α I : Type} {R : Realization} [R.World] {u : Budget α}
variable {B : α → AxBlock ℝ I}
variable [Finite I] [LinearOrder I] {s : Sonde R u B}
variable {ps qs : List (Cut (STw s.p I))}
variable {a b : STw s.p I} {x y : Wrd I}
variable {X Y : R.sat.RAb}

structure Performs
    (r : Tape s ((s.sense.slot x ps).obj a) X)
    (q : Tape s ((s.sense.slot y qs).obj b) Y)
    (f : WOp x y) (g : X ⟶ Y) : Prop where
  restr : s.sense.Restr ps qs
  admits : f.Admits s.sense qs
  fee : a + STw.ofTT s.p f.cost ≤ b
  «says» : r.Says q
    ((s.sense.res x restr).app a ≫ (f.eval s.sense qs).app _ _ fee) g

variable {r : Tape s ((s.sense.slot x ps).obj a) X}
variable {q : Tape s ((s.sense.slot y ps).obj b) Y}
variable {f : WOp x y} {g : X ⟶ Y}

lemma Performs.says_eval (h : r.Performs q f g) :
    r.Says q ((f.eval s.sense ps).app _ _ h.fee) g := by
  simpa only [Sense.res_self, NatTrans.id_app, Category.id_comp] using h.says

lemma performs_of_eval (m : f.Admits s.sense ps) (e : a + STw.ofTT s.p f.cost ≤ b)
    (h : r.Says q ((f.eval s.sense ps).app _ _ e) g) :
    r.Performs q f g where
  restr := s.sense.restr_self _
  admits := m
  fee := e
  «says» := by simpa only [Sense.res_self,NatTrans.id_app,Category.id_comp]

end Tape

namespace Album
variable {C : Context} {W : WX C} {i : W.α} {p : Nat.Primes}
variable {a b : Beat W.I p}
variable {X Y : Raw C.R.A} (r : Album W i p a X) (q : Album W i p b Y)

abbrev toRough (f : WOp a.word b.word) :
    WOp (r.box.w i) (q.box.w i) :=
  cast (congrArg₂ WOp
    (congrArg Beat.word r.address.symm)
    (congrArg Beat.word q.address.symm)) f

lemma performs_of_rough (n) (f : WOp a.word b.word) {g}
    (h : (r.rough n).Performs (q.rough n) (r.toRough q f) g) :
    (r.tape n).Performs (q.tape n) f g := by
  obtain ⟨_,_,_,rfl⟩ := r
  obtain ⟨_,_,_,rfl⟩ := q
  exact h


end Album

namespace Tape
variable {α I : Type} {R : Realization} [R.World] {u : Budget α}
variable {B : α → AxBlock ℝ I}
variable [Finite I] [LinearOrder I] {s : Sonde R u B}
variable {ps qs : List (Cut (STw s.p I))}
variable {a b : STw s.p I} {x y : Wrd I}

lemma basic_performs {X Y : Raw R.A}
    (r : Viewer s.forget ((Γ (s.sense.slot x ps)).obj a) (s.raw.obj X))
    (q : Viewer s.forget ((Γ (s.sense.slot y qs)).obj b) (s.raw.obj Y))
    (f : WOp x y) (g : X ⟶ Y)
    (k : s.sense.Restr ps qs)
    (m : f.Admits s.sense qs)
    (u : a + STw.ofTT s.p f.cost ≤ b)
    (peer : r.peer q
        ((Γmap (s.sense.res _ k)).app a ≫ (f.eval s.sense qs).Γ.app _ _ u)
      = s.raw.map g) :
    (basic (X := (s.sense.slot x ps).obj a) r).Performs
      (basic (X := (s.sense.slot y qs).obj b) q) f ((listensAt s).map g) := by
  refine ⟨k,m,u,basic_says ?_⟩
  erw [Functor.map_comp]
  exact peer

end Tape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin
