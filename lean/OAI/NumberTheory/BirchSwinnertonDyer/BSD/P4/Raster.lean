module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Etui.Tail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Col
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Scale

/-!
# Playing a constant column on the product cut
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category

namespace BSD.P4
open Pin P2 SharedCat Common Hodge P3.Raw

lemma sprig_times (p : Nat.Primes) (n : ℕ) {ι : Type*} (x : ι → AInf p) (v : ℕ) :
    sprig p n (v • x) = v • sprig p n x :=
  funext fun j => MeasureTheory.SimpleFunc.ext fun _ => by simp [sprig]

namespace Etui
variable {C : Context} {W : WX C} {i : W.α} {p : Nat.Primes}
variable {j k : Cut (STw p W.I)} {ps qs : List (Cut (STw p W.I))}
variable {y z r : STw p W.I} {e : W.I} {X Y : Log.Raw C.R.A}
variable (A : Primary) (c : ℝ) (x : A.obj.ι → AInf p)
variable (a : Album W i p ⟨1, [], r⟩ X) (b : Album W i p ⟨A.printAt e c, ps, y⟩ Y)

structure Emits (n : ℕ) (f : (channel C p n).obj X ⟶ (channel C p n).obj Y) : Prop where
  blue : (mic W i p n).Moored ps e
  step : (mic W i p n).Step [] r ps y
  play : (a.tape n).Says (b.tape n)
    (step.hom 1 ≫ ((mic W i p n).feather A c blue (sprig p n x)).app y) f

namespace Emits

private lemma tints {n} (m : (mic W i p n).Moored ps e) :
    (mic W i p n).Tints e
      ((mic W i p n).feather A c m (sprig p n x))
      ((A.printAt e c).putVec none (Vapor.glint ∘ x)) := by
  let v : A.obj.ι → Mist p := fun j => MeasureTheory.SimpleFunc.const _ (x j)
  have t : sprig p n x = Mist.red p n ∘ v :=
    funext fun j => MeasureTheory.SimpleFunc.ext (by simp [v,sprig,Mist.red_apply])
  rw [t]
  erw [← (mic W i p n).puff_mist A m c v]
  exact (mic W i p n).tints_puff ..

variable {A c x a b} {n : ℕ} {f g : (channel C p n).obj X ⟶ (channel C p n).obj Y}
variable {Z : Log.Raw C.R.A} {t : Album W i p ⟨A.printAt e c, qs, z⟩ Z}

lemma unique (u : Emits A c x a b n f) (v : Emits A c x a b n g) :
    f = g := u.play.unique v.play rfl

lemma next {h} (u : Emits A c x a b n f)
    (v : (b.tape n).Recites (t.tape n) h) (k : (mic W i p n).Restr ps qs) :
    Emits A c x a t n (f ≫ h) where
  blue := u.blue.res k
  step := u.step.trans v.step
  play := by
    have eq := u.play.comp v.says
    rw [u.step.write_feather_path A c v.step rfl k u.blue (u.blue.res k)] at eq
    exact eq

open Opposite

lemma reduces {m h}
    (u : Emits A c x a b n f) (v : Emits A c x a b m h)
    (r : (mic W i p n).Tie m 1 ps)
    (k : op n ⟶ op m) :
    f ≫ (Album.reduce C p k).app Y = (Album.reduce C p k).app X ≫ h := by
  apply a.says_reduce b k u.play v.play
  rw [Functor.map_comp,Functor.map_comp]
  exact ((a.tie n m).square_step r _ u.step v.step rfl).comp
    (r.square_tints (b.tie n m) _ u.blue v.blue
      (tints A c x u.blue) (tints A c x v.blue) _)

end Emits

lemma circulate (l : r ≤ y)
    (m : ∀ n, (mic W i p n).Moored ps e)
    (t : ∀ n m, (mic W i p n).Tie m 1 ps) :
    ∃ f : (pile C p).obj X ⟶ (pile C p).obj Y,
      ∀ n : ℕᵒᵖ, Emits A c x a b n.unop (f.app n) := by
  have h (n) : ∃ g, Emits A c x a b n g :=
    ⟨_,m n,((mic W i p n).restr_nil ps).step l,Tape.says_run ..⟩
  choose g s using h
  exact ⟨⟨fun n => g n.unop,fun n m k =>
    ((s n.unop).reduces (s m.unop) (t _ _) k).symm⟩,fun n => s n.unop⟩

variable {A c x a}
variable {E N L : Log.Raw C.R.A} {s : Spool E N L}
variable {d : Album W i p ⟨A.printAt e c, j :: ps, z⟩ L}
variable {b : Album W i p ⟨A.printAt e c, k :: ps, z⟩ N}

open Opposite

/-- Lift two manifestations of the same column to a column of sections. -/
lemma together (u : Show d b s)
    {h : ∀ n, (channel C p n).obj X ⟶ (channel C p n).obj L}
    {g : ∀ n, (channel C p n).obj X ⟶ (channel C p n).obj N}
    (leg : ∀ n, Emits A c x a d n (h n)) (pin : ∀ n, Emits A c x a b n (g n))
    (v : ∀ n m, (mic W i p n).Tie m 1 (j :: ps))
    (w : ∀ n m, (mic W i p n).Tie m 1 (k :: ps)) :
    ∃ f : (pile C p).obj X ⟶ (pile C p).obj E, ∀ n,
      f.app (op n) ≫ (channel C p n).map (s.stamp ≫ s.leg) = h n ∧
      f.app (op n) ≫ (channel C p n).map (s.stamp ≫ s.band) = g n := by
  obtain ⟨t,e⟩ := circulate A c x a u.joint (leg 0).step.le
    (fun n => (leg n).blue.overlay (pin n).blue)
    (fun n m => ⟨QSlot.regular_cons_add.mpr ⟨(v n m).upper,(w n m).upper⟩,
      QSlot.regular_cons_add.mpr ⟨(v n m).lower,(w n m).lower⟩⟩)
  obtain ⟨f,hf⟩ := through _ s.whole t
  refine ⟨f,fun n => ?_⟩
  have eq : f.app (op n) ≫ (channel C p n).map s.stamp = t.app (op n) :=
    NatTrans.congr_app hf _
  constructor
  · erw [Functor.map_comp,← assoc,eq]
    exact ((e (op n)).next (u.leg n) (u.leg n).restr).unique (leg n)
  · erw [Functor.map_comp,← assoc,eq]
    exact ((e (op n)).next (u.band n) (u.band n).restr).unique (pin n)

end Etui
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
