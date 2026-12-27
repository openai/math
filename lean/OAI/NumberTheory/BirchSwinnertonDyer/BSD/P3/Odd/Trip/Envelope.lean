module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Plan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Swing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Plate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs

/-!
# Envelope interface on scalar tensors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 P4 Log _root_.CategoryTheory CategoryTheory SharedCat

variable (R : Realization) [R.World]

namespace Couple
variable (q : Couple)

abbrev left := R.palette {realAxis q.x}
abbrev right := R.palette {realAxis q.y}
abbrev pair := R.live {q.x,q.y}

omit [R.World] in
lemma cross : Cross (q.left R) (q.right R) (q.pair R) where
  left := R.live_of_mem (by simp)
  right := R.live_of_mem (by simp)
  commute := R.palette.commute (by simpa using q.ne)

abbrev K := (q.cross R).kron
abbrev L := RawOver.enlargeReindex (q.cross R).left
abbrev R' := RawOver.enlargeReindex (q.cross R).right
abbrev L₁ : RawOver (q.left R) := Proj.one _
abbrev R₁ : RawOver (q.right R) := Proj.one _

abbrev bands (s t v w : ℝ) : RawOver (q.pair R) :=
  (q.K R).obj (R.arch q.x s t) (R.arch q.y v w)

abbrev rx (X : RawOver (q.left R)) :=
  ((q.K R).runit (q.L R) X).iso
abbrev lx (Y : RawOver (q.right R)) :=
  ((q.K R).lunit (q.R' R) Y).iso

abbrev fromX (X : RawOver (q.left R)) {Y} (v : q.R₁ R ⟶ Y) :=
  (q.rx R X).inv ≫ (q.K R).map (𝟙 X) v
abbrev fromY (Y : RawOver (q.right R)) {X} (v : q.L₁ R ⟶ X) :=
  (q.lx R Y).inv ≫ (q.K R).map v (𝟙 Y)
abbrev toX (X : RawOver (q.left R)) {Y} (v : Y ⟶ q.R₁ R) :=
  (q.K R).map (𝟙 X) v ≫ (q.rx R X).hom
abbrev toY (Y : RawOver (q.right R)) {X} (v : X ⟶ q.L₁ R) :=
  (q.K R).map v (𝟙 Y) ≫ (q.lx R Y).hom

variable (T : Primary) {s t v w s' t' v' w' : ℝ}

def CanGo (f : q.bands R s t v w ⟶ q.bands R s' t' v' w')
    (b : Backdrop) (a : ℝ) (b' : Backdrop) (a' : ℝ) : Prop :=
  ∀ (l : q.R₁ R ⟶ R.arch q.y v w) (r : R.arch q.x s' t' ⟶ q.L₁ R) (p : Nat.Primes) (n : ℕ),
    (R.sheet q.x T b a s t p n).push ((R.eye p n).map
      ((Raw.copies _).map (q.fromX R (R.arch q.x s t) l ≫ f ≫
        q.toY R (R.arch q.y v' w') r).raw)) ≤
    R.sheet q.y T b' a' v' w' p n

def CanReturn (f : q.bands R s t v w ⟶ q.bands R s' t' v' w')
    (b : Backdrop) (a : ℝ) (b' : Backdrop) (a' : ℝ) : Prop :=
  ∀ (l : q.L₁ R ⟶ R.arch q.x s t) (r : R.arch q.y v' w' ⟶ q.R₁ R) (p : Nat.Primes) (n : ℕ),
    (R.sheet q.y T b a v w p n).push ((R.eye p n).map
      ((Raw.copies _).map (q.fromY R (R.arch q.y v w) l ≫ f ≫
        q.toX R (R.arch q.x s' t') r).raw)) ≤
    R.sheet q.x T b' a' s' t' p n

end Couple

variable (T : Primary)

abbrev crop (x : ℝ) := Pane.crop (.infinite ()) (R.sWire (realAxis x))

abbrev SqLeg (q : Square) :=
  R.OSat (realAxis q.y) (q.γ • B)

abbrev SqLeg.on {q : Square} (M : SqLeg R q) (r) :=
  M.onPane (face 0 r) (face 0 r)

structure Square.Envelope (q : Square) where
  f : q.bands R q.p q.t 0 q.a ⟶ q.bands R q.p (q.p+q.h) 0 q.u
  F : q.bands R q.p q.t' 0 q.a ⟶ q.bands R q.p (q.p+q.h) 0 q.u'
  g : q.bands R q.p (q.p+q.h) 0 q.u' ⟶ q.bands R q.p q.z 0 q.a
  short :
    (q.K R).map (crop R q.x q.p q.t' q.p q.t) (𝟙 _) ≫ f =
    F ≫ (q.K R).map (𝟙 _) (crop R q.y 0 q.u' 0 q.u)
  there : q.CanGo R T F q.b q.a q.bg q.a
  back : q.CanReturn R T g (q.bg.bump q.γ) q.a q.bf q.a'
  cancel (M : SqLeg R q) :
    F ≫ (q.K R).map (𝟙 _) (M.on R q.u') ≫ g =
    (q.K R).map (crop R q.x q.p q.t' q.p q.z) (M.on R q.a)

structure Pulse.Envelope (q : Pulse) where
  g : q.bands R q.p (q.p+q.t) 0 q.u ⟶ q.bands R (q.p-q.t) q.z 0 q.d
  back : q.CanReturn R T g q.bg q.h q.b q.a
  error (p : Nat.Primes) (n : ℕ) :
    let err :=
      g ≫ (q.K R).map (crop R q.x (q.p-q.t) q.z (q.p-q.t) (q.p+q.t)) (𝟙 _) -
      (q.K R).map (crop R q.x q.p (q.p+q.t) (q.p-q.t) (q.p+q.t)) (crop R q.y 0 q.u 0 q.d)
    (R.eyeLen p n).rk ((R.eye p n).map err.raw) ≤
      ENNReal.ofReal ((q.L - q.S.mu) * q.d / R.b^2)

def Square.Post : Prop :=
  ∀ {I : Type} {b : Budget I} {q : I → Square}, Moves b.u q → (∀ i, Proper T (q i)) →
  ∃ e : ∀ i, Envelope R T (q i),
    R.plot.Good b (fun i => (e i).f.raw.matrix) ∧
    R.plot.Good b (fun i => (e i).F.raw.matrix) ∧
    R.plot.Good b (fun i => (e i).g.raw.matrix)

def Pulse.Post : Prop :=
  ∀ {I : Type} {b : Budget I} {q : I → Pulse}, Moves b.u q → (∀ i, Proper T (q i)) →
  ∃ e : ∀ i, Envelope R T (q i),
    R.plot.Good b (fun i => (e i).g.raw.matrix)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
