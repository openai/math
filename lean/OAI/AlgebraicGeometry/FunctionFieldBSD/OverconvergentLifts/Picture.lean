module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Waves
public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Gather

/-!
# The picture at infinity

Notation for the full probe and disk of a family.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Crystal La Depth ModPower
open scoped Matrix

structure Picture (p : ℕ) [Fact p.Prime] where
  f : Family (Line.win p)
  v : Bool
  U : f.A.UVE
  m : Model p (rGW p) U
  c : Package m

namespace Picture

variable {p : ℕ} [Fact p.Prime] (P : Picture p)

abbrev b := P.c.aBasis
abbrev r := P.f.slack P.b P.v
abbrev disk := P.f.disk P.b (geo p P.v) P.r
abbrev sig := P.f.Signal P.b (geo p P.v) P.r

abbrev X := sea p P.v
abbrev Q := P.c.Qbar P.X
abbrev pt := P.c.pointBar P.X
abbrev ins := P.c.insBar P.X
abbrev d := P.c.dbar P.X
abbrev θ := P.c.θbar P.X
abbrev lift := P.c.liftP P.X
abbrev strip := beach P.m
abbrev net (n j : ℕ) : AddSubgroup (P.Q n) := (P.strip n j).map (P.ins n)

lemma gap : (P.f.grid P.b (geo p P.v)).Gap P.r :=
  (P.f.slack_spec ..).2

def key {n : ℕ} (hn : 0 < n) :
    (P.m.Idx → Wn p n) →+ (Fin P.U.n → k p) :=
  .mk' (fun x i => digit p hn (x (.inl i))) (by intros; funext; simp)

lemma key_zero {n : ℕ} (hn : 0 < n) (x) :
    P.key hn x = 0 ↔ ∃ y, D p *ᵥ y = x := by
  constructor
  · intro h
    choose z e using fun i => (digit_zero p hn _).mp
      (show digit p hn (x (.inl i)) = 0 from congrFun h i)
    refine ⟨Sum.elim z (x ∘ Sum.inr),?_⟩
    funext i; cases i <;> simp [e]
  · rintro ⟨_,rfl⟩
    funext i
    exact (digit_zero p hn _).mpr (by rw [D_mulVec_inl]; exact dvd_mul_right ..)

structure Reads {n : ℕ} (hn : 0 < n) (j : ℕ) (q : P.Q n) : Prop where
  d_mem : P.d n q ∈ P.strip n j
  θ_mem : P.θ n q ∈ P.strip n (j/2)
  signal : P.sig j (P.pt n q) (P.key hn (row j (P.d n q)))

structure Place where
  j : ℕ
  far : 3*P.r < j
  x : P.f.A.atPt P.X.r
  mem : x ∈ P.disk j

def wing (a : P.Place) := a.j - P.r

abbrev Tray := P.Place → P.c.Q P.X.s

abbrev send (b : Bool) (n : ℕ) := P.c.mapBar n (twist p P.v b)
abbrev spinQ := P.send true

lemma send_false (n : ℕ) (q : P.Q n) : P.send false n q = q :=
  P.c.mapBar_id n q

def go (s : P.Tray) (n : ℕ) (a : P.Place) : P.Q n := P.c.qmk P.X n (s a)

lemma pt_go (s : P.Tray) (n : ℕ) (a : P.Place) :
    P.pt n (P.go s n a) = P.c.src P.X (s a) := rfl

def Accurate (s : P.Tray) : Prop :=
  ∀ a, P.c.src P.X (s a) = a.x

def Fidelity (s : P.Tray) {n : ℕ} (hn : 0 < n) (j : ℕ) : Prop :=
  ∀ a : P.Place, a.j = j → P.Reads hn j (P.go s n a)

def Coherent (s : P.Tray) (n j : ℕ) : Prop :=
  ∀ (a b d : P.Place), j ≤ a.j → b.j = j → d.j = j → ∀ t : Bool,
    let q := P.send t n (P.go s n a) - P.go s n b - P.go s n d
    P.pt n q = 0 → q ∈ P.net n j

lemma pt_net {n j : ℕ} {x} (h : x ∈ P.net n j) : P.pt n x = 0 := by
  obtain ⟨x,_,rfl⟩ := h
  exact P.c.pointBar_insBar _ _ x

lemma pt_spinQ {n : ℕ} (x : P.Q n) :
    P.pt n (P.spinQ n x) = P.f.φdisk P.v (P.pt n x) :=
  P.c.pointBar_mapBar ..

lemma spinQ_ins {n : ℕ} (x) :
    P.spinQ n (P.ins n x) = P.ins n (spin p x) :=
  P.c.mapBar_insBar ..

lemma d_spinQ {n : ℕ} (x : P.Q n) :
    P.d n (P.spinQ n x) = spin p (P.d n x) :=
  P.c.dbar_mapBar ..

lemma d_send {n j : ℕ} (b : Bool) (x : P.Q n)
    (hx : P.d n x ∈ P.strip n j) :
    P.d n (P.send b n x) ∈ P.strip n j := by
  cases b with
  | false => rwa [send_false]
  | true =>
    rw [← spinQ,P.d_spinQ]
    exact band_spin hx

lemma spinQ_net {n j : ℕ} {x} (hx : x ∈ P.net n j) :
    P.spinQ n x ∈ P.net n j := by
  obtain ⟨x,hx,rfl⟩ := hx
  exact ⟨_, band_spin hx, (P.spinQ_ins _).symm⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail.Picture
