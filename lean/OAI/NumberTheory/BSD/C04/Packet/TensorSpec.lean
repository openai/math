module

public import OAI.NumberTheory.BSD.C04.Packet.Fixed
public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs
public import OAI.NumberTheory.BSD.Cat.NCyl

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.LocalPanel
open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen

/-- Extend a panel to a tensor product with spectators. -/
class TensorAPI : Prop where
  /-- Extend the left factor (right is spectator). -/
  left {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
      {G : Type} {B : A.Bundle} {a : ℝ} {y : G → ℝ → B.DCut}
      (h : LocalPanel V B a y) (D : A.Bundle) :
    LocalPanel V (B ⊗ᵦ D) a (fun g t => y g t ⊗ᵈ ⊤)
  /-- Extend the right factor (left is spectator). -/
  right {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
      {G : Type} {B : A.Bundle} {a : ℝ} {y : G → ℝ → B.DCut}
      (h : LocalPanel V B a y) (D : A.Bundle) :
    LocalPanel V (D ⊗ᵦ B) a (fun g t => ⊤ ⊗ᵈ y g t)
  left_stable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
      {G : Type} {B : A.Bundle} {a : ℝ} {y : G → ℝ → B.DCut}
      (h : LocalPanel V B a y) (D : A.Bundle) {X : B.DCut} (hX : h.panel.Stable X) (Y : D.DCut) :
    (left h D).panel.Stable (X ⊗ᵈ Y)
  right_stable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
      {G : Type} {B : A.Bundle} {a : ℝ} {y : G → ℝ → B.DCut}
      (h : LocalPanel V B a y) (D : A.Bundle) {X : B.DCut} (hX : h.panel.Stable X) (Y : D.DCut) :
    (right h D).panel.Stable (Y ⊗ᵈ X)
  /-- Extend a single factor in an n-ary product. Here `Obj.cyl` is a
  *primal* cylinder, so we use the corresponding dual lattice map. -/
  cyl {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
      {G ι : Type} [Finite ι] (B : ι → A.Bundle) (i : ι) {a : ℝ} {y : G → ℝ → (B i).DCut}
      (h : LocalPanel V (B i) a y) :
    LocalPanel V (AC.Bundle.tensor B) a
      (fun g t => toDual (Obj.cyl (fun j => (B j).fiber) i (ofDual (y g t))))
  cyl_stable_ne {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
      {G ι : Type} [Finite ι] (B : ι → A.Bundle) {i j : ι} {a : ℝ} {y : G → ℝ → (B i).DCut}
      (h : LocalPanel V (B i) a y) (hne : i ≠ j) (Y : (B j).DCut) :
    (cyl B i h).panel.Stable (toDual (Obj.cyl (fun k => (B k).fiber) j (ofDual Y)))

export TensorAPI (left right left_stable right_stable cyl cyl_stable_ne)

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
variable {G H : Type} {a b : ℝ}

section

variable {B D : A.Bundle} {y : G → ℝ → B.DCut} (h : LocalPanel V B a y)
variable {z : H → ℝ → B.DCut} {z' : H → ℝ → D.DCut}

private lemma topStable : h.panel.Stable ⊤ := by
  intro s d hd
  simpa only [top_inf_eq] using h.panel.span hd.ge

variable [TensorAPI]

theorem comm_left (h' : LocalPanel V B b z) (D : A.Bundle)
    (hc : h.panel.Comm h'.panel) :
    (h.left D).panel.Comm (h'.left D).panel :=
  fun g t => h.left_stable D (hc g t) ⊤

theorem comm_right (h' : LocalPanel V B b z) (D : A.Bundle)
    (hc : h.panel.Comm h'.panel) :
    (h.right D).panel.Comm (h'.right D).panel :=
  fun g t => h.right_stable D (hc g t) ⊤

theorem left_comm_right (h' : LocalPanel V D b z') :
    (h.left D).panel.Comm (h'.right B).panel :=
  fun g t => h.left_stable D h.topStable (z' g t)

theorem right_comm_left (h' : LocalPanel V D b z') :
    (h.right D).panel.Comm (h'.left B).panel :=
  fun g t => h.right_stable D h.topStable (z' g t)

end

theorem comm_cyl [TensorAPI] {ι : Type} [Finite ι] (B : ι → A.Bundle)
    {i j : ι} {y : G → ℝ → (B i).DCut} {z : H → ℝ → (B j).DCut}
    (h : LocalPanel V (B i) a y) (h' : LocalPanel V (B j) b z) (hne : i ≠ j) :
    (h.cyl B i).panel.Comm (h'.cyl B j).panel :=
  fun g t => h.cyl_stable_ne B hne (z g t)

end OAI.NumberTheory.BSD.LocalPanel
