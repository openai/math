module

public import OAI.NumberTheory.BSD.C11.D.Display.Render
public import OAI.NumberTheory.BSD.AG.Rel.Forms

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C11

namespace Code

variable {k I T : Type} [Field k]

open Classical in
/-- Make a code, with fallback to zero when detection fails. -/
@[no_expose]
def ofFibers (U : I → Submodule k (T → k)) : Code k I T :=
  if h : ∃ J : Finset T, ∀ i s, s ∈ U i → (∀ t ∈ J, s t = 0) → s = 0 then ⟨U,h⟩
  else ⟨fun _ => ⊥, ∅, fun _ _ h _ => (Submodule.mem_bot k).mp h⟩

lemma fiber_ofFibers (U : I → Submodule k (T → k))
    (h : ∃ J : Finset T, ∀ i s, s ∈ U i → (∀ t ∈ J, s t = 0) → s = 0) :
    (ofFibers U).fiber = U := by
  rw [ofFibers, dite_eq_left h]

end Code

namespace D
open AG AuxGeom HeckeWeil.AR ShaFiniteness
open scoped AuxFast

structure Lines (ι S : Type) where
  line : S → Line (pow ι).sp
  slope : S → Matrix ι ι ℤ

variable {ι S : Type}

def twist (H : ℤ × Tors) : Line M.sp :=
  H.1 • θ .id + P .id (.const (-H.2.pt))

lemma twist_eq (H : ℤ × Tors) :
    twist H = (H.1-1) • θ .id + θ (.id - Map.const H.2.pt) := by
  rw [twist, P, θ_const, sub_zero, Map.const_neg, sub_smul, one_smul,
      sub_eq_add_neg Map.id _, sub_add_eq_add_sub, ← add_sub_assoc]

@[simp] lemma twist_zero (d : ℤ) : twist (d,0) = d • θ .id := by
  simp [twist]

lemma deg_twist (H : ℤ × Tors) : Deg (twist H) H.1 :=
  ⟨((rigid_θ _).zsmul _).add (rigid_P _ _), -H.2.pt, ⟨-H.2, map_neg _ _⟩, rfl⟩

lemma exists_twist_iso {L : Line M.sp} {d : ℤ} (h : Deg L d) :
    ∃ p : Tors, Nonempty (L.Iso (twist (d,p))) := by
  obtain ⟨a,ha⟩ := Deg.repr_tors h
  exact ⟨-a, by simpa [twist] using ha⟩

/-- Torsion offset in a path. -/
def stepBy (x : ι → ℤ) (t : Tors) (i : ι) : Tors := x i • t

@[implicit_reducible]
def pathMap (x : ι → ℤ) (p : ι → Tors) : Map M (pow ι) :=
  Map.col ((pow ι).pt p) x

lemma pathMap_acts (x : ι → ℤ) (p : ι → Tors) :
    (pathMap x p).Acts (fun t => p + stepBy x t) :=
  Map.Acts.col p x

namespace Lines

variable (L : Lines ι S)

def Good [Fintype ι] : Prop :=
  ∀ s, Form (L.line s) (L.slope s)

def q [Fintype ι] (s : S) (x : ι → ℤ) : ℤ :=
  x ⬝ᵥ ((L.slope s).mulVec x)

lemma q_nsmul [Fintype ι] (s : S) (n : ℕ) (x : ι → ℤ) :
    L.q s (n • x) = (n : ℤ) ^ 2 * L.q s x := by
  rw [q, q, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    nsmul_eq_mul, nsmul_eq_mul, sq, mul_assoc]

/-- The line along the path, before twisting. -/
def path (x : ι → ℤ) (p : Site ι S) : Line M.sp :=
  (L.line p.1).pull (pathMap x p.2).hom

/-- Scalar path code. -/
def code (x : ι → ℤ) (H : ℤ × Tors) : Code Kalg (Site ι S) Tors :=
  Code.ofFibers fun p => Γ (L.path x p + twist H)

structure CodeSpec [Fintype ι] : Prop where
  fiber (x) (H) (p) : L.code x H p = Γ (L.path x p + twist H)
  rank (x) (H : ℤ × Tors) (p) : L.q p.1 x + H.1 ≠ 0 →
    Module.finrank Kalg (L.code x H p) = (L.q p.1 x + H.1).toNat

end Lines

variable {C : Stage} {V : C.Obj}

namespace Display

variable (g : Display V ι S) (L : Lines ι S)

@[implicit_reducible]
def row (x : ι → ℤ) (H : ℤ × Tors) : Row Tors V :=
  g.render (L.code x H) (stepBy x)

structure RowSpec [C.Full] : Prop where
  pole (x) (H : ℤ × Tors) (t : Tors) :
    ∃ f, Row.IsEmbedding (g.row L x H) (g.row L x (H + (1,t))) id {t}ᶜ f ∧
      f.range = ((g.row L x (H + (1,t))).eval t).ker
  move (x) (H : ℤ × Tors) (b : Tors) :
    ∃ K : ℤ × Tors, K.1 = H.1 ∧ ∃ f,
      Row.IsEmbedding (g.row L x H) (g.row L x K) (· + b) Set.univ f
  cover (x) (m : ℕ+) (H : ℤ × Tors) (U : Tors → V.Cut) :
    len ((g.row L ((m : ℕ) • x) (twistPull m H)).sec fun t => U ((m : ℕ) • t)) =
      ∑ p : mu Tors m, len ((g.row L x (H + (0, (p : Tors)))).sec U)

end Display

class AtlasGap : Prop where
  codes {ι S : Type} [Fintype ι] [Finite S] {L : Lines ι S} :
    L.Good → L.CodeSpec
  rows {ι S : Type} [Fintype ι] [Finite S] {L : Lines ι S}
    {C : Stage} [C.Full] {V : C.Obj} (g : Display V ι S) :
    L.Good → g.RowSpec L

lemma Lines.Good.fiber_code [AtlasGap] [Fintype ι] [Finite S]
    {L : Lines ι S} (h : L.Good) (x) (H) (p) :
    L.code x H p = Γ (L.path x p + twist H) :=
  (AtlasGap.codes h).fiber x H p

end D
end OAI.NumberTheory.BSD.C11
