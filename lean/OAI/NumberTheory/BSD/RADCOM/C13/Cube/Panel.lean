module
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Axes
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Phase
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Cuts

/-!
# A cube on a tail

At mass in a box, take `A` the core pencil with both markers
and vertical auxiliary, and `F` the bigger pencil adding horizontal
auxiliary variables.

The relevant data:

* `Panel`: mixed pencil conditions and relation between A and F.
  A on vertical auxiliary slices is the vertical mixed module
  tensored with horizontal markers.
* `Relay`: generically A comes from an old PhaseV pencil times a
  rank-one spectator (with auxiliary variable).
  Specifically, we compare on split widths by an isomorphism
  and can transfer flat cuts.
* We'll then prove conservation for **any** lift to F from
  an old cone cut, compared on split widths in this way.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube

open Sheet Mix Translation Cones Conservation

variable {T : Tower} {D : Coh} {n d : ℕ}

section
variable (M : Mix T D n) (p : Fin d → Post n)

abbrev refs := M.pen (refFrame p)

abbrev zObj (w : Fin d → ℚ) := M.obj (zFrame p) (zWidth p w)

end

/-- Data of a tail assembly. `V` is here the vertical pencil on the full
vertical mixed domain (at mass). -/
structure Panel [D.Coords] (M : Mix T D n) (V : Pen T D.C)
    (p : Fin d → Post n) (ta tw : ℚ) (A F : Pen T D.C) : Prop where
  ambient : Ambient (marks p) F ta tw
  core : Mixed A (marks p).markers {va} ((marks p).tail ta tw)
  joint : F.Joint A (refs M p)
  slice {a w : Fin d → ℚ} : (∀ i, ta < a i) → (∀ i, tw < w i) →
    (A.slice {va} ((marks p).diag a w)).EqOn
      ((V.slice {va} (yWidth a)).tensR (zObj M p w)) (Pen.all {va})

section
variable [T.CoreBridge] [D.Coords] {Ps : GoodSet} [D.RRegular Ps] {G : QGroup}
    (s : PhaseV T D Ps G) (p : Fin d → Post n) (B : Box)

/-- Old core on the tail: just markers. -/
abbrev source (ta tw : ℚ) := (s.slot (zs p) B B.mass).gen.over (tail p ta tw)

/-- The source cut: cone kernel in the old core. -/
abbrev seedCut (τ : ℕ → T.E.dyadic) (e L : ℝ) :=
  s.eventKer (zs p) B B.mass (offset p τ) (.coneConst (Y d) e L)

end

/-- Cut in the core comes from X₀ in the old core,
with comparison on diagonal split widths. -/
def From (p : Fin d → Post n) (J : Pen T D.C) (ta tw : ℚ)
    (g : HMat ℕ → D.G.Arr) (X X₀ : HMat ℕ → D.G.Cut) : Prop :=
  ∀ {a w : Fin d → ℚ}, (∀ i, ta < a i) → (∀ i, tw < w i) →
    ∀ {u : HMat ℕ}, u.Width {va} →
    let b := (marks p).diag a w
    (g (u + b)).map (X (u + b)) = X₀ b * J.gen.full u

/-- The relay. Uses isomorphisms on split widths; we expose
naturality only on the pure marker tail. -/
structure Relay [T.CoreBridge] [D.Coords] {Ps : GoodSet} [D.RRegular Ps] {G : QGroup}
    (s : PhaseV T D Ps G) (M : Mix T D n) (J : Pen T D.C)
    (p : Fin d → Post n) (B : Box) (ta tw : ℚ)
    (A : Pen T D.C) (g : HMat ℕ → D.G.Arr) : Prop where
  source_mixed :
    (source s p B ta tw).IsMixed (marks p).markers ∅ ((marks p).tail ta tw)
  iso : A.gen.IsoOn ((source s p B ta tw).tensR (J.gen.obj 0)) g (tail p ta tw)
  diag {a w : Fin d → ℚ} : (∀ i, ta < a i) → (∀ i, tw < w i) →
    ∀ {u : HMat ℕ}, u.Width {va} →
    g (u + (marks p).diag a w) =
      (D.η.ob ((s.phase (yWidth a)).fam.S B B.mass)).id *
        (J.gen.obj u).swap (D.η.ob (zObj M p w))
  lift {X₀} : (source s p B ta tw).FlatCut X₀ →
    ∃ X, A.gen.FlatCut X ∧ From p J ta tw g X X₀

end OAI.NumberTheory.BSD.RADCOM.C13.Cube
