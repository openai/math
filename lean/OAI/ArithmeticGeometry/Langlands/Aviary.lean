module

public import OAI.CategoryTheory.Langlands.WindowTensor
import OAI.NumberTheory.Langlands.WindowLemmas
import OAI.CategoryTheory.Langlands.EpiGenerates.CoverNatural
import OAI.NumberTheory.Langlands.OpExact
import OAI.NumberTheory.Langlands.AbelOp
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Uniqueness of the star product and comparison

Supplement to reading windows on both sides of a reversal (Papers 4 & 5).
See also `Aviary.AviaryMirror` for calibration on wires.

Two `WindowTensor` structures on the same category can e.g. come from using
*different* mirror theories. Under a cogeneration hypothesis there is just
one natural identification compatible with comparison, and it also matches
associator, braiding and unit-window arrows. No need to relate the mirror
theories in advance!
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Aviary

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac
open Mor Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C]

@[expose] public section

/-- Enough windows for uniqueness. -/
def Embeds (C : Ac) [Abel C] [TauDepth C] : Prop :=
  ∀ ⦃d : ℝ⦄ ⦃Y : C⦄, Killed d Y → ∃ B : FB C, ∃ i : Mor Y (win d B), i.Monic

/-- Full second-product structure, over the fixed first-product structure. -/
structure Choice (C : Ac) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] where
  star : StarTensor C
  data : letI := star; WindowTensor C

variable {d e : ℝ} {X Y Z X' Y' Z' : C}

namespace Choice

variable (p : Choice C)

abbrev obj (X Y : C) : C := @sObj _ p.star X Y

abbrev map (f : Mor X X') (g : Mor Y Y') : Mor (p.obj X Y) (p.obj X' Y') :=
  @sMap _ p.star _ _ _ _ f g

abbrev cmp (d : ℝ) (X Y : C) : Mor (X ⊗ₒ Y) (p.obj X Y) :=
  @winComp _ _ _ _ _ _ _ p.star p.data d X Y

abbrev pref (d : ℝ) (X : C) : Mor (p.obj X (win d (winUnit C))) X :=
  @winPref _ _ _ _ _ _ _ p.star p.data d X

abbrev braid (X Y : C) : IsoA (p.obj X Y) (p.obj Y X) := @sBraid _ p.star X Y

abbrev assoc (X Y Z : C) : IsoA (p.obj (p.obj X Y) Z) (p.obj X (p.obj Y Z)) :=
  @sAssoc _ p.star X Y Z

end Choice

/-- Identification respecting comparison on killed inputs. -/
structure Link (p q : Choice C) where
  α (X Y : C) : IsoA (p.obj X Y) (q.obj X Y)
  natural {X Y X' Y' : C} (f : Mor X X') (g : Mor Y Y') :
    p.map f g ≫ₐ (α X' Y').hom = (α X Y).hom ≫ₐ q.map f g
  square {d : ℝ} {X Y : C} (hx : Killed d X) (hy : Killed d Y) :
    p.cmp d X Y ≫ₐ (α X Y).hom = q.cmp d X Y

end

variable {d e : ℝ} {X Y Z X' Y' Z' : C}

omit [SemTensor C] [TailTensor C] in
theorem triple (X Y Z : C) (d₀ : ℝ := 0) :
    ∃ d, d₀ ≤ d ∧ Killed d X ∧ Killed d Y ∧ Killed d Z := by
  obtain ⟨x,hx⟩ := LocalCore.torsion X
  obtain ⟨y,hy⟩ := LocalCore.torsion Y
  obtain ⟨z,hz⟩ := LocalCore.torsion Z
  rw [← killed_iff_tau] at hx hy hz
  refine ⟨max (max d₀ x) (max y z), ?_, hx.mono ?_, hy.mono ?_, hz.mono ?_⟩ <;>
    simp only [le_sup_iff, le_refl, true_or, or_true]

namespace Choice

variable (p : Choice C)

abbrev left (X : C) := @sLeft _ p.star X

theorem lex (X : C) : (p.left X).LeftExact :=
  @WindowTensor.leftExact _ _ _ _ _ _ _ p.star p.data X

theorem post (X : C) {g : Mor Y Y'} (hg : g.Monic) : (p.map (aid X) g).Monic :=
  (p.lex X).map_monic hg

theorem combine {X'' Y'' : C} (f : Mor X X') (g : Mor Y Y') (f' : Mor X' X'') (g' : Mor Y' Y'') :
    p.map f g ≫ₐ p.map f' g' = p.map (f ≫ₐ f') (g ≫ₐ g') :=
  @sMap_seq_sMap _ p.star _ _ _ _ _ _ f g f' g'

theorem split (f : Mor X X') (g : Mor Y Y') :
    p.map (aid X) g ≫ₐ p.map f (aid Y') = p.map f g := by
  rw [combine, aid_seq, seq_aid]

theorem seq_left (X : C) (g : Mor Y Y') (j : Mor Y' Z) :
    p.map (aid X) (g ≫ₐ j) = p.map (aid X) g ≫ₐ p.map (aid X) j :=
  (p.left X).map_seq ..

theorem cmpIso (hx : Killed d X) (B : FB C) : (p.cmp d X (win d B)).IsIso := by
  let := p.star
  let := p.data
  exact isIso_winComp_win_right hx B

theorem cmp_nat (hx : Killed d X) (hy : Killed d Y) (hx' : Killed d X') (hy' : Killed d Y')
    (f : Mor X X') (g : Mor Y Y') :
    p.cmp d X Y ≫ₐ p.map f g = f ⊗ₐ g ≫ₐ p.cmp d X' Y' := by
  let := p.star
  let := p.data
  exact winComp_nat hx hy hx' hy' f g

theorem subdivide (hx : Killed d X) (h : d ≤ e) (B : FB C) :
    X ◁ₐ down B h ≫ₐ p.cmp d X (win d B) ≫ₐ p.map (aid X) (up B h) =
      p.cmp e X (win e B) := by
  let := p.star
  let := p.data
  exact winComp_subdivide h hx (killed_win _ _) (killed_win _ _)
    (epic_down _ _) (monic_up _ _) (down_up ..)

end Choice

/-! ### Construction

For fixed X both functors ★(X,-) are left exact. To compare them, by the
dual of `OAI.CategoryTheory.Langlands.EpiGenerates.CoverNatural` it's enough to compare on
cogenerators. Use windows
of formal bundles at all widths killing X. There both comparisons are
invertible and give the desired identification.

We first check naturality on these windows, in particular across widths:
subdivision makes it work at `up`, then use this to reduce to the equal-width
case (in one direction factor through `up`, in the other direction
cancel against `up`).
-/

namespace Choice

variable (p q : Choice C)

def edge (hx : Killed d X) (B : FB C) :
    IsoA (p.obj X (win d B)) (q.obj X (win d B)) :=
  (p.cmpIso hx B).iso.symm.trans (q.cmpIso hx B).iso

theorem edge_sq (hx : Killed d X) (B : FB C) :
    p.cmp d X (win d B) ≫ₐ (p.edge q hx B).hom = q.cmp d X (win d B) :=
  (raₐ% (p.cmpIso hx B).iso.hom_inv) _

variable {A B : FB C}

theorem edge_here (hx : Killed d X) (hx' : Killed d X') (f : Mor X X')
    (g : Mor (win d A) (win d B)) :
    p.map f g ≫ₐ (p.edge q hx' B).hom = (p.edge q hx A).hom ≫ₐ q.map f g := by
  apply (p.cmpIso hx A).cancel_left.mp
  rw [raₐ% p.cmp_nat hx (killed_win _ A) hx' (killed_win _ B), edge_sq,
    raₐ% p.edge_sq q hx, q.cmp_nat hx (killed_win _ A) hx' (killed_win _ B)]

theorem edge_up (hx : Killed d X) (h : d ≤ e) (A : FB C) :
    p.map (aid X) (up A h) ≫ₐ (p.edge q (hx.mono h) A).hom =
    (p.edge q hx A).hom ≫ₐ q.map (aid X) (up A h) := by
  have ep : (X ◁ₐ down A h).Epic := (TailTensor.rightExact _).map_epic (epic_down _ _)
  apply (p.cmpIso hx A).cancel_left.mp
  apply ep.cancel.mp
  rw [raₐ% p.subdivide hx h, edge_sq, raₐ% p.edge_sq q hx, q.subdivide hx]

theorem edge_nat (hx : Killed d X) (hx' : Killed e X) (g : Mor (win d A) (win e B)) :
    p.map (aid X) g ≫ₐ (p.edge q hx' B).hom = (p.edge q hx A).hom ≫ₐ q.map (aid X) g := by
  rcases le_total d e with h|h
  · obtain ⟨i,rfl⟩ : ∃ i, i ≫ₐ up B h = g :=
      ⟨_, (exact_up_tau B h).lift_seq (monic_up _ _) _ (by rw [← tau_nat, tau_win, zero_seq])⟩
    rw [seq_left, seq_left, seq_assoc, p.edge_up q hx, raₐ% p.edge_here q hx hx]
  · apply (q.post X (monic_up B h)).cancel.mp
    rw [seq_assoc, seq_assoc, ← p.edge_up q hx', ← seq_assoc, combine, combine, aid_seq,
      p.edge_here q hx hx]

theorem fill (H : Embeds C) (X : C) :
    ∃ a : AI (p.left X) (q.left X),
      ∀ ⦃d : ℝ⦄ (hx : Killed d X) (B : FB C), a.app (win d B) = p.edge q hx B := by
  let G (i : {d : ℝ // Killed d X} × FB C) := win i.1.val i.2
  have hG : EpiGenerates (fun i => (G i).op) := by
    intro Y
    obtain ⟨d, -, hx, hy, -⟩ := triple X Y.unop X
    obtain ⟨B, j, hj⟩ := H hy
    exact ⟨(⟨d,hx⟩, B), j.op, j.epic_op.mpr hj⟩
  obtain ⟨u,hu⟩ := hG.extend_iso ((q.left X).rightExact_op.mpr (q.lex X))
    ((p.left X).rightExact_op.mpr (p.lex X))
    (fun i => (p.edge q i.1.property i.2).op)
    (fun i j f => (p.edge_nat q j.1.property i.1.property f.unop).symm)
  exact ⟨u.op, fun d hx B => congrArg IsoA.unop (hu (⟨d,hx⟩, B))⟩

end Choice

/-- Identification, respecting comparison. -/
public theorem linked (H : Embeds C) (p q : Choice C) : Nonempty (Link p q) := by
  choose a ha using p.fill q H
  have nat (X) {Y Y' : C} (g : Mor Y Y') :
      p.map (aid X) g ≫ₐ ((a X).app Y').hom = ((a X).app Y).hom ≫ₐ q.map (aid X) g :=
    (a X).natural g
  refine ⟨fun X => (a X).app, ?_, ?_⟩
  · -- Test in second slot against a window at a common width.
    intro X Y X' Y' f g
    obtain ⟨d, -, hx, hx', hy'⟩ := triple X X' Y'
    obtain ⟨B, j, hj⟩ := H hy'
    apply (q.post X' hj).cancel.mp
    rw [seq_assoc, seq_assoc, ← nat, raₐ% p.combine, q.combine, seq_aid,
      ← p.split, seq_assoc, ha _ hx', p.edge_here q hx hx', ← ha _ hx,
      raₐ% nat, q.split]
  · intro d X Y hx hy
    obtain ⟨B, j, hj⟩ := H hy
    apply (q.post X hj).cancel.mp
    rw [seq_assoc, ← nat, raₐ% p.cmp_nat hx hy hx (killed_win d B), ha _ hx,
      p.edge_sq, q.cmp_nat hx hy hx (killed_win d B)]

namespace Link

variable {p q : Choice C}

public theorem unique (H : Embeds C) (l r : Link p q) : l = r := by
  suffices l.α = r.α by cases l; cases r; congr
  funext X Y
  obtain ⟨d, -, hx, hy, -⟩ := triple X Y X
  obtain ⟨B, j, hj⟩ := H hy
  have e : (l.α X (win d B)).hom = (r.α X (win d B)).hom := by
    apply (p.cmpIso hx B).cancel_left.mp
    rw [l.square hx (killed_win ..), r.square hx (killed_win ..)]
  apply IsoA.ext
  apply (q.post X hj).cancel.mp
  rw [← l.natural, ← r.natural, e]

end Link

/-! ### Compatibility with units -/

namespace Choice

variable (p : Choice C)

theorem unit (hx : Killed d X) :
    winTail d X ≫ₐ p.cmp d X (win d (winUnit C)) ≫ₐ p.pref d X = aid X := by
  let := p.star
  let := p.data
  exact winComp_unit hx

theorem up_pref (h : d ≤ e) (X : C) :
    p.map (aid X) (up (winUnit C) h) ≫ₐ p.pref e X = p.pref d X := by
  let := p.star
  let := p.data
  exact up_winPref h X

end Choice

public theorem Link.pref {p q : Choice C} (l : Link p q) (d : ℝ) (X : C) :
    (l.α X (win d (winUnit C))).hom ≫ₐ q.pref d X = p.pref d X := by
  obtain ⟨e, h, hx, -, -⟩ := triple X X X d
  have key : (l.α X (win e (winUnit C))).hom ≫ₐ q.pref e X = p.pref e X := by
    apply (p.cmpIso hx (winUnit C)).cancel_left.mp
    apply (TailTensor.winTail_epi e X).cancel.mp
    rw [raₐ% l.square hx (killed_win e (winUnit C)), p.unit hx, q.unit hx]
  rw [← q.up_pref h, ← raₐ% l.natural, key, p.up_pref]

/-! ### Braid -/

namespace Choice

variable (p : Choice C)

theorem braid_nat (f : Mor X X') (g : Mor Y Y') :
    p.map f g ≫ₐ (p.braid X' Y').hom = (p.braid X Y).hom ≫ₐ p.map g f :=
  @sBraid_nat _ p.star _ _ _ _ f g

theorem cmp_braid (hx : Killed d X) (hy : Killed d Y) :
    p.cmp d X Y ≫ₐ (p.braid X Y).hom = (tBraid X Y).hom ≫ₐ p.cmp d Y X := by
  let := p.star
  let := p.data
  exact winComp_braid hx hy

theorem pre {f : Mor X X'} (hf : f.Monic) (Y : C) : (p.map f (aid Y)).Monic := by
  have h := (p.braid _ _).hom_monic.seq (p.post Y hf)
  rw [← p.braid_nat] at h
  exact h.of_seq

end Choice

public theorem Link.braid {p q : Choice C} (l : Link p q) (H : Embeds C) (X Y : C) :
    (p.braid X Y).hom ≫ₐ (l.α Y X).hom = (l.α X Y).hom ≫ₐ (q.braid X Y).hom := by
  obtain ⟨d, -, hx, hy, -⟩ := triple X Y X
  obtain ⟨B, j, hj⟩ := H hy
  let Z := win d B
  have hz : Killed d Z := killed_win ..
  have key : (p.braid X Z).hom ≫ₐ (l.α Z X).hom = (l.α X Z).hom ≫ₐ (q.braid X Z).hom := by
    apply (p.cmpIso hx B).cancel_left.mp
    rw [raₐ% p.cmp_braid hx hz, raₐ% l.square hx hz, q.cmp_braid hx hz, l.square hz hx]
  apply (q.pre hj X).cancel.mp
  rw [seq_assoc, seq_assoc, ← l.natural, ← q.braid_nat,
    ← raₐ% p.braid_nat, key, raₐ% l.natural]

/-! ### Associator

To check the cube on X,Y,Z, reduce by naturality to X,Z windows of
formal bundles at a common killing width. Then work from the tail side,
using the three-input comparison. The composite comparison we cancel is
invertible because each individual comparison used involves X or Z.
-/

namespace Choice

variable (p : Choice C)

def cmpL (d : ℝ) (X Y Z : C) :=
  p.cmp d (X ⊗ₒ Y) Z ≫ₐ p.map (p.cmp d X Y) (aid Z)

def cmpR (d : ℝ) (X Y Z : C) :=
  p.cmp d X (Y ⊗ₒ Z) ≫ₐ p.map (aid X) (p.cmp d Y Z)

theorem brack (hx : Killed d X) (hy : Killed d Y) (hz : Killed d Z) :
    (tAssoc X Y Z).inv ≫ₐ p.cmpL d X Y Z =
      p.cmpR d X Y Z ≫ₐ (p.assoc X Y Z).inv := by
  let := p.star
  let := p.data
  rw [cmpL, ← seq_assoc]
  exact winComp_assoc_inv hx hy hz

theorem iso_cmpR (A B : FB C) (hy : Killed d Y) :
    (p.cmpR d (win d A) Y (win d B)).IsIso := by
  let := p.star
  let := p.data
  exact (isIso_winComp_win A ((killed_win d B).tensor_left Y)).seq
    ((p.left _).map_isIso (p.cmpIso hy B))

theorem assoc_nat (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    p.map f (p.map g h) ≫ₐ (p.assoc X' Y' Z').inv =
      (p.assoc X Y Z).inv ≫ₐ p.map (p.map f g) h := by
  let := p.star
  exact IsoA.inv_natural (sAssoc_nat f g h)

theorem mono {f : Mor X X'} {g : Mor Y Y'} (hf : f.Monic) (hg : g.Monic) :
    (p.map f g).Monic := by
  rw [← p.split]
  exact (p.post X hg).seq (p.pre hf Y')

end Choice

namespace Link
variable {p q : Choice C} (l : Link p q)

@[expose] public def liftL (X Y Z : C) :=
  (l.α (p.obj X Y) Z).hom ≫ₐ q.map (l.α X Y).hom (aid Z)

@[expose] public def liftR (X Y Z : C) :=
  (l.α X (p.obj Y Z)).hom ≫ₐ q.map (aid X) (l.α Y Z).hom

theorem left_nat (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    p.map (p.map f g) h ≫ₐ l.liftL X' Y' Z' = l.liftL X Y Z ≫ₐ q.map (q.map f g) h := by
  unfold liftL
  rw [raₐ% l.natural, seq_assoc, q.combine, q.combine, l.natural, aid_seq, seq_aid]

theorem right_nat (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    p.map f (p.map g h) ≫ₐ l.liftR X' Y' Z' = l.liftR X Y Z ≫ₐ q.map f (q.map g h) := by
  unfold liftR
  rw [raₐ% l.natural, seq_assoc, q.combine, q.combine, l.natural, aid_seq, seq_aid]

theorem left (hx : Killed d X) (hy : Killed d Y) (hz : Killed d Z) :
    p.cmpL d X Y Z ≫ₐ l.liftL X Y Z = q.cmpL d X Y Z := by
  unfold Choice.cmpL liftL
  rw [seq_assoc, raₐ% l.natural, q.combine, aid_seq, l.square hx hy,
    raₐ% l.square (hy.tensor_left X) hz]

theorem right (hx : Killed d X) (hy : Killed d Y) (hz : Killed d Z) :
    p.cmpR d X Y Z ≫ₐ l.liftR X Y Z = q.cmpR d X Y Z := by
  unfold Choice.cmpR liftR
  rw [seq_assoc, raₐ% l.natural, q.combine, aid_seq, l.square hy hz,
    raₐ% l.square hx (hz.tensor_left Y)]

theorem flat (hx : Killed d X) (hy : Killed d Y) (hz : Killed d Z)
    (h : (p.cmpR d X Y Z).IsIso) :
    (p.assoc X Y Z).inv ≫ₐ l.liftL X Y Z =
      l.liftR X Y Z ≫ₐ (q.assoc X Y Z).inv := by
  apply h.cancel_left.mp
  rw [← raₐ% p.brack hx hy hz, l.left hx hy hz, raₐ% l.right hx hy hz, q.brack hx hy hz]

public theorem assoc (H : Embeds C) (X Y Z : C) :
    (p.assoc X Y Z).inv ≫ₐ l.liftL X Y Z =
      l.liftR X Y Z ≫ₐ (q.assoc X Y Z).inv := by
  obtain ⟨d, -, hx, hy, hz⟩ := triple X Y Z
  obtain ⟨A, i, hi⟩ := H hx
  obtain ⟨B, j, hj⟩ := H hz
  apply (q.mono (q.pre hi Y) hj).cancel.mp
  rw [seq_assoc, seq_assoc, ← l.left_nat, ← raₐ% p.assoc_nat,
    l.flat (killed_win d A) hy (killed_win d B) (p.iso_cmpR A B hy),
    raₐ% l.right_nat, q.assoc_nat]

end Link
end OAI.ArithmeticGeometry.Langlands.Aviary
