module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Tile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Seed

/-!
# Motions on labels

Conventions for arithmetic and monodromic moves. On wires the Galois action
is forward, loop action by inverse transport, and the combined move a Galois
move followed by a turn power. Labels take inverse transpose.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open Filter Topology H.Row Door Common.TruncPath

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one} (b : Batch L t a)

abbrev Position := b.J → Univ t.base

/-- Auxiliary position. -/
def aux : Position b := fun _ => ⟨_,a⟩

def monodromy : (b.J → Loop t.base) →* Matrix b.I b.I ℤ_[2] :=
  (VHS.extendMat ℤ_[2]).toMonoidHom.comp b.M

/-- Deck transformations on uniform band labels. -/
def deck (T : Tile) : (b.J → Loop t.base) →* Equiv.Perm (T.mail b.I) :=
  stampHom T.B.width (monodromy b)

/-- Matrix of a Galois move followed by (a power of) the cusp turn. -/
def moveMatrix (p : ℤ) (g : L.G) : Matrix b.I b.I ℤ_[2] :=
  monodromy b (fun _ => t.turn ^ p) * b.gal g

lemma moveMatrix_unit (p : ℤ) (g : L.G) : IsUnit (moveMatrix b p g) :=
  ((Group.isUnit _).map (monodromy b)).mul ((Group.isUnit _).map b.gal)

/-- Transport on labels (inverse transpose). -/
def move (T : Tile) (p : ℤ) (g : L.G) : T.mail b.I ≃+ T.mail b.I :=
  stamp T.B.width _ (moveMatrix_unit b p g)

lemma move_eq (T : Tile) (p : ℤ) (g : L.G) :
    (move b T p g).toEquiv =
      deck b T (fun _ => t.turn ^ p) * stampHom T.B.width b.gal g := by
  unfold move moveMatrix
  rw [stamp_mul _ _ _ ((Group.isUnit _).map (monodromy b)) ((Group.isUnit _).map b.gal)]
  rfl

variable (T : Tile) (γ : b.J → Loop t.base)

lemma deck_fits :
    FitsBands (labels (b.MC γ)) (fun _ => T.B) (fun _ => T.B) :=
  stamp_fits (b.M γ) ((Group.isUnit _).map b.M) T.B

lemma deck_map :
    (deck_fits b T γ).map.toEquiv = deck b T γ :=
  congrArg AddEquiv.toEquiv (stamp_map (b.M γ) ((Group.isUnit _).map b.M) T.B)

/-- An allowed arc parameter at a tile. -/
structure IsPhase (c β : ℝ) (τ : ℂ) : Prop where
  re : τ.re ∈ Set.Icc 0 1
  im : τ.im = c * (T.k : ℝ)^β

lemma exists_phase (c β : ℝ) : ∃ τ, IsPhase T c β τ :=
  ⟨⟨0,_⟩,⟨le_rfl,zero_le_one⟩,rfl⟩

lemma eventually_phase {ι : Type*} {u : Filter ι} {tiles : ι → Tile}
    (hm : Tendsto (fun i => (tiles i).m) u atTop)
    {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) {P : ℂ → Prop} (hp : ∀ᶠ z in high, P z) :
    ∀ᶠ i in u, ∀ τ, IsPhase (tiles i) c β τ → P τ := by
  obtain ⟨Y,hY⟩ := eventually_high.mp hp
  have ht := tendsto_natCast_atTop_atTop.comp (Tile.tendsto_k hm) (γ := ℝ)
  filter_upwards [(((tendsto_rpow_atTop hβ).comp ht).const_mul_atTop hc).eventually_gt_atTop Y]
    with i hi
  intro τ hτ
  exact hY _ (hτ.im.symm ▸ hi)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
