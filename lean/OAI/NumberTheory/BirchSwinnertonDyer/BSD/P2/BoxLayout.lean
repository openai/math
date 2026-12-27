module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Glue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarLocal

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Scalar core for rectangular layouts

More generally we can forget seams on any layout of fast boxes.
-/

namespace BSD.P2.Layout

open Log Box

variable {I ι : Type} {P : Type*} [AddCommGroup P] {r : P}

variable {S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable {G : Layout I P S r}

variable (G) {D E : Twist I P S}

/-- Box of a twist in a layout. -/
@[instance_reducible]
def box (hD : G.Good D) : Box I r := D.box (G.finite hD)

@[simp] lemma box_pole (hD : G.Good D) : (G.box hD).pole = D.pole := rfl

lemma box_live (hD : G.Good D) : (G.box hD).live ⊆ D.live r := D.box_live _

lemma box_plus (hD : G.Good D) (hE : G.Good E) (hF : G.Good (D.boxplus r E)) :
    (G.box hD).plus (G.box hE) = G.box hF := rfl

lemma box_disjoint (hD : G.Good D) (hE : G.Good E) (d : Disjoint (D.live r) (E.live r)) :
    Disjoint (G.box hD).live (G.box hE).live :=
  d.mono (G.box_live hD) (G.box_live hE)

lemma box_glue (hD : G.Good D) (hE : G.Good E) (d : Disjoint (D.live r) (E.live r)) :
    Glue (G.box hD) (G.box hE) (G.box (G.good_boxplus hD hE d)) :=
  glue_plus (G.box_disjoint hD hE d)

lemma box_le [PartialOrder P] (hD : G.Good D) (hE : G.Good E) (h : D ≤ E) :
    G.box hD ≤ G.box hE := h.1

variable [Lattice P] [Mass P ℝ]

/-- Layout has fast boxes. -/
def FastBoxes : Prop :=
  ∀ ⦃ι : Type⦄ ⦃b : Budget ι⦄ ⦃D⦄ (h : G.Fam b D), Fast b (fun i => G.box (G.good h i))

variable {G} {b : Budget ι} {Ω : ι → Set I}

lemma FastBoxes.fits (h : G.FastBoxes) {D} (hD : G.Fits b Ω D) :
    Box.Fits b Ω (fun i => G.box (hD.good i)) :=
  ⟨h hD.fam, fun i => (G.box_live _).trans (hD.span i)⟩

lemma FastBoxes.mono (h : G.FastBoxes) {G' : Layout I P S r} (e : G' ≤ G) :
    G'.FastBoxes :=
  fun _ _ _ hD => h (e.fam hD)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter

variable [Controls P] [Controls S] [ControlsMass P]

lemma fastBoxes_local : (LocalLayout I S r).FastBoxes := by
  intro ι b D hD
  rw [Fast.joint_iff]
  constructor
  · obtain ⟨_, hd⟩ := Eventually.exists hD
    obtain ⟨n, hn⟩ := LocalFam.bound hd
    refine (Poly.const _ n).of_le' (fun i => ?_)
    rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
    apply Set.ncard_le_ncard ((LocalLayout I S r).box_live _) (LocalFam.finite hd i) |>.trans
    exact_mod_cast (((LocalFam.finite hd i).cast_ncard_eq).le.trans (hn i))
  · have hc := (LocalLayout I S r).reindex hD (Prod.fst (β := I)) .rfl
    apply (Budget.scalable_iff (b.comp Prod.fst)).mpr
    exact Eventually.mono hc fun _ hd =>
      (ControlsMass.mass_control (LocalFam.pole_controlled hd Prod.snd)).max (ExpLin.const _ _)

lemma fastBoxes_rect : (RectLayout I S r).FastBoxes := fastBoxes_local.mono cut_le
end BSD.P2.Layout


namespace BSD.P2.Box

open Log

variable {I ι κ : Type} {b : Budget ι} {Ω : ι → Set I}
variable {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}

variable {S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable {G : Layout I P S r}

variable [IsOrderedAddMonoid P] [Fresh P] [Positive r]
variable {C : Type*} [Category C] [Preadditive C] {V : Box I r ⥤ C} [Binary V]
variable {A : Type*} [Ring A] {ρ : Rep V A} {L : Plot A} {M : Support I A}

namespace Rep.Cert

variable (c : ρ.Cert L M) (g : G.FastBoxes)

/-- Concrete scalar core on the box layout. -/
@[instance_reducible]
def core : ScalarCore G L M where
  toVPBundle := VPBundle.concrete (fun hD => ρ.rect.obj (G.box hD))
    (fun hD => c.supported.obj _ (G.box_live hD))
    (fun hD => c.quick.obj (g hD))
  rawMap hD hE h := inc ρ.rect (G.box_le hD hE h)
  rawMap_id _ := inc_id ρ.rect _
  rawMap_comp hD hE hF h k :=
    inc_trans ρ.rect (G.box_le hD hE h) (G.box_le hE hF k)
  lift_map hD hE h :=
    VP.Hom.liftWith (c.map (g.fits hD) (g.fits hE) (fun i => G.box_le _ _ (h i))) inferInstance

lemma core_obj {D} (hD : G.Fits b Ω D) :
    (c.core g).obj hD = c.obj (g.fits hD) := rfl

end Rep.Cert
end BSD.P2.Box

namespace BSD.P2.Box

variable {I : Type} {P : Type*} [AddCommGroup P] {r : P}
variable (S : Type*) [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Controls P] [Controls S]

lemma good (D : Box I r) : (RectLayout I S r).Good (D.twist S) :=
  ⟨by change ((D.twist S).live r).Finite; simpa using D.finite_live, rfl⟩

variable [PartialOrder P]

/-- Boxes correspond exactly to rectangular twists. -/
def rectEquiv : Box I r ≃o (RectLayout I S r).Point where
  toFun D := ⟨_, D.good S⟩
  invFun d := (RectLayout I S r).box d.2
  left_inv _ := rfl
  right_inv d := Subtype.ext (d.1.twist_box _ d.2.2)
  map_rel_iff' := twist_le S ..

end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
