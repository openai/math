module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GapTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Token

/-!
# External environments

For each nonzero auxiliary bundle E, study the lattice of subobjects ('cells') on
X⊗E. One may append further environments by tensoring — or 'plug' an arbitrary
modification on the new environment. This is the finite-level algebra behind
the completed lattice `Realm X` of the next file.

`XLE` compares cells over *distinct* environments, via integral subobject gap
in external product on the two auxiliary factors, normalized with respect to
their product mass. It is invariant to appending to either environment (and to
transporting it by iso). It has triangle inequality, but **not** reflexivity!
Over the same environment we can instead use internal comparison `ILE`.

This file proves the basic structural, valuation and gap formulas including
compatibility of plugging with external comparison. All tensor permutations
here are explicit and binary, with no choices of abundant environment reservoir.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Wild

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology

universe u

namespace Realm

variable {A : Arith.{u}} {X Y : A.C}

local infixr:70 " ⊗ₛ " => Subobject.tensor

/-- An auxiliary bundle on which a modification can live. -/
structure Env (A : Arith.{u}) where
  obj : A.C
  [bun : Bundle obj]
  pos : 0 < mass obj

attribute [instance] Env.bun

abbrev Env.prod (E F : Env A) : Env A :=
  ⟨E.obj ⊗ F.obj, by rw [mass_tensor]; exact mul_pos E.pos F.pos⟩

abbrev Env.unit (A : Arith.{u}) : Env A := ⟨𝟙_ A.C, by simp⟩

scoped infixr:70 " ⊗ᵣ " => Env.prod

/-- Comparing environment shapes (e.g. by braiding). -/
structure Rewire (E F : Env A) where
  e : E.obj ≅ F.obj

variable {E F G E' F' : Env A}

namespace Rewire

lemma ext (f g : Rewire E F) (h : f.e.hom = g.e.hom) : f = g := by
  cases f; cases g; congr; exact Iso.ext h

def refl (E : Env A) : Rewire E E := ⟨Iso.refl _⟩

def trans (f : Rewire E F) (g : Rewire F G) : Rewire E G := ⟨f.e ≪≫ g.e⟩

def symm (f : Rewire E F) : Rewire F E := ⟨f.e.symm⟩

def wr (f : Rewire E E') (F : Env A) : Rewire (E ⊗ᵣ F) (E' ⊗ᵣ F) :=
  ⟨whiskerRightIso f.e F.obj⟩

def wl (E : Env A) (f : Rewire F F') : Rewire (E ⊗ᵣ F) (E ⊗ᵣ F') :=
  ⟨whiskerLeftIso E.obj f.e⟩

def braid (E F : Env A) : Rewire (E ⊗ᵣ F) (F ⊗ᵣ E) := ⟨β_ E.obj F.obj⟩

def associ (E F G : Env A) : Rewire ((E ⊗ᵣ F) ⊗ᵣ G) (E ⊗ᵣ F ⊗ᵣ G) :=
  ⟨α_ E.obj F.obj G.obj⟩

def swapR (E F G : Env A) : Rewire ((E ⊗ᵣ F) ⊗ᵣ G) ((E ⊗ᵣ G) ⊗ᵣ F) :=
  (associ E F G).trans <| (wl E (braid F G)).trans (associ E G F).symm

def shuf (E F E' F' : Env A) :
    Rewire ((E ⊗ᵣ F) ⊗ᵣ E' ⊗ᵣ F') ((E ⊗ᵣ E') ⊗ᵣ F ⊗ᵣ F') :=
  (associ _ _ _).symm.trans <| ((swapR E F E').wr F').trans (associ _ _ _)

end Rewire

/-- An integral modification/condition in an auxiliary environment. -/
abbrev Cell (X : A.C) (E : Env A) := Subobject (X ⊗ E.obj)

abbrev Alter (E : Env A) := Subobject E.obj

namespace Cell

open Rewire

def turn (x : Cell X E) (f : Rewire E F) : Cell X F := x.push (X ◁ f.e.hom)

def plug (x : Cell X E) (d : Alter F) : Cell X (E ⊗ᵣ F) :=
  (x ⊗ₛ d).push (α_ X E.obj F.obj).hom

def box (p : Subobject X) (d : Alter E) : Cell X E := p ⊗ₛ d

def cross (d : Alter E) (c : Alter F) : Alter (E ⊗ᵣ F) := d ⊗ₛ c

def reroute (d : Alter E) (f : Rewire E F) : Alter F := d.push f.e.hom

def front (d : Alter E) : Cell (𝟙_ A.C) E := box ⊤ d

def base (p : Subobject X) (E : Env A) : Cell X E := box p ⊤

def upL (x : Cell X E) (F : Env A) : Cell X (E ⊗ᵣ F) := plug x ⊤

def upR (E : Env A) (y : Cell X F) : Cell X (E ⊗ᵣ F) :=
  turn (upL y E) (braid F E)

lemma box_plug (p : Subobject X) (d : Alter E) (c : Alter F) :
    plug (box p d) c = box p (cross d c) :=
  Subobject.push_tensor_associator p d c

lemma box_turn (p : Subobject X) (d : Alter E) (f : Rewire E F) :
    turn (box p d) f = box p (reroute d f) :=
  Subobject.push_tensor_whiskerLeft _ _ _

lemma turn_trans (x : Cell X E) (f : Rewire E F) (g : Rewire F G) :
    turn x (f.trans g) = turn (turn x f) g := by
  simp [turn, Rewire.trans, Subobject.push_comp]

lemma turn_braid (x : Cell X (E ⊗ᵣ F)) :
    turn (turn x (braid E F)) (braid F E) = x := by
  simp [turn, braid, ← Subobject.push_comp, ← whiskerLeft_comp]

lemma turn_symm_turn (x : Cell X E) (f : Rewire E F) :
    turn (turn x f) f.symm = x := by
  simp [turn, Rewire.symm, ← Subobject.push_comp, ← whiskerLeft_comp]

lemma turn_plug_wr (x : Cell X E) (d : Alter F) (f : Rewire E E') :
    turn (plug x d) (f.wr F) = plug (turn x f) d := by
  unfold plug turn
  rw [← Subobject.push_tensor_whiskerRight, ← Subobject.push_comp,
    ← Subobject.push_comp]
  simp [wr]

lemma turn_plug_wl (x : Cell X E) (d : Alter F) (g : Rewire F F') :
    turn (plug x d) (wl E g) = plug x (reroute d g) := by
  unfold plug turn reroute
  rw [← Subobject.push_tensor_whiskerLeft, ← Subobject.push_comp,
    ← Subobject.push_comp]
  simp [wl]

lemma plug_associ (x : Cell X E) (d : Alter F) (c : Alter G) :
    turn (plug (plug x d) c) (associ E F G) = plug x (cross d c) := by
  unfold plug turn cross
  rw [← Subobject.push_tensor_whiskerRight, ← Subobject.push_tensor_associator]
  simp [← Subobject.push_comp, associ]

lemma plug_associ_symm (x : Cell X E) (d : Alter F) (c : Alter G) :
    turn (plug x (cross d c)) (associ E F G).symm = plug (plug x d) c := by
  rw [← plug_associ, turn_symm_turn]

lemma reroute_braid (d : Alter E) (c : Alter F) :
    reroute (cross d c) (braid E F) = cross c d :=
  Subobject.push_tensor_braiding d c

lemma reroute_top (f : Rewire E F) : reroute ⊤ f = ⊤ := by
  rw [reroute, ← Subobject.push_pull_of_epi f.e.hom (⊤ : Alter F),
    Subobject.pull_top]

lemma cross_top (E F : Env A) : cross (E := E) (F := F) ⊤ ⊤ = ⊤ :=
  Subobject.tensor_top_top ..

lemma plug_swap (x : Cell X E) (d : Alter F) (c : Alter G) :
    turn (plug (plug x d) c) (swapR E F G) = plug (plug x c) d := by
  rw [swapR, turn_trans, plug_associ, turn_trans, turn_plug_wl, reroute_braid,
    plug_associ_symm]

lemma upL_swap (x : Cell X E) (F G : Env A) :
    turn (upL (upL x F) G) (swapR E F G) = upL (upL x G) F := plug_swap x _ _

lemma upL_wr (x : Cell X E) (F : Env A) (f : Rewire E E') :
    turn (upL x F) (f.wr F) = upL (turn x f) F := turn_plug_wr x _ _

lemma upR_wr (y : Cell X F) (f : Rewire E E') :
    turn (upR E y) (f.wr F) = upR E' y := by
  have h : (wl F f).trans (braid F E') = (braid F E).trans (f.wr F) := by
    exact Rewire.ext _ _ (BraidedCategory.braiding_naturality_right _ _)
  rw [upR, upL, ← turn_trans, ← h, turn_trans, turn_plug_wl, reroute_top]
  rfl

lemma upR_swap (y : Cell X F) (E G : Env A) :
    turn (upL (upR E y) G) (swapR E F G) = upR (E ⊗ᵣ G) y := by
  have h : ((braid F E).wr G).trans (swapR E F G) =
      (associ F E G).trans (braid F (E ⊗ᵣ G)) := by
    apply Rewire.ext
    simp [swapR, Rewire.trans, associ, braid, wr, wl, Rewire.symm]
  rw [upR, ← upL_wr, ← turn_trans, h, turn_trans, upL, upL, plug_associ, cross_top]
  rfl

lemma plug_shuf (x : Cell X E) (d : Alter F) (a : Alter E') (b : Alter F') :
    turn (plug (plug x d) (cross a b)) (shuf E F E' F') =
      plug (plug x a) (cross d b) := by
  rw [shuf, turn_trans, plug_associ_symm, turn_trans, turn_plug_wr, plug_swap,
    plug_associ]

lemma upL_shuf (x : Cell X E) (d : Alter F) (E' F' : Env A) :
    turn (upL (plug x d) (E' ⊗ᵣ F')) (shuf E F E' F') =
      plug (upL x E') (cross d ⊤) := by
  rw [upL, ← cross_top, plug_shuf]; rfl

private lemma braid_shuf (E F E' F' : Env A) :
    (braid _ _).trans (shuf E F E' F') = (shuf E' F' E F).trans
      (((braid E' E).wr _).trans (wl _ (braid F' F))) := by
  apply Rewire.ext
  token_ext
  intro a b c d
  simp [shuf, braid, swapR, Rewire.trans, Rewire.symm, associ, wl, wr]

lemma upR_shuf (E F : Env A) (y : Cell X E') (d : Alter F') :
    turn (upR (E ⊗ᵣ F) (plug y d)) (shuf E F E' F') =
      plug (upR E y) (cross ⊤ d) := by
  rw [upR, ← turn_trans, braid_shuf, turn_trans, upL_shuf, turn_trans, turn_plug_wr,
    turn_plug_wl, reroute_braid]
  rfl

lemma turn_upR (E : Env A) (y : Cell X F) :
    turn (upR E y) (braid E F) = upL y E := turn_braid _

lemma turn_base (p : Subobject X) (f : Rewire E F) : turn (base p E) f = base p F := by
  rw [base, box_turn, reroute_top]; rfl

lemma upL_base (p : Subobject X) (E F : Env A) :
    upL (base p E) F = base p (E ⊗ᵣ F) := by
  rw [base, upL, box_plug, cross_top]; rfl

lemma upR_base (p : Subobject X) (E F : Env A) :
    upR E (base p F) = base p (E ⊗ᵣ F) := by rw [upR, upL_base, turn_base]

lemma upL_box (p : Subobject X) (d : Alter E) (F : Env A) :
    upL (box p d) F = box p (cross d ⊤) := box_plug p d _

lemma upR_box (p : Subobject X) (E : Env A) (d : Alter F) :
    upR E (box p d) = box p (cross ⊤ d) := by
  rw [upR, upL_box, box_turn, reroute_braid]

lemma upL_front (d : Alter E) (F : Env A) :
    upL (front d) F = front (cross d ⊤) := upL_box ⊤ d F

lemma upR_front (E : Env A) (d : Alter F) :
    upR E (front d) = front (cross ⊤ d) := upR_box ⊤ E d

lemma plug_front (d : Alter E) (c : Alter F) :
    plug (front d) c = front (cross d c) := box_plug ⊤ d c

lemma turn_front (d : Alter E) (f : Rewire E F) :
    turn (front d) f = front (reroute d f) := box_turn ⊤ d f

lemma plug_base (p : Subobject X) (E : Env A) (d : Alter F) :
    plug (base p E) d = upR E (box p d) := by rw [base, box_plug, upR_box]

def back (x : Cell (𝟙_ A.C) E) : Alter E := x.push (λ_ E.obj).hom

lemma back_front (d : Alter E) : back (front d) = d :=
  Subobject.push_top_tensor_leftUnitor d

lemma front_back (x : Cell (𝟙_ A.C) E) : front (back x) = x := by
  apply Subobject.push_injective (λ_ E.obj).hom
  exact back_front _

end Cell

end Realm

end BSD.P2.Wild

namespace BSD.P2.Wild

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology

universe u

namespace Realm

variable {A : Arith.{u}} {X Y : A.C}

local infixr:70 " ⊗ₛ " => Subobject.tensor

/-! Preliminaries on ranks and tensor intersections. -/

abbrev vol (p : Subobject X) := mass (p : A.C)

lemma vol_mono : Monotone (vol (X := X)) := A.massLen.size_mono

lemma vol_nonneg (p : Subobject X) : 0 ≤ vol p := mass_nonneg _

lemma vol_le (p : Subobject X) : vol p ≤ mass X := A.massLen.size_le_len _

lemma vol_modular (p q : Subobject X) :
    vol (p ⊔ q) + vol (p ⊓ q) = vol p + vol q := by
  rw [add_comm]
  simp only [vol, ← size_liftCut, liftCut_inf, liftCut_sup]
  exact size_inf_add_size_sup ..

lemma vol_push (f : X ⟶ Y) [Mono f] (p : Subobject X) :
    vol (p.push f) = vol p := by
  rw [Subobject.push, imageSubobject_mono]; exact mass_mk _

lemma vol_tensor (p : Subobject X) (q : Subobject Y) : vol (p ⊗ₛ q) = vol p * vol q := by
  simp only [vol, ← size_liftCut, liftCut_tensor, size_tensorCut]

lemma vol_top (X : A.C) : vol (⊤ : Subobject X) = mass X := mass_top X

lemma inf_tensor_top [Bundle Y] (p q : Subobject X) :
    (p ⊓ q) ⊗ₛ (⊤ : Subobject Y) = p ⊗ₛ ⊤ ⊓ q ⊗ₛ ⊤ := by
  simp only [Subobject.tensor_top]
  exact Subobject.fmap_inf ..

lemma inf_tensor [Bundle X] [Bundle Y] (p q : Subobject X) (r : Subobject Y) :
    (p ⊓ q) ⊗ₛ r = p ⊗ₛ r ⊓ q ⊗ₛ r := by
  simp only [Subobject.tensor_via_right, Subobject.fmap_inf]
  exact Subobject.push_inf ..

lemma tensor_inf [Bundle X] [Bundle Y] (p : Subobject X) (q r : Subobject Y) :
    p ⊗ₛ (q ⊓ r) = p ⊗ₛ q ⊓ p ⊗ₛ r := by
  simp only [Subobject.tensor_via_left, Subobject.fmap_inf]
  exact Subobject.push_inf ..

lemma vol_sup_iff (p q : Subobject X) :
    vol (p ⊔ q) = vol q ↔ liftCut p ≤ liftCut q := by
  simp only [vol, ← size_liftCut, liftCut_sup, ← sup_eq_right]
  constructor
  · exact fun h => (eq_of_le_of_size_le le_sup_right h.le).symm
  · exact congrArg _

namespace Cell

variable {E F : Env A}

lemma base_sup (p q : Subobject X) (E : Env A) :
    base (p ⊔ q) E = base p E ⊔ base q E := Subobject.sup_tensor ..

lemma base_inf (p q : Subobject X) (E : Env A) :
    base (p ⊓ q) E = base p E ⊓ base q E := inf_tensor_top ..

lemma base_top (X : A.C) (E : Env A) : base (⊤ : Subobject X) E = ⊤ :=
  Subobject.tensor_top_top ..

lemma base_bot (X : A.C) (E : Env A) : base (⊥ : Subobject X) E = ⊥ :=
  Subobject.bot_tensor ..

lemma sup_plug (x y : Cell X E) (d : Alter F) :
    plug (x ⊔ y) d = plug x d ⊔ plug y d := by
  rw [plug, Subobject.sup_tensor, Subobject.push_sup]
  rfl

lemma plug_sup (x : Cell X E) (d c : Alter F) :
    plug x (d ⊔ c) = plug x d ⊔ plug x c := by
  rw [plug, Subobject.tensor_sup, Subobject.push_sup]
  rfl

lemma turn_sup (x y : Cell X E) (f : Rewire E F) :
    turn (x ⊔ y) f = turn x f ⊔ turn y f := Subobject.push_sup ..

lemma upL_sup (x y : Cell X E) (F : Env A) :
    upL (x ⊔ y) F = upL x F ⊔ upL y F := sup_plug x y _

lemma upR_sup (E : Env A) (x y : Cell X F) :
    upR E (x ⊔ y) = upR E x ⊔ upR E y := by
  rw [upR, upL_sup, turn_sup]; rfl

lemma front_sup (d c : Alter E) : front (d ⊔ c) = front d ⊔ front c :=
  Subobject.tensor_sup ..

lemma inf_plug [Bundle X] (x y : Cell X E) (d : Alter F) :
    plug (x ⊓ y) d = plug x d ⊓ plug y d := by
  rw [plug, inf_tensor, Subobject.push_inf]
  rfl

lemma plug_inf [Bundle X] (x : Cell X E) (d c : Alter F) :
    plug x (d ⊓ c) = plug x d ⊓ plug x c := by
  rw [plug, tensor_inf, Subobject.push_inf]
  rfl

lemma turn_inf (x y : Cell X E) (f : Rewire E F) :
    turn (x ⊓ y) f = turn x f ⊓ turn y f := Subobject.push_inf ..

lemma upL_inf (x y : Cell X E) (F : Env A) :
    upL (x ⊓ y) F = upL x F ⊓ upL y F := by
  rw [upL, plug, inf_tensor_top, Subobject.push_inf]
  rfl

lemma upR_inf (E : Env A) (x y : Cell X F) :
    upR E (x ⊓ y) = upR E x ⊓ upR E y := by
  rw [upR, upL_inf, turn_inf]; rfl

lemma front_inf (d c : Alter E) : front (d ⊓ c) = front d ⊓ front c :=
  tensor_inf ..

/-! Normalizing ranks and degrees removes environment dependence. -/

def μ (x : Cell X E) := vol x / mass E.obj

def δ (x : Cell X E) := (subdeg x - μ x * deg E.obj) / mass E.obj

lemma μ_mono : Monotone (μ (X := X) (E := E)) :=
  fun _ _ h => div_le_div_of_nonneg_right (vol_mono h) E.pos.le

lemma μ_sup_iff (x y : Cell X E) :
    μ (x ⊔ y) = μ y ↔ liftCut x ≤ liftCut y := by
  rw [μ, μ, div_left_inj' E.pos.ne', vol_sup_iff]

lemma μ_modular (x y : Cell X E) : μ (x ⊔ y) + μ (x ⊓ y) = μ x + μ y := by
  simp only [μ, ← add_div, vol_modular]

lemma δ_modular (x y : Cell X E) : δ (x ⊔ y) + δ (x ⊓ y) = δ x + δ y := by
  unfold δ
  rw [← add_div, ← add_div, sub_add_sub_comm, subdeg_modular, ← add_mul,
    μ_modular, add_mul, ← sub_add_sub_comm]

lemma μ_turn (x : Cell X E) (f : Rewire E F) : μ (turn x f) = μ x := by
  rw [μ, μ, turn, vol_push, mass_iso f.e]

lemma δ_turn (x : Cell X E) (f : Rewire E F) : δ (turn x f) = δ x := by
  rw [δ, δ, μ_turn, turn, subdeg_push_mono, mass_iso f.e, deg_iso f.e]

lemma μ_base (p : Subobject X) (E : Env A) : μ (base p E) = vol p := by
  rw [μ, base, box, vol_tensor, vol_top, mul_div_cancel_right₀ _ E.pos.ne']

lemma δ_base (p : Subobject X) (E : Env A) : δ (base p E) = subdeg p := by
  rw [δ, μ_base, base, box, subdeg_tensor_top, add_sub_cancel_left,
    mul_div_cancel_right₀ _ E.pos.ne']

lemma vol_front (d : Alter E) : vol (front d) = vol d := by
  rw [front, box, vol_tensor, vol_top, mass_unit, one_mul]

lemma subdeg_front (d : Alter E) : subdeg (front d) = subdeg d := by
  conv_rhs => rw [← back_front d, back, subdeg_push_mono]

lemma μ_front_one (d : Alter E) : μ (front d) = 1 ↔ vol d = mass E.obj := by
  rw [μ, vol_front, div_eq_one_iff_eq E.pos.ne']

lemma δ_front (d : Alter E) (h : μ (front d) = 1) :
    δ (front d) = (subdeg d - deg E.obj) / mass E.obj := by
  rw [δ, h, one_mul, subdeg_front]

lemma env_prod (E F : Env A) : (E ⊗ᵣ F).obj = E.obj ⊗ F.obj := rfl

lemma μ_upL (x : Cell X E) (F : Env A) : μ (upL x F) = μ x := by
  rw [μ, upL, plug, vol_push, vol_tensor, vol_top, env_prod, mass_tensor,
    mul_div_mul_right _ _ F.pos.ne']
  rfl

lemma δ_upL (x : Cell X E) (F : Env A) : δ (upL x F) = δ x := by
  rw [δ, μ_upL, upL, plug, subdeg_push_mono, subdeg_tensor_top, env_prod,
    mass_tensor, deg_tensor, δ]
  have := E.pos.ne'
  have := F.pos.ne'
  unfold μ vol
  field_simp
  ring

lemma μ_upR (E : Env A) (x : Cell X F) : μ (upR E x) = μ x := by
  rw [upR, μ_turn, μ_upL]

lemma δ_upR (E : Env A) (x : Cell X F) : δ (upR E x) = δ x := by
  rw [upR, δ_turn, δ_upL]

lemma μ_plug (x : Cell X E) (d : Alter F) (h : μ (front d) = 1) :
    μ (plug x d) = μ x := by
  rw [μ, plug, vol_push, vol_tensor, (μ_front_one d).mp h, env_prod, mass_tensor,
    mul_div_mul_right _ _ F.pos.ne']
  rfl

lemma δ_plug [Bundle X] (x : Cell X E) (d : Alter F) (h : μ (front d) = 1) :
    δ (plug x d) = δ x + μ x * δ (front d) := by
  rw [δ_front d h, δ, μ_plug _ _ h, plug, subdeg_push_mono, subdeg_tensor,
    show mass (d : A.C) = mass F.obj from (μ_front_one d).mp h, env_prod,
    mass_tensor, deg_tensor, δ]
  have := E.pos.ne'
  have := F.pos.ne'
  unfold μ vol
  field_simp
  ring

end Cell

end Realm

end BSD.P2.Wild

namespace BSD.P2.Wild

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology

universe u

namespace Realm

variable {A : Arith.{u}} {X Y : A.C}

local infixr:70 " ⊗ₛ " => Subobject.tensor

variable {E F G E' F' : Env A}

open Cell

/-- Internal directed error, requiring generic inclusion to give finite degree cost. -/
def ILE (x y : Cell X E) (r : ℝ) := GapLE x y (r * mass E.obj)

/-- Directed error in external product. Even a cell compared to itself has a
self-error: two copies on independent tensor factors needn't agree! -/
def XLE (x : Cell X E) (y : Cell X F) (r : ℝ) := ILE (upL x F) (upR E y) r

variable {r s : ℝ}

section Internal

variable {x y z x' y' : Cell X E}

lemma ile_iff : ILE x y r ↔ μ (x ⊔ y) = μ y ∧ δ (x ⊔ y) - δ y ≤ r := by
  rw [ILE, gapLE_def, ← μ_sup_iff, and_congr_right_iff]
  intro he
  rw [δ, δ, he, ← sub_div, sub_sub_sub_cancel_right, div_le_iff₀ E.pos]
  rfl

lemma ile_turn (f : Rewire E F) : ILE (turn x f) (turn y f) r ↔ ILE x y r := by
  rw [ILE, ILE, turn, turn, gapLE_push_mono_iff, mass_iso f.e]

lemma ile_upL (F : Env A) : ILE (upL x F) (upL y F) r ↔ ILE x y r := by
  simp only [ile_iff, ← upL_sup, μ_upL, δ_upL]

lemma ile_upR (F : Env A) : ILE (upR F x) (upR F y) r ↔ ILE x y r := by
  rw [upR, upR, ile_turn, ile_upL]

lemma ile_base (p q : Subobject X) (E : Env A) : ILE (base p E) (base q E) r ↔ GapLE p q r := by
  simp only [ile_iff, ← base_sup, μ_base, δ_base, vol_sup_iff, gapLE_def, dgap]

lemma ile_front {d c : Alter E} :
    ILE (front d) (front c) r ↔ GapLE d c (r * mass E.obj) := by
  conv_rhs => rw [← back_front d, ← back_front c, back, back, gapLE_push_mono_iff]
  rfl

namespace ILE

lemma gapLE (h : ILE x y r) : GapLE x y (r * mass E.obj) := h

lemma of_le (h : x ≤ y) : ILE x y 0 := by rw [ILE, zero_mul, gapLE_zero_iff]; exact h

lemma weaken (h : ILE x y r) (h' : r ≤ s) : ILE x y s :=
  h.gapLE.weaken (by gcongr; exact E.pos.le)

lemma nonneg (h : ILE x y r) : 0 ≤ r :=
  nonneg_of_mul_nonneg_left h.gapLE.nonneg E.pos

lemma trans (h : ILE x y r) (k : ILE y z s) : ILE x z (r+s) := by
  rw [ILE, add_mul]; exact h.gapLE.trans k.gapLE

lemma sup (h : ILE x y r) (k : ILE x' y' s) : ILE (x ⊔ x') (y ⊔ y') (r+s) := by
  rw [ILE, add_mul]; exact h.gapLE.sup k.gapLE

lemma inf (h : ILE x y r) (k : ILE x' y' s) : ILE (x ⊓ x') (y ⊓ y') (r+s) := by
  rw [ILE, add_mul]; exact h.gapLE.inf k.gapLE

lemma μ_le (h : ILE x y r) : μ x ≤ μ y :=
  (μ_mono le_sup_left).trans_eq (ile_iff.mp h).1

lemma δ_le (h : ILE x y r) (hm : μ x = μ y) : δ x - δ y ≤ r := by
  have t : liftCut y ≤ liftCut x :=
    (μ_sup_iff ..).mp (by rw [sup_comm, (ile_iff.mp h).1, hm])
  rw [δ, δ, hm, ← sub_div, sub_sub_sub_cancel_right, div_le_iff₀ E.pos]
  exact (subdeg_sub_le t).trans h.gapLE.le

lemma plug_bound [Bundle X] (h : ILE x y r) {d c : Alter F} (k : ILE (front d) (front c) s) :
    ILE (plug x d) (plug y c) (r + mass X * s) := by
  rw [ILE, plug, plug, gapLE_push_mono_iff, env_prod, mass_tensor]
  refine ((h.gapLE.tensor_right d).trans ((ile_front.mp k).tensor_left y)).weaken ?_
  calc
    _ ≤ (r * mass E.obj) * mass F.obj + (mass X * mass E.obj) * (s * mass F.obj) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (vol_le d) h.gapLE.nonneg
      · exact mul_le_mul_of_nonneg_right ((vol_le y).trans_eq (mass_tensor ..)) k.gapLE.nonneg
    _ = _ := by ring

end ILE

end Internal

section External
variable {x x' : Cell X E} {y y' : Cell X F} {z : Cell X G}

open Rewire

lemma xle_rev : XLE x y r ↔ ILE (upR F x) (upL y E) r := by
  rw [XLE, ← ile_turn (braid E F), turn_upR]
  rfl

lemma xle_turn_left (f : Rewire E E') : XLE (turn x f) y r ↔ XLE x y r := by
  conv_rhs => rw [XLE, ← ile_turn (f.wr F), upL_wr, upR_wr]
  rfl

lemma xle_turn_right (g : Rewire F F') : XLE x (turn y g) r ↔ XLE x y r := by
  conv_rhs => rw [xle_rev, ← ile_turn (g.wr E), upL_wr, upR_wr]
  exact xle_rev

lemma xle_upL_left (G : Env A) : XLE (upL x G) y r ↔ XLE x y r := by
  conv_rhs => rw [XLE, ← ile_upL G, ← ile_turn (swapR E F G), upL_swap, upR_swap]
  rfl

lemma xle_upL_right (G : Env A) : XLE x (upL y G) r ↔ XLE x y r := by
  conv_rhs => rw [xle_rev, ← ile_upL G, ← ile_turn (swapR F E G), upL_swap, upR_swap]
  exact xle_rev

lemma xle_upR_left (G : Env A) : XLE (upR G x) y r ↔ XLE x y r := by
  rw [upR, xle_turn_left, xle_upL_left]

lemma xle_upR_right (G : Env A) : XLE x (upR G y) r ↔ XLE x y r := by
  rw [upR, xle_turn_right, xle_upL_right]

lemma xle_base (p q : Subobject X) (E F : Env A) :
    XLE (base p E) (base q F) r ↔ GapLE p q r := by
  rw [XLE, upL_base, upR_base, ile_base]

lemma xle_front {d : Alter E} {c : Alter F} :
    XLE (front d) (front c) r ↔ GapLE (d ⊗ₛ ⊤) (⊤ ⊗ₛ c) (r * (mass E.obj * mass F.obj)) := by
  rw [XLE, upL_front, upR_front, ile_front, ← mass_tensor]
  rfl

namespace XLE

lemma ie (h : XLE x y r) : ILE (upL x F) (upR E y) r := h

lemma weaken (h : XLE x y r) (h' : r ≤ s) : XLE x y s := h.ie.weaken h'

lemma nonneg (h : XLE x y r) : 0 ≤ r := h.ie.nonneg

lemma μ_le (h : XLE x y r) : μ x ≤ μ y := by
  simpa only [μ_upL, μ_upR] using h.ie.μ_le

lemma δ_le (h : XLE x y r) (hm : μ x = μ y) : δ x - δ y ≤ r := by
  simpa only [δ_upL, δ_upR] using h.ie.δ_le (by rwa [μ_upL, μ_upR])

lemma sup (h : XLE x y r) (k : XLE x' y' s) : XLE (x ⊔ x') (y ⊔ y') (r+s) := by
  rw [XLE, upL_sup, upR_sup]
  exact h.ie.sup k.ie

lemma inf (h : XLE x y r) (k : XLE x' y' s) : XLE (x ⊓ x') (y ⊓ y') (r+s) := by
  rw [XLE, upL_inf, upR_inf]
  exact h.ie.inf k.ie

lemma of_ile (h : ILE x x' r) (k : XLE x' y s) : XLE x y (r+s) :=
  ((ile_upL F).mpr h).trans k.ie

lemma to_ile (h : XLE x y r) (k : ILE y y' s) : XLE x y' (r+s) :=
  h.ie.trans ((ile_upR E).mpr k)

lemma internal (h : XLE x x' r) (k : XLE x' x' s) : ILE x x' (r+s) :=
  (ile_upL E).mp <| h.ie.trans (xle_rev.mp k)

lemma trans (h : XLE x y r) (k : XLE y z s) : XLE x z (r+s) :=
  (xle_upL_left F).mp <| of_ile h.ie ((xle_upR_left E).mpr k)

lemma plug_bound [Bundle X] (h : XLE x y r) {d : Alter E'} {c : Alter F'}
    (k : XLE (front d) (front c) s) :
    XLE (plug x d) (plug y c) (r + mass X * s) := by
  rw [XLE, ← ile_turn (shuf ..), upL_shuf, upR_shuf]
  rw [XLE, upL_front, upR_front] at k
  exact h.ie.plug_bound k

end XLE

end External

section Sequence

abbrev Series (X : A.C) (E : ℕ → Env A) := ∀ i, Cell X (E i)

variable {E F G E' F' : ℕ → Env A}

def Almost (x : Series X E) (y : Series X F) := ∀ ε > 0, ∀ᶠ i in atTop, XLE (x i) (y i) ε

def Stable (x : Series X E) := ∀ ⦃a b : ℕ → ℕ⦄, Tendsto a atTop atTop → Tendsto b atTop atTop →
  Almost (fun i => x (a i)) (fun i => x (b i))

variable {x x' : Series X E} {y y' : Series X F} {z : Series X G}

lemma stable_iff : Stable x ↔ ∀ ε > 0, ∃ n, ∀ i ≥ n, ∀ j ≥ n, XLE (x i) (x j) ε := by
  constructor
  · intro h ε hε
    by_contra! H
    choose i hi j hj hbad using H
    obtain ⟨n, hn⟩ := (h (tendsto_atTop_mono hi tendsto_id)
      (tendsto_atTop_mono hj tendsto_id) ε hε).exists
    exact hbad n hn
  · intro h a b ha hb ε hε
    obtain ⟨n, hn⟩ := h ε hε
    filter_upwards [ha.eventually (eventually_ge_atTop n), hb.eventually (eventually_ge_atTop n)]
      with i hi hj using hn _ hi _ hj

lemma Stable.self (h : Stable x) : Almost x x := h tendsto_id tendsto_id

lemma Almost.trans (h : Almost x y) (k : Almost y z) : Almost x z := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with i hi ki
  exact (hi.trans ki).weaken (add_halves _).le

lemma Almost.sup (h : Almost x y) (k : Almost x' y') :
    Almost (fun i => x i ⊔ x' i) (fun i => y i ⊔ y' i) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with i hi ki
  exact (hi.sup ki).weaken (add_halves _).le

lemma Almost.inf (h : Almost x y) (k : Almost x' y') :
    Almost (fun i => x i ⊓ x' i) (fun i => y i ⊓ y' i) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with i hi ki
  exact (hi.inf ki).weaken (add_halves _).le

lemma Almost.subseq (h : Almost x y) {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) :
    Almost (fun i => x (a i)) (fun i => y (a i)) := fun _ he => ha.eventually (h _ he)

lemma Stable.transfer (h : Stable x) (k : Almost x y) (l : Almost y x) : Stable y :=
  fun _ _ ha hb => (l.subseq ha).trans ((h ha hb).trans (k.subseq hb))

lemma almost_internal (h : Almost x' x') :
    Almost x x' ↔ ∀ ε > 0, ∀ᶠ i in atTop, ILE (x i) (x' i) ε := by
  constructor
  · intro k ε hε
    filter_upwards [k _ (half_pos hε), h _ (half_pos hε)] with i ki hi
    exact (ki.internal hi).weaken (add_halves _).le
  · intro k ε hε
    filter_upwards [k _ (half_pos hε), h _ (half_pos hε)] with i ki hi
    exact (hi.of_ile ki).weaken (add_halves _).le

lemma almost_base (p q : Subobject X) (E F : ℕ → Env A) :
    Almost (fun i => base p (E i)) (fun i => base q (F i)) ↔ p ≤ q := by
  simp only [Almost, xle_base, eventually_const]
  exact ⟨le_of_gapLE_eps, fun h _ hε => (GapLE.of_le h).weaken hε.le⟩

variable {d : ∀ i, Alter (E' i)} {c : ∀ i, Alter (F' i)}

lemma Almost.plug [Bundle X] (h : Almost x y)
    (k : Almost (fun i => front (d i)) (fun i => front (c i))) :
    Almost (fun i => plug (x i) (d i)) (fun i => plug (y i) (c i)) := by
  intro ε hε
  have hp : 0 < 1 + mass X := add_pos_of_pos_of_nonneg one_pos (mass_nonneg X)
  filter_upwards [h _ (div_pos hε hp), k _ (div_pos hε hp)] with i hi ki
  exact (hi.plug_bound ki).weaken (by rw [← one_add_mul, mul_div_cancel₀ _ hp.ne'])

lemma Stable.plug [Bundle X] (h : Stable x) (k : Stable (fun i => front (d i))) :
    Stable (fun i => plug (x i) (d i)) := fun _ _ ha hb => (h ha hb).plug (k ha hb)

end Sequence

end Realm

end BSD.P2.Wild

end OAI.NumberTheory.BirchSwinnertonDyer
