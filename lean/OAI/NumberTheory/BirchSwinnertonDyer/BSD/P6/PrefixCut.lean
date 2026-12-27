module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixStatic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Functors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# The archimedean objects of finite prefixes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

open Log

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
variable {I : Type*} {W : C} {b : PBase W I}

abbrev PBase.arch (b : PBase W I) : Arch W I where
  u := b.u
  S i := (b.S i).toSubring

lemma PFormat.cut_size {x : I → RList} {u : I → ℝ} (hx : PFormat u x) (d : PLevel u) :
    MSize u (d.shape x) :=
  mSize_iff.mpr (hx.moderate d d.moderate)

namespace PCat

variable {X Y Z : PCat b}

lemma Hom.floor_cut_good (f : X ⟶ Y) (d e : PLevel b.u) :
    b.arch.ctrl.Good (f.floor.cut d e) :=
  ⟨Y.format.cut_size e, X.format.cut_size d, fun _ _ _ => f.floor_supported ..,
    (f.floor_weight.reindex (PCoord.ofCut d e)).mono (PCoord.poly_ofCut d e)⟩

lemma cut_floor_mul (f : X ⟶ Y) (g : Y ⟶ Z) {e k : PLevel b.u}
    (hg : g.floor.Respects e k) (d : PLevel b.u) :
    g.floor.cut e k * f.floor.cut d e = (f ≫ g).floor.cut d k := by
  rw [hg.cut_mul, floor_comp]


lemma cut_floor_left (f : X ⟶ Y) {e k : PLevel b.u} (h : k ≤ e) (d : PLevel b.u) :
    Y.e.cut e k * f.floor.cut d e = f.floor.cut d k := by
  rw [(Y.e.respects_of_depth Y.depth h).cut_mul, f.e_floor]

lemma cut_floor_right (f : X ⟶ Y) {d e : PLevel b.u} (h : d ≤ e) (k : PLevel b.u) :
    f.floor.cut e k * X.e.cut d e = f.floor.cut d k := by
  rw [f.floor.cut_mul_right_of_depth X.e X.depth h, f.floor_e]

/-- The exact Arch object cut at a given level (inclusive prefix). -/
@[instance_reducible] def cut (X : PCat b) (d : PLevel b.u) : b.arch.Cat where
  n := d.shape X.l
  e := X.e.cut d d
  good := Hom.floor_cut_good (𝟙 X) d d
  idem := Control.Rel.of_eq (C := b.arch.ctrl)
    (X.format.cut_size d) (X.format.cut_size d) (cut_floor_right (𝟙 X) le_rfl d)

/-- Compress the constant coefficient to finite prefixes. -/
def Hom.cut (f : X ⟶ Y) (d e : PLevel b.u) :
    X.cut d ⟶ Y.cut e :=
  Proj.Hom.mk _ (f.floor_cut_good d e)
    (.of_eq (Y.cut e).size (X.cut d).size (cut_floor_right f le_rfl e))
    (.of_eq (Y.cut e).size (X.cut d).size (cut_floor_left f le_rfl d))

@[simp] lemma mat_cut (f : X ⟶ Y) (d e : PLevel b.u) :
    (f.cut d e).mat = f.floor.cut d e := rfl


/-- Comparison (projection or inclusion). -/
def cutπ (X : PCat b) (d e : PLevel b.u) : X.cut d ⟶ X.cut e :=
  Hom.cut (𝟙 X) d e

@[simp] lemma mat_cutπ (X : PCat b) (d e : PLevel b.u) :
    (X.cutπ d e).mat = X.e.cut d e := rfl

@[simp] lemma cutπ_self (X : PCat b) (d : PLevel b.u) :
    X.cutπ d d = 𝟙 _ := rfl

@[simp] lemma cut_id (X : PCat b) (d e : PLevel b.u) :
    Hom.cut (𝟙 X) d e = X.cutπ d e := rfl

variable {d e k : PLevel b.u}

lemma cut_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hg : g.floor.Respects e k) :
    (f ≫ g).cut d k = f.cut d e ≫ g.cut e k :=
  Proj.Hom.ext (cut_floor_mul f g hg d).symm

@[reassoc] lemma cut_cutπ (f : X ⟶ Y) (h : k ≤ e) :
    f.cut d e ≫ Y.cutπ e k = f.cut d k :=
  Proj.Hom.ext (cut_floor_left f h d)

@[reassoc] lemma cutπ_cut (f : X ⟶ Y) (h : d ≤ e) :
    X.cutπ d e ≫ f.cut e k = f.cut d k :=
  Proj.Hom.ext (cut_floor_right f h k)

@[reassoc] lemma cutπ_cut_of_respects (f : X ⟶ Y) (hf : f.floor.Respects e k) :
    X.cutπ d e ≫ f.cut e k = f.cut d k := by
  rw [cutπ, ← cut_comp _ _ hf, Category.id_comp]


@[reassoc] lemma cutπ_cutπ (X : PCat b) (h : k ≤ e) :
    X.cutπ d e ≫ X.cutπ e k = X.cutπ d k :=
  cut_cutπ (𝟙 X) h

@[reassoc] lemma cutπ_cutπ' (X : PCat b) (h : d ≤ e) :
    X.cutπ d e ≫ X.cutπ e k = X.cutπ d k :=
  cutπ_cut (𝟙 X) h

@[reassoc] lemma cutπ_split (X : PCat b) (h : d ≤ e) :
    X.cutπ d e ≫ X.cutπ e d = 𝟙 _ := by rw [cutπ_cutπ _ h, cutπ_self]

lemma cutπ_epi (X : PCat b) (h : e ≤ d) : IsSplitEpi (X.cutπ d e) :=
  ⟨⟨⟨_, cutπ_split X h⟩⟩⟩

lemma cutπ_mono (X : PCat b) (h : d ≤ e) : IsSplitMono (X.cutπ d e) :=
  ⟨⟨⟨_, cutπ_split X h⟩⟩⟩

@[simp] lemma cut_zero : (0 : X ⟶ Y).cut d e = 0 := rfl
@[simp] lemma cut_add (f g : X ⟶ Y) : (f+g).cut d e = f.cut d e + g.cut d e := rfl
@[simp] lemma cut_neg (f : X ⟶ Y) : (-f).cut d e = -f.cut d e := rfl
@[simp] lemma cut_sub (f g : X ⟶ Y) : (f-g).cut d e = f.cut d e - g.cut d e := rfl

end PCat


variable {J : Type*} {c : PBase W J} {r : J → I}

abbrev PLevel.reindex (d : PLevel b.u) (hr : b.CanReindex c r) : PLevel c.u :=
  d.pull r hr.param


omit [CostLinear ℝ C] in
lemma PBase.CanReindex.arch (hr : b.CanReindex c r) :
    Reindex b.arch.ctrl r c.arch.ctrl :=
  (b.arch.rePull r).trans
    ((b.arch.pull r).weaken c.arch hr.param hr.supp (by intro h; cases h))

namespace PCat
variable (hr : b.CanReindex c r)

lemma reindex_cut (X : PCat b) (d : PLevel b.u) :
    hr.arch.functor.obj (X.cut d) = ((reindex hr).obj X).cut (d.reindex hr) := rfl

lemma reindex_cut_map {X Y : PCat b} (f : X ⟶ Y) (d e : PLevel b.u) :
    hr.arch.functor.map (f.cut d e) =
      ((reindex hr).map f).cut (d.reindex hr) (e.reindex hr) := rfl

lemma reindex_cutπ (X : PCat b) (d e : PLevel b.u) :
    hr.arch.functor.map (X.cutπ d e) =
      ((reindex hr).obj X).cutπ (d.reindex hr) (e.reindex hr) := rfl

end PCat
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
