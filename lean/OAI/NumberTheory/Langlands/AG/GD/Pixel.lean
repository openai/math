module

public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.AG.SpaceRed

/-! # The lattice of invariant closed supports -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y} {K : GD Z}

@[ext] structure Pixel (G : GD X) where
  set : Set X.Pt
  closed : IsClosed set
  stable : G.Stable set

namespace Pixel

instance : PartialOrder (Pixel G) := .lift set fun _ _ h => Pixel.ext h

lemma le_iff {s t : Pixel G} : s ≤ t ↔ s.set ⊆ t.set := Iff.rfl

instance : DistribLattice (Pixel G) where
  sup s t := ⟨_,s.closed.union t.closed,s.stable.union t.stable⟩
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset
  inf s t := ⟨_,s.closed.inter t.closed,s.stable.inter t.stable⟩
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ := subset_inter
  le_sup_inf s t u := @le_sup_inf _ _ s.set t.set u.set

instance : BoundedOrder (Pixel G) where
  top := ⟨_,isClosed_univ,G.stable_univ⟩
  le_top _ := subset_univ _
  bot := ⟨_,isClosed_empty,G.stable_empty⟩
  bot_le _ := empty_subset _

@[simp] lemma set_sup (s t : Pixel G) : (s ⊔ t).set = s.set ∪ t.set := rfl
@[simp] lemma set_inf (s t : Pixel G) : (s ⊓ t).set = s.set ∩ t.set := rfl

@[simp] lemma set_top : (⊤ : Pixel G).set = Set.univ := rfl
@[simp] lemma set_bot : (⊥ : Pixel G).set = ∅ := rfl

variable (s : Pixel G)

abbrev space := (X.red s.set).space
abbrev inc : s.space ⟶ X := (X.red s.set).ι
abbrev gd := G.restrict s.inc
abbrev map : Map s.gd G s.inc := G.restrictMap s.inc

lemma range : Set.range (ptMap s.inc) = s.set := range_red _

lemma mem (p) : ptMap s.inc p ∈ s.set := s.range ▸ mem_range_self _

lemma reduced : Reduced s.space := reduced_red _

def lift (r : Reduced Y) {f : Y ⟶ X} (h : ∀ p, ptMap f p ∈ s.set) :
    Y ⟶ s.space :=
  (X.red s.set).lift f fun x => map_mem_red f (fun p _ => h p) (r x)

@[simp] lemma lift_inc (r : Reduced Y) {f : Y ⟶ X} (h : ∀ p, ptMap f p ∈ s.set) :
    s.lift r h ≫ s.inc = f := rfl

def liftMap (r : Reduced Y) {f : Y ⟶ X} (F : Map H G f)
    (h : ∀ p, ptMap f p ∈ s.set) :
    Map H s.gd (s.lift r h) := F.lift _ rfl

variable {f : Y ⟶ X} {g : Z ⟶ Y} (F : Map H G f) (D : Map K H g)

def pull : Pixel H :=
  ⟨_,s.closed.preimage (continuous_ptMap f), s.stable.preimage F⟩

@[simp] lemma set_pull : (s.pull F).set = ptMap f ⁻¹' s.set := rfl
@[simp] lemma pull_refl : s.pull (refl _) = s := by ext; simp
lemma pull_trans : s.pull (D.trans F) = (s.pull F).pull D := by ext; simp [ptMap_comp]

@[simp] lemma sup_pull (t) : (s ⊔ t).pull F = s.pull F ⊔ t.pull F := rfl
@[simp] lemma inf_pull (t) : (s ⊓ t).pull F = s.pull F ⊓ t.pull F := rfl
@[simp] lemma top_pull : pull ⊤ F = ⊤ := rfl
@[simp] lemma bot_pull : pull ⊥ F = ⊥ := rfl

lemma pull_mono {s t} (h : s ≤ t) : pull s F ≤ pull t F := Set.preimage_mono h

variable {s} {t : Pixel H}

lemma inc_mem {F : Map H G f} (h : t ≤ s.pull F) (p) :
    ptMap (t.inc ≫ f) p ∈ s.set := by
  rw [ptMap_comp]
  exact le_iff.mp h (t.mem p)

def send (h : t ≤ s.pull F) : t.space ⟶ s.space := s.lift t.reduced (inc_mem h)

def sends (h : t ≤ s.pull F) : Map t.gd s.gd (send F h) :=
  s.liftMap t.reduced (t.map.trans F) (inc_mem h)

@[simp] lemma send_inc (h : t ≤ s.pull F) :
    send F h ≫ s.inc = t.inc ≫ f := rfl

@[simp] lemma sends_map (h : t ≤ s.pull F) :
    (sends F h).trans s.map = t.map.trans F := rfl

lemma le_comp {F : Map H G f} {D : Map K H g} {u : Pixel K}
    (h : t ≤ s.pull F) (i : u ≤ t.pull D) :
    u ≤ s.pull (D.trans F) := by rw [pull_trans]; exact i.trans (pull_mono D h)

lemma send_comp {u : Pixel K} (h : t ≤ s.pull F) (i : u ≤ t.pull D) :
    send (D.trans F) (le_comp h i) = send D i ≫ send F h := rfl

lemma sends_comp {u : Pixel K} (h : t ≤ s.pull F) (i : u ≤ t.pull D) :
    sends (D.trans F) (le_comp h i) = (sends D i).trans (sends F h) := rfl

lemma send_refl (s : Pixel G) :
    send (refl _) s.pull_refl.ge = 𝟙 s.space := rfl

lemma sends_refl (s : Pixel G) :
    sends (refl _) s.pull_refl.ge = refl s.gd := rfl

end Pixel
end OAI.NumberTheory.Langlands.AG.GD
