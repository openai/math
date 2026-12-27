module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Station
public import Mathlib.Topology.UniformSpace.Matrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Ambient.Site

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

/-!
# Pad

The Pad space is the closure of the finite-temperature, quantitatively
localized locus.
-/

open CAT Labels _root_.Filter Filter Topology Set

namespace World

variable {S : World} {I : Span}

section

variable {α β : Type} [Finite α] [Finite β]

namespace Ambient

lemma site_stable : W.Stable (site S I α) := by
  exact site_stable_Impl

lemma empty_mem_site : ∀ [IsEmpty α] (x : S.Ambient I α), x ∈ site S I α := by
  exact empty_mem_site_Impl

lemma ten_site : ∀ {x y}, x ∈ site S I α → y ∈ site S I β →
    x.ten y ∈ site S I (α ⊕ β) := by
  exact ten_site_Impl

lemma perm_site : ∀ (e : α ≃ β) {x}, x ∈ site S I α →
    x.perm e ∈ site S I β := by
  exact perm_site_Impl

lemma head_site : ∀ {x}, x ∈ site S I (α ⊕ β) → x.head ∈ site S I α := by
  exact head_site_Impl

lemma tail_site : ∀ {x}, x ∈ site S I (α ⊕ β) → x.tail ∈ site S I β := by
  exact tail_site_Impl

instance : W.Stable (site S I α) := site_stable
instance : MixClosed (site S I α) := site_stable.mix
instance : CompleteSpace (site S I α) := site_stable.closed.completeSpace_coe

end Ambient

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Ambient

def Pad (S : World) (I : Span) (α : Type) [Finite α] : Type 1 :=
  site S I α

namespace Pad

instance : MetricSpace (S.Pad I α) := inferInstanceAs (MetricSpace (site S I α))

instance : CAT0 (S.Pad I α) := inferInstanceAs (CAT0 (site S I α))
instance : CompleteSpace (S.Pad I α) := inferInstanceAs (CompleteSpace (site S I α))
instance : WSpace (S.Pad I α) := inferInstanceAs (WSpace (site S I α))

def val (x : S.Pad I α) : S.Ambient I α := x.1

abbrev view (b : α → Band) (x : S.Pad I α) : S.Sky (Labels b) :=
  x.val.view b

def Cool (x : S.Pad I α) (K h : ℝ) : Prop := x.val.Cool K h

def Warm (x : S.Pad I α) (K h : ℝ) : Prop := x.val.Warm K h

def Local (x : S.Pad I α) : Prop := ∃ K, x.Cool K 0 ∧ x.Warm K 0

/-- Length; meaningful on Local. -/
def len (x : S.Pad I α) : ℝ :=
  limUnder atTop fun b : α → Band => (x.view b).netLen I

def ten (x : S.Pad I α) (y : S.Pad I β) : S.Pad I (α ⊕ β) :=
  ⟨x.val.ten y.val, ten_site x.2 y.2⟩

def perm (e : α ≃ β) (x : S.Pad I α) : S.Pad I β :=
  ⟨x.val.perm e, perm_site e x.2⟩

def head (x : S.Pad I (α ⊕ β)) : S.Pad I α :=
  ⟨x.val.head, head_site x.2⟩

def tail (x : S.Pad I (α ⊕ β)) : S.Pad I β :=
  ⟨x.val.tail, tail_site x.2⟩

/-- Representation by finite bands, respecting caps. -/
structure Approx (x : S.Pad I α) {b : ℕ → α → Band}
    (X : ∀ n, S.Sky (Labels (b n))) : Prop extends x.val.Conv X where
  bounded : ∀ᶠ n in atTop, (X n).BoundedBy I

/-- Representation respecting uniform tail rates (for lengths). -/
structure Rated (x : S.Pad I α) {b : ℕ → α → Band}
    (X : ∀ n, S.Sky (Labels (b n))) : Prop extends Approx x X where
  rate : ∃ K, ∀ᶠ n in atTop, (X n).Cool I.lo K 0 ∧ (X n).Warm I.hi K 0

instance [IsEmpty α] : Nonempty (S.Pad I α) :=
  ⟨⟨S.step I α 0, empty_mem_site _⟩⟩

instance [IsEmpty α] : Subsingleton (S.Pad I α) :=
  inferInstanceAs (Subsingleton (site S I α))

lemma isometry_val : Isometry (val (S:=S) (I:=I) (α:=α)) :=
  Isometry.of_dist_eq (fun _ _ => rfl)

@[ext] lemma ext {x y : S.Pad I α} (h : x.val = y.val) : x = y :=
  isometry_val.injective h

lemma preserves_val : W.Preserves (val (S:=S) (I:=I) (α:=α)) :=
  W.preserves_subtype

@[simp] lemma dist_val (x y : S.Pad I α) : dist x.val y.val = dist x y := rfl

@[simp] lemma val_mix (t : ℝ) (x y : S.Pad I α) :
    (mix t x y).val = mix t x.val y.val :=
  isometry_val.catMix ..

@[simp] lemma val_perm (e : α ≃ β) (x : S.Pad I α) :
    (x.perm e).val = x.val.perm e := rfl

@[simp] lemma val_ten (x : S.Pad I α) (y : S.Pad I β) :
    (x.ten y).val = x.val.ten y.val := rfl

@[simp] lemma val_head (x : S.Pad I (α ⊕ β)) : x.head.val = x.val.head := rfl
@[simp] lemma val_tail (x : S.Pad I (α ⊕ β)) : x.tail.val = x.val.tail := rfl

lemma Cool.mono {K h K' h' : ℝ} {x : S.Pad I α}
    (hx : x.Cool K h) (hk : K ≤ K') (hh : h' ≤ h) : x.Cool K' h' :=
  Ambient.Cool.mono hx hk hh

lemma Warm.mono {K h K' h' : ℝ} {x : S.Pad I α}
    (hx : x.Warm K h) (hk : K ≤ K') (hh : h ≤ h') : x.Warm K' h' :=
  Ambient.Warm.mono hx hk hh

lemma dense_local : Dense {x : S.Pad I α | x.Local} := by
  change Dense {x : site S I α | Pad.Local x}
  intro x
  rw [closure_subtype]
  apply closure_mono _ x.2
  rintro y ⟨hy,K,hk⟩
  exact ⟨⟨y,mem_site hy hk.1 hk.2⟩, ⟨K,hk⟩, rfl⟩

lemma isometry_perm (e : α ≃ β) : Isometry (perm (S:=S) (I:=I) e) :=
  fun x y => Ambient.isometry_perm e x.val y.val

@[simp] lemma dist_perm (e : α ≃ β) (x y : S.Pad I α) : dist (x.perm e) (y.perm e) = dist x y :=
  (isometry_perm e).dist_eq ..

lemma preserves_perm (e : α ≃ β) : W.Preserves (perm (S:=S) (I:=I) e) :=
  W.Preserves.of_emb preserves_val isometry_val
    ((Ambient.preserves_perm e).comp preserves_val)

lemma dist_sq_ten (x : S.Pad I α) (y : S.Pad I β)
    (u : S.Pad I α) (v : S.Pad I β) :
    dist (x.ten y) (u.ten v)^2 = dist x u ^ 2 + dist y v ^ 2 :=
  Ambient.dist_sq_ten x.val y.val u.val v.val

lemma isTensor : IsTensor (ten (S:=S) (I:=I) (α:=α) (β:=β)) := ⟨dist_sq_ten⟩

lemma preserves_ten : W.Preserves₂ (ten (S:=S) (I:=I) (α:=α) (β:=β)) :=
  W.Preserves₂.of_emb preserves_val isometry_val
    (Ambient.preserves_ten.pre preserves_val preserves_val)

variable {γ δ : Type} [Finite γ] [Finite δ]

@[simp] lemma perm_refl (x : S.Pad I α) : x.perm (Equiv.refl α) = x :=
  ext (Ambient.perm_refl x.val)

lemma perm_trans (e : α ≃ β) (f : β ≃ γ) (x : S.Pad I α) :
    x.perm (e.trans f) = (x.perm e).perm f :=
  ext (Ambient.perm_trans e f x.val)

variable (x : S.Pad I α) (y : S.Pad I β)

lemma ten_swap :
    (x.ten y).perm (Equiv.sumComm _ _) = y.ten x :=
  ext (Ambient.ten_swap x.val y.val)

lemma ten_assoc (z : S.Pad I γ) :
    ((x.ten y).ten z).perm (Equiv.sumAssoc _ _ _) = x.ten (y.ten z) :=
  ext (Ambient.ten_assoc x.val y.val z.val)

lemma perm_sumCongr (e : α ≃ γ) (f : β ≃ δ) :
    (x.ten y).perm (e.sumCongr f) = (x.perm e).ten (y.perm f) :=
  ext (Ambient.perm_sumCongr x.val y.val e f)

@[simp] lemma ten_empty_left [IsEmpty α] :
    (x.ten y).perm (Equiv.emptySum _ _) = y :=
  ext (Ambient.ten_empty_left x.val y.val)

@[simp] lemma ten_empty_right [IsEmpty β] :
    (x.ten y).perm (Equiv.sumEmpty _ _) = x :=
  ext (Ambient.ten_empty_right x.val y.val)

@[simp] lemma dist_ten_left (y' : S.Pad I β) :
    dist (x.ten y) (x.ten y') = dist y y' :=
  (isTensor.isometry_right x).dist_eq ..

@[simp] lemma dist_ten_right (x' : S.Pad I α) :
    dist (x.ten y) (x'.ten y) = dist x x' :=
  (isTensor.isometry_left y).dist_eq ..

lemma ten_eq_ten {x x' : S.Pad I α} {y y' : S.Pad I β} :
    x.ten y = x'.ten y' ↔ x = x' ∧ y = y' :=
  ⟨isTensor.injective, by rintro ⟨rfl,rfl⟩; rfl⟩

variable {x y}

lemma perm_inj (e : α ≃ β) {x' : S.Pad I α} :
    x.perm e = x'.perm e ↔ x = x' :=
  (isometry_perm e).injective.eq_iff

lemma dist_congr (e : α ≃ β) {x' : S.Pad I α} {y' : S.Pad I β}
    (h : x.perm e = y) (h' : x'.perm e = y') : dist x x' = dist y y' := by
  rw [← h, ← h', dist_perm]

@[simp] lemma perm_symm_perm (e : α ≃ β) (x : S.Pad I α) :
    (x.perm e).perm e.symm = x := by simp [← perm_trans]

@[simp] lemma perm_perm_symm (e : α ≃ β) (y : S.Pad I β) :
    (y.perm e.symm).perm e = y := by simp [← perm_trans]

lemma perm_eq_iff (e : α ≃ β) (x : S.Pad I α) (y : S.Pad I β) :
    x.perm e = y ↔ x = y.perm e.symm := by constructor <;> rintro rfl <;> simp

lemma perm_mix (e : α ≃ β) (t : ℝ) (x x' : S.Pad I α) :
    (mix t x x').perm e = mix t (x.perm e) (x'.perm e) :=
  (isometry_perm e).catMix ..

lemma ten_mix (t : ℝ) (x x' : S.Pad I α) (y y' : S.Pad I β) :
    (mix t x x').ten (mix t y y') = mix t (x.ten y) (x'.ten y') :=
  isTensor.map_mix ..

end Pad

def padUnit (S : World) (I : Span) : S.Pad I Empty := Classical.ofNonempty

def padSystem (S : World) (I : Span) : Dance.System Dance.axes where
  Pt a := S.Pad I a.X
  unit := S.padUnit I
  put := Pad.perm
  ten := Pad.ten
  put_id := Pad.perm_refl
  put_put _ _ _ := (Pad.perm_trans ..).symm
  natural _ _ _ _ := Pad.perm_sumCongr ..
  assoc := Pad.ten_assoc
  swap := Pad.ten_swap
  left x := Pad.ten_empty_left _ x

instance : Dance.Chart (S.Pad I α) (S.padSystem I) ⟨α⟩ where
  check := rfl

end

namespace Pad

/-!
Linear action, via the exactly viewable (staggered lattice) case,
continuous extension of block shears, then Weyl element.
-/

section

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def exactGrid (g : Matrix α α ℝ) : S.Pad I α → S.Pad I α :=
  haveI : Nonempty (S.Pad I α → S.Pad I α) := ⟨id⟩
  Classical.epsilon fun f => ∀ {b c} (h : FitsBands g b c) x,
    (f x).view c = (x.view b).perm h.map

def lowerGate :
    Matrix β α ℝ → S.Pad I (α ⊕ β) → S.Pad I (α ⊕ β) :=
  haveI : Nonempty (S.Pad I (α ⊕ β) → S.Pad I (α ⊕ β)) := ⟨id⟩
  Classical.epsilon fun p =>
    Continuous (Function.uncurry p) ∧
    ∀ {f r}, GridIso (shearMatrix f) r r → p f = exactGrid (shearMatrix f)

def upperGate (f : Matrix α β ℝ) (z : S.Pad I (α ⊕ β)) : S.Pad I (α ⊕ β) :=
  ((z.perm (Equiv.sumComm ..)).lowerGate f).perm (Equiv.sumComm ..)

def reflectGate (g : Matrix α α ℝ) (z : S.Pad I (α ⊕ α)) : S.Pad I (α ⊕ α) :=
  ((z.upperGate g).lowerGate (-(g⁻¹))).upperGate g

opaque packaged (g : Matrix α α ℝ) (x : S.Pad I α) :
    {y // y = if g.det = 0 then x else ((x.ten x).reflectGate g).head} :=
  ⟨_,rfl⟩

/-- Real GL action (identity fallback on singular matrices). -/
def act (g : Matrix α α ℝ) (x : S.Pad I α) : S.Pad I α :=
  (packaged g x).val

lemma act_singular {g : Matrix α α ℝ} (h : g.det = 0) (x : S.Pad I α) :
    x.act g = x :=
  (packaged g x).property.trans (_root_.ite_eq_left h)

lemma act_eq_reflect {g : Matrix α α ℝ} (h : g.det ≠ 0) (x : S.Pad I α) :
    x.act g = ((x.ten x).reflectGate g).head :=
  (packaged g x).property.trans (_root_.ite_eq_right h)

end

def diffGate {α : Type} [Finite α] : S.Pad I (α ⊕ α) → S.Pad I (α ⊕ α) :=
  letI := Fintype.ofFinite α
  letI := Classical.typeDecidableEq α
  act (upperMatrix (-1))

/-- Lower comparator, difference quotient. -/
def low {α : Type} [Finite α] (x y : S.Pad I α) : S.Pad I α :=
  (x.ten y).diffGate.head

/-- Higher comparator, diagonal kernel. -/
def high {α : Type} [Finite α] (x y : S.Pad I α) : S.Pad I α :=
  (x.ten y).diffGate.tail

variable {α : Type} [f : Fintype α] [d : DecidableEq α]

lemma diffGate_eq (z : S.Pad I (α ⊕ α)) :
    z.diffGate = z.act (upperMatrix (-1)) := by
  unfold diffGate
  rw [Subsingleton.elim (Fintype.ofFinite α) f,
    Subsingleton.elim (Classical.typeDecidableEq α) d]

lemma low_eq (x y : S.Pad I α) :
    x.low y = ((x.ten y).act (upperMatrix (-1))).head := by rw [low,diffGate_eq]

lemma high_eq (x y : S.Pad I α) :
    x.high y = ((x.ten y).act (upperMatrix (-1))).tail := by rw [high,diffGate_eq]

end Pad
end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
