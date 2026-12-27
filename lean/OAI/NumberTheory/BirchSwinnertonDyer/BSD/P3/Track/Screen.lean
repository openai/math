module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Blend

/-!
Abstracting sections with one root pinned and a coherent phase partition.
Here: mixed images across a partition, and complementarity for stamp
approximants.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat
open scoped Cut

structure Screen (p : Nat.Primes) (I : Type) (C : Type*) [Category* C] [Abelian C] where
  ref : Pole
  b : ℝ
  scale : ℝ
  V : Root I ⥤ C
  read (D : Root I) (n : ℕ) : Partition (V.obj D) (PhaseBlock p n)

namespace Screen
variable {p : Nat.Primes} {I : Type} {C : Type*} [Category* C] [Abelian C]
variable (F : Screen p I C)
section
variable {D E : Root I} {n m : ℕ}

def inc (h : D ≤ E) := F.V.map (homOfLE h)

def down (D : Root I) (x : Cut (Root I)) :=
  F.inc (sub_le_self D x.property)

/-- Decreased subobject. -/
def dec (D : Root I) (x : Cut (Root I)) :=
  imageSubobject (F.down D x)

/-- Event part of a decrease. -/
def slice (D : Root I) (B : PhaseBlock p n) (x : Cut (Root I)) :=
  (F.read D n).part B (F.dec D x)

/-- Mixed decrease. -/
def mix (D : Root I) (x : PhaseBlock p n → Cut (Root I)) :=
  (F.read D n).blend fun B => F.dec D (x B)

end
section

variable [Finite I]

class Shuttle : Prop where
  pos : 0 < F.b
  natural {D E n} (h : D ≤ E) (B) :
    (F.read D n).e B ≫ F.inc h = F.inc h ≫ (F.read E n).e B
  absorb_left {m n} (D) (h : n ≤ m) (B : PhaseBlock p m) :
    (F.read D n).e (B.lower h) ≫ (F.read D m).e B = (F.read D m).e B
  absorb_right {m n} (D) (h : n ≤ m) (B : PhaseBlock p m) :
    (F.read D m).e B ≫ (F.read D n).e (B.lower h) = (F.read D m).e B
  mono_stamp (D i x) : Mono (F.down D (stamp i x))
  mono_plain (D a) : Mono (F.down D (sprout a))
  compl_aux {D i a r x} (hx : Good p a x)
      (h : Fits (shapeZ D - bar i a)) (e : a + r = (shapeZ D).1 i) :
    IsCompl (F.dec D (stamp i x)) (F.dec D (stamp i (aux r)))

export Shuttle (pos natural absorb_left absorb_right mono_stamp mono_plain compl_aux)
end

variable {D E : Root I} {n m : ℕ}

@[simp] theorem inc_refl (D) : F.inc (le_refl D) = 𝟙 _ := F.V.map_id _

theorem inc_comp (h : D ≤ E) {D'} (k : E ≤ D') :
    F.inc h ≫ F.inc k = F.inc (h.trans k) :=
  (F.V.map_comp _ _).symm

theorem dec_eq (h : D ≤ E) (x) (e : E - x.val = D) :
    F.dec E x = imageSubobject (F.inc h) := by subst D; rfl

@[simp] theorem dec_zero (D) : F.dec D 0 = ⊤ := by
  rw [F.dec_eq (le_refl D) _ (by simp), F.inc_refl, ← Subobject.push_top, Subobject.push_id]

theorem push_dec (h : D ≤ E) (y) (e : E - y.val = D) (x) :
    (F.dec D x).push (F.inc h) = F.dec E (y + x) := by
  conv_lhs => unfold dec down
  rw [← Subobject.image_comp, inc_comp]
  exact (F.dec_eq _ _ (by rw [Nonneg.coe_add, ← sub_sub, e])).symm

theorem down_dec (D) (y x) :
    (F.dec (D - y.val) x).push (F.down D y) = F.dec D (y + x) :=
  F.push_dec _ _ rfl _

theorem dec_anti (D) : Antitone (F.dec D) := by
  intro x y h
  obtain ⟨z,rfl⟩ := exists_add_of_le h
  rw [← F.down_dec]
  exact Subobject.push_le_image ..

theorem slice_anti (D) (B : PhaseBlock p n) : Antitone (F.slice D B) :=
  fun _ _ h => (F.read _ _).part_mono _ (F.dec_anti D h)

theorem mix_anti (D) : Antitone (F.mix (n := n) D) :=
  fun _ _ h => (F.read _ _).blend_mono (fun B => F.dec_anti D (h B))

theorem slice_le_mix (D) (x : PhaseBlock p n → Cut (Root I)) (B : PhaseBlock p n) :
    F.slice D B (x B) ≤ F.mix D x :=
  (F.read D n).part_le_blend B (fun B => F.dec D (x B))

theorem mix_le (D) {x : PhaseBlock p n → Cut (Root I)} {S}
    (h : ∀ B, F.slice D B (x B) ≤ S) : F.mix D x ≤ S :=
  (F.read _ _).blend_le h

variable [Finite I] [F.Shuttle]

theorem dec_stable (D n x) : (F.read D n).Stable (F.dec D x) :=
  (F.read D n).stable_image (F.read _ n) _ (F.natural _)

@[simp] theorem mix_const (D n x) : F.mix (n := n) D (fun _ => x) = F.dec D x :=
  (F.read D n).blend_const (F.dec_stable _ _ _)

theorem push_slice (h : D ≤ E) (y) (e : E - y.val = D) (B : PhaseBlock p n) (x) :
    (F.slice D B x).push (F.inc h) = F.slice E B (y + x) := by
  unfold slice
  rw [(F.read _ _).push_part _ _ (F.natural h), F.push_dec h y e]

theorem down_slice (D y) (B : PhaseBlock p n) (x) :
    (F.slice (D - y.val) B x).push (F.down D y) = F.slice D B (y + x) :=
  F.push_slice _ _ rfl ..

theorem push_mix (h : D ≤ E) (y) (e : E - y.val = D) (x : PhaseBlock p n → Cut (Root I)) :
    (F.mix D x).push (F.inc h) = F.mix E (fun B => y + x B) := by
  unfold mix
  rw [(F.read _ _).push_blend _ _ (F.natural h)]
  simp_rw [F.push_dec h y e]

theorem down_mix (D y) (x : PhaseBlock p n → Cut (Root I)) :
    (F.mix (D - y.val) x).push (F.down D y) = F.mix D (fun B => y + x B) :=
  F.push_mix _ _ rfl _

theorem mix_raise (h : n ≤ m) (D) (x : PhaseBlock p n → Cut (Root I)) :
    F.mix D (fun B : PhaseBlock p m => x (B.lower h)) = F.mix D x :=
  (F.read D n).blend_refine (F.read D m) (fun B => B.lower h)
    (F.absorb_left D h) (F.absorb_right D h)
    (fun B => F.dec D (x B)) (fun _ => F.dec_stable _ _ _)

variable {i : I} {a r : ℝ} {x : Stamp}

omit [Finite I] in
theorem fit_aux {s : Shape I} (ha : 0 ≤ a)
    (h : Fits (s - bar i a)) (e : a + r = s.1 i) :
    0 ≤ r ∧ Fits s ∧ Fits (s - bar i r) ∧ Fits (s - bar i a - bar i r) := by
  have hf := h.restore (fits_bar i ha)
  refine ⟨by linarith [bar_le h], hf, hf.sub_bar (by linarith), ?_⟩
  rw [sub_sub, ← map_add, e]
  exact hf.sub_bar le_rfl

def oneAxis (D) (i : I) (X : PhaseBlock p n → Stamp) :=
  F.mix D fun B => stamp i (X B)

def someBlock (p : Nat.Primes) (n) : PhaseBlock p n :=
  PhaseBlock.of n 0 (Phase.of p ⟨0,1⟩).place ⟨le_rfl, Phase.period_pos _⟩

variable {X : PhaseBlock p n → Stamp}

theorem compl_oneAxis (hx : ∀ B, Good p a (X B)) (h : Fits (shapeZ D - bar i a))
    (e : a + r = (shapeZ D).1 i) :
    IsCompl (F.oneAxis D i X) (F.dec D (stamp i (aux r))) := by
  have k (B) := F.compl_aux (hx B) h e
  rw [← F.mix_const D n (stamp i (aux r)), oneAxis, mix, mix]
  constructor
  · exact (F.read D n).disjoint_blend fun B =>
      (k B).disjoint.mono (F.dec_stable D n _ B) (F.dec_stable D n _ B)
  · rw [codisjoint_iff, ← Partition.blend_sup]
    simp_rw [fun B => (k B).sup_eq_top]
    exact (F.read D n).blend_const (F.read D n).stable_top

end Screen
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
