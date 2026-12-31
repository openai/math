module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
public import OAI.NumberTheory.Langlands.Ribbon.Tie.Wave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Current
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Brook
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Node.Stack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleDegree

/-! A spring is the integral choice of tree representatives via scaling.
Also: for generic arrows, `Stream` is existence of a representative
for normalized and scaled arrows. `exists_sound` gives generic motor data. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

def speed (c : Clock I) (i : I) : {x : ℝ // 0 < x} :=
  ⟨(c.n i : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr (c.pos i))⟩

abbrev ebb (A : Arith) (c : Clock I) (i : I) := A.scale (speed c i)
abbrev flow (A : Arith) (c : Clock I) (i : I) : TFun A.B (ebb A c i).B :=
  current A (speed c i)

/-- Scaled array representative for a tree. -/
abbrev pool (J : Ribbon A.B) (X : Tree c A) (i : I) :=
  flow A c i (X.stack J i)

structure Spring (J : Ribbon A.B) (p : Passage c.U (ebb A c) S) (F : Frame c S.B)
    extends Float J (flow A c) p F where
  leaf : Jug (flood c A) → S.B
  level (v) : Bridge p (pool J (.vert v)) (leaf v)

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}
namespace Spring
variable (b : Spring J p F)

abbrev bed (X : Tree c A) := (mask F b.leaf X).bundle

def over : (X : Tree c A) → Bridge p (pool J X) (b.bed X) :=
  Node.ind (motive := _) p.unit (fun a => b.bridge a.wire)
    b.level (fun _ _ l r => l.tensor r)

def drop (X : Tree c A) :
    Cord J (flow A c) p X.obj X.energy (b.bed X) where
  stack := X.stack J
  tie := X.tie J
  model := pool J X
  tether _ := .refl _ _
  bridge := b.over X

def brook : Brook J (flow A c) p F where
  toFloat := b.toFloat
  leaf := b.leaf
  drop := b.drop
  one := rfl
  hor _ := rfl
  pair X Y := by
    unfold drop Cord.pair
    congr 1
    funext i
    refine congrArg TFun.Tie.mk (IsoA.ext ?_)
    change aid _ = (aid (pool J X i) ⊗ₐ aid (pool J Y i)) ≫ₐ aid _
    simp

theorem drip (X Y : Tree c A) (f : Arr X.obj Y.obj) :
    b.brook.drip (X := X) (Y := Y) f = (b.over X).mor (b.over Y)
      (fun i => (flow A c i).map ((X.tie J i).nor (Y.tie J i) (f i))) := by
  unfold Brook.drip Cord.send
  refine congrArg ((b.over X).mor (b.over Y)) ?_
  funext i
  change aid _ ≫ₐ
    (flow A c i).map ((X.tie J i).nor (Y.tie J i) (f i)) ≫ₐ aid _ = _
  rw [Mor.aid_seq, Mor.seq_aid]

end Spring

theorem fits_flow {X : A.Bundle} {r : ℝ} (i : I)
    (h : FitsBand X (r * c.timer.N i)) :
    FitsBand (flow A c i X) r := by
  change FitsBand (X.scale _) _
  have cancel : (speed c i : ℝ) * (r * c.timer.N i) = r := by
    change (c.n i : ℝ)⁻¹ * (r * (c.n i : ℝ)) = r
    rw [mul_comm r, ← mul_assoc, inv_mul_cancel₀, one_mul]
    exact (Nat.cast_pos.mpr (c.pos i)).ne'
  have nonneg : (0 : EReal) ≤ ((speed c i : ℝ) : EReal) := by
    exact_mod_cast (speed c i).2.le
  refine ⟨cancel ▸ mul_nonneg (speed c i).2.le h.1, ⟨?_, ?_⟩⟩
  · intro Y
    erw [X.scale_d, X.scale_deg]
    refine (mul_le_mul_of_nonneg_left (h.2.lower Y) nonneg).trans ?_
    rw [← EReal.coe_mul, mul_sub, ← mul_assoc, mul_neg, cancel]
    exact le_rfl
  · intro Y
    erw [X.scale_d]
    refine (mul_le_mul_of_nonneg_left (h.2.upper Y) nonneg).trans ?_
    rw [← EReal.coe_mul, ← mul_assoc, cancel]
    exact le_rfl

theorem ui_fits {U : UFrame I} {R : I → Arith} {X : ∀ i, (R i).Bundle} {r : ℝ}
    (rank : ∃ k, ∀ᶠ i in U.f, (X i).rank ≤ k)
    (h : ∀ᶠ i in U.f, FitsBand (X i) r) : UI U X where
  rank := rank
  upper ε he := ⟨r, h.mono fun i hi => iSup_le fun Y => by
    simp only [List.map_nil, List.sum_nil, EReal.coe_zero, add_zero]
    refine ((add_le_add (hi.2.upper Y) (le_refl (-_)))).trans ?_
    rw [← sub_eq_add_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith⟩
  lower ε he := ⟨r, h.mono fun i hi => iSup_le fun Y => by
    simp only [List.map_nil, List.sum_nil, EReal.coe_zero, add_zero]
    refine (add_le_add (hi.2.lower Y) (le_refl (-_))).trans ?_
    rw [← sub_eq_add_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith⟩

theorem fits_tip [BandAPI A] (j : J.Valid) (v : Jug (flood c A)) :
    ∃ r, ∀ᶠ i in c.U.f, FitsBand (pool J (.vert v) i) r := by
  obtain ⟨r, hr⟩ := v.ok.2
  refine ⟨r, hr.mono fun i hi => fits_flow i ?_⟩
  have hn : FitsBand (J.bun (v.energy i)) 0 :=
    ⟨le_rfl, by rw [neg_zero]; exact (j.neutral _).slopesIn⟩
  have h := BandAPI.fits_tensor hi hn
  rw [add_zero] at h
  exact h

theorem ui_tip [BandAPI A] (j : J.Valid) (v : Jug (flood c A)) :
    UI c.U (pool J (.vert v)) := by
  obtain ⟨r, hr⟩ := fits_tip j v
  refine ui_fits ?_ hr
  obtain ⟨m, _, hm⟩ := v.ok.1
  refine ⟨m+1, (hm.eventually (gt_mem_nhds (show m < m+1 by linarith))).mono ?_⟩
  intro i hi
  change len A.G
    ((v.val i).gen ⊗ₒ (J.bun (v.energy i)).gen) ≤ _
  rw [len_tObj]
  change _ * (J.bun _).rank ≤ _
  rw [j.rank]
  exact le_of_lt hi

theorem spring_exists [BandAPI A] (j : J.Valid)
    (l : Float J (flow A c) p F) : Nonempty (Spring J p F) :=
  ⟨⟨l, fun _ => p.lim (ui_tip j _), fun _ => p.bridge _⟩⟩

namespace Spring
/-- For generic arrow families, wave puts in shelf coordinates with
the ribbon spectator. -/
abbrev sea (J : Ribbon A.B) (X Y : Tree c A)
    (f : ∀ i, Mor (A.gen (X.obj i)) (A.gen (Y.obj i))) (i) :
    Mor (Bundle.gen (pool J X i)) (Bundle.gen (pool J Y i)) :=
  (X.tie J i).wave (Y.tie J i) (f i)

variable [BandAPI A] {W : Set A.Place} (b : Spring J p F)
def Sound (g : Gush W b.brook) : Prop :=
  ∀ (X Y : Arbor c (genKit W)) (f : Arr X.obj Y.obj), SafeMap X Y f →
    (b.over X).GenMor (b.over Y) (sea J X Y (fun i => (f i).val)) (g.send X Y f)

local notation "Tr" => Arbor c (genKit W)

abbrev reaches (X Y : Tr) (f : Arr X.obj Y.obj)
    (g : Mor (S.gen (b.bed X)) (S.gen (b.bed Y))) : Prop :=
  (b.over X).GenMor (b.over Y) (sea J X Y (fun i => (f i).val)) g

def Stream (W : Set A.Place) : Prop :=
  ∀ (X Y : Arbor c (genKit W)) (f : Arr X.obj Y.obj), SafeMap X Y f →
    ∃ g, b.reaches X Y f g

private def cast (X Y : Tr) (f : Arr X.obj Y.obj) :
    Mor (S.gen (b.bed X)) (S.gen (b.bed Y)) :=
  Classical.epsilon (b.reaches X Y f)

private theorem cast_eq {X Y : Tr} {f} {g} (h : b.reaches X Y f g) :
    b.cast X Y f = g := by
  have he : ∃ g', b.reaches X Y f g' := ⟨_, h⟩
  exact Bridge.GenMor.unique (Classical.epsilon_spec he) h

variable (h : b.Stream W)

include h
private theorem reaches_cast (X Y : Tr) {f} (hf : SafeMap X Y f) :
    b.reaches X Y f (b.cast X Y f) :=
  Classical.epsilon_spec (h X Y f hf)

theorem exists_sound : ∃ g : Gush W b.brook, b.Sound g := by
  refine ⟨⟨b.cast, ?_, ?_, ?_, ?_, ?_⟩, fun X Y _ hf => b.reaches_cast h X Y hf⟩
  · intro X Y f _
    apply b.cast_eq
    erw [b.drip]
    refine (Bridge.GenMor_mor ..).congr (.of_forall fun i => ?_)
    exact ((X.tie J i).wave_map (Y.tie J i) (f i)).symm
  · intro X Y f g hf eq
    symm
    apply b.cast_eq
    refine (b.reaches_cast h X Y hf).congr (eq.mono fun i e => ?_)
    unfold sea
    beta_reduce
    rw [e]
  · intro X Y f g hf hg
    apply b.cast_eq
    refine ((b.reaches_cast h X Y hf).add (b.reaches_cast h X Y hg)).congr
      (.of_forall fun i => ?_)
    exact ((X.tie J i).wave_add ..).symm
  · intro X Y Z f g hf hg
    apply b.cast_eq
    refine ((b.reaches_cast h X Y hf).seq (b.reaches_cast h Y Z hg)).congr
      (.of_forall fun i => ?_)
    exact ((X.tie J i).wave_seq (Y.tie J i) (Z.tie J i) (congrFun hf.1 i) _ _).symm
  · intro X Y Z P f g hf hg
    apply b.cast_eq
    refine ((b.reaches_cast h X Y hf).tMap (b.reaches_cast h Z P hg)).congr
      (.of_forall fun i => ?_)
    exact ((X.tie J i).wave_pair (Z.tie J i) (Y.tie J i) (P.tie J i)
      (congrFun hf.1 i) (congrFun hg.1 i) _ _).symm

end Spring
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
