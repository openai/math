module

public import OAI.NumberTheory.BSD.C09.Mask.Calculus
public import OAI.NumberTheory.BSD.C09.Star.Defs
public import OAI.NumberTheory.BSD.C08.Diag.Def
import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.C09.Rect

/-!
# Syntax of a probe with masks

Probe a star section with a list of mask constraint targets. Every edge
is a meet of rectangles.

Main calculation: when a fresh leaf constraint is painted into the mask
for a mesh cell, the probe is itself a probe on a larger star.

The calculations here are in the generic fiber.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09.Mask

open HeckeWeil.AR ShaFiniteness Stage Obj

variable {C : Stage}
variable {X Y Z X' Y' : C.Obj}

section
variable (e : X ≅ₒ Y)

private lemma iso_gc : GaloisConnection e.symm.hom.map e.hom.map := by
  intro u v
  exact ⟨fun h => (e.hom_symm_map u).ge.trans (e.hom.map_mono h),
    fun h => (e.symm.hom.map_mono h).trans (e.symm_hom_map v).le⟩

lemma iso_iInf [C.Full] {ι : Sort*} (f : ι → X.Cut) :
    e.hom.map (⨅ i, f i) = ⨅ i, e.hom.map (f i) :=
  (iso_gc e).u_iInf

lemma iso_inf (x y : X.Cut) :
    e.hom.map (x ⊓ y) = e.hom.map x ⊓ e.hom.map y :=
  (iso_gc e).u_inf

lemma iso_top : e.hom.map ⊤ = ⊤ := e.range_hom

lemma iso_len (x : X.Cut) : len (e.hom.map x) = len x :=
  Hom.len_map_of_injective e.injective x

end

variable [C.Tensor]

lemma iso_cross (e : X ≅ₒ X') (d : Y ≅ₒ Y') (x : X.Cut) (y : Y.Cut) :
    (e.tens d).hom.map (x.cross y) = (e.hom.map x).cross (d.hom.map y) :=
  Hom.map_cross_of_surjective e.surjective d.surjective x y

lemma iso_tens (e : X ≅ₒ X') (d : Y ≅ₒ Y') (x : X.Cut) (y : Y.Cut) :
    (e.tens d).hom.map (x ⊗ₛ y) = e.hom.map x ⊗ₛ d.hom.map y :=
  Hom.map_tens ..

def turn (X Y Z : C.Obj) : X ⊗ₒ Y ⊗ₒ Z ≅ₒ Y ⊗ₒ X ⊗ₒ Z :=
  ((X.assoc Y Z).symm.trans ((X.braid Y).tens (.refl Z))).trans (Y.assoc X Z)

lemma turn_left (x : X.Cut) :
    (turn X Y Z).hom.map (x ⊗ₛ ⊤) = ⊤ ⊗ₛ x ⊗ₛ ⊤ := by
  simp only [turn, Iso.trans_hom, Hom.comp_map, map_assoc_symm_tens_top,
    iso_tens, map_braid_tens, iso_top, map_assoc_tens]

def padR (Z : C.Obj) (x : (X ⊗ₒ Y).Cut) : (X ⊗ₒ Y ⊗ₒ Z).Cut :=
  (X.assoc Y Z).hom.map (x ⊗ₛ ⊤)

def padL (Z : C.Obj) (x : (X ⊗ₒ Y).Cut) : ((X ⊗ₒ Z) ⊗ₒ Y).Cut :=
  (Y.braid _).hom.map (padR Z ((X.braid Y).hom.map x))

lemma padR_cross (x : X.Cut) (y : Y.Cut) :
    padR Z (x.cross y) = x.cross (y ⊗ₛ ⊤) := by
  rw [padR, ← Cut.cross_bot, map_assoc_cross, Cut.cross_bot]

lemma padL_cross (x : X.Cut) (y : Y.Cut) :
    padL Z (x.cross y) = (x ⊗ₛ ⊤).cross y := by
  rw [padL, map_braid_cross, padR_cross, map_braid_cross]

private lemma assoc_symm_old (x : X.Cut) (z : Z.Cut) :
    (X.assoc Y Z).symm.hom.map (x.cross (⊤ ⊗ₛ z)) = (x ⊗ₛ ⊤).cross z := by
  rw [← Cut.bot_cross, map_assoc_symm_cross, Cut.cross_bot]

variable [C.Full] {G : PhaseGroup} {ι : Type}

/-- A diagonal-type constraint. Profile points from right to left. -/
def edge (p : Profile G) (s : Profile G → X.Cut) (K : Profile G → Y.Cut) :
    (X ⊗ₒ Y).Cut :=
  ⨅ F, ⨅ H, ⨅ (_ : p.Rect F H), (s H).cross (K F)

lemma edge_flip (p : Profile G) (s : Profile G → X.Cut) (K : Profile G → Y.Cut) :
    edge p s K = (Y.braid X).hom.map
      (⨅ F, ⨅ H, ⨅ (_ : p.Rect F H), (K F).cross (s H)) := by
  simp only [edge, iso_iInf, map_braid_cross]

def edges (s : ι → Profile G → X.Cut) (p : ι → Profile G) (K : Profile G → Y.Cut) :
    (X ⊗ₒ Y).Cut :=
  ⨅ i, edge (p i) (s i) K

def probe (s : ι → Profile G → X.Cut) (p : ι → Profile G) (M : X.Cut)
    (K : Profile G → Y.Cut) (m : Portion → Y.Cut) (P : Tags X.Cut) :
    (X ⊗ₒ Y).Cut :=
  (M ⊗ₛ ⊤) ⊓ edges s p K ⊓ P.inf (fun q x => x.cross (m q))

section

variable (s : ι → Profile G → X.Cut) (p : ι → Profile G) (M : X.Cut)
  (K : Profile G → Y.Cut) (m : Portion → Y.Cut) (P : Tags X.Cut)

lemma probe_top :
    probe s p M K (fun _ => ⊤) P = (M ⊗ₛ ⊤) ⊓ edges s p K := by
  simp [probe, Tags.inf]

/-- Probe ranks depend only on the constituent constraints up to isomorphism. -/
lemma probe_iso (e : X ≅ₒ X') (d : Y ≅ₒ Y')
    {s' : ι → Profile G → X'.Cut} {K' : Profile G → Y'.Cut} {m' : Portion → Y'.Cut}
    (hs : ∀ i H, e.hom.map (s i H) = s' i H)
    (hK : ∀ F, d.hom.map (K F) = K' F)
    (hm : ∀ q, d.hom.map (m q) = m' q) :
    len (probe s p M K m P) =
      len (probe s' p (e.hom.map M) K' m' (P.on e.hom.map)) := by
  rw [← iso_len (e.tens d)]
  simp only [probe, edges, edge, Tags.inf_on]
  simp only [iso_inf, iso_tens, iso_top, Tags.inf, iso_iInf, iso_cross, hs, hK, hm]

lemma probe_iso_right (d : Y ≅ₒ Y')
    {K' : Profile G → Y'.Cut} {m' : Portion → Y'.Cut}
    (hK : ∀ F, d.hom.map (K F) = K' F)
    (hm : ∀ q, d.hom.map (m q) = m' q) :
    len (probe s p M K m P) = len (probe s p M K' m' P) := by
  have hP : P.on X.id.map = P := by simp [Tags.on]
  simpa only [Iso.refl_hom, Hom.id_map, hP] using
    probe_iso s p M K m P (.refl X) d (s':=s) (by simp) hK hm

lemma probe_iso_left (e : X ≅ₒ X')
    {s' : ι → Profile G → X'.Cut}
    (hs : ∀ i H, e.hom.map (s i H) = s' i H) :
    len (probe s p M K m P) = len (probe s' p (e.hom.map M) K m (P.on e.hom.map)) :=
  probe_iso s p M K m P e (.refl Y) hs (by simp) (by simp)

end

private lemma edges_step (s : ι → Profile G → X.Cut) (p : ι → Profile G)
    (K : Profile G → Y.Cut) (j : Profile G → X.Cut) (q : Profile G) :
    edges (Sum.elim s (fun _ : Unit => j)) (Sum.elim p (fun _ => q)) K =
      edges s p K ⊓ edge q j K := by
  simp [edges, iInf_sum]

variable [C.TensorFlat] [C.TensorVol]

lemma tens_left_iInf {κ : Sort*} (f : κ → X.Cut) :
    (⨅ i, f i) ⊗ₛ (⊤ : Y.Cut) = ⨅ i, f i ⊗ₛ ⊤ :=
  (X.rect Y).left_iInf _

lemma cross_right_iInf {κ : Sort*} (x : X.Cut) (f : κ → Y.Cut) :
    x.cross (⨅ i, f i) = ⨅ i, x.cross (f i) :=
  (X.rect Y).cross_iInf_right _ _

lemma padR_iInf {κ : Sort*} (f : κ → (X ⊗ₒ Y).Cut) :
    padR Z (⨅ i, f i) = ⨅ i, padR Z (f i) := by
  simp only [padR, tens_left_iInf, iso_iInf]

lemma padL_iInf {κ : Sort*} (f : κ → (X ⊗ₒ Y).Cut) :
    padL Z (⨅ i, f i) = ⨅ i, padL Z (f i) := by
  simp only [padL, iso_iInf, padR_iInf]

lemma padR_edge (p : Profile G) (s : Profile G → X.Cut) (K : Profile G → Y.Cut) :
    padR Z (edge p s K) = edge p s (fun F => K F ⊗ₛ ⊤) := by
  simp only [edge, padR_iInf, padR_cross]

lemma padR_edges (s : ι → Profile G → X.Cut) (p : ι → Profile G)
    (K : Profile G → Y.Cut) :
    padR Z (edges s p K) = edges s p (fun F => K F ⊗ₛ ⊤) := by
  simp only [edges, padR_iInf, padR_edge]

lemma padL_edges (s : ι → Profile G → X.Cut) (p : ι → Profile G)
    (K : Profile G → Y.Cut) :
    padL Z (edges s p K) = edges (fun i H => s i H ⊗ₛ ⊤) p K := by
  simp only [edges, edge, padL_iInf, padL_cross]

private lemma assoc_fresh (p : Profile G)
    (J : Profile G → Y.Cut) (K : Profile G → Z.Cut) (x : X.Cut) :
    (X.assoc Y Z).symm.hom.map (x.cross (edge p J K)) =
      edge p (fun H => x.cross (J H)) K := by
  simp only [edge, cross_right_iInf, iso_iInf, map_assoc_symm_cross]

private lemma assoc_paint (m : Portion → Z.Cut) (P : Tags X.Cut) (ha : P.Apart)
    (J : Profile G → Y.Cut) (K : Profile G → Z.Cut) (c : Cell) (p : Profile G) :
    (X.assoc Y Z).symm.hom.map (P.inf fun q x =>
      x.cross (paint (fun r => ⊤ ⊗ₛ m r) c (edge p J K) q)) =
    edge p (fun H => (target c P).cross (J H)) K ⊓
      (P.on (fun x => x ⊗ₛ ⊤)).inf (fun q x => x.cross (m q)) := by
  change (X.assoc Y Z).symm.hom.map (P.cond (X.rect _) (paint _ c _)) = _
  rw [cond_paint _ _ _ _ ha, inf_comm, iso_inf, rect_cross, assoc_fresh, Tags.inf_on]
  simp only [Tags.cond, Tags.inf, rect_cross, iso_iInf, assoc_symm_old]

/-- Replace the coefficient object with its tensor product with a fresh leaf;
replace one mask ingredient (with tag targets) by an actual new arm. -/
lemma probe_paint (s : ι → Profile G → X.Cut) (p : ι → Profile G) (M : X.Cut)
    (K : Profile G → Z.Cut) (m : Portion → Z.Cut)
    (P : Tags X.Cut) (ha : P.Apart)
    (J : Profile G → Y.Cut) (c : Cell) (stamp : Profile G) :
    len (probe s p M (fun F => ⊤ ⊗ₛ K F)
      (paint (fun q => ⊤ ⊗ₛ m q) c (edge stamp J K)) P) =
    len (probe
      (Sum.elim (fun i H => s i H ⊗ₛ ⊤) (fun (_ : Unit) H => (target c P).cross (J H)))
      (Sum.elim p (fun _ => stamp)) (M ⊗ₛ ⊤) K m (P.on fun x => x ⊗ₛ ⊤)) := by
  rw [← iso_len (X.assoc Y Z).symm, probe, probe, edges_step, iso_inf, iso_inf,
    map_assoc_symm_tens_top, assoc_paint m P ha]
  simp only [edges, edge, iso_iInf, assoc_symm_old, inf_assoc]

end OAI.NumberTheory.BSD.C09.Mask

namespace OAI.NumberTheory.BSD.C09.Mask

open HeckeWeil.AR ShaFiniteness Stage Obj

variable {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}
variable {B : A.Bundle} {ι : Type}

structure Test (T : Kernel A G) (B : A.Bundle) (ι : Type) where
  s : Spokes T B ι
  p : ι → Profile G
  M : B.Cut
  P : Tags B.Cut

def Test.extend (t : Test T B ι) (c : Cell) (stamp : Profile G) :
    Test T (B ⊗ᵦ T.tape 1) (ι ⊕ Unit) where
  s := (t.s.whisker _).append (Spokes.last T B 1 (target c t.P))
  p := Sum.elim t.p (fun _ => stamp)
  M := t.M ⊗ₛ ⊤
  P := t.P.on fun x => x ⊗ₛ ⊤

/-- Provisional masks, together with an amplifier Q for the tapes. -/
structure Dye (T : Kernel A G) where
  Q : A.Bundle
  m (w : ℝ) (p : Portion) : (T.tape w ⊗ᵦ Q).Cut

namespace Dye

variable (d : Dye T)

def K (w : ℝ) (F : Profile G) : (T.tape w ⊗ᵦ d.Q).Cut := T.K w F ⊗ₛ ⊤

def read (w : ℝ) (t : Test T B ι) : ℝ :=
  len (probe t.s.arm t.p t.M (d.K w) (d.m w) t.P)

def blank (T : Kernel A G) : Dye T where
  Q := A.unit
  m _ _ := ⊤

def patch (c : Cell) (stamp : Profile G) : Dye T where
  Q := T.tape 1 ⊗ᵦ d.Q
  m w q := (turn _ _ _).symm.hom.map
    (paint (fun r => ⊤ ⊗ₛ d.m w r) c (edge stamp (T.K 1) (d.K w)) q)

lemma edge_eq (w : ℝ) (stamp : Profile G) :
    edge stamp (T.K 1) (d.K w) = padR d.Q.fiber
      (((T.tape w).fiber.braid _).hom.map (T.diag w T 1 stamp)) := by
  unfold Kernel.diag
  rw [← edge_flip, padR_edge]
  rfl

lemma blank_read (w : ℝ) (t : Test T B ι) :
    (blank T).read w t = len (t.s.sec w t.p t.M) := by
  unfold read
  refine (probe_iso_right _ _ _ _ _ _ (T.tape w).fiber.unitRight
    (K':=T.K w) (m':=fun _ => ⊤) (fun _ => map_unitRight_tens ..) (fun _ => iso_top _)).trans ?_
  rw [probe_top]
  rfl

lemma patch_read (c : Cell) (stamp : Profile G) (w : ℝ) (t : Test T B ι)
    (ha : t.P.Apart) :
    (d.patch c stamp).read w t = d.read w (t.extend c stamp) := by
  exact (probe_iso_right _ _ _ _ _ _
    (turn (T.tape w).fiber (T.tape 1).fiber d.Q.fiber)
    (fun F => turn_left (T.K w F)) (fun _ => Iso.hom_symm_map ..)).trans
    (probe_paint t.s.arm t.p t.M (d.K w) (d.m w) t.P ha (T.K 1) c stamp)

lemma patch_pattern (c : Cell) (stamp : Profile G) (w : ℝ) (h : Pattern (d.m w)) :
    Pattern ((d.patch c stamp).m w) :=
  (((h.map (fun x => ⊤ ⊗ₛ x) (fun _ _ => Cut.tens_inf ..) Cut.top_tens_top).paint c _).map
    (turn _ _ _).symm.hom.map (iso_inf _) (iso_top _))

/-- Reading with one tag (target bottom), no arms, and test object rank
one, gives just the mask length. -/
lemma read_single [IsEmpty ι] (hB : B.rank = 1) (w : ℝ) (q : Portion)
    (s : Spokes T B ι) (p : ι → Profile G) :
    d.read w ⟨s, p, ⊤, [(q,⊥)]⟩ = len (d.m w q) := by
  have h : len (⊤ : B.Cut) = 1 := hB
  simp only [read, probe, edges, iInf_of_empty, Cut.top_tens_top, inf_top_eq,
    Tags.inf_cons, Tags.inf_nil, Cut.bot_cross, top_inf_eq, Cut.len_tens, h, one_mul]

end Dye

def mesh (T : Kernel A G) (stamp : Cell → Profile G) (l : List Cell) : Dye T :=
  l.foldr (fun c d => d.patch c (stamp c)) (.blank T)

lemma mesh_pattern (T : Kernel A G) (stamp : Cell → Profile G)
    (l : List Cell) (w : ℝ) : Pattern ((mesh T stamp l).m w) := by
  induction l with
  | nil => exact Pattern.top
  | cons c _ ih => exact Dye.patch_pattern _ c _ w ih

end OAI.NumberTheory.BSD.C09.Mask
