module

public import OAI.NumberTheory.BSD.C06.Match.Pair
public import OAI.NumberTheory.BSD.C06.Match.BundleEdge
public import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.Wire
import OAI.NumberTheory.BSD.C06.Split.CellAction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Match

open ShaFiniteness Stage Obj HeckeWeil.AR

section

variable {C : Stage} [C.Tensor] {b c X Y : C.Obj}

def carry (Y : C.Obj) (U : (b ⊗ₒ X).Cut) : (b ⊗ₒ (X ⊗ₒ Y)).Cut :=
  (b.assoc X Y).hom.map (U ⊗ₛ ⊤)

def carryL (X : C.Obj) (V : (b ⊗ₒ Y).Cut) : (b ⊗ₒ (X ⊗ₒ Y)).Cut :=
  (b.id ⊗ₕ (Y.braid X).hom).map (carry X V)

private theorem carry_map (e : b ⟶ₒ c) (Y : C.Obj) (U : (b ⊗ₒ X).Cut) :
    carry Y ((e ⊗ₕ X.id).map U) = (e ⊗ₕ (X ⊗ₒ Y).id).map (carry Y U) := by
  have t := congrArg (·.map (U ⊗ₛ ⊤)) (assoc_nat e X.id Y.id)
  simp [Hom.comp_map] at t
  exact t

theorem edge23_carry (U : (c ⊗ₒ X).Cut) (Y b : C.Obj) :
    (carry Y U).edge23 b = carry Y (U.edge23 b) := by
  rw [Cut.edge23, ← Iso.symm_hom_map (b.assoc c (X ⊗ₒ Y)) (carry Y (U.edge23 b))]
  congr 1
  rw [carry, carry, ← Hom.comp_map, ← pentagon]
  simp [Hom.comp_map, Cut.edge23]

theorem edge13_carry (U : (b ⊗ₒ X).Cut) (Y c : C.Obj) :
    (carry Y U).edge13 c = carry Y (U.edge13 c) := by
  rw [Cut.edge13, Cut.edge13, Iso.tens_hom, Iso.refl_hom,
    Iso.tens_hom, Iso.refl_hom, carry_map, edge23_carry]

theorem assoc_carryL (V : (b ⊗ₒ Y).Cut) (X : C.Obj) :
    (b.assoc X Y).symm.hom.map (carryL X V) = V.edge13 X := by
  have w : (b.assoc X Y).symm.hom ∘ₒ (b.id ⊗ₕ (Y.braid X).hom) ∘ₒ (b.assoc Y X).hom =
      ((X.braid b).tens (.refl Y)).hom ∘ₒ (X.assoc b Y).symm.hom ∘ₒ
      ((b ⊗ₒ Y).braid X).hom := by string_diagram
  rw [carryL, carry, ← Hom.comp_map (b.id ⊗ₕ _), ← Hom.comp_map, w,
    Hom.comp_map, Hom.comp_map, map_braid_tens]
  rfl

theorem swap_carry (U : (b ⊗ₒ X).Cut) (c Y : C.Obj) :
    (interchange b c X Y).hom.map (carry Y (U.edge13 c)) = U ⊗ₛ ⊤ := by
  have w : (interchange b c X Y).hom ∘ₒ ((b ⊗ₒ c).assoc X Y).hom =
      ((b ⊗ₒ X).assoc c Y).hom ∘ₒ
      (((b.assoc X c).symm.hom ∘ₒ (b.id ⊗ₕ (c.braid X).hom) ∘ₒ (b.assoc c X).hom) ⊗ₕ Y.id) := by
    unfold interchange
    string_diagram
  rw [carry, ← Hom.comp_map, w, Hom.comp_map, Hom.map_tens, Hom.comp_map,
    Hom.comp_map, ← assoc_carryL, Iso.hom_symm_map, carryL,
    ← Hom.comp_map (b.id ⊗ₕ _), Hom.tens_comp_tens, braid_braid, Hom.id_comp,
    id_tens_id, Hom.id_map, carry, Iso.symm_hom_map, map_assoc_tens,
    Hom.id_map, Cut.top_tens_top]

theorem swap_carryL (V : (c ⊗ₒ Y).Cut) (b X : C.Obj) :
    (interchange b c X Y).hom.map (carryL X (V.edge23 b)) = ⊤ ⊗ₛ V := by
  have w : (interchange b c X Y).hom ∘ₒ ((b ⊗ₒ c).id ⊗ₕ (Y.braid X).hom) =
      ((c ⊗ₒ Y).braid (b ⊗ₒ X)).hom ∘ₒ (interchange c b Y X).hom ∘ₒ
      ((b.braid c).hom ⊗ₕ (Y ⊗ₒ X).id) := by
    unfold interchange
    string_diagram
  rw [carryL, ← Hom.comp_map, w, Hom.comp_map, Hom.comp_map, ← carry_map]
  change ((c ⊗ₒ Y).braid (b ⊗ₒ X)).hom.map
    ((interchange c b Y X).hom.map (carry X (V.edge13 b))) = ⊤ ⊗ₛ V
  rw [swap_carry, map_braid_tens]

end

namespace Pair

variable {A : AC} [A.Tensor] (p : Pair A)

structure Side where
  bg : A.Bundle
  s : A.Bundle
  neutral : s.Neutral
  rank : s.rank = 1
  link (X : A.Bundle) : s.tensLeft.Link (bg ⊗ᵦ X) (p.d ⊗ᵦ X)
  cyl (X : A.Bundle) : (bg ⊗ᵦ X).Cut → (p.d ⊗ᵦ X).Cut
  rel (X U) : (link X).fiber.relCut U (cyl X U)
  natural (X Y : A.Bundle) (f : X.fiber ⟶ₒ Y.fiber) :
    (link X).fiber.relHom (link Y).fiber (bg.fiber.id ⊗ₕ f) (p.d.fiber.id ⊗ₕ f)
  old (X : A.Bundle) (U : X.Cut) : cyl X (⊤ ⊗ₛ U) = ⊤ ⊗ₛ U
  cyl_carry (X Y : A.Bundle) (U) :
    cyl (X ⊗ᵦ Y) (carry Y.fiber U) = carry Y.fiber (cyl X U)
  compress_good (h : p.Scales) (X U) (h₁ : p.Inv X (cyl X U))
    (r : (bg ⊗ᵦ X).Good U) (n : ℕ) :
    len (p.compress X (cyl X U) n) = p.zoom.scale n * len U

@[implicit_reducible] def B : p.Side where
  bg := p.b
  s := p.c
  neutral := p.neutral_c
  rank := p.rank_c
  link X := p.b.link13 p.c X
  cyl _ U := U.edge13 p.c.fiber
  rel _ U := U.rel_edge13 p.c.fiber
  natural X Y f := by
    simpa only [id_tens_id] using! link13_rel_tens p.c.fiber p.b.fiber.id f
  old X U := by
    simp [Cut.edge13, Cut.edge23]
  cyl_carry _ _ _ := edge13_carry ..
  compress_good h := h.sideB

@[implicit_reducible] def C : p.Side where
  bg := p.c
  s := p.b
  neutral := p.neutral_b
  rank := p.rank_b
  link X := p.b.link23 p.c X
  cyl _ U := U.edge23 p.b.fiber
  rel _ U := U.rel_edge23 p.b.fiber
  natural X Y f := by
    simpa only [id_tens_id] using! link23_rel_tens p.b.fiber p.c.fiber.id f
  old X U := by
    simp [Cut.edge23]
  cyl_carry _ _ _ := edge23_carry ..
  compress_good h := h.sideC

namespace Side

variable {p} (t : p.Side) (X Y : A.Bundle)

def iso : t.s ⊗ᵦ (t.bg ⊗ᵦ X) ≅ᵦ p.d ⊗ᵦ X :=
  (t.s.tensLeftLink _).change (t.link X)

theorem cyl_eq (U) : t.cyl X U = (t.iso X).fiber.hom.map (⊤ ⊗ₛ U) := by
  have h := (t.s.tensLeftLink _).fiber.change_cut (t.link X).fiber U
  have r := t.s.fiber.tensLeft.root_cut U
  rw [tensLeft_cut] at r
  have r' : (t.s.tensLeftLink _).fiber.cut U = ⊤ ⊗ₛ U := r
  rw [r', (t.rel X U).eq] at h
  exact h.symm

theorem len_cyl (U) : len (t.cyl X U) = len U := by
  rw [cyl_eq, Hom.len_map_of_injective (t.iso X).fiber.injective, Cut.len_top_tens,
    show t.s.fiber.vol = 1 from t.rank, one_mul]

theorem cyl_inf (U V) : t.cyl X (U ⊓ V) = t.cyl X U ⊓ t.cyl X V :=
  (t.rel X _).unique ((t.rel X U).inf (t.rel X V))

theorem cyl_map (f : X.fiber ⟶ₒ Y.fiber) (U) :
    t.cyl Y ((t.bg.fiber.id ⊗ₕ f).map U) = (p.d.fiber.id ⊗ₕ f).map (t.cyl X U) :=
  (t.rel Y _).unique ((t.natural X Y f).map (t.rel X U))

theorem cyl_comap (f : X.fiber ⟶ₒ Y.fiber) (V) :
    t.cyl X ((t.bg.fiber.id ⊗ₕ f).comap V) = (p.d.fiber.id ⊗ₕ f).comap (t.cyl Y V) :=
  (t.rel X _).unique ((t.natural X Y f).comap (t.rel Y V))

theorem cyl_carryL (V) :
    t.cyl (X ⊗ᵦ Y) (carryL X.fiber V) = carryL X.fiber (t.cyl Y V) :=
  (t.cyl_map (Y ⊗ᵦ X) (X ⊗ᵦ Y) (Y.fiber.braid X.fiber).hom _).trans
    (congrArg _ (t.cyl_carry Y X V))

theorem continuous_cyl : Continuous (t.cyl X) := by
  refine (Isometry.of_dist_eq fun U V => ?_).continuous
  simp only [dist_eq_d1, d1_eq, gap, ← cyl_inf, len_cyl]

end Side

/-! ## Invariant cuts and compression -/

variable (X Y : A.Bundle)

theorem mask_eq (n) : p.mask X n = ((p.e n).left X.fiber).yes :=
  (Cell.yes_left ..).symm

theorem compress_inf (U V) (n) :
    p.compress X (U ⊓ V) n = p.compress X U n ⊓ p.compress X V n := by
  unfold compress
  rw [inf_inf_inf_comm U (p.mask X n), inf_idem]

theorem continuous_compress (n) : Continuous (fun U => p.compress X U n) :=
  continuous_id.inf continuous_const

theorem inv_old (U : X.Cut) : p.Inv X (⊤ ⊗ₛ U) :=
  fun u _ => u.preserves_top.left U

theorem closed_inv : IsClosed {U | p.Inv X U} := by
  unfold Inv
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun _ =>
    Cell.isClosed_preserves.preimage (continuous_const.prodMk continuous_id)

private theorem intertwine (f : X.fiber ⟶ₒ Y.fiber) (u : Cell p.d.Cut) :
    (u.left X.fiber).Intertwines (p.d.fiber.id ⊗ₕ f) (u.left Y.fiber) :=
  Cell.Intertwines.left (by simp [Cell.intertwines_iff]) f

/-- Invariant cuts close after compression. -/
structure Close (U V : (p.d ⊗ᵦ X).Cut) : Prop where
  left : p.Inv X U
  right : p.Inv X V
  near : p.zoom.Near (p.compress X U) (p.compress X V)

variable {p X} {U V U' V' : (p.d ⊗ᵦ X).Cut}

namespace Inv

theorem inf (h : p.Inv X U) (k : p.Inv X V) : p.Inv X (U ⊓ V) :=
  fun u hu => (h u hu).inf (k u hu)

theorem map (h : p.Inv X U) (f : X.fiber ⟶ₒ Y.fiber) :
    p.Inv Y ((p.d.fiber.id ⊗ₕ f).map U) :=
  fun u hu => (p.intertwine X Y f u).preserves_map (h u hu)

theorem comap (h : p.Inv X U) (f : Y.fiber ⟶ₒ X.fiber) :
    p.Inv Y ((p.d.fiber.id ⊗ₕ f).comap U) :=
  fun u hu => (p.intertwine Y X f u).preserves_comap (h u hu)

theorem carry (h : p.Inv X U) :
    p.Inv (X ⊗ᵦ Y) (carry Y.fiber U) := by
  intro u hu
  have g := ((u.left X.fiber).left Y.fiber).intertwines_iso (p.d.fiber.assoc _ _)
  rw [Cell.left_left_assoc] at g
  exact g.preserves_map ((h u hu).left ⊤)

theorem compress_map (h : p.Inv X U) (f : X.fiber ⟶ₒ Y.fiber) (n) :
    p.compress Y ((p.d.fiber.id ⊗ₕ f).map U) n =
      (p.d.fiber.id ⊗ₕ f).map (p.compress X U n) := by
  rw [compress, compress, mask_eq, mask_eq]
  exact ((p.intertwine X Y f _).map_inf_yes (h _ (p.mem_pool n))).symm

theorem self (h : p.Inv X U) : p.Close X U U := ⟨h,h,.of_eq fun _ => rfl⟩

end Inv

private theorem compress_comap (f : Y.fiber ⟶ₒ X.fiber) (n) :
    p.compress Y ((p.d.fiber.id ⊗ₕ f).comap U) n =
      (p.d.fiber.id ⊗ₕ f).comap (p.compress X U n) ⊓ p.mask Y n := by
  rw [compress, compress, mask_eq, mask_eq, Hom.comap_inf, inf_assoc]
  congr 1
  symm
  rw [inf_eq_right]
  exact (Hom.gc ..).mp (p.intertwine Y X f _).1

private theorem compress_carry (n) :
    p.compress (X ⊗ᵦ Y) (carry Y.fiber U) n =
      carry Y.fiber (p.compress X U n) := by
  rw [compress, compress, carry, carry, Cut.inf_tens, (p.d.fiber.assoc X.fiber Y.fiber).embed.inf,
    mask, mask, map_assoc_tens, Cut.top_tens_top]

private theorem dist_carry :
    dist (carry Y.fiber U) (carry Y.fiber V) ≤ Y.rank * dist U V := by
  rw [carry, carry]
  apply (Hom.dist_map_le ..).trans_eq
  simp only [dist_eq_d1, d1_eq_sub, ← Cut.sup_tens, ← Cut.inf_tens, Cut.len_tens_top]
  rw [mul_comm Y.rank, ← sub_mul]; rfl

namespace Close

variable (h : p.Close X U V)
include h

theorem inf (k : p.Close X U' V') : p.Close X (U ⊓ U') (V ⊓ V') :=
  ⟨h.left.inf k.left, h.right.inf k.right,
    (h.near.inf k.near).congr (p.compress_inf X U U') (p.compress_inf X V V')⟩

theorem map (f : X.fiber ⟶ₒ Y.fiber) :
    p.Close Y ((p.d.fiber.id ⊗ₕ f).map U) ((p.d.fiber.id ⊗ₕ f).map V) := by
  refine ⟨h.left.map Y f, h.right.map Y f, h.near.via 1 fun i => ?_⟩
  rw [h.left.compress_map Y, h.right.compress_map Y, one_mul]
  exact Hom.dist_map_le ..

theorem comap (f : Y.fiber ⟶ₒ X.fiber) :
    p.Close Y ((p.d.fiber.id ⊗ₕ f).comap U) ((p.d.fiber.id ⊗ₕ f).comap V) := by
  refine ⟨h.left.comap Y f, h.right.comap Y f, h.near.via 1 fun i => ?_⟩
  rw [compress_comap Y (X := X), compress_comap Y (X := X), one_mul]
  exact (dist_inf_right_le ..).trans (Hom.dist_comap_le ..)

theorem carry : p.Close (X ⊗ᵦ Y) (carry Y.fiber U) (carry Y.fiber V) := by
  refine ⟨h.left.carry Y, h.right.carry Y, h.near.via Y.rank fun i => ?_⟩
  rw [compress_carry, compress_carry]
  exact dist_carry Y

theorem carryL : p.Close (Y ⊗ᵦ X) (carryL Y.fiber U) (carryL Y.fiber V) :=
  (h.carry Y).map _ _

end Close

/-! ## Matched cuts -/

variable (p X)

theorem matches_iff (W Z) :
    p.Matches X W Z ↔ p.Close X (p.B.cyl X W) (p.C.cyl X Z) :=
  ⟨fun h => ⟨h.invB,h.invC,h.near⟩, fun h => ⟨h.left,h.right,h.near⟩⟩

theorem matched_iff (W) :
    p.Matched X W ↔ ∃ Z, p.Close X (p.B.cyl X W) (p.C.cyl X Z) :=
  exists_congr fun _ => p.matches_iff ..

theorem matched_old (W : X.Cut) : p.Matched X (⊤ ⊗ₛ W) := by
  rw [matched_iff]
  refine ⟨⊤ ⊗ₛ W, ?_⟩
  rw [p.B.old, p.C.old]
  exact (p.inv_old X W).self

namespace Matched

variable {p X} {W W' : (p.b ⊗ᵦ X).Cut} (h : p.Matched X W)
include h

theorem inf (k : p.Matched X W') : p.Matched X (W ⊓ W') := by
  rw [matched_iff] at *
  obtain ⟨Z,h⟩ := h
  obtain ⟨Z',k⟩ := k
  exact ⟨Z ⊓ Z', by rw [p.B.cyl_inf, p.C.cyl_inf]; exact h.inf k⟩

theorem carry : p.Matched (X ⊗ᵦ Y) (carry Y.fiber W) := by
  rw [matched_iff] at h ⊢
  obtain ⟨Z,h⟩ := h
  refine ⟨Match.carry Y.fiber Z, ?_⟩
  rw [p.B.cyl_carry, p.C.cyl_carry]
  exact h.carry Y

theorem map (f : X.fiber ⟶ₒ Y.fiber) : p.Matched Y ((p.b.fiber.id ⊗ₕ f).map W) := by
  rw [matched_iff] at h ⊢
  obtain ⟨Z,h⟩ := h
  refine ⟨(p.c.fiber.id ⊗ₕ f).map Z, ?_⟩
  have g := h.map Y f
  rw [← p.B.cyl_map X, ← p.C.cyl_map X] at g
  exact g

theorem comap (f : Y.fiber ⟶ₒ X.fiber) : p.Matched Y ((p.b.fiber.id ⊗ₕ f).comap W) := by
  rw [matched_iff] at h ⊢
  obtain ⟨Z,h⟩ := h
  refine ⟨(p.c.fiber.id ⊗ₕ f).comap Z, ?_⟩
  have g := h.comap Y f
  rw [← p.B.cyl_comap Y X, ← p.C.cyl_comap Y X] at g
  exact g

end Matched

/-- Scale hypotheses with no rationality requirement. -/
structure Proportional : Prop where
  side (t : p.Side) (X : A.Bundle) {u} (h : p.Inv X (t.cyl X u)) (n : ℕ) :
    len (p.compress X (t.cyl X u) n) = p.zoom.scale n * len u
  rect (X Y : A.Bundle) (u v) (h : p.InvB X u) (h' : p.InvC Y v) (n : ℕ) :
    len ((u ⊗ₛ v) ⊓ p.rectMask X Y n) = p.zoom.scale n * (len u * len v)

namespace Proportional

variable {p} (s : p.Proportional)
include s

theorem dist_eq (t : p.Side) {u v}
    (h : p.Inv X (t.cyl X u)) (k : p.Inv X (t.cyl X v)) (n : ℕ) :
    dist (p.compress X (t.cyl X u) n) (p.compress X (t.cyl X v) n) =
      p.zoom.scale n * dist u v := by
  have i : p.Inv X (t.cyl X (u ⊓ v)) := by rw [t.cyl_inf]; exact h.inf k
  rw [dist_eq_d1, d1_eq, gap, gap, inf_comm (p.compress X (t.cyl X v) n),
    ← compress_inf, ← t.cyl_inf, s.side t X h, s.side t X k, s.side t X i,
    dist_eq_d1, d1_eq, gap, gap, inf_comm v, mul_add, mul_sub, mul_sub]

theorem closed : IsClosed {u | p.Matched X u} := by
  have c (t : p.Side) : IsClosed {u | p.Inv X (t.cyl X u)} :=
    (p.closed_inv X).preimage (t.continuous_cyl X)
  have h := p.zoom.closed_domain (c p.B) (c p.C) (s.dist_eq X p.B) (s.dist_eq X p.C)
  refine Eq.mpr (congrArg IsClosed ?_) h
  ext u
  exact (p.matched_iff ..).trans (exists_congr fun _ =>
    ⟨fun h => ⟨h.left,h.right,h.near⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩)

end Proportional

def swap : p.d ⊗ᵦ (X ⊗ᵦ Y) ≅ᵦ (p.b ⊗ᵦ X) ⊗ᵦ (p.c ⊗ᵦ Y) :=
  let mid := (p.c.assoc X Y).symm.trans
    (((p.c.braid X).tens (.refl Y)).trans (X.assoc p.c Y))
  (p.b.assoc p.c _).trans
    (((AC.Bundle.Iso.refl p.b).tens mid).trans (p.b.assoc X _).symm)

theorem left_swap (u) :
    (p.swap X Y).fiber.hom.map (carry Y.fiber (p.B.cyl X u)) = u ⊗ₛ ⊤ :=
  swap_carry u _ _

theorem right_swap (v) :
    (p.swap X Y).fiber.hom.map (carryL X.fiber (p.C.cyl Y v)) = ⊤ ⊗ₛ v :=
  swap_carryL v _ _

theorem mixed_swap (u v) :
    (p.swap X Y).fiber.hom.map
      (carry Y.fiber (p.B.cyl X u) ⊓ carryL X.fiber (p.C.cyl Y v)) = u ⊗ₛ v := by
  rw [(p.swap X Y).fiber.embed.inf, left_swap, right_swap, ← Cut.tens_eq_inf]

theorem mask_swap (n) :
    (p.swap X Y).fiber.hom.map (p.mask (X ⊗ᵦ Y) n) = p.rectMask X Y n :=
  rfl

/-- Invariant and with the expected rank scaling. Propagates
to staircases. -/
def Balanced (u : (p.d ⊗ᵦ X).Cut) : Prop :=
  p.Inv X u ∧ ∀ n, len (p.compress X u n) = p.zoom.scale n * len u

theorem balanced_bot : p.Balanced X ⊥ :=
  ⟨fun _ _ => Cell.preserves_bot _, fun n => by simp [compress]⟩

theorem balanced_closed : IsClosed {u | p.Balanced X u} := by
  simp only [Balanced, Set.ofPred_and, Set.ofPred_forall]
  exact (p.closed_inv X).inter (isClosed_iInter fun n =>
    isClosed_eq (continuous_len.comp (p.continuous_compress X n))
      (continuous_const.mul continuous_len))

variable {p X}

theorem Balanced.step (h : p.Balanced X U) (k : p.Balanced X V)
    (m : p.Balanced X (U ⊓ V)) : p.Balanced X (U ⊔ V) := by
  refine ⟨fun u hu => (h.1 u hu).sup (k.1 u hu), fun n => ?_⟩
  have t : p.compress X (U ⊔ V) n = p.compress X U n ⊔ p.compress X V n := by
    unfold compress
    rw [mask_eq]
    exact (h.1 _ (p.mem_pool n)).sup_inf_yes (k.1 _ (p.mem_pool n))
  rw [t]
  apply add_left_cancel (a := len (p.compress X U n ⊓ p.compress X V n))
  rw [len_val, h.2, k.2, ← compress_inf, m.2, ← mul_add, ← mul_add, len_val]

namespace Proportional

variable (X) (s : p.Proportional)
include s

theorem balanced_side (t : p.Side) {u} (h : p.Inv X (t.cyl X u)) :
    p.Balanced X (t.cyl X u) :=
  ⟨h, fun _ => by rw [s.side _ _ h, t.len_cyl]⟩

theorem balanced_mixed {u v} (hu : p.Inv X (p.B.cyl X u)) (hv : p.Inv Y (p.C.cyl Y v)) :
    p.Balanced (X ⊗ᵦ Y) (carry Y.fiber (p.B.cyl X u) ⊓ carryL X.fiber (p.C.cyl Y v)) ∧
    len (carry Y.fiber (p.B.cyl X u) ⊓ carryL X.fiber (p.C.cyl Y v)) = len u * len v := by
  have i := (hu.carry Y).inf (hv.self.carryL X).left
  have t := Hom.len_map_of_injective (p.swap X Y).fiber.injective
  have m : len (carry Y.fiber (p.B.cyl X u) ⊓ carryL X.fiber (p.C.cyl Y v)) = len u * len v := by
    rw [← t, mixed_swap, Cut.len_tens]
  refine ⟨⟨i, fun n => ?_⟩, m⟩
  rw [m, ← t, compress, (p.swap X Y).fiber.embed.inf, mixed_swap, mask_swap]
  exact s.rect _ _ _ _ hu hv n

/-- Rectangle formula on matched cuts with the shared background. -/
theorem rectangle {u v} (h : p.Matched X u) (k : p.Matched Y v) :
    len (carry Y.fiber u ⊓ carryL X.fiber v) = len u * len v := by
  obtain ⟨_,h⟩ := (p.matched_iff ..).mp h
  obtain ⟨w,k⟩ := (p.matched_iff ..).mp k
  have l : len v = len w :=
    k.near.len_eq (s.side _ _ k.left) (s.side _ _ k.right)
  have c := (h.left.self.carry Y).inf (k.carryL X)
  have c' : p.Close (X ⊗ᵦ Y)
      (p.B.cyl _ (carry Y.fiber u ⊓ carryL X.fiber v))
      (carry Y.fiber (p.B.cyl X u) ⊓ carryL X.fiber (p.C.cyl Y w)) := by
    rw [p.B.cyl_inf, p.B.cyl_carry, p.B.cyl_carryL]
    exact c
  obtain ⟨b,e⟩ := s.balanced_mixed X Y h.left k.right
  rw [c'.near.len_eq (s.side _ _ c'.left) b.2, e, l]

end Proportional

end Pair
end OAI.NumberTheory.BSD.C06.Match
