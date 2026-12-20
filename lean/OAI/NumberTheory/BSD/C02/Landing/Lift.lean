module

public import OAI.NumberTheory.BSD.C02.Landing.Sample
public import OAI.NumberTheory.BSD.C02.Assign.Result
public import OAI.NumberTheory.BSD.C02.Assembly.Raw

/-!
# Transport of recorded samples to the enlarged palette

All displacements, including those with spectators in arbitrary registers.
Centering recognition uses the trivial-center law on enlarged samples.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Landing

open HeckeWeil AR G Ent

namespace Single

variable {s : Ent.Scale} {F : Frame} {W : Web F}
variable {r : Recode (frame s) F}

/-- Sampled temperatures in stage syntax, at distance scale factor l. -/
structure Lineage (l : ℝ) (Z : Temps r W) : Prop where
  zero (A) : Z A 0 = 0
  center (A) {t : ℝ} : 0 ≤ t → Center (Z A t)
  speed (A) {t u : ℝ} : 0 ≤ t → 0 ≤ u →
    dist (Z A t) (Z A u) ^ 2 = l^2 * ((t - u)^2 * Reg.rate A)
  act {A B} (g : Gate A B) {t : ℝ} : 0 ≤ t → r.map g.up ▷ᵍ Z A t = Z B t
  ten (A B) {t : ℝ} : 0 ≤ t →
    r.zip A B ▷ᵍ (Z A t ⊗ᵍ Z B t) = Z (A ×ₑ B) t
  ctrl {A B : Reg s} (f : ∀ i, A i → (B i ≃ B i)) {t u : ℝ} : 0 ≤ u → u ≤ t →
    r.map (Gate.ctrl (A := A) (B := B) (C := B) f).up ▷ᵍ
      r.zip A B ▷ᵍ (Z A t ⊗ᵍ Z B u) =
      r.zip A B ▷ᵍ (Z A t ⊗ᵍ Z B u)
  ea {A B C : Reg s} {Q : F} (x : W (Q ▣ r A)) (f : Value A B)
      (p : ∀ i, B i → (C i ≃ C i)) {t : ℝ} : 0 ≤ t →
    shot r (Gate.ctrl (fun i a => p i (f i a))) x (Z C t) ≤
      16 * shot r (Gate.shear f) x (Z B t)

abbrev Picture (r : Recode (frame s) F) (W : Web F) (d : Diorama s) :=
  (i : d.I) → d.Pt i → W (r (d.lab i))

structure Accurate (l : ℝ) (Z : Temps r W)
    {d : Diorama s} (a : Picture r W d) : Prop where
  center (i) (x) : Center (a i x)
  dist_sq {i} (x y : d.Pt i) : dist (a i x) (a i y) ^ 2 = l^2 * d.sq x y
  anchor (i) {t : ℝ} : 0 ≤ t → a i (d.anc i t) = Z (d.lab i) t
  shear {i j} {x : d.Pt i} {y : d.Pt j} {f} :
    d.shear x y f → RawEmit r (a i x) f (a j y)

structure Answer (l : ℝ) {N : NF} {d : N.Pl → Diorama s}
    (q : Request d) (v : N.Pl) (a : Picture r W (d v)) (X : ℝ → W (r q.lab)) : Prop where
  center {t : ℝ} : 0 < t → Center (X t)
  size_sq {t : ℝ} : 0 < t → size (X t) ^ 2 ≤ l^2 * (t^2 * q.mass)
  lower {t : ℝ} : 0 < t → RawEmit r (X t) (Value.id _) 0
  emits {t : ℝ} (ht : 0 < t) (i y f) (hy : q.tests v t i y f) :
    RawEmit r (X t) f (a i y)

end Single

open Palette Assign

variable [Nonempty Time] {ρ : Roster Time} {B : Bench}
variable {Site : Type} {C : Catalog Site}

/-- All rows for temperature labels are allowed. -/
def Allows (ρ : Roster Time) (B : Bench) : Prop :=
  ∀ A : Reg B.size.ent, ρ.allows (B.grid.label A)

namespace Allows

abbrev tag (C : Catalog Site) (h : Allows ρ B) (A : Reg B.size.ent) : palette C ρ :=
  badge C ρ 1 _ (h A)

theorem tag_plain (C : Catalog Site) (h : Allows ρ B) (A : Reg B.size.ent) :
    Plain (h.tag C A) := ⟨.refl 1⟩

/-- Coding labels into legless palette registers. -/
@[implicit_reducible] def code (C : Catalog Site) (h : Allows ρ B) :
    Recode (frame B.size.ent) (palette C ρ) where
  obj := h.tag C
  map g := regular _ _ (.refl 1) (B.grid.map g.down)
  zip A D := regular _ _ (.rightUnit 1) (B.grid.zip A D)
  start := regular _ _ (.refl 1) (fun _ => {
    toFun := fun x _ => x
    invFun := fun _ => ()
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl })
  map_id _ := rfl
  map_seq _ _ := rfl
  zip_par _ _ := gate_ext_empty (.rightUnit 1) rfl
  zip_swap _ _ := gate_ext_empty (.rightUnit 1) rfl
  zip_assoc _ _ _ := gate_ext_empty ((Rack.Iso.rightUnit (1*1)).trans (.rightUnit 1)) rfl
  zip_unitor _ := gate_ext_empty (.rightUnit 1) rfl


variable {W : RowWeb Time C} {U : Web (palette C ρ)}

private theorem shot_unzip {s : Ent.Scale} (r : Recode (frame s) (palette C ρ))
    {Q : palette C ρ} {A D : Reg s}
    (g : Gate (A ×ₑ D) (A ×ₑ D)) (x : U (Q ▣ r A)) (y : U (r D)) :
    shot r g x y =
      watch x y (r.zip A D ≫ᵍ r.map g.up ≫ᵍ (r.zip A D)⁻¹ᵍ) := by
  unfold shot watch
  dsimp only
  symm
  rw [← U.dist_act ((palette C ρ).id Q ⊠ᵍ r.zip A D), U.act_seq]
  congr 1
  simp only [← U.act_seq, Frame.seq_seq, ← Frame.par_seq,
    Frame.seq_id, Frame.inv_seq_self]

variable [W.TrayData] [Lat U] [Blocks U]
variable {L : C.kind → Slot} {Y : ∀ k, W (.single k) (L k).row}
variable (h : Allows ρ B) (r : Reads W U L Y)
variable {A D : Reg B.size.ent}

/-- Lift from a legless label to the coded register. -/
def lift (A : Reg B.size.ent) :
    W 1 (B.grid.label A) ≃ᵢ U (h.code C A) :=
  (r.plain (h.tag_plain C A)).symm

theorem plain_lift (x : W 1 (B.grid.label A)) :
    r.plain (h.tag_plain C A) (h.lift r A x) = x :=
  (r.plain (h.tag_plain C A)).apply_symm_apply x

theorem lift_zero (A : Reg B.size.ent) :
    h.lift r A 0 = 0 :=
  (r.plain (h.tag_plain C A)).injective ((h.plain_lift r _).trans (r.plain_zero (h.tag_plain C A)).symm)

theorem lift_center [TrivialCenter U] {x : W 1 (B.grid.label A)} (hx : len x = 0) :
    Center (h.lift r A x) := by
  apply TrivialCenter.center
  rw [← r.plain_len (h.tag_plain C A), plain_lift, hx]

theorem lift_act (g : Gate A D) (x : W 1 (B.grid.label A)) :
    (h.code C).map g.up ▷ᵍ h.lift r A x =
      h.lift r D (W.reindex (B.grid.map g) x) := by
  apply (r.plain (h.tag_plain C D)).injective
  rw [r.plain_act (h.tag_plain C A), plain_lift, plain_lift]
  rfl

theorem lift_ten (x : W 1 (B.grid.label A)) (y : W 1 (B.grid.label D)) :
    (h.code C).zip A D ▷ᵍ (h.lift r A x ⊗ᵍ h.lift r D y) =
      h.lift r (A ×ₑ D) (W.reindex (B.grid.zip A D) (W.ltensor x y)) := by
  apply (r.plain (h.tag_plain C (A ×ₑ D))).injective
  rw [r.plain_act ((h.tag_plain C A).box (h.tag_plain C D)),
      r.plain_tensor (h.tag_plain C A) (h.tag_plain C D), plain_lift, plain_lift, plain_lift]
  rfl

theorem lift_pair {g : Gate (A ×ₑ D) (A ×ₑ D)}
    {x : W 1 (B.grid.label A)} {y : W 1 (B.grid.label D)}
    (he : W.reindex (Sample.pairIso B g) (W.ltensor x y) = W.ltensor x y) :
    (h.code C).map g.up ▷ᵍ
      (h.code C).zip A D ▷ᵍ (h.lift r A x ⊗ᵍ h.lift r D y) =
      (h.code C).zip A D ▷ᵍ (h.lift r A x ⊗ᵍ h.lift r D y) := by
  set z := h.lift r A x ⊗ᵍ h.lift r D y
  set k := (h.code C).zip A D
  have e : (k ≫ᵍ (h.code C).map g.up ≫ᵍ k⁻¹ᵍ) ▷ᵍ z = z := by
    apply (r.plain ((h.tag_plain C A).box (h.tag_plain C D))).injective
    unfold z
    rw [r.plain_act ((h.tag_plain C A).box (h.tag_plain C D)),
        r.plain_tensor (h.tag_plain C A) (h.tag_plain C D), plain_lift, plain_lift]
    exact he
  simpa only [U.act_seq, Web.act_inv] using congrArg (U.act k) e

theorem lift_emits {x : W 1 (B.grid.label A)} {y : W 1 (B.grid.label D)} {f : Value A D}
    (he : Sample.Emits B W x f y) :
    RawEmit (h.code C) (h.lift r A x) f (h.lift r D y) :=
  h.lift_pair r he

def temps (Z : Sample.Line B W) : Temps (h.code C) U :=
  fun A t => h.lift r A (Z A t)

def picture {d : Diorama B.size.ent} (a : Sample.Picture B W d) :
    Single.Picture (h.code C) U d :=
  fun i x => h.lift r _ (a i x)

variable [TrivialCenter U] {Z : Sample.Line B W} {l : Gear}

theorem lineage (e : Sample.Lineage B W l Z) :
    Single.Lineage l (h.temps r Z) where
  zero A := by unfold temps; rw [e.zero, lift_zero]
  center A _ ht := h.lift_center r (e.center A ht)
  speed A _ _ ht hu := by unfold temps; rw [IsometryEquiv.dist_eq]; exact e.speed A ht hu
  act g _ ht := by unfold temps; rw [lift_act, e.act g ht]
  ten A D _ ht := by unfold temps; rw [lift_ten, e.ten A D ht]
  ctrl f _ _ hu hut := h.lift_pair r (e.ctrl f hu hut)
  ea {A D J Q} x f p {t} ht := by
    obtain ⟨R,E,x',hw⟩ := r.spectator (h.tag_plain C A) x
    unfold temps; rw [shot_unzip, shot_unzip, hw (h.tag_plain C J), hw (h.tag_plain C D),
      plain_lift, plain_lift]
    exact e.ea (E := E) x' f p ht

theorem accurate {d : Diorama B.size.ent} {a : Sample.Picture B W d}
    (e : Sample.Accurate B W l Z a) :
    Single.Accurate l (h.temps r Z) (h.picture r a) where
  center i x := h.lift_center r (e.center i x)
  dist_sq x y := by unfold picture; rw [IsometryEquiv.dist_eq]; exact e.dist_sq x y
  anchor i _ ht := by unfold picture temps; rw [e.anchor i ht]
  shear he := h.lift_emits r (e.shear he)

theorem answer {d : B.F.Pl → Diorama B.size.ent}
    {q : Request d} {v : B.V} {a : Sample.Picture B W (d v)}
    {X : ℝ → W 1 (B.grid.label q.lab)} (e : Sample.Answer B W l q v a X) :
    Single.Answer l q v (h.picture r a) (fun t => h.lift r _ (X t)) where
  center ht := h.lift_center r (e.center ht)
  size_sq ht := by
    rw [size, ← h.lift_zero r, IsometryEquiv.dist_eq]
    exact e.size_sq ht
  lower ht := by
    rw [← h.lift_zero r]
    exact h.lift_emits r (e.lower ht)
  emits ht i y f hy := h.lift_emits r (e.emits ht i y f hy)

end Allows

end OAI.NumberTheory.BSD.C02.Landing
