module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Stock

/-!
# Rational and integral cutoff transit past the cut
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
-- Uniform hypotheses across the disk calculation.
variable [HasLimitsOfShape ℕᵒᵖ C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

section
variable {p : ℕ} {X Y : C}

/-- Geometric inversion on a lattice. -/
lemma geometric {T : Subobject X} (cp : Adic.Complete p (T : C))
    {f : X ⟶ X} (hf : MapsTo f T T) (k : ℕ)
    (nil : MapsTo (iter f k) T (scale p 1 T)) :
    T.push (𝟙 _ - f) = T ∧
    (Frac.Hull (some p) T.arrow → IsIso (𝟙 _ - f)) := by
  let j := 𝟙 _ - hf.restrict
  have sq : j ≫ T.arrow = T.arrow ≫ (𝟙 _ - f) := by simp [j]
  have ij : IsIso j := by
    apply cp.iso_one_sub hf.restrict k
    have e := (scale_arrow (p := p) 1 (iter hf.restrict k)).mp (by
      rw [iter_sq hf.restrict_arrow, MapsTo.comp_push, push_arrow_top]
      exact nil)
    rw [pow_one] at e; exact e
  constructor
  · rw [← push_arrow_top T, ← push_comp]
    rw [← sq, push_comp, push_top, image_eq_top_iff.mpr inferInstance]
  intro h
  let inv' := h.desc h.loc (inv j ≫ T.arrow)
  have a : T.arrow ≫ inv' = inv j ≫ T.arrow := h.comp_desc ..
  refine ⟨inv', h.ext h.loc ?_, h.ext h.loc ?_⟩
  · rw [← assoc, ← sq, assoc, a, IsIso.hom_inv_id_assoc, comp_id]
  · rw [← assoc, a, assoc, ← sq, IsIso.inv_hom_id_assoc, comp_id]

lemma gain_comp {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : ℕ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hz : IsIso (p • 𝟙 Z)) {S T V} {a b}
    (hf : MapsTo f S (scale p a T)) (hg : MapsTo g T (scale p b V)) :
    MapsTo (f ≫ g) S (scale p (a + b) V) := by
  rw [← scale_scale hz]
  exact hf.comp (hg.scale ..)

lemma split_of_comp {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsSplitMono (f ≫ g)) : IsSplitMono f :=
  ⟨⟨g ≫ retraction (f ≫ g), by rw [← assoc, IsSplitMono.id]⟩⟩

lemma split_comp {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsSplitMono f) (hg : IsSplitMono g) : IsSplitMono (f ≫ g) := by infer_instance

lemma split_iter {f : X ⟶ X} (hf : IsSplitMono f) (k : ℕ) : IsSplitMono (iter f k) := by
  induction k with
  | zero => rw [iter_zero]; infer_instance
  | succ k ih => rw [iter_succ]; exact split_comp ih hf

lemma iso_iter {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {X : C} {f : X ⟶ X} (hf : IsIso f) (k : ℕ) : IsIso (iter f k) := by
  induction k with
  | zero => rw [iter_zero]; infer_instance
  | succ k ih => rw [iter_succ]; infer_instance

lemma Carton.support_cap {I J : Type} {B : Carton p I X} {C' : Carton p J Y}
    {f : B.Y ⟶ C'.Y} {s t} (h : MapsTo f (B.piece B.cap s) (C'.span t)) :
    MapsTo f (B.span s) (C'.span t) := by
  have sup : imageSubobject (B.mask s ≫ f) ≤ C'.span t := by
    refine C'.image_le_span.mpr fun j hj => B.hull.ext (Frac.isLocal_obj _ _) ?_
    rw [comp_zero, ← assoc]
    refine C'.image_le_span.mp ?_ j hj
    rw [image_comp, B.range_zip]
    exact (B.mask_shelf_piece ..).comp h
  let a := B.span s
  change imageSubobject (a.arrow ≫ f) ≤ _
  have e : a.arrow ≫ f = a.arrow ≫ B.mask s ≫ f := by
    rw [← assoc, B.mask_fixed (by rw [imageSubobject_mono, mk_arrow])]
  simpa only [← e] using (imageSubobject_comp_le a.arrow _).trans sup

end

open Local Filling

variable {p : Nat.Primes} {r : Radius p}
variable {H : C} {A : Slot p H}
namespace Stock

variable (S : Stock r A)

/-! ## The two inversions of a leg -/

def ringlet (A : Slot p H) (c : ℝ) (m : ℕ) : Roll A c ⟶ Roll A c :=
  x A c m - (p : ℕ) • 𝟙 _

include S in
lemma split_ringlet (c m) : IsSplitMono (ringlet A c m) := by
  apply split_of_comp (g := S.rewind c m)
  rw [ringlet, sub_comp, nsmul_comp, id_comp, x_rewind]
  have := (complete_roll A c).iso_one_sub ((p : ℕ) • S.rewind c m) 1 (by
    rw [iter_one, nsmul_comp, ← comp_nsmul, nsmul_mk, comp_zero])
  infer_instance

def ring (c m) := S.wheel c m - (p : ℕ) • 𝟙 _

lemma lay_ring (c m) :
    (S.box c).lay ≫ S.ring c m = ringlet A c m ≫ (S.box c).lay := by simp [ring, ringlet, lay_wheel]

lemma ring_tail (c m D) : MapsTo (S.ring c m) (S.tail c D) (S.tail c D) :=
  (S.wheel_tail ..).sub ((MapsTo.id _).nsmul _)

def rotation (c m) := S.wheel c m ≫ pn (S.box c).invp (-1)

lemma ring_factor (c m) :
    S.ring c m = -((𝟙 _ - S.rotation c m) ≫ pn (S.box c).invp 1) := by
  rw [sub_comp, id_comp, rotation, assoc, pn_neg_pn, comp_id, neg_sub, pn_one]
  rfl

lemma rotation_iter (c m k) :
    iter (S.rotation c m) k = S.wheel c (m * k) ≫ pn (S.box c).invp (-k) := by
  induction k with
  | zero => simp [wheel_zero]
  | succ k ih =>
    rw [iter_succ, ih, Nat.mul_succ, wheel_add, rotation, assoc, ← assoc (pn ..),
      pn_comm _ (S.box c).invp, assoc, assoc, ← pn_add]
    rw [Nat.cast_succ, neg_add]

lemma complete_barrel (c) {u} (hu : Pace r u) (D) :
    Adic.Complete (p : ℕ) (S.barrel c u D : C) :=
  (S.box c).complete_piece (S.fits _ hu) _

lemma hull_barrel (c) : Frac.Hull (some (p : ℕ)) (S.barrel c (fast r) 0).arrow := by
  rw [barrel_zero]
  exact (S.box c).spans_cap.hull (S.box c).loc

lemma rotation_gain (c) {u} (hu : Pace r u) {m} (hm : r.Q ≤ m)
    (k : ℕ) (d : ℤ) (hd : (d : ℝ) ≤ 0.001 * k) (D) :
    MapsTo (iter (S.rotation c m) k) (S.barrel c u D)
      (scale p d (S.barrel c u D)) := by
  have bd (i : Gel p) : ((d + k : ℤ) : ℝ) ≤ u * i.η * ((m * k : ℕ) : ℝ) := by
    push_cast
    have h : 1.001 ≤ u * i.η * m :=
      (hu.margin i).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm)
        (mul_pos hu.pos i.η_pos).le)
    rw [← mul_assoc]
    exact le_trans (by linarith) (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg k))
  rw [rotation_iter, MapsTo, push_comp, push_pn]
  apply (scale_mono _ _ (S.wheel_gain c hu.pos.le bd D)).trans
  rw [scale_scale (S.box c).invp, ← add_assoc, neg_add_cancel_comm]

lemma rotation_geometric (c) {u} (hu : Pace r u) {m} (hm : r.Q ≤ m) (D) :
    let T := S.barrel c u D
    T.push (𝟙 _ - S.rotation c m) = T ∧
    (Frac.Hull (some (p : ℕ)) T.arrow → IsIso (𝟙 _ - S.rotation c m)) :=
  geometric (S.complete_barrel c hu D)
    (by simpa using S.rotation_gain c hu hm 1 0 (by norm_num) D) 1000
    (S.rotation_gain c hu hm 1000 1 (by norm_num) D)

lemma iso_neg {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {X Y : C} (f : X ⟶ Y) [IsIso f] : IsIso (-f) :=
  ⟨-inv f, by simp, by simp⟩

lemma iso_ring (c) {m} (hm : r.Q ≤ m) : IsIso (S.ring c m) := by
  have := (S.rotation_geometric c (pace_fast _) hm 0).2 (S.hull_barrel c)
  rw [S.ring_factor]
  exact iso_neg _

lemma ring_barrel (c) {u} (hu : Pace r u) {m} (hm : r.Q ≤ m) (D k) :
    (S.barrel c u D).push (iter (S.ring c m) k) = scale p k (S.barrel c u D) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iter_succ, push_comp, ih, ← scale_nat_push, S.ring_factor, push_neg, push_comp,
      (S.rotation_geometric c hu hm D).1, push_pn, scale_scale (S.box c).invp, Nat.cast_succ]

/-! ## One-step reverse passage -/

variable {c d : ℝ}

structure Step (A : Slot p H) (c d : ℝ) (m k : ℕ) : Prop where
  le : c ≤ d
  ok : MapsTo (iter (A.x m - (p : ℕ) • 𝟙 _) k) (A.U d 0) (A.U c 0)

namespace Step

variable {m k : ℕ} (h : Step A c d m k)

def rev : Roll A d ⟶ Roll A c := h.ok.restrict

lemma unit : inc A h.le ≫ h.rev = iter (ringlet A c m) k := by
  rw [← cancel_mono (A.U c 0).arrow, assoc, rev, MapsTo.restrict_arrow, inc_arrow_assoc]
  exact (iter_sq (by simp [ringlet]) k).symm

lemma counit : h.rev ≫ inc A h.le = iter (ringlet A d m) k := by
  rw [← cancel_mono (A.U d 0).arrow, assoc, inc_arrow, rev, MapsTo.restrict_arrow]
  exact (iter_sq (by simp [ringlet]) k).symm

lemma comm (n) : x A d n ≫ h.rev = h.rev ≫ x A c n := by
  have : Mono (inc A h.le) := by unfold inc; infer_instance
  rw [← cancel_mono (inc A h.le), assoc, assoc, x_inc, ← assoc h.rev, h.counit]
  refine (iter_sq ?_ _).symm
  simp [ringlet, ← x_add, add_comm]

lemma cells (i) : MapsTo h.rev (S.mute d i) (S.mute c i) := by
  rw [S.mute_eq_pull h.le, ← MapsTo.comp_pull, counit]
  exact ((S.x_mute ..).sub ((MapsTo.id _).nsmul _)).iter _

def returnPour := (S.convolution h.rev h.comm (h.cells S)).choose

lemma return_stamp :
    (S.box d).Stamped (S.box c) (trail 0) h.rev (h.returnPour S) :=
  (S.convolution h.rev h.comm (h.cells S)).choose_spec

lemma runit :
    S.pour h.le ≫ h.returnPour S = iter (S.ring c m) k :=
  ext_at_tail (fun D =>
    ((S.pour_tail ..).comp (S.stamp_tail (h.return_stamp S) D)).sub ((S.ring_tail ..).iter _))
    (by rw [lay_pour_assoc, (h.return_stamp S).agree, ← assoc, h.unit,
      iter_sq (S.lay_ring c m).symm])

lemma rcounit :
    h.returnPour S ≫ S.pour h.le = iter (S.ring d m) k :=
  ext_at_tail (fun D =>
    ((S.stamp_tail (h.return_stamp S) D).comp (S.pour_tail ..)).sub ((S.ring_tail ..).iter _))
    (by rw [← assoc, (h.return_stamp S).agree, assoc, lay_pour, ← assoc, h.counit,
      iter_sq (S.lay_ring d m).symm])

end Step

structure Transit (le : c ≤ d) (k : ℕ) : Prop where
  split : IsSplitMono (inc A le)
  iso : IsIso (S.pour le)
  covers {u} (hu : Pace r u) (D) :
    scale p k (S.barrel d u D) ≤ (S.barrel c u D).push (S.pour le)

lemma Step.transit {m k} (h : Step A c d m k) (hm : r.Q ≤ m) :
    S.Transit h.le k where
  split := split_of_comp (g := h.rev) (by rw [h.unit]; exact split_iter (S.split_ringlet ..) _)
  iso := by
    have hl : IsIso (S.pour h.le ≫ h.returnPour S) := by
      rw [h.runit]; exact iso_iter (S.iso_ring c hm) _
    have hr : IsIso (h.returnPour S ≫ S.pour h.le) := by
      rw [h.rcounit]; exact iso_iter (S.iso_ring d hm) _
    have := mono_of_mono (S.pour h.le) (h.returnPour S)
    have := epi_of_epi (h.returnPour S) (S.pour h.le)
    exact isIso_of_mono_of_epi _
  covers hu D := by
    rw [← S.ring_barrel d hu hm, ← h.rcounit, push_comp]
    exact push_mono _ (S.stamp_barrel (h.return_stamp S) hu.pos.le D)

lemma transit_refl (c) : S.Transit (le_refl c) 0 where
  split := by rw [inc_refl]; infer_instance
  iso := by rw [pour_refl]; infer_instance
  covers _ D := by simp [pour_refl]

lemma Transit.trans {S : Stock r A} {e} {h : c ≤ d} {h' : d ≤ e} {k k'}
    (g : S.Transit h k) (g' : S.Transit h' k') :
    S.Transit (h.trans h') (k + k') where
  split := by rw [← inc_comp A h h']; exact split_comp g.split g'.split
  iso := by rw [← S.pour_comp h h']; have := g.iso; have := g'.iso; infer_instance
  covers hu D := by
    rw [← S.pour_comp h h', push_comp, Nat.cast_add, ← scale_scale (S.box e).invp]
    apply (scale_mono _ _ (g'.covers hu D)).trans
    rw [scale_nat_push]
    exact push_mono _ (g.covers hu D)

lemma transit_step (i : ℕ) :
    S.Transit (r.high_mono (Nat.le_succ i)) A.height := by
  let h : r.high i ≤ r.high (i + 1) := r.high_mono (Nat.le_succ i)
  have st : Step A (r.high i) (r.high (i + 1)) ((p : ℕ) ^ (r.q + i + 1)) A.height := by
    refine ⟨h, ?_⟩
    rw [Radius.high, Radius.high, ← add_assoc]
    exact A.step (r.q + i) 0
  exact st.transit S (Nat.pow_le_pow_right p.2.pos (by omega))

lemma transit_high {i j} (h : i ≤ j) :
    S.Transit (r.high_mono h) (A.height * (j - i)) := by
  induction j, h using Nat.le_induction with
  | base => rw [Nat.sub_self, mul_zero]; exact S.transit_refl _
  | succ j h ih =>
    rw [Nat.succ_sub h, Nat.mul_succ]
    exact ih.trans (S.transit_step _)

lemma transit (j) :
    S.Transit (r.high_mono (Nat.zero_le j)) (A.height * j) := by
  simpa using S.transit_high (Nat.zero_le j)

/-! ## A common target -/

abbrev stage (r : Radius p) (A : Slot p H) (j : ℕ) := Roll A (r.high j)

abbrev Y := (S.box r.cut).Y

/-- Compare each disk to the disk at the cut. -/
def ferry (j) : (S.box (r.high j)).Y ≅ S.Y :=
  have := (S.transit j).iso
  (asIso (S.pour (r.high_mono (Nat.zero_le j)))).symm

lemma ferry_inv (j) :
    (S.ferry j).inv = S.pour (r.high_mono (Nat.zero_le j)) := rfl

lemma ferry_barrel (j) {u} (hu : Pace r u) (D) :
    MapsTo (S.ferry j).hom (S.barrel (r.high j) u D)
      (scale p (-(A.height * j : ℕ)) (S.barrel r.cut u D)) := by
  rw [MapsTo, ← scale_gc (S.box r.cut).invp _, scale_nat_push]
  apply (push_mono _ ((S.transit j).covers hu D)).trans
  rw [← push_comp, ← ferry_inv, Iso.inv_hom_id, push_id]

lemma ferry_tail (j D) :
    MapsTo (S.ferry j).hom (S.tail (r.high j) D) (S.tail r.cut D) :=
  Carton.support_cap ((S.ferry_barrel j (pace_fast r) D).mono_right (by
    rw [barrel, Carton.scale_piece]; exact Carton.piece_le_span ..))

lemma ferry_zero : (S.ferry 0).hom = 𝟙 _ := by
  rw [← cancel_epi (S.ferry 0).inv, Iso.inv_hom_id, comp_id, ferry_inv, pour_refl]

@[reassoc] lemma pour_ferry {i j} (h : i ≤ j) :
    S.pour (r.high_mono h) ≫ (S.ferry j).hom = (S.ferry i).hom := by
  rw [← cancel_epi (S.ferry i).inv, Iso.inv_hom_id, ferry_inv, pour_comp_assoc, ← ferry_inv,
    Iso.inv_hom_id]

def draw (j : ℕ) : stage r A j ⟶ S.Y :=
  (S.box _).lay ≫ (S.ferry j).hom

instance (j : ℕ) : Mono (S.draw j) := by unfold draw; infer_instance

lemma draw_zero : S.draw 0 = (S.box r.cut).lay := by rw [draw, ferry_zero, comp_id]

@[reassoc] lemma inc_draw {i j} (h : i ≤ j) :
    inc A (r.high_mono h) ≫ S.draw j = S.draw i := by
  rw [draw, draw, ← lay_pour_assoc, S.pour_ferry h]

lemma draw_cost (j) {u} (hu : Pace r u) :
    imageSubobject (S.draw j) ≤ scale p (-(A.height * j : ℕ)) (S.barrel r.cut u 0) := by
  rw [draw, image_comp, Carton.range_lay]
  exact (S.ferry_barrel j hu 0).mono_left (by
    rw [barrel_zero]; exact Carton.shelf_mono _ (wt_nonneg hu.pos.le))

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
