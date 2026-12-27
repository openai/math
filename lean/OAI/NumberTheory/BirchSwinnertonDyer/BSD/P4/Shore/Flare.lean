module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Dive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Sweep
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Integral columns, and single-place patches
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Opposite
open P2 SharedCat Splice

variable {R : Realization} {p : Nat.Primes}

/-! ## Realization lemmas -/

open Log Sound Subobject
section
variable (R p)

abbrev surfaced : L R ⥤ R.sat.RAb := currents R p ⋙ lim
abbrev power := (powerEval R p).flip ⋙ lim

def opening : power R p ≅ heart R ⋙ surfaced R p :=
  Functor.isoWhiskerRight (heartCurrents R p) lim

instance : (surfaced R p).Additive := inferInstance

instance : (power R p).Additive :=
  Functor.additive_of_iso (opening R p).symm

abbrev sampleAt (n : ℕᵒᵖ) := (powerEval R p).obj n

variable {R}

def sampleπ (Y : Raw R.A) (n : ℕᵒᵖ) :
    (power R p).obj Y ⟶ (sampleAt R p n).obj Y :=
  limit.π ((powerEval R p).flip.obj Y) n

variable {Y Z : Raw R.A}

@[reassoc]
lemma sample_natural (f : Y ⟶ Z) (n : ℕᵒᵖ) :
    (power R p).map f ≫ sampleπ p Z n =
      sampleπ p Y n ≫ (sampleAt R p n).map f :=
  limMap_π ((powerEval R p).flip.map f) n

lemma sample_ext {W : R.sat.RAb} {f g : W ⟶ (power R p).obj Y}
    (h : ∀ n, f ≫ sampleπ p Y n = g ≫ sampleπ p Y n) : f = g :=
  limit.hom_ext h

@[reassoc]
lemma opening_π (X : Raw R.A) (n : ℕᵒᵖ) :
    (opening R p).hom.app X ≫
      limit.π ((currents R p).obj ((heart R).obj X)) n =
    sampleπ p X n ≫ ((heartCurrents R p).hom.app X).app n :=
  limMap_π ((heartCurrents R p).hom.app X) n

lemma sample_flat (X : Raw R.A) : Adic.FlatTower p.val ((powerEval R p).flip.obj X) :=
  (flat_currents R p _).of_iso ((heartCurrents R p).app X)

instance (X : Raw R.A) (n : ℕᵒᵖ) : Epi (sampleπ p X n) :=
  (sample_flat p X).epi_π n
end

variable (X : Shore R) {Y : Shore R} (p q : Nat.Primes)

abbrev floe (r : ℝ) (a : Caps) := (surfaced R p).obj (X.Γ r a)
abbrev spraybank := limit (X.wave p (.finite q))

@[instance_reducible]
def reefswell (R : Realization) (p q : Nat.Primes) : Shore R ⥤ R.sat.RAb where
  obj X := X.spraybank p q
  map f := limMap (f.mapWave p (.finite q))
  map_id X := (waves R p (.finite q) ⋙ lim).map_id X
  map_comp f g := (waves R p (.finite q) ⋙ lim).map_comp f g

instance : (reefswell R p q).Additive :=
  inferInstanceAs ((waves R p (.finite q) ⋙ lim).Additive)

variable {X} in
lemma Hom.Reaches.beach {f : X ⟶ Y} {r s d e : ℝ} (h : f.Reaches r s)
    (a : f.Allows q d e) :
    MapsTo ((reefswell R p q).map f) (X.beach p q r d) (Y.beach p q s e) :=
  bed.map_lim (f.mapWave p (.finite q)) fun n => h.shingle p a n

def flarp (r : ℝ) (a : Caps) : X.floe p r a ⟶ X.spraybank p q :=
  limMap (X.swim p (.finite q) r a)

variable {r s : ℝ} {a b : Caps}

variable {X} in
@[reassoc]
lemma Hom.Pays.flarp {f : X ⟶ Y} (h : f.Pays r a s b) :
    X.flarp p q r a ≫ (reefswell R p q).map f =
      (surfaced R p).map h.sectionMap ≫ Y.flarp p q s b := by
  simpa only [Functor.map_comp] using! congrArg lim.map (h.sectionMap_swim p (.finite q)).symm

@[reassoc]
lemma raise_flare (h : r ≤ s) (k : Below a b) :
    (surfaced R p).map (X.raise h k) ≫ X.flarp p q s b = X.flarp p q r a := by
  simpa only [Functor.map_comp] using! congrArg lim.map (X.raise_swim p (.finite q) h k)


open Subobject Wide

lemma flare_depth (r : ℝ) (a : Caps) :
    (X.beach p q r (-a (.finite q))).Factors (X.flarp p q r a) := by
  rw [factors_beach]
  intro n
  erw [flarp, limMap_π]
  exact factors_of_factors_right _ (image_le_iff.mp (X.swim_depth p r a q n))

def flot (a : Caps) (hb : (X.X r).High b) (ba : Below b a) :
    (power R p).obj ((X.X r).E b) ⟶ X.floe p r a :=
  (opening R p).hom.app _ ≫ (surfaced R p).map (X.embed r a hb ba)

@[reassoc]
lemma flot_flare (a : Caps) (hb : (X.X r).High b) (ba : Below b a) (n : ℕᵒᵖ) :
    X.flot p a hb ba ≫ X.flarp p q r a ≫ limit.π _ n =
    sampleπ p ((X.X r).E b) n ≫ ((X.test p n).X r).intoTotal hb ≫
     ((X.test p n).X r).expand (.finite q) ≫ (X.waveι p (.finite q) r).app n := by
  erw [flot, flarp, assoc, limMap_π]
  erw [← assoc ((surfaced R p).map _),
    limMap_π ((currents R p).map (X.embed r a hb ba)), assoc,
    opening_π_assoc, X.embed_swim]


namespace Buoyant
variable {X p} (u : X.Buoyant p)
include u

lemma flot_span (hb : (X.X r).High b) (ba : Below b 0) (bq : b (.finite q) = 0)
    {v : ℝ} (hv : 0 ≤ v) (wide : (X.X r).ceil + v ≤ deg b) :
    imageSubobject (X.flot p 0 hb ba ≫ X.flarp p q r 0) ⊔ X.beach p q r v =
      X.beach p q r 0 := by
  apply @beach_span_high _ _ _ q u r v hv _ (sample_flat p _).complete _ _ _ hb bq wide
    (sampleπ p ((X.X r).E b) _) (inferInstanceAs (Epi (sampleπ p ((X.X r).E b) (op 1))))
  · erw [assoc, flot_flare]
  · rw [image_le_iff]
    apply factors_of_factors_right
    simpa using X.flare_depth p q r 0

end Buoyant

/-! ## Multi-place windows -/

open Common

variable {S : Finset Nat.Primes}

instance mono_bayBetti (S : Finset Nat.Primes) :
    Mono (limMap (X.bayToBetti p (Splaces ℚ S))) :=
  mono_lim _ fun _ => inferInstance

namespace Buoyant
variable {X p} (u : X.Buoyant p)
include u

lemma beach_displays (hp : p ∈ S) (r : ℝ) (ha : Supported (Splaces ℚ S) a) :
    Displays (fun w : S => limMap (X.loc p (Splaces ℚ S) (.finite w)))
      (fun w => X.beach p w r (-a (.finite w))) (limMap (X.bayToBetti p (Splaces ℚ S)))
      ((surfaced R p).map (X.β r a)) :=
  Displays.limit (fun _ => inferInstance) (u.dive_displays r a ha hp)

lemma beach_ferries (S : Finset Nat.Primes) (r : ℝ) (d : S → ℝ) :
    Ferries (fun w : S => limMap (X.loc p (Splaces ℚ S) (.finite w)))
      (fun w => X.beach p w r (d w)) := by
  let : Nonempty (Splaces ℚ S) := ⟨⟨arch, sky_subset_Splaces S arch_mem⟩⟩
  exact Ferries.limit (X.flat_bay _ _) (fun _ => X.flat_wave _ _)
    (fun _ => (u.beach_shoal _).paved _ _) (u.bay_ferries r d _)
end Buoyant

variable (ha : Supported (Splaces ℚ S) a)

/-- A column through the uncut globals. -/
def cable (r : ℝ) (ha : Supported (Splaces ℚ S) a) :
    X.floe p r a ⟶ limit (X.bay p (Splaces ℚ S)) :=
  limMap (X.dive p S r a ha)

lemma cable_loc :
    X.cable p r ha ≫ limMap (X.loc p (Splaces ℚ S) (.finite q)) = X.flarp p q r a := by
  simpa only [Functor.map_comp] using! congrArg lim.map (X.dive_loc p (.finite q) S r a ha)

lemma cable_arch :
    X.cable p r ha ≫ limMap (X.bayToBetti p (Splaces ℚ S)) =
      (surfaced R p).map (X.β r a) := by
  simpa only [Functor.map_comp] using! congrArg lim.map (X.dive_bayToBetti p S r a ha)

instance cable_mono : Mono (X.cable p r ha) :=
  mono_lim _ fun _ => inferInstance

lemma epi_of_ferries {C : Type*} [Category* C] [Abelian C] {I : Type} [Finite I]
    {G : C} {L : I → C} {g : ∀ i, G ⟶ L i} {U : ∀ i, Subobject (L i)}
    (e : Ferries g U) (i : I) : Epi (g i ≫ (U i).proj) := by
  unfold Ferries at e
  rw [← Pi.lift_comp_π (fun j => g j ≫ (U j).proj) i]
  infer_instance

lemma window_eq {C : Type*} [Category* C] [Abelian C] {I : Type}
    [Subsingleton I] {G B Z : C} {L : I → C} {g : ∀ i, G ⟶ L i} {U : ∀ i, Subobject (L i)}
    {α : G ⟶ B} [Mono α] {x : Z ⟶ B} (h : Displays g U α x)
    {e : Z ⟶ G} [Mono e] (he : e ≫ α = x) (i : I) :
    imageSubobject e = (U i).pull (g i) := by
  have : e = h.foot := (cancel_mono α).mp (he.trans h.foot_α.symm)
  apply le_antisymm
  · rw [← push_le_iff_le_pull, ← image_comp, image_le_iff, this]
    exact h.foot_factors i
  · rw [imageSubobject_mono]
    apply Subobject.le_of_factors
    rw [mk_factors_iff]
    change ∃ z, z ≫ e = _
    rw [this, h.range]
    intro j
    rw [Subsingleton.elim j i]
    exact (MapsTo.pull (g i) (U i)).factors

namespace Mobile
variable {X p} (m : X.Mobile p) (β : ℝ)

structure Lone (p : Nat.Primes) (β : ℝ) (a : Caps) : Prop where
  supported : Supported (Splaces ℚ {p}) a
  eq : a (.finite p) = -β

lemma lone_zero (p : Nat.Primes) : Lone p 0 0 := ⟨fun _ _ => rfl, by simp⟩

lemma lone_depth (p : Nat.Primes) (β : ℝ) : Lone p β (pdepth p β) :=
  ⟨fun v h => pdepth_other _ _ (by
    rintro rfl
    exact h ((finite_mem_Splaces _).mpr (Finset.mem_singleton_self p))), pdepth_apply ..⟩

variable {β} (h : Lone p β a)
include h

/-- The one-place patch; no away places needed. -/
@[instance_reducible]
def islet (h : Lone p β a) : Local.Patch (m.slot β)
    (limMap (X.loc p (Splaces ℚ {p}) (.finite p))) where
  X r := X.floe p r a
  emb r := X.cable p r h.supported
  mono _ := inferInstance
  range r := by
    rw [m.slot_base, show X.beach p p r β = X.beach p p r (-a (.finite p)) by rw [h.eq, neg_neg]]
    exact window_eq (m.buoyant.beach_displays (Finset.mem_singleton_self p) r h.supported)
      (X.cable_arch p h.supported) ⟨p, Finset.mem_singleton_self p⟩
  epi r t :=
    epi_of_ferries (m.buoyant.beach_ferries {p} r (fun _ => depth p β t))
      ⟨p, Finset.mem_singleton_self p⟩

lemma islet_loc (r : ℝ) :
    (m.islet h).loc r ≫ ((m.slot β).U r 0).arrow = X.flarp p p r a := by
  rw [Local.Patch.loc_arrow]
  exact X.cable_loc p p h.supported

lemma islet_inc (rs : r ≤ s) :
    (m.islet h).inc rs = (surfaced R p).map (X.raise rs (Below.refl a)) := by
  rw [← cancel_mono ((m.islet h).emb s), Local.Patch.inc_emb]
  symm
  simpa only [Functor.map_comp] using! congrArg lim.map
    (X.raise_dive p {p} h.supported rs (Below.refl a) h.supported)

end Mobile

namespace Mobile
variable {X p} (m : X.Mobile p) (n : Y.Mobile p)
    {β γ : ℝ} {f : X ⟶ Y}

lemma move (h : f.Reaches r s) (e : f.Allows p β γ) :
    MapsTo ((reefswell R p p).map f) ((m.slot β).U r 0) ((n.slot γ).U s 0) := by
  rw [m.slot_base, n.slot_base]
  exact h.beach p p e

lemma move_depth (h : f.Reaches r s) {u v : ℝ}
    (e : f.Allows p (depth p β u) (depth p γ v)) :
    MapsTo ((reefswell R p p).map f) ((m.slot β).U r u) ((n.slot γ).U s v) :=
  h.beach p p e

lemma anti (h : γ ≤ β) (r t : ℝ) : ((m.slot β).U r t) ≤ ((m.slot γ).U r t) :=
  X.beach_anti _ _ r (by unfold depth; gcongr)

def chord (r : ℝ) (ok : a (.finite p) ≤ -β) :
    X.floe p r a ⟶ ((m.slot β).U r 0 : R.sat.RAb) :=
  ((m.slot β).U r 0).factorThru (X.flarp p p r a) (by
    rw [m.slot_base]
    rw [← image_le_iff]
    apply le_trans _ (X.beach_anti _ _ _ (show β ≤ -a (.finite p) by linarith))
    rw [image_le_iff]
    exact X.flare_depth ..)

@[reassoc]
lemma chord_arrow (r : ℝ) (ok : a (.finite p) ≤ -β) :
    m.chord r ok ≫ ((m.slot β).U r 0).arrow = X.flarp p p r a :=
  factorThru_arrow ..

lemma islet_chord (h : Lone p β a) (r : ℝ) :
    (m.islet h).loc r = m.chord r h.eq.le :=
  (cancel_mono _).mp ((m.islet_loc h r).trans (m.chord_arrow ..).symm)

private lemma chord_aux {C : Type*} [Category* C] [Abelian C] {A B X Y : C}
    {f : X ⟶ Y} {S : Subobject X} {T : Subobject Y} (g : MapsTo f S T)
    (x : A ⟶ (S : C)) (y : B ⟶ (T : C)) (h : A ⟶ B) {a : A ⟶ X} {b : B ⟶ Y}
    (ex : x ≫ S.arrow = a) (ey : y ≫ T.arrow = b) (e : a ≫ f = h ≫ b) :
    x ≫ g.restrict = h ≫ y := by
  rw [← cancel_mono T.arrow, assoc, assoc, ey, g.restrict_arrow, ← assoc, ex, e]

lemma chord_map (h : f.Pays r a s b)
    (g : MapsTo ((reefswell R p p).map f) ((m.slot β).U r 0) ((n.slot γ).U s 0))
    (ok : a (.finite p) ≤ -β) (ok' : b (.finite p) ≤ -γ) :
    m.chord r ok ≫ g.restrict = (surfaced R p).map h.sectionMap ≫ n.chord s ok' := by
  exact chord_aux g _ _ _ (m.chord_arrow ..) (n.chord_arrow ..) (h.flarp p p)

lemma chord_raise (h : r ≤ s) (k : Below a b)
    (e : (m.slot β).U r 0 ≤ (m.slot γ).U s 0)
    (ok : a (.finite p) ≤ -β) (ok' : b (.finite p) ≤ -γ) :
    m.chord r ok ≫ ofLE _ _ e = (surfaced R p).map (X.raise h k) ≫ m.chord s ok' := by
  rw [← cancel_mono ((m.slot γ).U s 0).arrow, assoc, assoc, ofLE_arrow,
    chord_arrow, chord_arrow, raise_flare]

end Mobile

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore
