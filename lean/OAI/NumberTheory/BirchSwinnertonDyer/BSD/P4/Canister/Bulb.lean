module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Rim

/-!
# Sheared and unsheared disk estimates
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

open Local Filling P3.Paired _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair C ℤ} {A : PairedSlot p H}

/-- After reduction to one cut. -/
structure Bulb (P : Plan r j A) (R : CochainComplex C ℤ)
    (M L : ∀ i, Subobject (R.X i)) where
  leak : P.disk.complex ⟶ R
  rat (i) : IsIso ((p : ℕ) • 𝟙 (R.X i))
  y (i) : (M i : C) ⟶ P.disk.complex.X (i + 1)
  base : (flask leak).IsSub fun i =>
    tilt (flask.split leak i) (y i) (M i).arrow (P.Dry (i + 1))
  m : Meter
  loss (i) : Plan.loss r j (P.e i) ≤ m.g i
  spill (i) : imageSubobject (y i) ≤ scale p (-m.g i) (P.Dew (i + 1))
  drips (i) (D : ℝ) (k : ℤ) (hk : (k : ℝ) ≤ Stock.thin r * D - m.g i) :
    MapsTo (leak.f i) (P.volume i D) (scale p k (M i))
  comparison (i) : M i ≤ scale p (-m.g i) (L i)
  denom (i) : MapsTo (R.d i (i + 1)) (L i) (scale p (-m.g i) (L (i + 1)))
  vanishing (i) (hi : i < 0) : P.Dew (i + 1) = ⊥ ∧ L i = ⊥

section
variable {b : ℕ} {X Y : C} {U W : Subobject X} {V : Subobject Y} {f : X ⟶ Y} {i j k : ℤ}

lemma stepped
    {C : Type u} [Category.{v} C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C] {b : ℕ} {X Y : C}
    {U : Subobject X} {V : Subobject Y} {f : X ⟶ Y} {i j k : ℤ}
    (hy : IsIso (b • 𝟙 Y))
    (h : MapsTo f U (scale b i V)) (e : k ≤ j + i) :
    MapsTo f (scale b j U) (scale b k V) :=
  (h.scale ..).mono_right (by rw [scale_scale hy]; exact scale_anti _ e _)

lemma ratchet (hx : IsIso (b • 𝟙 X)) (h : U ≤ scale b i W) (e : k ≤ j + i) :
    scale b j U ≤ scale b k W :=
  MapsTo.id_iff.mp (stepped hx (.of_le h) e)
end

namespace Bulb

variable {P : Plan r j A} {R : CochainComplex C ℤ} {M L : ∀ i, Subobject (R.X i)} (B : Bulb P R M L)

abbrev vase := flask B.leak

abbrev s := flask.split B.leak

/-- First lattice. -/
abbrev roots (i) := tilt (B.s i) (B.y i) (M i).arrow (P.Dry (i + 1))

/-- Sheared lattice. -/
def trunk (i) := tilt (B.s i) (B.y i) (M i).arrow (P.Pot B.m (i + 1))

lemma trunk_eq (i) : B.trunk i =
    B.roots i ⊔ (P.Steam B.m 0 (i + 1)).push (B.s i).inl := by
  unfold trunk roots tilt
  rw [P.Pot_split, push_sup]
  ac_rfl

lemma roots_trunk (i) : B.roots i ≤ B.trunk i := by rw [trunk_eq]; exact le_sup_left

lemma left (i) : MapsTo (B.s i).inl (P.Pot B.m (i + 1)) (B.trunk i) := tilt.inl ..

lemma left_fee (i) :
    MapsTo (B.s i).inl (P.Mist (i + 1)) (scale p (-(10004 * B.m.g i)) (B.trunk i)) := by
  have h := ((B.left i).mono_left (P.Mist_Pot B.m i)).scale p (-(10004 * B.m.g i))
  rw [scale_scale (P.rat _), neg_add_cancel, scale_zero] at h
  exact h

lemma rat_vase (i) : IsIso ((p : ℕ) • 𝟙 (B.vase.X i)) :=
  iso_pair (B.s i) (P.rat _) (B.rat i)

lemma right_fee (i) :
    MapsTo (B.s i).inr (M i) (scale p (-(10005 * B.m.g i)) (B.trunk i)) := by
  let t := (B.s i).lift (B.y i) (M i).arrow
  have e : (M i).arrow ≫ (B.s i).inr = t - B.y i ≫ (B.s i).inl := by
    simp [t, BinSum.lift]
  have hl : imageSubobject (B.y i) ≤ scale p (-B.m.g i) (P.Mist (i + 1)) :=
    (B.spill i).trans (scale_mono _ _ (P.Dew_Mist _))
  rw [MapsTo, push, ← push_top, e]
  apply MapsTo.sub
  · rw [MapsTo, push_top]
    exact (tilt.roof ..).trans (le_scale _ (by linarith [B.m.pos i]) _)
  · rw [MapsTo, push_top, image_comp]
    exact (stepped (B.rat_vase _) (B.left_fee i) (by linarith)).mono_left hl

lemma sprayed_lane {u} (hu : Pace r u) (D : ℝ) (k : ℤ) (t i)
    (h : (k : ℝ) ≤ fast r * D - B.m.g i) :
    MapsTo (P.rush.get t i) ((P.lane i).barrel r.cut u D)
      (scale p k (P.shelf (t.dst i) (wt u))) :=
  ((P.rush_gain t i).gain hu D k (by linarith [B.loss i])).mono_right
    (scale_mono _ _ (Carton.piece_le_shelf ..))

lemma pos (i) : 1 ≤ (B.m.g i : ℝ) := by exact_mod_cast B.m.pos i

lemma sprayed {u} (hu : Pace r u) (D : ℝ) (k : ℤ) (i)
    (h : (k : ℝ) ≤ fast r * D - 2 * B.m.g i) :
    MapsTo (P.rush.d P.bin i)
      (P.bin.total (fun j => (P.lane j).barrel r.cut u D) i)
      (scale p k (P.bin.total (fun j => P.shelf j (wt u)) (i + 1))) := by
  have h₀ : (k : ℝ) ≤ fast r * D - B.m.g (i - 1) := by
    have g : B.m.g (i - 1) ≤ 2 * B.m.g i := by
      linarith [B.m.near i (i - 1) (by simp), B.m.pos i]
    exact h.trans (sub_le_sub le_rfl (by exact_mod_cast g))
  have h₁ : (k : ℝ) ≤ fast r * D - B.m.g i := by linarith [B.pos i]
  rw [scale_subobj]
  exact (Pass.mapsTo_block'_iff
    (U := fun j => (P.lane j).barrel r.cut u D)
    (V := fun j => scale p k (P.shelf j (wt u))) ..).mpr
    ⟨B.sprayed_lane hu D k .a _ h₀, B.sprayed_lane hu D k .p _ h₁,
      B.sprayed_lane hu D k .b _ h₀, B.sprayed_lane hu D k .c _ h₁⟩

lemma steam_spray (n i) :
    MapsTo (P.rush.d P.bin i) (P.Steam B.m n i)
      (scale p (10006 * B.m.g i + n) (P.Mist (i + 1))) := by
  refine MapsTo.mono_left ?_ (P.Steam_flick ..)
  refine stepped (P.rat _) (B.sprayed (pace_fast r) _ (10 * B.m.g i + n) _ ?_) (by linarith)
  rw [Meter.flick_eq]
  push_cast
  linarith [B.pos i, Nat.cast_nonneg (α := ℝ) n]

lemma steam_spill (n i) :
    MapsTo (B.leak.f i) (P.Steam B.m n i)
      (scale p (10006 * B.m.g i + n) (M i)) := by
  refine MapsTo.mono_left ?_ (P.Steam_flick ..)
  refine stepped (B.rat _) (B.drips _ _ (10 * B.m.g i + n) ?_) (by linarith)
  rw [Stock.thin, mul_assoc, Meter.flick_eq]
  push_cast
  linarith [B.pos i, Nat.cast_nonneg (α := ℝ) n]

lemma steam_rise (n i) :
    MapsTo (P.rush.d P.bin i) (P.Steam B.m n i)
      (scale p (n + 1) (P.Pot B.m (i + 1))) := by
  apply (B.steam_spray n i).mono_right
  apply le_trans _ (scale_mono _ _ (P.Mist_Pot ..))
  rw [scale_scale (P.rat _)]
  exact scale_anti _ (by linarith [B.m.pos i]) _

lemma disk_d (P : Plan r j A) (i) :
    P.disk.complex.d i (i + 1) = P.rush.d P.bin i + P.BasicD i := by
  rw [Pair.complex_d]; exact Blocks.add_d ..

lemma steam_jump (n i) :
    MapsTo ((B.s i).inl ≫ B.vase.d i (i + 1) - P.BasicD (i + 1) ≫ (B.s (i + 1)).inl)
      (P.Steam B.m n (i + 1)) (scale p (n + 1) (B.trunk (i + 1))) := by
  rw [flask.next, BinSum.inl_mat, disk_d, BinSum.lift, add_comp,
    add_right_comm _ (P.BasicD (i + 1) ≫ (B.s (i + 1)).inl), add_sub_cancel_right]
  refine ((B.steam_rise n _).comp ((B.left _).scale ..)).add ?_
  exact (B.steam_spill n _).comp (stepped (B.rat_vase _)
    (B.right_fee (i + 1)) (by linarith [B.m.pos (i + 1)]))

lemma trunk_sub : B.vase.IsSub B.trunk := by
  refine .mkUp fun i => ?_
  rw [B.trunk_eq i, MapsTo.sup_left_iff]
  refine ⟨(B.base i _).mono_right (B.roots_trunk _), ?_⟩
  have h : MapsTo (P.BasicD (i + 1)) (P.Steam B.m 0 (i + 1)) (P.Pot B.m (i + 1 + 1)) :=
    (Pass.basic (P.steam_pot B.m 0)).d ..
  rw [← MapsTo.comp_push, ← sub_add_cancel ((B.s i).inl ≫ B.vase.d i (i + 1)) (P.BasicD (i + 1) ≫ (B.s (i + 1)).inl)]
  exact ((B.steam_jump 0 i).mono_right (scale_le _ (by omega) _)).add (h.comp (B.left _))

/-! ## Split fiber, after further enlargement -/

def petals (i) := scale p (-B.m.swell i) (P.Dew (i + 1))

def bark (i) := scale p (-B.m.swell i) (L i)

lemma spray_dew (i) : MapsTo (P.disk.complex.d i (i + 1)) (P.Dew i)
    (scale p (-(2 * B.m.g i)) (P.Dew (i + 1))) := by
  have h := B.sprayed (pace_slow r) 0 (-(2 * B.m.g i)) i (by simp)
  rw [disk_d]
  have e : P.bin.total (fun j => (P.lane j).barrel r.cut (slow r) 0) i = P.Dew i := by
    simp [Stock.barrel_zero]
  rw [e] at h
  exact h.add (((Pass.basic (le_refl P.dew)).d P.bin i).mono_right
    (le_scale _ (by linarith [B.m.pos i]) _))

lemma spill_dew (i) : MapsTo (B.leak.f i) (P.Dew i) (scale p (-(2 * B.m.g i)) (L i)) := by
  have h := B.drips i 0 (-B.m.g i) (by simp)
  rw [P.volume_zero] at h
  exact h.mono (P.Dew_Mist i) (ratchet (B.rat _) (B.comparison i) (by linarith))

lemma reaches (i) : imageSubobject (B.y i) ≤ B.petals i ∧ M i ≤ B.bark i := by
  have e : -B.m.swell i ≤ -B.m.g i := by linarith [B.m.pos i, B.m.swell_ge i]
  exact ⟨(B.spill i).trans (scale_anti _ e _), (B.comparison i).trans (scale_anti _ e _)⟩

def blossom (i) := (B.s i).subobj (B.petals i) (B.bark i)

lemma blossom_neg (i) (hi : i < 0) : B.blossom i = ⊥ := by
  rcases B.vanishing i hi with ⟨d, l⟩
  unfold blossom petals bark
  rw [d, l, ← push_pn (P.rat _), ← push_pn (B.rat _)]
  simp

lemma blossom_sub : B.vase.IsSub B.blossom := by
  refine .mkUp fun i => ?_
  obtain hi|hi := lt_or_ge i 0
  · rw [B.blossom_neg i hi]; exact MapsTo.bot ..
  rw [flask.next]
  have step := B.m.swell_step hi
  have pos := B.m.pos i
  have e : -B.m.swell (i + 1) ≤ -B.m.swell i + -(2 * B.m.g (i + 1)) := by
    linarith [B.m.near i (i + 1) (by simp)]
  exact (BinSum.mapsTo_mat ..).mpr
    ⟨stepped (P.rat _) (B.spray_dew _) e, .zero ..,
      stepped (B.rat _) (B.spill_dew _) e,
      (stepped (B.rat _) (B.denom _) (by linarith)).neg⟩

def crown (i) := (B.s i).subobj (P.Saucer B.m (i + 1)) (B.bark i)

lemma crown_split (i) : B.crown i = B.trunk i ⊔ B.blossom i := by
  have e : imageSubobject ((B.s i).lift (B.y i) (M i).arrow) ≤ B.blossom i := by
    rw [← push_top]
    apply ((B.s i).mapsTo_lift).mpr
    simp only [MapsTo, push_top, imageSubobject_mono ((M i).arrow), mk_arrow]
    exact B.reaches i
  rw [trunk, tilt, sup_assoc, sup_eq_right.mpr e, crown, P.Saucer_split,
    congrArg B.m.swell (add_sub_cancel_right i 1),
    BinSum.subobj, push_sup, sup_assoc]
  rfl

lemma trunk_crown (i) : B.trunk i ≤ B.crown i := by rw [crown_split]; exact le_sup_left

lemma crown_sub : B.vase.IsSub B.crown := by
  rw [show B.crown = _ from funext B.crown_split]
  exact B.trunk_sub.sup B.blossom_sub

lemma crown_entries (i) :
    MapsTo (P.disk.complex.d (i + 1) (i + 1 + 1)) (P.Saucer B.m (i + 1)) (P.Saucer B.m (i + 1 + 1)) ∧
    MapsTo (B.leak.f (i + 1)) (P.Saucer B.m (i + 1)) (B.bark (i + 1)) ∧
    MapsTo (R.d i (i + 1)) (B.bark i) (B.bark (i + 1)) := by
  have h := B.crown_sub i (i + 1)
  rw [flask.next, crown, crown, BinSum.mapsTo_mat] at h
  exact ⟨h.1, h.2.2.1, by simpa using h.2.2.2.neg⟩

lemma bark_sub : R.IsSub B.bark := .mkUp fun i => (B.crown_entries i).2.2

lemma saucer_sub : P.disk.complex.IsSub (P.Saucer B.m) :=
  .mkUp fun i => by obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by simp⟩; exact (B.crown_entries k).1

lemma drains (i) : MapsTo (B.leak.f i) (P.Saucer B.m i) (B.bark i) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by simp⟩; exact (B.crown_entries k).2.1

/-- Original and enlarged complexes. -/
abbrev EU := B.base.complex

abbrev ED := B.trunk_sub.complex

def grow : B.EU ⟶ B.ED := B.base.ofLE _ B.roots_trunk

/-- Split complex, disk and residue lattices. -/
abbrev YD := B.saucer_sub.complex

abbrev S := B.bark_sub.complex

def rho : B.YD ⟶ B.S := B.saucer_sub.restrict B.bark_sub B.leak B.drains

abbrev G := flask B.rho

abbrev cord := flask.split B.rho

def put : B.G ⟶ B.vase :=
  flask.send B.rho B.leak B.saucer_sub.ι B.bark_sub.ι
    (B.saucer_sub.restrict_ι ..).symm

lemma put_f (i) : B.put.f i =
    (B.cord i).map (B.s i) (P.Saucer B.m (i + 1)).arrow (B.bark i).arrow :=
  flask.send_f ..

lemma put_range (i) : imageSubobject (B.put.f i) = B.crown i := by
  rw [put_f, BinSum.imageSubobject_map, imageSubobject_mono, imageSubobject_mono, mk_arrow, mk_arrow]; rfl

instance (i) : Mono (B.put.f i) := by
  rw [put_f]
  exact (BinSum.map_mono_iff ..).mpr ⟨by infer_instance, by infer_instance⟩

lemma into_aux : ∃ f, f ≫ B.put = B.trunk_sub.ι := by
  choose f e using fun i => from_image
    (show imageSubobject (B.trunk i).arrow ≤ imageSubobject (B.put.f i) by
      rw [put_range, imageSubobject_mono, mk_arrow]; exact B.trunk_crown i)
  refine ⟨CochainComplex.ofHom f ?_, by ext i; exact e i⟩
  intro i
  rw [← cancel_mono (B.put.f (i + 1)), assoc, assoc, ← B.put.comm, e, ← assoc, e]
  exact B.trunk_sub.ι.comm ..

/-- Second enlargement. -/
def burst : B.ED ⟶ B.G := B.into_aux.choose

lemma burst_put : B.burst ≫ B.put = B.trunk_sub.ι := B.into_aux.choose_spec

instance : Mono B.burst := mono_of_mono_fac B.burst_put

lemma grow_burst_put : B.grow ≫ B.burst ≫ B.put = B.base.ι := by rw [burst_put, grow, IsSub.ofLE_ι]

abbrev fork (i) := { tilt.duo (B.s i) (B.y i) (M i).arrow (P.Pot B.m (i + 1)) with pt := B.ED.X i }

lemma more (i) : P.Pot B.m i ≤ P.Saucer B.m i := by rw [P.Saucer_split]; exact le_sup_left

lemma burst_left (i) :
    (B.fork i).inl ≫ B.burst.f i = ofLE _ _ (B.more (i + 1)) ≫ (B.cord i).inl := by
  rw [← cancel_mono (B.put.f i), assoc, ← comp_f, burst_put, assoc, put_f,
    BinSum.inl_map, ofLE_arrow_assoc]
  exact tilt.left ..

lemma burst_snd (i) :
    B.burst.f i ≫ (B.cord i).snd = (B.fork i).snd ≫ ofLE _ _ (B.reaches i).2 := by
  rw [← cancel_mono (B.bark i).arrow, assoc, assoc, ofLE_arrow,
      ← BinSum.map_snd (B.cord i) (B.s i) (P.Saucer B.m (i + 1)).arrow,
      ← put_f, ← assoc, ← comp_f, burst_put]
  change (B.trunk i).arrow ≫ _ = _
  have e : (B.trunk i).arrow = tilt.join _ _ _ _ (B.fork i) := tilt.duo_arrow ..
  rw [e]
  exact tilt.join_snd ..

end Bulb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
