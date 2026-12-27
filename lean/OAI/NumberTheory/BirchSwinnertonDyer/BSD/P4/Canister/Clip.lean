module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Bulb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Homotopy

/-!
# Cutting a pair on paired tails
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

open P3.Paired _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

lemma rat_retract {L U : C} (f : L ⟶ U) (g : U ⟶ L) (e : f ≫ g = 𝟙 _) (a : ℕ)
    (hx : IsIso (a • 𝟙 U)) : IsIso (a • 𝟙 L) := by
  refine ⟨f ≫ inv (a • 𝟙 _) ≫ g, ?_, ?_⟩
  · rw [nsmul_comp, id_comp, ← comp_nsmul, ← nsmul_comp,
      ← id_comp (inv _), ← nsmul_comp, IsIso.hom_inv_id, id_comp, e]
  · rw [assoc, assoc, comp_nsmul, comp_id, ← id_comp g, ← nsmul_comp,
      IsIso.inv_hom_id_assoc, e]

namespace Clip

variable {X : Pair C ℤ} {T : ∀ i, Subobject (X.R i)}
variable (h : Stable X T)

abbrev lanes (T : ∀ i, Subobject (X.R i)) := fun i => (T i).quot

def blocks : Blocks (lanes T) := Blocks.of fun t i => (h.pass t i).quot

lemma inter : Inter X.blocks (blocks h) (fun i => (T i).proj) :=
  .of_get (by intro t i; rw [blocks, Blocks.of_apply, MapsTo.proj_quot])

@[instance_reducible]
def shallow : Pair C ℤ := ⟨_, blocks h, X.isDiff.of_epi (inter h)⟩

def q : X ⟶ shallow h := ⟨_, inter h⟩

def notch : X.complex ⟶ (shallow h).complex := Pair.complexMap' (std _) (std _) (q h)

def slice : h.restrict.complex ⟶ X.complex := Pair.complexMap' (std _) (std _) h.arrow

lemma notch_k (i) : kernelSubobject ((notch h).f i) = (std X.R).total T i := by
  change kernelSubobject ((std X.R i).map (std (shallow h).R i) (T _).proj (T _).proj) = _
  rw [BinSum.kernelSubobject_map, ← pull_bot, pull_proj_bot, ← pull_bot, pull_proj_bot]

instance (i) : Epi ((notch h).f i) :=
  (BinSum.map_epi_iff _ _ (T (i - 1)).proj (T i).proj).mpr ⟨by infer_instance, by infer_instance⟩

lemma slice_range (i) : imageSubobject ((slice h).f i) = (std X.R).total T i := by
  change imageSubobject ((std h.restrict.R i).map (std X.R i) (T _).arrow (T _).arrow) = _
  rw [BinSum.imageSubobject_map, imageSubobject_mono, imageSubobject_mono, mk_arrow, mk_arrow]

instance (i) : Mono ((slice h).f i) :=
  (BinSum.map_mono_iff _ _ (T (i - 1)).arrow (T i).arrow).mpr ⟨by infer_instance, by infer_instance⟩

lemma ses {A B D : C} {u : A ⟶ B} {v : B ⟶ D} [Mono u] [Epi v]
    (e : imageSubobject u = kernelSubobject v) : IsSES u v :=
  ⟨⟨image_le_kernel_iff.mp e.le, (ShortComplex.exact_iff_image_eq_kernel _).mpr e⟩, inferInstance, inferInstance⟩

lemma notch_qi (piv : ∀ i, IsIso (h.restrict.blocks.p i)) : QuasiIso (notch h) := by
  have s : IsSES (slice h) (notch h) := .of_f fun i => ses (by rw [slice_range, notch_k])
  exact s.quasiIso_g_iff.mpr (h.restrict.acyclic _)

variable {L : ∀ i, Subobject (X.complex.X i)} (l : X.complex.IsSub L)

def roll : l.complex ⟶ (l.push (notch h)).complex :=
  l.restrict _ (notch h) (fun _ => le_rfl)

lemma roll_arrow (i) :
    (roll h l).f i ≫ ((L i).push ((notch h).f i)).arrow =
    (L i).arrow ≫ (notch h).f i := MapsTo.restrict_arrow (by exact le_rfl)

instance (i) : Epi ((roll h l).f i) := by
  rw [← image_eq_top_iff]
  apply push_injective ((L i).push ((notch h).f i)).arrow
  rw [← image_comp, roll_arrow, push_top, image_comp, imageSubobject_mono, mk_arrow, imageSubobject_mono, mk_arrow]

lemma roll_kernel (i) : (kernelSubobject ((roll h l).f i)).push (L i).arrow =
    L i ⊓ (std X.R).total T i := by
  have e : kernelSubobject ((roll h l).f i) =
      ((std X.R).total T i).pull (L i).arrow := by
    rw [← notch_k h, ← pull_bot, ← pull_bot, ← pull_comp, ← roll_arrow h l,
      pull_comp, pull_bot ((L i).push ((notch h).f i)).arrow, kernel_eq_bot_iff.mpr inferInstance]
  rw [e, push_pull, imageSubobject_mono, mk_arrow]

lemma roll_qi {E} (k : Stable X E)
    (eq : ∀ i, L i ⊓ (std X.R).total T i = (std X.R).total E i)
    (piv : ∀ i, IsIso (k.restrict.blocks.p i)) : QuasiIso (roll h l) := by
  have le i : (L i).Factors ((slice k).f i) := by
    rw [← image_le_iff, slice_range, ← eq]; exact inf_le_left
  let f := l.lift (slice k) le
  have s : IsSES f (roll h l) := .of_f fun i => by
    have w : f.f i ≫ (L i).arrow = (slice k).f i := factorThru_arrow _ _ (le i)
    have := mono_of_mono_fac w
    apply ses
    apply push_injective (L i).arrow
    rw [← image_comp, w, slice_range, roll_kernel, eq]
  exact s.quasiIso_g_iff.mpr (k.restrict.acyclic _)

lemma step (i) :
    h.restrict.blocks.p i ≫ (T i).arrow = (T i).arrow ≫ X.blocks.p i :=
  (h.inter.p i).symm

end Clip

-- Uniform hypotheses across the disk calculation.
lemma Clip.rat_pivot [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
    [SubobjectComplete C] {X : Pair C ℤ} {T E} (h : Stable X T) (k : Stable X E)
    (i) (le : E i ≤ T i) {p : Option ℕ}
    (hull : Frac.Hull p (ofLE _ _ le))
    (iso : IsIso (k.restrict.blocks.p i)) : IsIso (h.restrict.blocks.p i) := by
  rw [← isIso_comp_left_iff hull.iso.hom, ← Frac.comp_iso hull hull (k.restrict.blocks.p i) _
    (by rw [← cancel_mono (T i).arrow, assoc, assoc, step, ofLE_arrow, ofLE_arrow_assoc, step])]
  infer_instance

variable [HasLimitsOfShape ℕᵒᵖ C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

lemma Clip.pivot {X : Pair C ℤ} {T} (h : Stable X T) {p : ℕ} (i)
    (cp : Adic.Complete p (T i : C))
    (bound : MapsTo (X.blocks.p i - 𝟙 _) (T i) (scale p 1 (T i))) :
    IsIso (h.restrict.blocks.p i) := by
  have e := (scale_arrow (p := p) (T := T i) 1 (h.restrict.blocks.p i - 𝟙 _)).mp (by
    rw [sub_comp, step, id_comp, ← comp_id (T i).arrow, assoc, id_comp,
      ← comp_sub, MapsTo.comp_push, push_arrow_top]
    exact bound)
  rw [pow_one, sub_comp, id_comp, sub_eq_zero] at e
  exact cp.iso_of_mk _ e

namespace Carton

variable {p : ℕ} {I J : Type} {U V X Z : C}
variable (B : Carton p I U)

lemma halt (s : Set I) :
    ∃ t, t ≫ (B.span s).arrow = B.mask s ∧ (B.span s).arrow ≫ t = 𝟙 _ := by
  obtain ⟨t, e⟩ := from_image (show imageSubobject (B.mask s) ≤ imageSubobject (B.span s).arrow by
    rw [imageSubobject_mono (B.span s).arrow, mk_arrow, image_le_span]
    exact fun i hi => B.mask_out hi)
  exact ⟨t, e, by
    rw [← cancel_mono (B.span s).arrow, id_comp, assoc, e]
    exact B.mask_fixed (by rw [imageSubobject_mono, mk_arrow])⟩

lemma span_loc (s) : Frac.IsLocal (some p) (B.span s : C) := by
  intro i
  obtain ⟨t, -, e⟩ := B.halt s
  change IsIso (p • 𝟙 _)
  exact rat_retract _ _ e _ B.invp

lemma piece_hull {w} (h : Frac.Spans (some p) (B.shelf w)) (s : Set I) :
    Frac.Hull (some p) (ofLE _ _ (B.piece_le_span w s)) := by
  obtain ⟨t, e, k⟩ := B.halt s
  have := epi_of_epi_fac k
  let g := ofLE _ _ (B.piece_le_span w s)
  obtain ⟨z, d⟩ := from_image
    (show imageSubobject ((B.shelf w).arrow ≫ t) ≤ imageSubobject g by
      apply (push_le_push_iff (B.span s).arrow).mp
      rw [← image_comp, ← image_comp, ofLE_arrow, imageSubobject_mono (B.piece w s).arrow, mk_arrow,
        assoc, e]
      exact B.mask_shelf_piece ..)
  let F := Frac.functor (C := C) (some p)
  have : Epi (F.map g) := by
    have : Epi (F.map (B.shelf w).arrow) := h
    exact epi_of_epi_fac
      (show F.map z ≫ F.map g = F.map (B.shelf w).arrow ≫ F.map t by
        rw [← F.map_comp, d, F.map_comp])
  exact ⟨B.span_loc _, isIso_of_mono_of_epi (F.map g)⟩

end Carton

open Local Filling

variable {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair C ℤ} {A : PairedSlot p H}

namespace Bulb

variable {P : Plan r j A} {R : CochainComplex C ℤ} {M L : ∀ i, Subobject (R.X i)} (B : Bulb P R M L)

/-- Admissible thresholds. -/
structure High (S : ℤ → ℝ) : Prop where
  high (i) : B.m.low r i ≤ S i
  near (i k) (h : |k - i| ≤ 2) : S k ≤ 2 * S i

abbrev tail (P : Plan r j A) (S : ℤ → ℝ) (i) := (P.lane i).tail r.cut (S i)

abbrev stub (S : ℤ → ℝ) (i) := P.pot B.m i ⊓ tail P S i

namespace High

variable {B} {S : ℤ → ℝ} (h : B.High S)
include h

lemma large (i) : 2 ≤ S i := by
  linarith [h.high i, B.m.low_cost r i, B.pos i]

lemma deeper (i k) (hk : |k - i| ≤ 2) : S k ≤ 1000 * S i + P.e i := by
  have lo := B.loss i
  unfold Plan.loss at lo
  linarith [h.near i k hk, h.large i, h.high i, B.m.low_cost r i, neg_le_abs (P.e i),
    show 0 ≤ (r.q : ℝ) * j by positivity]

lemma pass : Pass P.rush (tail P S) (tail P S) := by
  refine fun t i => ((P.rush_gain t i).tail (S i)).mono_right ?_
  exact (P.lane _).tail_anti _ (h.deeper _ _ (by cases t <;> simp [Tag.dst, add_assoc]))

lemma stable : Stable P.disk (tail P S) := h.pass.add (.basic le_rfl)

lemma saucer_inf {i n} (hn : n = i ∨ n = i + 1) :
    P.saucer B.m n i ⊓ tail P S i = B.stub S i :=
  le_antisymm (le_inf ((P.saucer_tail B.m (h.high _) hn).trans (P.steam_pot ..)) inf_le_right)
    (inf_le_inf (P.pot_saucer ..) le_rfl)

lemma lattice_eq (i) :
    P.Saucer B.m i ⊓ P.bin.total (tail P S) i = P.bin.total (B.stub S) i := by
  rw [← subobj_inf, h.saucer_inf (.inr (by omega)), h.saucer_inf (.inl rfl)]

lemma stub_steam (i) : B.stub S i ≤ P.steam B.m 0 i := by
  rw [← h.saucer_inf (.inl rfl)]
  exact P.saucer_tail B.m (h.high _) (.inl rfl)

lemma stub_fee : Pass P.rush (B.stub S) (fun i => scale p 1 (B.stub S i)) := by
  have g : Pass P.rush (B.stub S) (fun i => scale p 1 (P.pot B.m i)) :=
    (show Pass P.rush (P.steam B.m 0) _ from
      (pass_iff P.bin).mpr fun i => by
        rw [Sums.total, Sums.total, ← scale_subobj]
        exact B.steam_rise 0 i).mono_left h.stub_steam
  intro t i
  change MapsTo _ _ (scale p 1 (P.pot B.m (t.dst i) ⊓ tail P S (t.dst i)))
  rw [(P.box _).tfY.scale_inf, tail, Stock.tail, Carton.scale_span]
  exact le_inf (g t i) ((h.pass t i).mono_left inf_le_right)

lemma intact : Stable P.disk (B.stub S) :=
  (h.stub_fee.mono_right (fun _ => scale_le _ (by omega) _)).add (.basic le_rfl)

lemma piv (i) : IsIso (h.intact.restrict.blocks.p i) := by
  refine Clip.pivot h.intact i ((P.box i).complete_piece (P.pot_fits B.m i) (aft p (S i))) ?_
  change MapsTo ((P.drain - Blocks.basic P.Y).p i) _ _
  rw [P.drain_sub]
  exact h.stub_fee.p i

omit h in
lemma pot_spans (B : Bulb P R M L) (i) : Frac.Spans (some (p : ℕ)) (P.pot B.m i) :=
  ((P.box i).spans_cap.scale (B.m.shoulder i)).mono (P.mist_pot B.m i)

lemma rat_piv (i) : IsIso (h.stable.restrict.blocks.p i) :=
  Clip.rat_pivot h.stable h.intact i inf_le_right
    ((P.box i).piece_hull (pot_spans B i) (aft p (S i))) (h.piv i)

/-- The paired shallow quotient. -/
abbrev V := Clip.shallow h.stable

/-- Morphism on pairs, given by truncation. -/
abbrev q := Clip.q h.stable

/-- Cochain form. -/
abbrev notch := Clip.notch h.stable

theorem notch_qi : QuasiIso h.notch := Clip.notch_qi h.stable h.rat_piv

/-- Lattice on shallow terms by projection of enlarged disk lattice. -/
def X (i) := (P.Saucer B.m i).push (h.notch.f i)

lemma X_sub : h.V.complex.IsSub h.X := B.saucer_sub.push _

def roll : B.YD ⟶ h.X_sub.complex := Clip.roll h.stable B.saucer_sub

theorem roll_qi : QuasiIso h.roll :=
  Clip.roll_qi h.stable B.saucer_sub h.intact h.lattice_eq h.piv

instance (i) : Epi (h.q.f i) := inferInstanceAs (Epi (tail P S i).proj)

lemma q_ker (i) : kernelSubobject (h.q.f i) = tail P S i := by
  rw [← pull_bot]
  exact pull_proj_bot _

lemma perturb : Inter P.rush (h.V.blocks - Blocks.basic _) h.q.f := by
  rw [← P.drain_sub]
  exact h.q.comm.sub_blocks (Blocks.basic_inter _)

/-- Inside the set, depth alone gives unipotence. -/
lemma unipotent (i) (hi : P.e i = 1) :
    iter (h.V.blocks.p i - 𝟙 _) ⌈S i⌉₊ = 0 := by
  rw [← cancel_epi (h.q.f i), comp_zero]
  refine (iter_sq (h.perturb.p i).symm ⌈S i⌉₊).symm.trans ?_
  rw [← image_le_kernel_iff, q_ker]
  apply le_trans _ ((P.lane i).tail_anti _ (Nat.le_ceil _))
  generalize ⌈S i⌉₊ = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iter_succ, image_comp]
    exact ((P.rush_gain .p i).tail n).mono ih ((P.lane i).tail_anti _ (by
      rw [hi, Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) n]))

end High
end Bulb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
