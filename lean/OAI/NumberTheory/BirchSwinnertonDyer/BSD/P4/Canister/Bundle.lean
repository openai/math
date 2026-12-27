module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Bulb

/-!
# The weight-diagonal expansion
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Canister

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Product presentation of a term. -/
structure Crate (U : C) (K : ℕ → C) where
  pr (n) : U ⟶ K n
  isLimit : IsLimit (Fan.mk U pr)

namespace Crate

variable {p : ℕ} {U U' V V' X : C} {K L : ℕ → C}
  (R : Crate U K) (S : Crate V L)

def lift (f : ∀ n, X ⟶ K n) : X ⟶ U := Fan.IsLimit.lift R.isLimit f

omit [Abelian C] in
@[reassoc (attr := simp)]
lemma lift_pr (f : ∀ n, X ⟶ K n) (n) : R.lift f ≫ R.pr n = f n := Fan.IsLimit.fac R.isLimit f n

omit [Abelian C] in
lemma ext {f g : X ⟶ U} (h : ∀ n, f ≫ R.pr n = g ≫ R.pr n) : f = g :=
  Fan.IsLimit.hom_ext R.isLimit _ _ h

/-- Dry→wet inclusion is diagonal with weights p^n. -/
def Expand (p : ℕ) (R : Crate U K) (R' : Crate U' K) (f : U ⟶ U') : Prop :=
  ∀ n : ℕ, f ≫ R'.pr n = p ^ n • R.pr n

def limit (pr : ∀ n, U ⟶ K n)
    (ext : ∀ {X} {f g : X ⟶ U}, (∀ n, f ≫ pr n = g ≫ pr n) → f = g)
    (load : ∀ {X} (f : ∀ n, X ⟶ K n), ∃ g, ∀ n, g ≫ pr n = f n) :
    IsLimit (Fan.mk U pr) :=
  Fan.IsLimit.mk _ (fun s => (load s.proj).choose) (fun s => (load s.proj).choose_spec)
    fun s _ h => ext fun n => (h n).trans ((load s.proj).choose_spec n).symm

variable (s : BinSum U V) (t : ∀ n, BinSum (K n) (L n))

def duo : Crate s.pt (fun n => (t n).pt) where
  pr n := s.map (t n) (R.pr n) (S.pr n)
  isLimit := limit _ (by
    intro X f g h
    apply s.hom_ext
    · exact R.ext fun n => by simpa using (h n =≫ (t n).fst)
    · exact S.ext fun n => by simpa using (h n =≫ (t n).snd))
    (fun f => ⟨s.lift (R.lift (fun n => f n ≫ (t n).fst)) (S.lift (fun n => f n ≫ (t n).snd)),
      fun n => (t n).hom_ext (by simp) (by simp)⟩)

lemma tail_duo {z : X ⟶ s.pt} {n} (h : z ≫ (R.duo S s t).pr n = 0) :
    (z ≫ s.fst) ≫ R.pr n = 0 ∧ (z ≫ s.snd) ≫ S.pr n = 0 :=
  ⟨by simpa [duo] using (h =≫ (t n).fst), by simpa [duo] using (h =≫ (t n).snd)⟩

variable {R S} in
lemma Expand.duo (s' : BinSum U' V') {f : U ⟶ U'} {g : V ⟶ V'}
    {R' : Crate U' K} {S' : Crate V' L}
    (h : Expand p R R' f) (g' : Expand p S S' g) :
    Expand p (R.duo S s t) (R'.duo S' s' t) (s.map s' f g) :=
  fun n => (t n).hom_ext (by simp [Crate.duo, h n]) (by simp [Crate.duo, g' n])

open scoped ZeroObject

abbrev single (U : C) : ℕ → C
  | 0 => U
  | _ + 1 => 0

def solo (U : C) : Crate U (single U) where
  pr
    | 0 => 𝟙 U
    | _ + 1 => 0
  isLimit := limit _ (fun h => by simpa using h 0) (fun f => ⟨f 0, by
    rintro (_|n)
    · exact comp_id _
    · exact (isZero_zero C).eq_of_tgt ..⟩)

lemma solo_expand (p : ℕ) (U : C) : Expand p (solo U) (solo U) (𝟙 U) := by
  rintro (_|n)
  · simp
  · exact (isZero_zero C).eq_of_tgt ..

end Crate
-- Uniform hypotheses across the disk calculation.
variable [HasLimitsOfShape ℕᵒᵖ C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

namespace Carton

variable {p : ℕ} {I J : Type} {U V X Z : C}
variable (B : Carton p I U)

variable (w : I → ℕ)
abbrev cage (n : ℕ) : Set I := {i | w i = n}

abbrev kernel (n) := B.piece 0 (cage w n)

variable {b : I → ℤ} {g : ℕ → ℤ} (eqn : ∀ i, b i = g (w i))

include eqn in
lemma cageScale (n) :
    scale p (g n) (B.piece b (cage w n)) = B.kernel w n := by
  rw [scale_piece]
  apply le_antisymm <;> apply B.piece_mono le_rfl <;> rintro i (h : w i = n) <;> simp [eqn, h]

include eqn in
lemma cageMap (n) :
    MapsTo (B.mask (cage w n) ≫ pn B.invp (g n)) (B.shelf b) (B.kernel w n) :=
  (B.mask_shelf_piece ..).comp (by rw [MapsTo, push_pn, cageScale B w eqn])

def segment (n) : (B.shelf b : C) ⟶ (B.kernel w n : C) :=
  (B.cageMap w eqn n).restrict

lemma segment_arrow (n) :
    B.segment w eqn n ≫ (B.kernel w n).arrow =
      (B.shelf b).arrow ≫ B.mask (cage w n) ≫ pn B.invp (g n) :=
  MapsTo.restrict_arrow ..

def unpack (n) : (B.kernel w n : C) ⟶ B.Y :=
  (B.kernel w n).arrow ≫ pn B.invp (-g n)

instance (n) : Mono (B.unpack w (g := g) n) := by unfold unpack; infer_instance

lemma segment_unpack (n) :
    B.segment w eqn n ≫ B.unpack w (g := g) n =
      (B.shelf b).arrow ≫ B.mask (cage w n) := by
  rw [unpack, ← assoc, segment_arrow]; simp

lemma segment_ext {f f' : X ⟶ (B.shelf b : C)}
    (h : ∀ n, f ≫ B.segment w eqn n = f' ≫ B.segment w eqn n) : f = f' := by
  rw [← cancel_mono (B.shelf b).arrow]
  refine B.ρ_ext fun i => ?_
  rw [← B.mask_in (show i ∈ cage w (w i) from rfl)]
  simp only [← assoc _ (B.mask _), assoc _ (B.shelf b).arrow,
    ← B.segment_unpack w eqn, ← assoc _ (B.segment ..), h]

lemma segment_load (fit : B.Fits b) (f : ∀ n, X ⟶ (B.kernel w n : C)) :
    ∃ z, ∀ n, z ≫ B.segment w eqn n = f n := by
  let y n := f n ≫ B.unpack w (g := g) n
  have e n : imageSubobject (y n) ≤ B.piece b (cage w n) := by
    refine (imageSubobject_comp_le ..).trans ?_
    rw [unpack, image_pn, imageSubobject_mono, mk_arrow, ← B.cageScale w eqn,
      scale_scale B.invp, neg_add_cancel, scale_zero]
  have ρ i := B.image_le_shelf.mp ((e (w i)).trans (B.piece_le_shelf ..)) i
  obtain ⟨z, ez⟩ := B.realize fit _ ρ
  obtain ⟨u, h⟩ := from_image
    (show imageSubobject z ≤ imageSubobject (B.shelf b).arrow by
      rw [imageSubobject_mono (B.shelf b).arrow, mk_arrow, image_le_shelf]
      intro i; rw [ez]; exact ρ i)
  refine ⟨u, fun n => ?_⟩
  rw [← cancel_mono (B.unpack w (g := g) n), assoc, segment_unpack, ← assoc, h]
  change _ = y n
  refine B.ρ_ext fun i => ?_
  by_cases hi : i ∈ cage w n
  · rw [assoc, B.mask_in hi, ez, show w i = n from hi]
  · rw [assoc, B.mask_out hi, comp_zero]
    exact (B.image_le_span.mp ((e n).trans (B.piece_le_span ..)) i hi).symm

def crate (fit : B.Fits b) :
    Crate (B.shelf b : C) (fun n => (B.kernel w n : C)) where
  pr := B.segment w eqn
  isLimit := Crate.limit _ (B.segment_ext w eqn) (B.segment_load w eqn fit)

lemma tail (fit : B.Fits b) (f : X ⟶ (B.shelf b : C)) (s : Set I)
    (h : ∀ i ∉ s, f ≫ (B.crate w eqn fit).pr (w i) = 0) :
    imageSubobject (f ≫ (B.shelf b).arrow) ≤ B.piece b s := by
  refine le_inf ((imageSubobject_comp_le ..).trans (by rw [imageSubobject_mono, mk_arrow]))
    (B.image_le_span.mpr fun i hi => ?_)
  rw [← B.mask_in (show i ∈ cage w (w i) from rfl), ← assoc, assoc f, ← B.segment_unpack w eqn, ← assoc f,
    show f ≫ B.segment w eqn (w i) = 0 from h i hi, zero_comp, zero_comp]

abbrev rawCrate := B.crate w (g := 0) (fun _ => rfl) B.fits_zero

lemma expand (h : ∀ i, b i = w i) (fit : B.Fits b) (le : B.shelf 0 ≤ B.shelf b) :
    Crate.Expand p (B.rawCrate w) (B.crate w h fit) (ofLE _ _ le) := by
  intro n
  unfold rawCrate crate
  rw [← cancel_mono (B.kernel w n).arrow, nsmul_comp, assoc,
    segment_arrow, ofLE_arrow_assoc, segment_arrow]
  simp [pn_nat]

end Carton
end BSD.P4.Canister

namespace BSD.P4.Canister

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

lemma total_inclusion {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {X Y : C} (s : BinSum X Y)
    {U U' : Subobject X} {V V' : Subobject Y} (a : U ≤ U') (b : V ≤ V') :
    ofLE _ _ (s.subobj_mono a b) =
      (s.subSum U V).map (s.subSum U' V') (ofLE _ _ a) (ofLE _ _ b) := by
  rw [← cancel_mono (s.subobj U' V').arrow, ofLE_arrow, BinSum.subSum_arrow, BinSum.subSum_arrow,
    BinSum.map_map, ofLE_arrow, ofLE_arrow]

namespace Plan

variable (P : Plan r j A) (m : Meter)

abbrev atom (i n) := (P.box i).kernel (fun k => (m.b r i k).toNat) n

abbrev dryCrate (i) := (P.box i).rawCrate (fun k => (m.b r i k).toNat)

abbrev potCrate (i) := (P.box i).crate (fun k => (m.b r i k).toNat)
  (g := (↑)) (fun k => (Int.toNat_of_nonneg (m.b_nonneg r i k)).symm) (P.pot_fits m i)

lemma expandLane (i) : Crate.Expand p (P.dryCrate m i) (P.potCrate m i) (ofLE _ _ (P.dry_pot m i)) :=
  fun _ => Carton.expand ..

abbrev drySums : Sums (fun i => (P.dry i : C)) := fun i => (P.bin i).subSum ..

abbrev potSums : Sums (fun i => (P.pot m i : C)) := fun i => (P.bin i).subSum ..

abbrev atomSums (n) := std (fun i => (P.atom m i n : C))

lemma tailLane (i n) {X : C} (z : X ⟶ (P.pot m i : C))
    (h : ∀ k ≤ 1000 * n, z ≫ (P.potCrate m i).pr k = 0) :
    imageSubobject (z ≫ (P.pot m i).arrow) ≤ P.steam m n i :=
  (P.box i).tail _ _ _ z _ fun k hk => h _ (by
    have hk : m.b r i k ≤ 1000 * n := le_of_not_gt hk
    exact Int.toNat_le.mpr (by exact_mod_cast hk))

def DryCrate (i) : Crate (P.Dry i : C) (fun n => (P.atomSums m n i).pt) :=
  Crate.duo (P.dryCrate m _) (P.dryCrate m _) (P.drySums i) (fun n => P.atomSums m n i)

def PotCrate (i) : Crate (P.Pot m i : C) (fun n => (P.atomSums m n i).pt) :=
  Crate.duo (P.potCrate m _) (P.potCrate m _) (P.potSums m i) (fun n => P.atomSums m n i)

lemma Dry_Pot (i) : P.Dry i ≤ P.Pot m i := BinSum.subobj_mono _ (P.dry_pot m _) (P.dry_pot m _)

lemma expand (i) : Crate.Expand p (P.DryCrate m i) (P.PotCrate m i) (ofLE _ _ (P.Dry_Pot m i)) := by
  rw [total_inclusion _ (P.dry_pot m _) (P.dry_pot m _)]
  exact Crate.Expand.duo _ _ _ (P.expandLane m _) (P.expandLane m _)

lemma tail (i n) {X : C} (z : X ⟶ (P.Pot m i : C))
    (h : ∀ k ≤ 1000 * n, z ≫ (P.PotCrate m i).pr k = 0) :
    imageSubobject (z ≫ (P.Pot m i).arrow) ≤ P.Steam m n i := by
  rw [← all_iff, BinSum.mapsTo_subobj_right, BinSum.subSum_arrow]
  rw [assoc, BinSum.map_fst, assoc, BinSum.map_snd, ← assoc z, ← assoc z, all_iff, all_iff]
  have ht := fun k e => Crate.tail_duo _ _ (P.potSums m i) (fun n => P.atomSums m n i) (h k e)
  exact ⟨P.tailLane m _ _ _ (fun k e => (ht k e).1), P.tailLane m _ _ _ (fun k e => (ht k e).2)⟩

abbrev dPot (i) := (Blocks.basic _).d (P.potSums m) i

abbrev dAtom (n i) := (Blocks.basic _).d (P.atomSums m n) i

lemma pr_d (n i) :
    P.dPot m i ≫ (P.PotCrate m (i + 1)).pr n =
      (P.PotCrate m i).pr n ≫ P.dAtom m n i :=
  ((Blocks.basic_inter (fun i => (P.potCrate m i).pr n)).d _ _ i).symm

lemma dArrow (i) :
    P.dPot m i ≫ (P.Pot m (i + 1)).arrow = (P.Pot m i).arrow ≫ P.BasicD i := by
  rw [BinSum.subSum_arrow, BinSum.subSum_arrow]
  exact ((Blocks.basic_inter (fun i => (P.pot m i).arrow)).d _ _ i).symm

end Plan

lemma tilt_edge {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {A B Z : C} (s : BinSum A B) (H : Z ⟶ A) (j : Z ⟶ B) [Mono j]
    {U V} (h : U ≤ V) :
    ofLE _ _ (tilt.mono s H j h) =
      (tilt.duo s H j U).map (tilt.duo s H j V) (ofLE _ _ h) (𝟙 _) := by
  rw [← cancel_mono (tilt s H j V).arrow, ofLE_arrow]
  apply (tilt.duo s H j U).hom_ext'
  · rw [tilt.left, BinSum.inl_map_assoc, tilt.left, ofLE_arrow_assoc]
  · rw [tilt.right, BinSum.inr_map_assoc, tilt.right, id_comp]

section
variable {K : ℤ → C} (s : Sums K)
abbrev start (i) := (Blocks.basic K).d s i

abbrev ender (i) := backward (fun j => 𝟙 (K j)) (add_sub_cancel_right _ _).symm (s (i + 1)) (s i)

lemma anticomm {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape (Discrete ℕ) C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {K : ℤ → C} (s : Sums K) (i) :
    start s (i + 1) ≫ ender s (i + 1) + ender s i ≫ start s i = 𝟙 _ := by
  unfold start Blocks.d ender
  rw [backward_formula]
  simp [off]
end

namespace Bulb

variable {P : Plan r j A} {R : CochainComplex C ℤ} {M L : ∀ i, Subobject (R.X i)} (B : Bulb P R M L)

abbrev rootsFork (i) := { tilt.duo (B.s i) (B.y i) (M i).arrow (P.Dry (i + 1)) with pt := B.EU.X i }

abbrev bin (i n) := BinSum.std (P.atomSums B.m n (i + 1)).pt (Crate.single (M i : C) n)

abbrev K (i n) := (B.bin i n).pt

def dryCrate (i) : Crate (B.EU.X i) (B.K i) :=
  Crate.duo (P.DryCrate B.m _) (Crate.solo _) (B.rootsFork i) (B.bin i)

def wetCrate (i) : Crate (B.ED.X i) (B.K i) :=
  Crate.duo (P.PotCrate B.m _) (Crate.solo _) (B.fork i) (B.bin i)

lemma expand (i) : Crate.Expand p (B.dryCrate i) (B.wetCrate i) (B.grow.f i) := by
  have e : B.grow.f i = (B.rootsFork i).map (B.fork i)
      (ofLE _ _ (P.Dry_Pot B.m (i + 1))) (𝟙 _) := by
    rw [grow, IsSub.ofLE_f]
    exact tilt_edge (B.s i) (B.y i) (M i).arrow (P.Dry_Pot B.m (i + 1))
  rw [e]
  exact Crate.Expand.duo _ _ _ (P.expand B.m _) (Crate.solo_expand _ _)

def δ (i n) : B.K i n ⟶ B.K (i + 1) n :=
  (B.bin i n).map (B.bin (i + 1) n) (P.dAtom B.m n (i + 1)) 0

def back (i n) : B.K (i + 1) n ⟶ B.K i n :=
  (B.bin (i + 1) n).map (B.bin i n) (ender (P.atomSums B.m n) (i + 1)) 0

lemma anti (i) {n} (hn : 0 < n) :
    B.δ (i + 1) n ≫ B.back (i + 1) n + B.back i n ≫ B.δ i n = 𝟙 _ := by
  have e : (0 : Crate.single (M (i + 1) : C) n ⟶ _) = 𝟙 _ := by
    cases n
    · omega
    · exact (isZero_zero C).eq_of_tgt ..
  unfold δ back
  rw [BinSum.map_map, BinSum.map_map, ← BinSum.map_add, zero_comp, zero_comp, add_zero, e,
    anticomm, BinSum.map_id]

def dPair (i) : B.ED.X i ⟶ B.ED.X (i + 1) :=
  (B.fork i).map (B.fork (i + 1)) (P.dPot B.m (i + 1)) 0

lemma pr_d (i n) :
    B.dPair i ≫ (B.wetCrate (i + 1)).pr n = (B.wetCrate i).pr n ≫ B.δ i n := by
  unfold dPair wetCrate Crate.duo δ
  rw [BinSum.map_map, BinSum.map_map, zero_comp, comp_zero, Plan.pr_d]

lemma fork_left (i) :
    (B.fork i).inl ≫ (B.trunk i).arrow = (P.Pot B.m (i + 1)).arrow ≫ (B.s i).inl :=
  tilt.left ..

lemma error_left (i) :
    (B.fork i).inl ≫ (B.ED.d i (i + 1) - B.dPair i) ≫ (B.trunk (i + 1)).arrow =
      (P.Pot B.m (i + 1)).arrow ≫
        ((B.s i).inl ≫ B.vase.d i (i + 1) - P.BasicD (i + 1) ≫ (B.s (i + 1)).inl) := by
  have e : B.ED.d i (i + 1) ≫ (B.trunk (i + 1)).arrow = (B.trunk i).arrow ≫ B.vase.d i (i + 1) :=
    (B.trunk_sub.ι.comm ..).symm
  rw [sub_comp, e, comp_sub, comp_sub, dPair, BinSum.inl_map_assoc, fork_left,
    ← assoc, fork_left, assoc, ← assoc (P.dPot ..), Plan.dArrow, assoc]

lemma error (i n) {X : C} (z : X ⟶ B.ED.X i)
    (h : ∀ k ≤ 1000 * n, z ≫ (B.wetCrate i).pr k = 0) :
    (z ≫ (B.ED.d i (i + 1) - B.dPair i)) ≫ Adic.mk ((p : ℕ) ^ (n + 1)) _ = 0 := by
  have e := fun k g => Crate.tail_duo _ _ (B.fork i) (B.bin i) (h k g)
  have l := P.tail B.m (i + 1) n _ fun k g => (e k g).1
  have r : z ≫ (B.fork i).snd = 0 := (comp_id _).symm.trans (e 0 (Nat.zero_le _)).2
  have eq : z = (z ≫ (B.fork i).fst) ≫ (B.fork i).inl :=
    (B.fork i).hom_ext (by rw [assoc, (B.fork i).inl_fst, comp_id])
      (by rw [r, assoc, (B.fork i).inl_snd, comp_zero])
  rw [← scale_arrow (T := B.trunk (i + 1)), eq, assoc _ _ (B.trunk _).arrow, assoc, error_left, ← assoc,
    MapsTo.comp_push, push_top, Nat.cast_succ]
  exact (B.steam_jump n i).mono_left l

end Bulb
end BSD.P4.Canister

end OAI.NumberTheory.BirchSwinnertonDyer
