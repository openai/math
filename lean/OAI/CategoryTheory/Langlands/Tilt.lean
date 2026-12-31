module

public import OAI.CategoryTheory.Langlands.TorsionPair.TiltBasic
public import OAI.NumberTheory.Langlands.AF.Resolves.IsKer
public import OAI.NumberTheory.Langlands.EquivBasic
public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.ActionA.ModuleAction
public import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.Naturals
public import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.AF.Resolves.Add
import OAI.NumberTheory.Langlands.AF.Resolves.Lift
import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.Action
import OAI.NumberTheory.Langlands.AF.Resolves.Naturals
import OAI.NumberTheory.Langlands.AF.Resolves.Extend

/-!
# Abelian tilt for a torsion pair

The high class is a regular category; we tilt by taking its abelian exact completion.
We use this to transport additive degrees to lengths, and to lift actions.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

open scoped Ac

namespace OAI.CategoryTheory.Langlands

namespace TorsionPair

variable {C : Ac} [Abel C] (s : TorsionPair C)

section

variable {X Y Z : C}

/-- Strict epis (in the high class). -/
def Cover (f : Mor X Z) : Prop :=
  f.Epic ∧ s.high f.ker.obj

theorem cover {i : Mor X Y} {f : Mor Y Z} (h : ShortExactA i f) (hX : s.high X) :
    s.Cover f :=
  ⟨h.epic, s.high_iso (h.monic.iso f.ker.incl_monic (by simp [h.exact.range])) hX⟩

theorem high_of_cover {f : Mor X Z} (hf : s.Cover f) (h : s.high Z) : s.high X :=
  s.high_extension ⟨f.ker.incl_monic, f.exact_ker, hf.1⟩ hf.2 h

theorem pull {f : Mor X Z} (hf : s.Cover f) (g : Mor Y Z)
    {W : C} (a : Mor W X) (b : Mor W Y)
    (comm : ∀ w, f (a w) = g (b w))
    (ext : ∀ w w', a w = a w' → b w = b w' → w = w')
    (lift : ∀ x y, f x = g y → ∃ w, a w = x ∧ b w = y) :
    s.Cover b := by
  constructor
  · intro y
    obtain ⟨x, hx⟩ := hf.1 (g y)
    obtain ⟨w, _, hw⟩ := lift x y hx
    exact ⟨w, hw⟩
  · have mono : (b.ker.incl ≫ₐ a).Monic :=
      fun _ _ h => b.ker.incl_monic (ext _ _ (by simpa using h)
        ((b.exact_ker.apply_eq_zero _).trans (b.exact_ker.apply_eq_zero _).symm))
    refine s.high_iso (f.ker.incl_monic.iso mono ?_) hf.2
    rw [Sb.range_incl]
    refine Sb.ext fun x => ⟨fun hx => ?_, ?_⟩
    · obtain ⟨w, rfl, hw⟩ := lift x 0 (by simpa using show f x = 0 from hx)
      obtain ⟨z, rfl⟩ := b.exact_ker.exists_of_eq_zero hw
      exact ⟨z, by simp⟩
    · rintro ⟨z, rfl⟩
      change f _ = 0
      simp [comm, b.exact_ker.apply_eq_zero]

theorem cover_cancel (f : Mor X Y) (g : Mor Y Z) (h : s.Cover (f ≫ₐ g)) (hY : s.high Y) :
    s.Cover g := by
  refine ⟨h.1.of_seq, ?_⟩
  suffices hc : s.Cover (bip.desc f g.ker.incl) from
    s.high_epi (bip.short_inl ..).epic (s.high_of_cover hc hY)
  apply s.pull h g bip.fst
  · intro w
    simp [bip.desc, g.exact_ker.apply_eq_zero]
  · intro w w' h₁ h₂
    have h₃ : bip.snd.act w = bip.snd.act w' := g.ker.incl_monic (by
      simpa [bip.desc, h₁] using h₂)
    rw [← bip.pair_eta w, h₁, h₃, bip.pair_eta]
  · intro x y e
    rw [Mor.seq_apply] at e
    obtain ⟨k, hk⟩ := g.exact_ker.exists_of_eq_zero (y := y - f x) (by simp [e])
    exact ⟨bip.pair x k, by simp, by simp [bip.desc, hk]⟩

theorem cover_seq {f : Mor X Y} {g : Mor Y Z} (hf : s.Cover f) (hg : s.Cover g) :
    s.Cover (f ≫ₐ g) := by
  refine ⟨hf.1.seq hg.1, ?_⟩
  let i := (f ≫ₐ g).ker.incl
  let b := g.exact_ker.lift g.ker.incl_monic (i ≫ₐ f)
    (by rw [Mor.seq_assoc]; exact (f ≫ₐ g).exact_ker.seq_eq_zero)
  have hb (w) : f (i w) = g.ker.incl (b w) := by
    rw [← Mor.seq_apply, ← Mor.seq_apply, ExactA.lift_seq]
  refine s.high_of_cover (s.pull hf g.ker.incl i b hb
    (fun _ _ h _ => (f ≫ₐ g).ker.incl_monic h) ?_) hg.2
  intro x y e
  obtain ⟨w, rfl⟩ := (f ≫ₐ g).exact_ker.exists_of_eq_zero (y := x)
    (by simp [e, g.exact_ker.apply_eq_zero])
  exact ⟨w, rfl, g.ker.incl_monic ((hb w).symm.trans e)⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem cover_base {f : Mor X Z} (hf : s.Cover f) (g : Mor Y Z) :
    ∃ (W : C) (b : Mor W Y) (a : Mor W X), s.Cover b ∧ a ≫ₐ f = b ≫ₐ g := by
  let p := bip.desc f (-g)
  let a := p.ker.incl ≫ₐ bip.fst
  let b := p.ker.incl ≫ₐ bip.snd
  have e (w) : f (a w) = g (b w) := sub_eq_zero.mp (by
    simpa [p, a, b, bip.desc, sub_eq_add_neg] using p.exact_ker.apply_eq_zero w)
  refine ⟨_, b, a, s.pull hf g a b e ?_ ?_, Mor.ext fun _ => by simp [e]⟩
  · intro w w' ha hb
    simp only [a, b, Mor.seq_apply] at ha hb
    apply p.ker.incl_monic
    rw [← bip.pair_eta (p.ker.incl w), ha, hb, bip.pair_eta]
  · intro x y h
    obtain ⟨w, hw⟩ := p.exact_ker.exists_of_eq_zero (y := bip.pair x y)
      (by simp [p, bip.desc, h])
    exact ⟨w, by simp [a, hw], by simp [b, hw]⟩

theorem cover_id (X : C) : s.Cover (aid X) :=
  s.cover (i := (0 : Mor 0 X)) (by
    refine ⟨?_, ?_, ?_⟩
    · intro x y _
      have : aid (0 : C) = 0 := Mor.aid_zero C
      suffices (aid (0 : C)) x = (aid (0 : C)) y by simpa
      rw [this]; simp
    · intro x; simp [eq_comm]
    · exact fun x => ⟨x, by simp⟩) s.high_zero

end

/-- Coverage on the high class by strict epis. -/
def covers : Covers s.High where
  cov f := s.Cover (s.inc.map f)
  id _ := s.cover_id _
  seq := s.cover_seq
  cancel {_ Y _ f g} h := s.cover_cancel _ _ h Y.2
  base {_ _ Z _} hf g := by
    obtain ⟨W, b, a, h, e⟩ := s.cover_base hf (s.inc.map g)
    exact ⟨⟨W, s.high_of_cover h Z.2⟩, b, a, h, e⟩

variable {A B D : s.High}

set_option backward.isDefEq.respectTransparency.types false in
/-- Internal mono means the ordinary kernel is low. -/
theorem isMono_iff {f : Mor A B} :
    f.IsMono ↔ s.low (s.inc.map f).ker.obj := by
  let i := (s.inc.map f).ker.incl
  constructor
  · intro h
    refine s.low_iff.mpr fun W hw p => (s.inc.map f).ker.incl_monic.cancel.mp ?_
    rw [Mor.zero_seq]
    let g : Mor (⟨W, hw⟩ : s.High) A := s.sub.liftMor (p ≫ₐ i)
    suffices g = 0 from this
    apply h
    change (p ≫ₐ i) ≫ₐ s.inc.map f = 0
    simp [i, Mor.ker_incl_seq]
  · intro h W g hg
    let p := s.inc.map g
    have he := (s.inc.map f).exact_ker.lift_seq (s.inc.map f).ker.incl_monic p hg
    rw [s.orth W.2 h ((s.inc.map f).exact_ker.lift _ _ _), Mor.zero_seq] at he
    exact he.symm

theorem isMono {f : Mor A B} (hf : (s.inc.map f).Monic) : f.IsMono :=
  fun _ g hg => hf.cancel.mp (show s.inc.map g ≫ₐ _ = 0 ≫ₐ _ by rw [Mor.zero_seq]; exact hg)

/-- Positive-part coreflection preserves kernels. -/
theorem pos_isKer {X Y Z : C} {f : Mor X Y} {g : Mor Y Z}
    (hf : f.Monic) (h : ExactA f g) : IsKer (s.pos.map f) (s.pos.map g) where
  mono := s.isMono (Mor.Monic.of_seq (g := s.into Y) (by rw [s.nat]; exact s.into_monic.seq hf))
  zero := by rw [← AF.map_seq, h.seq_eq_zero, AF.map_zero]
  lift {W} p hp := by
    have h0 : (s.inc.map p ≫ₐ s.into Y) ≫ₐ g = 0 := by
      rw [Mor.seq_assoc, ← s.nat, ← Mor.seq_assoc, ← AF.map_seq, hp, AF.map_zero, Mor.zero_seq]
    refine ⟨s.lift (h.lift hf _ h0), s.sub.incl_faithful ?_⟩
    apply (s.into_monic (X := Y)).cancel.mp
    rw [AF.map_seq, Mor.seq_assoc, s.nat, ← Mor.seq_assoc, s.lift_into, ExactA.lift_seq]

theorem ker (f : Mor A B) :
    ∃ (K : s.High) (i : Mor K A), IsKer i f ∧ (s.inc.map i).Monic := by
  let S := (s.inc.map f).ker
  let i : Mor (s.pos S.obj) A := s.sub.liftMor (s.into _ ≫ₐ S.incl)
  have m : (s.inc.map i).Monic := s.into_monic.seq S.incl_monic
  refine ⟨_, i, ⟨s.isMono m, ?_, ?_⟩, m⟩
  · change (s.into _ ≫ₐ S.incl) ≫ₐ s.inc.map f = 0
    simp [S, Mor.ker_incl_seq]
  · intro W p hp
    let h := (s.inc.map f).exact_ker
    refine ⟨s.lift (h.lift S.incl_monic (s.inc.map p) hp), s.sub.incl_faithful ?_⟩
    rw [AF.map_seq]
    change _ ≫ₐ (s.into _ ≫ₐ S.incl) = _
    rw [← Mor.seq_assoc, s.lift_into]
    exact h.lift_seq ..

theorem factor (f : Mor A B) :
    ∃ (D : s.High) (p : Mor A D) (j : Mor D B),
      p ≫ₐ j = f ∧ s.covers.cov p ∧ j.IsMono := by
  obtain ⟨K, i, k, m⟩ := s.ker f
  let S := (s.inc.map i).range
  let D : s.High := ⟨S.quot, s.high_epi S.proj_epic A.2⟩
  let p : Mor A D := S.proj
  have hp : s.covers.cov p :=
    s.cover ⟨m, (s.inc.map i).exact_range, S.proj_epic⟩ K.2
  let j : Mor D B := S.desc (s.inc.map f) (Mor.range_le_ker_iff.mpr k.zero)
  have e : p ≫ₐ j = f := S.proj_desc ..
  refine ⟨D, p, j, e, hp, ?_⟩
  intro W g hg
  obtain ⟨V, v, a, hv, he⟩ := s.covers.base hp g
  obtain ⟨b, rfl⟩ := k.lift a
    (by rw [← e, ← Mor.seq_assoc, he, Mor.seq_assoc, hg, Mor.seq_zero])
  have hz : i ≫ₐ p = 0 := (s.inc.map i).exact_range.seq_eq_zero
  apply s.sub.incl_faithful
  apply hv.1.cancel.mp
  rw [← AF.map_seq, ← he, Mor.seq_assoc, hz]
  simp

theorem regular : s.covers.Regular where
  ker f := by
    obtain ⟨K, i, h, _⟩ := s.ker f
    exact ⟨K, i, h⟩
  factor := s.factor
  iso {X Y f} hc m := by
    have hz : IsZeroA (s.inc.map f).ker.obj := s.orth hc.2 (s.isMono_iff.mp m) _
    have h : (s.inc.map f).Monic := (s.inc.map f).exact_ker.monic_iff.mpr (hz.eq_from _)
    exact h.isIso hc.1

end TorsionPair
end OAI.CategoryTheory.Langlands

namespace OAI.CategoryTheory.Langlands

universe u
variable {C : Ac.{u}} [Abel C]

/-- An abelian tilt. This refers to the subcategory resolved by the high class in
the usual tilt at a torsion pair. Here we do not need to identify it as such or
assume the high class supplies all objects by (co)resolutions. -/
structure AbTilt (s : TorsionPair C) where
  cat : Ac.{u}
  [abel : Abel cat]
  i : AF s.High cat
  resolves : i.Resolves
  epic {A B : s.High} (f : Mor A B) : (i.map f).Epic ↔ s.covers.cov f

attribute [instance] AbTilt.abel

theorem TorsionPair.nonempty_tilt [ExRegAPI] {C : Ac.{0}} [Abel C] (s : TorsionPair C) :
    Nonempty (AbTilt s) := by
  obtain ⟨cat, abel, i, hi, hf⟩ := ExRegAPI.exists_completion s.regular
  exact ⟨⟨cat, i, hi, hf⟩⟩

namespace AbTilt

variable {s : TorsionPair C} (t : AbTilt s)
variable {A B D : s.High}

theorem monic (f : Mor A B) : (t.i.map f).Monic ↔ s.low (s.inc.map f).ker.obj :=
  t.resolves.isMono_iff.symm.trans s.isMono_iff

theorem map_short {f : Mor A B} {g : Mor B D}
    (h : ShortExactA (s.inc.map f) (s.inc.map g)) :
    ShortExactA (t.i.map f) (t.i.map g) := by
  have hc : s.covers.cov g := s.cover h A.2
  have hk : IsKer f g := by
    refine ⟨s.isMono h.monic, h.exact.seq_eq_zero, ?_⟩
    intro W p hp
    exact ⟨h.exact.lift h.monic (s.inc.map p) hp, h.exact.lift_seq ..⟩
  obtain ⟨m, e⟩ := t.resolves.isKer_iff.mp hk
  exact ⟨m, e, (t.epic g).mpr hc⟩

theorem reflect_short {f : Mor A B} {g : Mor B D}
    (h : ShortExactA (t.i.map f) (t.i.map g)) :
    ShortExactA (s.inc.map f) (s.inc.map g) := by
  obtain ⟨e, hK⟩ := (t.epic g).mp h.epic
  let K : s.High := ⟨_, hK⟩
  let a : Mor K B := (s.inc.map g).ker.incl
  have k : ShortExactA (s.inc.map a) (s.inc.map g) :=
    ⟨(s.inc.map g).ker.incl_monic, (s.inc.map g).exact_ker, e⟩
  have h' := t.map_short k
  let p := t.resolves.full.preimageIso t.resolves.faithful
    (h.monic.iso h'.monic (h.exact.range.trans h'.exact.range.symm))
  have eqn : p.hom ≫ₐ a = f := t.resolves.faithful (by
    rw [AF.map_seq, AF.Full.map_preimageIso_hom, Mor.Monic.iso_hom])
  have hp := s.inc.map_isIso p.hom_isIso
  rw [← eqn, AF.map_seq]
  exact ⟨hp.monic.seq k.monic, (ExactA.epi_seq hp.epic).mpr k.exact, e⟩

/-- The positive-part functor with target the tilt. -/
def cut : AF C t.cat := s.pos.seq t.i

theorem leftExact : t.cut.LeftExact := by
  intro X Y Z f g h hf
  exact (t.resolves.isKer_iff.mp (s.pos_isKer hf h)).symm

def round : AI (s.inc.seq t.cut) t.i where
  app W := t.i.iso (s.round W)
  natural f := by
    change t.i.map (s.pos.map (s.inc.map f)) ≫ₐ t.i.map _ = t.i.map _ ≫ₐ t.i.map f
    rw [← AF.map_seq, ← AF.map_seq, s.nat_round]

/-- Short exact sequences whose kernel is high remain exact after the cut. -/
theorem cut_cover {Y Z : C} {g : Mor Y Z} (hg : s.Cover g) : (t.cut.map g).Epic := by
  obtain ⟨W, b, a, hb, e⟩ := s.cover_base hg (s.into Z)
  let V : s.High := ⟨W, s.high_of_cover hb (s.part_high Z)⟩
  let f : Mor V (s.pos Y) := s.lift a
  have eqn : s.inc.map (f ≫ₐ s.pos.map g) = b := by
    apply (s.into_monic (X := Z)).cancel.mp
    rw [AF.map_seq, Mor.seq_assoc, s.nat, ← Mor.seq_assoc, s.lift_into]
    exact e
  refine (t.epic (s.pos.map g)).mpr (s.covers.cancel (f := f) ?_)
  change s.Cover _
  rwa [eqn]

theorem cut_short {X Y Z : C} {f : Mor X Y} {g : Mor Y Z}
    (h : ShortExactA f g) (hX : s.high X) :
    ShortExactA (t.cut.map f) (t.cut.map g) :=
  let h' := t.leftExact h.exact h.monic
  ⟨h'.2, h'.1, t.cut_cover (s.cover h hX)⟩

/-- A separating degree extends to a (possibly nonfaithful) length on the tilt. -/
theorem exists_length (d : C → ℝ)
    (add : ∀ {X Y Z : C} {f : Mor X Y} {g : Mor Y Z}, ShortExactA f g → d Y = d X + d Z)
    (hi : ∀ {X}, s.high X → 0 ≤ d X) (lo : ∀ {X}, s.low X → d X ≤ 0) :
    ∃ ℓ : Length t.cat ℝ, ∀ A, ℓ (t.i A) = d (s.inc A) := by
  have ha : t.i.RelAdditive (fun A => d (s.inc A)) :=
    fun _ _ _ _ _ h => add (t.reflect_short h)
  obtain ⟨v, hadd, heq⟩ := t.resolves.lift_additive ha
  refine ⟨⟨v, ?_, fun h => hadd h, ?_⟩, heq⟩
  · have h : ShortExactA (aid (0 : t.cat)) (aid (0 : t.cat)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro x y; simp
      · intro x
        have hx : x = 0 := by
          have : (aid (0 : t.cat)) x = 0 := by rw [Mor.aid_zero]; simp
          simpa
        simp [hx]
      · intro x; exact ⟨x, by simp⟩
    exact add_left_cancel ((hadd h).symm.trans (add_zero _).symm)
  · intro Z
    obtain ⟨B, p, hp⟩ := t.resolves.cover Z
    obtain ⟨A, k, h⟩ := t.resolves.present hp
    rw [← sub_eq_iff_eq_add'.mpr (hadd h), heq, heq]
    apply sub_nonneg.mpr
    let f := s.inc.map k
    calc d (s.inc A)
        = d f.ker.obj + d f.range.obj := add f.short_factor
      _ ≤ d f.range.obj := add_le_of_nonpos_left (lo ((t.monic k).mp h.monic))
      _ ≤ d f.range.obj + d f.range.quot :=
        le_add_of_nonneg_right (hi (s.high_epi f.range.proj_epic B.2))
      _ = d (s.inc B) := (add f.range.short).symm

end AbTilt
end OAI.CategoryTheory.Langlands

namespace OAI.CategoryTheory.Langlands

variable {C : Ac} [Abel C] {E : Ac}

namespace TorsionPair

variable (s : TorsionPair C)

theorem pos_into (X : C) : s.pos.map (s.into X) = (s.round (s.pos X)).hom :=
  s.sub.incl_faithful (s.into_monic.cancel.mp (s.nat (s.into X)))

def roundAI : AI (s.inc.seq s.pos) (.id _) where
  app := s.round
  natural := s.nat_round

theorem pos_naturals (P : AF s.High E → Prop) : s.pos.ExtendsNaturals P where
  ext {F G} _ _ α β h := by
    refine AT.ext fun W => ?_
    apply (F.map_isIso (s.round W).hom_isIso).cancel_left.mp
    rw [α.natural, β.natural, h]
  lift {F G} _ _ α := by
    refine ⟨((s.roundAI.post F).inv.seq (α.pre s.inc)).seq (s.roundAI.post G).hom,
      fun X => ?_⟩
    change (F.map (s.round (s.pos X)).inv ≫ₐ α.app _) ≫ₐ G.map (s.round (s.pos X)).hom = _
    have h := α.natural (s.into X)
    rw [AF.seq_map, AF.seq_map, s.pos_into] at h
    rw [Mor.seq_assoc, ← h, ← Mor.seq_assoc, ← F.map_seq, IsoA.inv_hom, F.map_aid,
      Mor.aid_seq]

end TorsionPair

namespace AbTilt

variable {s : TorsionPair C} (t : AbTilt s) [Abel E]

theorem naturals : t.cut.ExtendsNaturals (AF.RightExact (D := E)) := by
  have hp := s.pos_naturals (fun _ : AF s.High E => True)
  have hi := t.resolves.naturals E
  constructor
  · intro F G hF hG α β h
    exact hi.ext hF hG α β (hp.eq trivial trivial (α.pre t.i) (β.pre t.i) h)
  · intro F G hF hG α
    obtain ⟨β, hb⟩ := hp.lift (F := t.i.seq F) (G := t.i.seq G) trivial trivial α
    obtain ⟨γ, hg⟩ := hi.lift hF hG β
    exact ⟨γ, fun X => (hg _).trans (hb X)⟩

theorem cut_low {X : C} (h : s.low X) : IsZeroA (t.cut X) := by
  apply t.i.map_isZero
  change aid (s.inc (s.pos X)) = 0
  exact s.into_monic.cancel.mp (s.orth (s.part_high _) h _ |>.trans (Mor.zero_seq _ _).symm)

/-- A left exact functor exact at strict epis and killing low objects
extends to an exact functor on the tilt. -/
theorem extend {F : AF C E} (hF : F.LeftExact)
    (hshort : ∀ {X Y Z} {f : Mor X Y} {g : Mor Y Z},
      ShortExactA f g → s.high X → ShortExactA (F.map f) (F.map g))
    (hlow : ∀ {X}, s.low X → IsZeroA (F X)) :
    ∃ G : AF t.cat E, G.Exact ∧ Nonempty (AI (t.cut.seq G) F) := by
  have hr : t.i.RelExact (s.inc.seq F) := by
    constructor
    · intro A B D f g h
      have h' := hshort (t.reflect_short h) A.2
      exact ⟨h'.exact, h'.epic⟩
    · intro A B f h
      have hz := hlow ((t.monic f).mp h)
      exact (hF (s.inc.map f).exact_ker (s.inc.map f).ker.incl_monic).1.monic_iff.mpr
        (hz.eq_from _)
  obtain ⟨G, hG, ⟨a⟩⟩ := t.resolves.lift_exact hr
  have hu (X : C) : (F.map (s.into X)).IsIso :=
    let h := hshort (s.part X).short (s.part_high X)
    h.monic.isIso (h.exact.epic_iff.mpr ((hlow (s.part_low X)).eq_to _))
  refine ⟨G, hG, ⟨(a.pre s.pos).trans ⟨fun X => (hu X).iso, ?_⟩⟩⟩
  intro X Y f
  change F.map (s.inc.map (s.pos.map f)) ≫ₐ F.map _ = F.map _ ≫ₐ F.map f
  rw [← F.map_seq, s.nat, F.map_seq]

theorem transport {s' : TorsionPair E} (t' : AbTilt s') {F : AF C E}
    (hF : F.Exact) (hi : ∀ X, s.high X → s'.high (F X))
    (lo : ∀ X, s.low X → s'.low (F X)) :
    ∃ G : AF t.cat t'.cat, G.Exact ∧ Nonempty (AI (t.cut.seq G) (F.seq t'.cut)) :=
  t.extend (hF.leftExact.seq t'.leftExact)
    (fun h hx => t'.cut_short (hF h) (hi _ hx))
    (fun h => t'.cut_low (lo _ h))

theorem lift_action {A : Ac} [Tensor A] (S : ActionA C A)
    (hS : ∀ a, (S.right a).Exact)
    (hi : ∀ a X, s.high X → s.high (S.obj X a))
    (lo : ∀ a X, s.low X → s.low (S.obj X a)) :
    ∃ (T : ActionA t.cat A) (k : S.ModFun T),
      k.toAF = t.cut ∧ (∀ a, (T.right a).Exact) ∧ (S.Coherent → T.Coherent) :=
  t.naturals.lift_action S (fun _ => AF.Exact)
    (fun _ _ _ _ _ h e => ⟨h, e⟩) (fun _ _ => AF.RightExact.seq)
    (fun _ _ h => h.rightExact)
    (fun a => t.transport t (hS a) (hi a) (lo a))

end AbTilt
end OAI.CategoryTheory.Langlands
