module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Score.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Plaza

/-!
# Bridge: tables and quotients, pitches and period keys; model assembly
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent Score Impact Replay

open Raw Common
variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {R : Type} [CommRing R] {J : Type 1} [LargeCategory J]
  (A : Atlas K S)
variable (z : J ⥤ Arms K S)

open Filter

lemma fixed {G : Type} [Group G] [TopologicalSpace G] (M : CRep R G)
    [DiscreteTopology M] [Finite M] : IsLocallyConstant (fun g => M.ρ g) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have h : ∀ᶠ t in nhds g, ∀ x, M.ρ t x = M.ρ g x := by
    refine eventually_all.mpr fun x => ?_
    have : Continuous (fun a => M.ρ a x) := CRep.continuous_ρ continuous_id continuous_const
    exact (this.tendsto g).eventually (show ∀ᶠ t in nhds (M.ρ g x), t = M.ρ g x by simp)
  exact h.mono fun _ ht => LinearMap.ext ht

variable (R)

abbrev ensemble :
    Orchestra (Players A z R (some S)) (winds A) z R where
  view := view R A z (some S)
  additive := inferInstance
  tone M j := tone (M.obj j)
  small M j := (small_iff _).mpr (M.good j)
  fixed M j := fixed (M.obj j)
  step M {_ _} f := carries (M.map f)
  changeCoeff {M _} u j := carries (M := M.obj j) (q := .id _) (u.app j)

variable {z}

abbrev keys (d : Replay.Dial (pit A z)) : Keys (winds A) z where
  slots := d.D
  rotate j a g := a * d.χ j g
  back f := d.α f

abbrev tables (d : Replay.Dial (pit A z)) :
    Tables (ensemble R A z) (keys A d) (d.B R S) where
  read _ _ := LinearEquiv.refl _ _
  natural _ _ _ _ := rfl
  act _ _ _ _ _ := rfl
  step _ {_ _} _ _ _ := rfl

/-- Pitches from tuners and vice versa. -/
abbrev pitch (s : Tuner (pit A z)) : Pitch (winds A) z :=
  ⟨s.N, @s.le⟩

abbrev tuner (s : Pitch (winds A) z) : Tuner (pit A z) :=
  ⟨s.N, @s.le⟩

lemma deep {q : Pitch (winds A) z → Prop}
    (h : ∀ᶠ s : Tuner (pit A z) in atBot, q (pitch A s)) : Deep q := by
  obtain ⟨s, hs⟩ := eventually_atBot.mp h
  exact ⟨pitch A s, fun t htt => hs (tuner A t) htt⟩

abbrev change (s : Tuner (pit A z)) :
    Change (ensemble R A z) (pitch A s) where
  B := s.dial.B R S
  Q := s.dial.Q R S
  π := s.dial.π R S
  tables := tables R A s.dial
  surjective M j := ((M.obj j).tableSES (s.dial.χ j)).surjective
  kernel M j x := by
    have h := ((M.obj j).tableSES (s.dial.χ j)).exact x
    exact h.trans (exists_congr fun _ => eq_comm)

/-- Key for any choice of character. -/
abbrev key (χ : GalS K S →ₜ* Duplex) :
    Key (Replay.world S A.ref) where
  D := Duplex
  a := -1
  double := ⟨by decide, by decide⟩
  χ a := χ.comp (placeInto A.ref a)
  sq f g := by cases f <;> rfl

variable (z) (χ : GalS K S →ₜ* Duplex)

abbrev keyFor : Key (pit A z) := (key A χ).reindex z

lemma beat (n : ℕ) (M : Players A z R (some S)) (j)
    (x : Duplex → M.obj j) (a : Duplex) :
    (((((keyFor A z χ).duo R S).obj M).d n ↑(n+1)).app j x) a =
      if n % 2 = 0 then x a - x (-1 * a) else x a + x (-1 * a) := by
  rw [Duo.obj_d, Duo.δ]
  split
  · exact congrArg (fun f => (f x) a)
      ((M.obj j).tableπ_diff ((keyFor A z χ).χ j) (-1 : Duplex))
  · exact congrArg (fun f => (f x) a)
      ((M.obj j).tableSum_unit ((keyFor A z χ).χ j) (keyFor A z χ).double)

abbrev pulse : Pulse (ensemble R A z) χ where
  F := ((keyFor A z χ).period R S).F
  negative := ((keyFor A z χ).period R S).geX
  tables _ := tables R A (keyFor A z χ).dial
  differential := beat R A z χ

/-! ## Model recipe given the audience -/

variable {R z}

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
open CochainComplex.mappingFiber
open BSD.SharedCat

section
variable {D : Type*} [Category* D] [Abelian D]
variable (g : Replay.Engine (Players A z R (some S)) D)

abbrev saved (s : Tuner (pit A z)) :
    Save (change R A s) g.F where
  F := (g.save (s.layer R S)).F
  additive := inferInstance
  p := {
    app _ := π _
    naturality _ _ u := map_π (h := NatTrans.naturality
      (Functor.whiskerRight (s.layer R S).π g.F) u) ..
  }
  q _ i j h := snd _ i j h
  natural u _ _ _ := map_f_snd (h := NatTrans.naturality
    (Functor.whiskerRight (s.layer R S).π g.F) u) ..
  diff _ _ _ _ := d_snd ..
  split _ i j h _ x y :=
    ⟨liftX _ i j h x y,
     ⟨liftX_fst .., liftX_snd ..⟩,
     fun _ hz => hom_ext _ j h (hz.1.trans (liftX_fst ..).symm) (hz.2.trans (liftX_snd ..).symm)⟩

variable {E : Type 1} [Category.{1} E] [Preadditive E]

abbrev stretched (p : Replay.Engine E E) (f : Replay.Engine E D) :
    Stretch p.F f.F where
  F := (f.per p).F
  additive := inferInstance
  has M := inferInstanceAs
    (HomologicalComplex₂.HasTotal (f.bi.obj (p.F.obj M)) (.up ℤ))
  e _ := .refl _
  natural u := (Category.comp_id ((f.per p).F.map u)).trans (Category.id_comp _).symm

end

variable {C : P4.Context} {B : Wire (plaza C)} {T : Source (Hub.lobby A)}
  {X : Expansion B T}

variable (a : Audience X (ensemble R A z)) [a.H.Additive]
  (x : Ch (Players A z R (some S))) (s t : Tuner (pit A z))

abbrev performance : Play X χ (pitch A s) (pitch A t) (sing A x) where
  ensemble := Players A z R (some S)
  O := ensemble R A z
  x := x
  presents := rfl
  pulse := pulse R A z χ
  first := change R A s
  second := change R A t
  audience := a
  late := saved A (center a.H) t
  early := saved A ((center a.H).save (t.layer R S)) s
  result := stretched ((keyFor A z χ).period R S)
    (core a.H (s.layer R S) (t.layer R S))

lemma performance_model :
    (performance A χ a x s t).model =
      recipe a.H ((keyFor A z χ).period R S) (s.layer R S) (t.layer R S) x := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings
