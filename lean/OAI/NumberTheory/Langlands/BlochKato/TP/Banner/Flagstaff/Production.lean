module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.HueSwatch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Site.Patch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Scan
public import OAI.NumberTheory.Langlands.BlochKato.TP.Song

/-!
# Patching up to the tower
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Y Gait

variable {D : Cadre K} {dye : D.Pigment} {d : Type} [Fintype d]
variable {R : Rates K} {B : Braid D dye} {χ : Chime K d} {S : Finset (Place ℚ)}

set_option backward.isDefEq.respectTransparency.types false in
/-- Inputs to the flag construction. -/
structure Production (R : Rates K) (B : Braid D dye) (χ : Chime K d) (S : Finset (Place ℚ)) where
  eqp : D.Equipped R
  ok : dye.OK
  valid : (D.baseline S).Valid
  z : ℕ
  hz : D.b z = 1
  song : Song B χ R

/-- A particular test: stage, axis, label. -/
structure Test (P : Production R B χ S) where
  c : Site D S
  fresh : c.x ≠ P.z
  p : d
  pitch : Aura.OnPitch χ (label p)

namespace Test

variable {P : Production R B χ S} (t : Test P)

section

variable (a m : ℕ) [NeZero m]

/-- Local answers at amplitude a, modulus m. -/
def localAnswer (v : Place ℚ) (h : ℝ) : D.scalar m →ₗ[D.E.R] D.M (Coef.pair m) :=
  P.song.Z P.z m t.c.x (label t.p) a v h

/-- Normalized answers. -/
def replies : D.scalar m →ₗ[D.E.R] (Place ℚ → D.M (Coef.pair m)) :=
  LinearMap.pi fun v => t.localAnswer a m v t.c.h - t.localAnswer a m (firstPlace S) 1

lemma replies_eq (u v) : t.replies a m u v =
    t.localAnswer a m v t.c.h u - t.localAnswer a m (firstPlace S) 1 u := rfl

variable {a}

lemma reply_patch (ha : 0 < a) (u) : ∃! y, t.c.Reads (t.replies a m u) y := by
  have law := P.song.smooth P.hz m
  apply t.c.patch P.eqp
  · intro v
    rw [replies_eq]
    apply Submodule.sub_mem
    · rw [t.c.perch_tack]
      exact law.mem ⟨t.fresh, t.c.width⟩ t.pitch ha _ t.c.h_one u
    · refine (P.eqp.rect _).mono (t.c.perch_nn v) ?_
      rw [show (0 : ℕ →₀ Pole K) = (((1 : ℝ) - 1) • tack K t.c.x (berth (firstPlace S))).1 by simp]
      exact law.mem ⟨t.fresh, t.c.width⟩ t.pitch ha _ le_rfl u
  · rw [replies_eq, t.c.perch_tack, t.c.head_tack]
    exact law.compat ⟨t.fresh, t.c.width⟩ t.pitch ha _ le_rfl t.c.h_one u

private lemma reply_linear (ha : 0 < a) :
    ∃ f : D.scalar m →ₗ[D.E.R] D.X (Coef.pair m) t.c.page,
      ∀ u, t.c.Reads (t.replies a m u) (f u) := by
  choose f hf using fun u => (t.reply_patch m ha u).exists
  refine ⟨⟨⟨f, fun u v => ?_⟩, fun r u => ?_⟩, hf⟩
  · refine (t.reply_patch m ha _).unique (hf _) ?_
    rw [map_add]
    exact (hf u).add (hf v)
  · refine (t.reply_patch m ha _).unique (hf _) ?_
    rw [map_smul]
    exact (hf u).smul r

end

lemma replies_map (a) {m n} [NeZero m] [NeZero n] (h : m ∣ n) (u) :
    t.replies a m ((D.piano 0).red h u) =
      D.map (U := Coef.pair n) (V := Coef.pair m) (bellPair h) ∘ t.replies a n u := by
  funext v
  rw [Function.comp_apply, replies_eq, replies_eq, map_sub]
  exact congrArg₂ _ (P.song.red P.z h ..).symm (P.song.red P.z h ..).symm

/-- All-moduli criterion. -/
def Produced (a : ℕ) (f : (D.piano 0).Full →ₗ[D.E.R] (D.tower t.c.page).Full) : Prop :=
  ∀ (m) [NeZero m] u,
    t.c.Reads (t.replies a m ((D.piano 0).proj m u)) ((D.tower t.c.page).proj m (f u))

lemma produce (a) : ∃ f, 0 < a → t.Produced a f := by
  by_cases ha : 0 < a
  · choose f hf using fun (m) [NeZero m] => t.reply_linear m ha
    have compat : (D.piano 0).Compat (D.tower t.c.page) f := by
      constructor
      intro m n _ _ h u
      refine (t.reply_patch m ha _).unique ?_ (hf m _)
      rw [replies_map]
      exact (hf n u).map (V := Coef.pair m) (bellPair h)
    refine ⟨(D.piano 0).map _ f, fun _ m _ u => ?_⟩
    rw [compat.proj_map]
    exact hf _ _
  exact ⟨0, fun h => (ha h).elim⟩

/-- The operator for the test. Only specified at positive amplitudes. -/
def operator (a) := (t.produce a).choose

lemma produced {a} (ha : 0 < a) : t.Produced a (t.operator a) :=
  (t.produce a).choose_spec ha

end Test

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff
