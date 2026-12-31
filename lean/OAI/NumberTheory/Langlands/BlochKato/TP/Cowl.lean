module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Crew
public import OAI.NumberTheory.Langlands.BlochKato.TP.SpokesCap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.WarpLicense
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Forge

/-!
# Decoding caps under coats

This notation presents single decoder maps (also in coefficient towers) and
the column valued simultaneous decoder once in scalar coordinates. Decoding
works on caps guarded by the pin, in particular on caps for just that pin.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Fabric

open Function DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G : Fabric R D} {e : ℝ →+o D} {S : List (ℝ →+o D)} {K : Set D} {a b : ℝ}

theorem Spokes.capGuard {ι : Type} [Fintype ι] (s : F.Spokes G ι)
    (g : F.CapGuard e S K) : G.CapGuard e S K :=
  fun t ht => (g t ht).imp fun _ ⟨ha,i⟩ => ⟨ha,s.covers i⟩

theorem Probe.OK.dec_restrict_bij {w : Probe F G e b} (h : w.OK)
    (ha : 0 ≤ a) (f : F.Covers {e a} K) (g : G.Covers {e a} K) (d) :
    Bijective (((w.dec.op a ha).restrict f).diag d).f := by
  have left {F G : Fabric R D} {w : Probe F G e b} (h : w.OK)
      (f : F.Covers {e a} K) (g : G.Covers {e a} K) :
      LeftInverse (((w.enc.op a ha).restrict g).diag d).f
        (((w.dec.op a ha).restrict f).diag d).f := by
    intro z
    rw [← LinearMap.comp_apply, ← Hom.comp_f, ← Op.putL_diag,
      ← Op.restrict_putL]
    change ((((w.enc.comp w.dec).op a ha).restrict g).diag d).f z = _
    rw [h.enc_dec]
    simp [Taut.id]
  exact ⟨(left h f g).injective, fun z => ⟨_, left h.symm g f z⟩⟩

end Studio.Fabric

namespace ENV.Coat

open DC Function
open scoped LiftChain

open Studio Local

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I}

variable (O : Coat S T) (x : ℕ) (A C : ℝ) (m : ℕ)
  {J J' : List (ℝ →+o Paint K)} {L L' : Set (Paint K)} {a a' : ℝ}
  {d d' : Paint K}

local notation "e" => timer p (tack K x)
local notation "Y" => T.patch x A C
local notation "s" => Fabric.powSpokes (X.F m) I

/-- Window coordinates. -/
def shade (ha : 0 ≤ a) (g : (X.F m).Covers {e a} L)
    (d) (i : I) : ((Y).F m).slot L d ⟶d (X.F m).slot L d :=
  (((s).pr L i).diag d).comp
    ((((O.probe x A C m).dec.op a ha).restrict ((s).covers g)).diag d)

abbrev shadeCut (L d) (ha : 0 ≤ a) (i : I) :=
  O.shade x A C m ha ((X.F m).covers_subset
    (Set.singleton_subset_iff.mpr (Set.mem_insert (e a) L))) d i

theorem shade_to (ha : 0 ≤ a) (g : (X.F m).Covers {e a} L)
    (ha' : 0 ≤ a') (g' : (X.F m).Covers {e a'} L') (h : d ≤ d')
    (j : ((Y).F m).To L d L' d') (k : (X.F m).To L d L' d') (i z) :
    (O.shade x A C m ha' g' d' i).f (j.map.f z) =
      k.map.f ((O.shade x A C m ha g d i).f z) := by
  simp only [shade, Hom.comp_f, LinearMap.comp_apply]
  rw [← (O.probe x A C m).dec.naturality ha ha' ((s).covers g) _ h j ((s).go h k),
    (s).pr_to h k]

theorem shade_bij (h : (O.probe x A C m).OK)
    (ha : 0 ≤ a) (g : (X.F m).Covers {e a} L) (g' : ((Y).F m).Covers {e a} L)
    (d) :
    Bijective (LinearMap.pi fun i => (O.shade x A C m ha g d i).f) :=
  (show Bijective (LinearMap.pi fun i => (((s).pr L i).diag d).f) from
    (s).slot_bij L d).comp (h.dec_restrict_bij ha ((s).covers g) g' d)

/-- Cap coordinates. -/
def decode (g : (X.F m).CapGuard e J L) (d) (i : I) : ((Y).F m).cap J L d ⟶d (X.F m).cap J L d :=
  ((s).capPr J L d i).comp ((O.probe x A C m).dec.extend ((s).capGuard g) d)

def cabin (g : (X.F m).CapGuard e J L) (d) :=
  LinearMap.pi fun i => (O.decode x A C m g d i).f

theorem cabin_apply (g : (X.F m).CapGuard e J L) (d z i) :
    O.cabin x A C m g d z i = (O.decode x A C m g d i).f z := rfl

theorem cabin_bij (g : (X.F m).CapGuard e J L) (h : (O.probe x A C m).OK)
    (f : ((Y).F m).CapGuard e J L) (d) : Bijective (O.cabin x A C m g d) :=
  ((s).cap_bij J L d).comp (h.dec_extend_bij f ((s).capGuard g) d)

theorem decode_cycles_bij (g : (X.F m).CapGuard e J L) (h : (O.probe x A C m).OK)
    (f : ((Y).F m).CapGuard e J L) (d n) :
    Bijective (LinearMap.pi fun i => (O.decode x A C m g d i).cycles n) :=
  cols_cycles_bij _ (O.cabin_bij x A C m g h f d) n

theorem decode_eval (g : (X.F m).CapGuard e J L) (d i t) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (k : (X.F m).Covers {e a} (panes J L t)) (z) :
    ((X.F m).capEval J L d t ht).f ((O.decode x A C m g d i).f z) =
      (O.shade x A C m ha k d i).f ((((Y).F m).capEval J L d t ht).f z) := by
  rw [decode, Hom.comp_f, LinearMap.comp_apply, (s).capPr_eval,
    Fabric.Taut.eval_extend _ _ _ ht ha ((s).covers k)]
  rfl

theorem decode_to (g : (X.F m).CapGuard e J L) (g' : (X.F m).CapGuard e J' L')
    (j : ((Y).F m).CapTo J L d J' L' d') (k : (X.F m).CapTo J L d J' L' d')
    (i z) :
    (O.decode x A C m g' d' i).f (j.map.f z) =
      k.map.f ((O.decode x A C m g d i).f z) := by
  simp only [decode, Hom.comp_f, LinearMap.comp_apply]
  rw [← (s).capPr_to k]
  apply congrArg
  exact congrArg (fun f => Hom.f f z) ((O.probe x A C m).dec.extend_natural
    ((s).capGuard g) ((s).capGuard g') j ((s).capTo k)).symm

abbrev dec (L) := O.decode x A C m ((X.F m).capGuard_one e L)
abbrev cab (L) := O.cabin x A C m ((X.F m).capGuard_one e L)

theorem cab_apply (L d z i) : O.cab x A C m L d z i = (O.dec x A C m L d i).f z := rfl

theorem cab_bij (h : (O.probe x A C m).OK) (L d) : Bijective (O.cab x A C m L d) :=
  O.cabin_bij x A C m _ h (Fabric.capGuard_one _ _ _) _

theorem dec_cycles_bij (h : (O.probe x A C m).OK) (L d n) :
    Bijective (LinearMap.pi fun i => (O.dec x A C m L d i).cycles n) :=
  cols_cycles_bij _ (O.cab_bij x A C m h L d) n

theorem dec_slot_of_cover (ha : 0 ≤ a) (k : (X.F m).Covers {e a} L)
    (d i z) :
    (O.dec x A C m L d i).f ((((Y).F m).slotCap [e] L d).f z) =
      ((X.F m).slotCap [e] L d).f ((O.shade x A C m ha k d i).f z) := by
  simp only [dec, decode, shade, Hom.comp_f, LinearMap.comp_apply]
  rw [← (s).capPr_slot]
  apply congrArg
  exact Fabric.Taut.cap_slot_of_cover _ ha _ _

theorem dec_eval (L d i t) (ht : 0 ≤ t) (z) :
    ((X.F m).capEval [e] L d t ht).f ((O.dec x A C m L d i).f z) =
      (O.shadeCut x A C m L d ht i).f ((((Y).F m).capEval [e] L d t ht).f z) :=
  O.decode_eval x A C m _ d i t ht ht _ z

theorem dec_up (L) (h : d ≤ d') (i z) :
    (O.dec x A C m L d' i).f ((((Y).F m).capUp [e] L h).f z) =
      ((X.F m).capUp [e] L h).f ((O.dec x A C m L d i).f z) :=
  O.decode_to x A C m _ _ _ _ i z

theorem dec_res (h : L ⊆ L') (d i z) :
    (O.dec x A C m L' d i).f ((((Y).F m).capRes [e] h d).f z) =
      ((X.F m).capRes [e] h d).f ((O.dec x A C m L d i).f z) :=
  O.decode_to x A C m _ _ _ _ i z

def deck (h : (O.probe x A C).OK) (g : ∀ m, (X.F m).CapGuard e J L)
    (d) (i : I) : (Y).cap J L d ⟶l X.cap J L d :=
  ((X.powSpokes I).capPr J L d i).comp
    ((O.probe x A C).dec.extend h.dec
      (fun m => ((X.F m).powSpokes I).capGuard (g m)) d)

theorem deck_f (h : (O.probe x A C).OK) (g : ∀ m, (X.F m).CapGuard e J L)
    (d i) :
    (O.deck x A C h g d i).f m = O.decode x A C m (g m) d i := rfl

namespace Crew

variable {O x A C m} {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}

abbrev decode (c : O.Crew ρ D) (x A C)
    (g : ∀ m, (X.F m).CapGuard (timer p (tack K x)) J L) :=
  O.deck x A C (c.ok x A C) g

theorem decode_f (c : O.Crew ρ D) (x A C)
    (g : ∀ m, (X.F m).CapGuard (timer p (tack K x)) J L) (d i m) :
    (c.decode x A C g d i).f m = O.decode x A C m (g m) d i := rfl

abbrev dec (c : O.Crew ρ D) (x A C L) :=
  c.decode x A C (fun _ => Fabric.capGuard_one _ _ L)

theorem dec_f (c : O.Crew ρ D) (x A C L d i m) :
    (c.dec x A C L d i).f m = O.dec x A C m L d i := rfl

end Crew
end ENV.Coat
end OAI.NumberTheory.Langlands.BlochKato.TP
