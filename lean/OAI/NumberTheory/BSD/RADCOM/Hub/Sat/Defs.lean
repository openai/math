module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.Defs
public import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Defs
public import Mathlib.Logic.Small.Set

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter

inductive Pin (W : Coh)
  | g_ob (x : W.G.Ob)
  | g_arr (x : W.G.Arr)
  | g_cut (x : W.G.Cut)
  | c_ob (x : W.C.Ob)
  | c_arr (x : W.C.Arr)
  | c_cut (x : W.C.Cut)

section Near
variable (W : Coh) [W.Strict]

def Fix (F : Strong W W) : Pin W → Prop
  | .g_ob x => F.g.ob x = x
  | .g_arr x => F.g.arr x = x
  | .g_cut x => F.g.cut x = x
  | .c_ob x => F.c.ob x = x
  | .c_arr x => F.c.arr x = x
  | .c_cut x => F.c.cut x = x

/-- Near-identity filter on strong self-maps: eventually, each prescribed
parameter is literally fixed; closed under all small intersections. -/
def near : Filter (Strong W W) where
  sets := {s | ∃ P : Set (Pin W), Small.{0} P ∧ ∀ F, (∀ p ∈ P, W.Fix F p) → F ∈ s}
  univ_sets := ⟨∅, inferInstance, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro X Y ⟨P,h,H⟩ hXY
    exact ⟨P,h,fun F hF => hXY (H F hF)⟩
  inter_sets := by
    rintro X Y ⟨P,h,H⟩ ⟨Q,k,K⟩
    refine ⟨P ∪ Q,inferInstance,fun F hF => ⟨H F ?_, K F ?_⟩⟩
    · exact fun p hp => hF p (Or.inl hp)
    · exact fun p hp => hF p (Or.inr hp)

lemma near_forall {ι : Type*} [Small.{0} ι] {P : Strong W W → ι → Prop}
    (h : ∀ i, ∀ᶠ F in W.near, P F i) :
    ∀ᶠ F in W.near, ∀ i, P F i := by
  change ∀ i, ∃ s : Set (Pin W), Small.{0} s ∧ ∀ F, (∀ p ∈ s, W.Fix F p) → P F i at h
  choose s hs h using h
  exact ⟨⋃ i, s i, inferInstance, fun F hF i =>
    h i F (fun p hp => hF p (Set.mem_iUnion.mpr ⟨i,hp⟩))⟩

lemma near_pin (p : Pin W) : ∀ᶠ F in W.near, W.Fix F p :=
  ⟨{p}, inferInstance, fun _ h => h p rfl⟩

lemma near_g_ob (x : W.G.Ob) : ∀ᶠ F in W.near, F.g.ob x = x :=
  W.near_pin (.g_ob x)

lemma near_g_arr (x : W.G.Arr) : ∀ᶠ F in W.near, F.g.arr x = x :=
  W.near_pin (.g_arr x)

lemma near_g_cut (x : W.G.Cut) : ∀ᶠ F in W.near, F.g.cut x = x :=
  W.near_pin (.g_cut x)

lemma near_c_ob (x : W.C.Ob) : ∀ᶠ F in W.near, F.c.ob x = x :=
  W.near_pin (.c_ob x)

lemma near_c_arr (x : W.C.Arr) : ∀ᶠ F in W.near, F.c.arr x = x :=
  W.near_pin (.c_arr x)

lemma near_c_cut (x : W.C.Cut) : ∀ᶠ F in W.near, F.c.cut x = x :=
  W.near_pin (.c_cut x)

end Near

open Cardinal hiding mk

/-- Weight bound (not on labels). -/
structure Weight (V : Coh) (k : Cardinal.{1}) : Prop where
  bundle : ∃ s : Set V.C.Ob, #s ≤ k ∧ (∀ A ∈ s, V.Bundle A) ∧
    ∀ A, V.Bundle A → ∃ B ∈ s, ∃ f : V.C.Arr, (f :ₒ A ⟶ B) ∧ f.Iso
  cut (A) : V.Bundle A → #(Set.Iic (V.η.ob A).full) ≤ k

/-- Large enough to take the required unions without increasing size. -/
structure SaturationCard (k : Cardinal.{1}) : Prop where
  infinite : ℵ₀ ≤ k
  big (I : Type) : Cardinal.lift.{1} #I ≤ k
  pow (I : Type) : k ^ (Cardinal.lift.{1} #I) ≤ k

variable {W V : Coh}

/-- Preservation of spectator tests at a pair of generic objects. -/
def Strong.SpectAt [W.Strict] [V.Strict] (F : Strong W V) (T P : W.G.Ob) : Prop :=
  ∀ ⦃n⦄ ⦃D⦄ ⦃K K' : Fin n → W.G.Cut⦄ ⦃r⦄, SpectBound T P D K K' r →
    SpectBound (F.g.ob T) (F.g.ob P) (F.g.cut D) (F.g.cut ∘ K) (F.g.cut ∘ K') r

/-- Preservation of spectator tests on bundles. -/
def Strong.Spect [W.Strict] [V.Strict] (F : Strong W V) : Prop :=
  ∀ ⦃T P⦄, W.Bundle T → W.Bundle P → F.SpectAt (W.η.ob T) (W.η.ob P)

variable [W.Core] [V.Core]

/-- A return through D. Includes the roundtrip (back ∘ up). -/
structure Return (F : Strong W V) (D : Coh) [D.Core] [D.Dense] [D.Trimmed] where
  up : Strong W D
  via : Strong D V
  [trim : via.Trim]
  out : via.CompEq up F
  back : Strong D W
  spect : back.Spect
  roundtrip : Strong W W
  roundtrip_eq : back.CompEq up roundtrip

attribute [instance] Return.trim

/-- For every small list of parameters there is a return fixing them. -/
def Returns (F : Strong W V) : Prop :=
  ∀ ⦃P : Strong W W → Prop⦄, (∀ᶠ g in W.near, P g) →
    ∃ (D : Coh) (_ : D.Core) (_ : D.Dense) (_ : D.Trimmed) (r : Return F D),
      P r.roundtrip

structure MonsterAt (W : Coh) [W.Core] (k : Cardinal.{1}) : Prop extends SaturationCard k where
  weight : W.Weight k
  returns {V : Coh} [V.Core] (F : Strong W V) : F.Spect → V.Weight k → Returns F

/-- Saturated system. Used alongside Dense and Trimmed. -/
class Monster (W : Coh) [W.Core] : Prop where
  some : ∃ k, W.MonsterAt k

/-- Existence theory; proof separate. -/
class SatTheory : Prop where
  exists_sat (W : Coh) [W.Core] [W.Dense] [W.Trimmed] :
    ∃ (V : Coh) (_ : V.Core) (_ : V.Dense) (_ : V.Trimmed) (_ : V.Monster),
      Nonempty (Strong W V)

end OAI.NumberTheory.BSD.RADCOM.Coh
