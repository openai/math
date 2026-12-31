module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Coast
import OAI.NumberTheory.Langlands.Sounds

/-!
# Coasts receding to the lid

A depth condition implies agreement to increasing depth with
the lid tags. We use this for weather both on the disk and on
actual endpoints. No assertion of compact containment of tags.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Filter Cyc
open LatticeModifications Supply FieldSetup

namespace Nub

variable {p : ℕ} [Fact p.Prime] {I J : Type}

structure Distant (U : UFrame I) (y : J) (k : I → J → ℤ) (z : I → Pt p) : Prop where
  high (j) : j ≠ y → Tendsto (fun i => k i j) U.f atTop
  deep : Tendsto (fun i => v (z i).val) U.f atTop

variable {U : UFrame I} {y : J} {k : I → J → ℤ} {z : I → Pt p}

lemma Sound.high (h : Sound U y k z) : Distant U y k z :=
  ⟨h.escape.high,h.deep⟩

lemma Distant.reindex (h : Distant U y k z)
    {I' : Type} {V : UFrame I'} {f : I' → I} (hf : Tendsto f V.f U.f) :
    Distant V y (k ∘ f) (z ∘ f) :=
  ⟨fun j hj => (h.high j hj).comp hf, h.deep.comp hf⟩

lemma Distant.of_branch {B : Type} {V : UFrame B} (b : V.Branch U)
    (h : ∀ᶠ i in V.f, Distant (b.over i) y k z) :
    Distant U y k z where
  high j hj := b.limits (h.mono fun _ hi => hi.high j hj)
  deep := b.limits (h.mono fun _ hi => hi.deep)

lemma Distant.points [DecidableEq J] (h : Distant U y k z) (j : J) :
    Tendsto (fun i => v (pts y (k i) (z i) j).val) U.f atTop := by
  by_cases e : j = y
  · simp only [e,pts_self]; exact h.deep
  · simp only [pts_ne _ _ _ e]; exact (tendsto_v_base p).comp (h.high j e)

lemma diskTag_deep {p : Nat.Primes} (z : Pt p) {d} (hd : d ≤ v z.val) :
    (diskTag z).α - p.val ∈ Tags.integralDepth p _ d := by
  obtain ⟨x,hx,e⟩ := diskTag_standard z
  rw [e,Tag.standard_α,sub_right_comm,sub_self,zero_sub]
  apply neg_mem
  exact teich_mem.mpr ((diskTag_coord_norm e).le.trans
    (Real.exp_le_exp.mpr (neg_le_neg hd)))

end Nub
namespace Config

open Nub
variable {F : Type} [Field F] [NumberField F] (g : Config F)
  {p : Nat.Primes} (l : g.setup.Scope p)
  {s : Stage g.d.N}

lemma bay_standard (y : s.Packet) (k : s.Packet → ℤ) (z : Pt p) (i) :
    ∃ x hx, g.bay y k z i = Tag.standard p x hx := by
  rcases i with ((i|i)|i)
  · exact Coil.hue_standard p (some 0)
  · rw [bay_high]
    exact diskTag_standard _
  · exact Fin.elim0 i

lemma bay_deep {I : Type} {U : UFrame I} {y : s.Packet} {k} {z : I → Pt p}
    (h : Distant U y k z) (i d) :
    ∀ᶠ j in U.f, (g.bay y (k j) (z j) i).α - (g.lids p i).α ∈ Tags.integralDepth p _ d := by
  rcases i with ((i|i)|i)
  · refine .of_forall fun _ => ?_
    rw [bay_low,lids_low,sub_self]
    exact zero_mem _
  · filter_upwards [tendsto_atTop.mp (h.points (s.pack i)) d] with j hj
    rw [bay_high,lids_high]
    exact diskTag_deep _ hj
  · exact Fin.elim0 i

end Config


namespace Nub

variable {p : ℕ} [Fact p.Prime] {I J H I' : Type}
  {U : UFrame I} {V : UFrame J} {W : UFrame I'}

/-- Distant after each root. -/
def DeepOver (b : U.Branch V) (y : H) (k : J → H → ℤ) (z : J → Pt p) : Prop :=
  ∀ᶠ i in U.f, Distant (b.over i) y k z

/-- Disk timing after each root. -/
def SoundOver (b : U.Branch V) (y : H) (k : J → H → ℤ) (z : J → Pt p) : Prop :=
  ∀ᶠ i in U.f, Sound (b.over i) y k z

variable {b : U.Branch V} {y : H} {k : J → H → ℤ} {z : J → Pt p}

lemma SoundOver.deep (h : SoundOver b y k z) : DeepOver b y k z :=
  Eventually.mono h fun _ => Sound.high

namespace DeepOver

variable (h : DeepOver b y k z)
include h

lemma all : Distant V y k z := .of_branch b h

lemma post (c : V.Branch W) :
    DeepOver (b.trans c) y (k ∘ c.base) (z ∘ c.base) :=
  Eventually.mono h fun _ hi => hi.reindex (c.tendsto_after _)

lemma pre (c : W.Branch U) : DeepOver (c.trans b) y k z :=
  (c.eventually_iff.mp h).mono fun i hi =>
    .of_branch (V := c.over i) ⟨b.base,b.over,b.back,.rfl⟩ hi

end DeepOver

namespace SoundOver

variable (h : SoundOver b y k z)
include h

lemma all : Sound V y k z := .of_branch b h

lemma post (c : V.Branch W) :
    SoundOver (b.trans c) y (k ∘ c.base) (z ∘ c.base) :=
  Eventually.mono h fun _ hi => hi.reindex (c.tendsto_after _)

lemma pre (c : W.Branch U) : SoundOver (c.trans b) y k z :=
  (c.eventually_iff.mp h).mono fun i hi =>
    .of_branch (V := c.over i) ⟨b.base,b.over,b.back,.rfl⟩ hi

end SoundOver

end Nub
end OAI.NumberTheory.Langlands.ArithmeticShtukas
