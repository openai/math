module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Motion
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
open LatticeModifications FieldSetup Scope.Quake

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable (v : Vesper l y)

private lemma touch_tier {a : S.QuakeShape} {t t' : S.clock.Panel → StringTag p}
    {x : (a.play l t).Pair} {x' : (a.play l t').Pair} (h : Touch (Fr.ideal p 1) x x')
    {n} (hx : x.Tier n) : x'.Tier n :=
  ⟨h.label ▸ hx.label, fun b => ((h.lat b _).bounded_iff one_pos).mp (hx.bound b)⟩

private lemma touch_anchored {a : S.QuakeShape} {t t' : S.clock.Panel → StringTag p}
    {x : (a.play l t).Pair} {x' : (a.play l t').Pair} (h : Touch (Fr.ideal p 1) x x')
    {n} {d : ℝ} (hd : d ≤ 1) (hx : x.Anchored d n) : x'.Anchored d n := by
  have g := h.symm.mono (Fr.ideal_anti hd)
  intro b
  constructor
  · intro i
    obtain ⟨j,hj,k⟩ := (hx b).1 i
    exact ⟨j,hj,(g.lat b i).trans k⟩
  · intro i
    obtain ⟨j,hj,k⟩ := (hx b).2 i
    exact ⟨j,hj,(g.aux b i).trans k⟩

def center : v.b.End := ⟨_, v.b.ae.exists.choose_spec⟩

namespace Placing

variable {v} {Z : Finset ℕ} (x : v.Placing Z)

/-- Tier via any representative (here one motif venue). -/
def Tier (n : ℕ) := (x.pose v.center).Tier n

def Moored (n : ℕ) := (x.pose v.center).Moored n

variable {x} {t : Venue l y} {z : v.b.End} {P : t.Pose Z}

private lemma touch_center (h : x.Models z P) (s) :
    Touch (Fr.ideal p 1) ((x.pose v.center).pair s) (P.pair s) :=
  ((x.path s).grip v.center z).toTouch.trans ((h.2 s).mono bot_le)

lemma Models.tier (h : x.Models z P) (n) : x.Tier n ↔ P.Tier n :=
  forall_congr' fun s =>
    ⟨touch_tier (touch_center h s), touch_tier (touch_center h s).symm⟩

lemma Models.moored (h : x.Models z P) (n) : x.Moored n ↔ P.Moored n := by
  have le : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  exact forall_congr' fun s =>
    ⟨touch_anchored (touch_center h s) le, touch_anchored (touch_center h s).symm le⟩

end Placing

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
