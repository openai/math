module
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Spin
public import OAI.NumberTheory.RankCircuits.Ramp.Setlist

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

open Drift

/-- Scalar displacement response. -/
def Sounds (f : Profile) (X Y : V.Pt) (z : ℝˢ) :=
  (X.d Y).val ^ 2 =ₐ[Q 790] f.sq z ∧ Bill X Y (|z|+(Q 790)⁻¹)

namespace Sounds

variable {f : Profile} {X Y X' Y' : V.Pt} {z : ℝˢ}

theorem echo (s : Sounds f X Y z) (e : Echo snipS X' Y' X Y) :
    Sounds f X' Y' z :=
  ⟨by trop [s.1,e.dsq],fun {a} h w => by trop [e.tail (-a),e.flip (-a),s.2 h w]⟩

theorem flip_neg (s : Sounds f Y X (-z)) : Sounds f X Y z := by
  rw [Sounds,Arena.Pt.d_comm, f.even,abs_neg] at s
  exact ⟨s.1,s.2.symm⟩

end Sounds

theorem snapping {z} (a : |z| ≤ U) : notate z ∈ Notes :=
  ⟨locked_notate _,by trop⟩

/-- Signal at `endTime` using truncation toward zero (for `|z| ≤ U`). -/
@[internal] def snap (z : ℝˢ) := buy endTime (notate z)

/-- One profile in effect for scalar displacement on all leads (both signs). -/
def Melody (c : Console E V) (f : Profile) :=
  ∀ (j : Marker) {z}, |z| ≤ U → Sounds f
    (c.rise (voice (lead j) (snap 0))) (c.rise (voice (lead j) (snap z))) z

namespace Book

variable [Oven V] {c : Console E V}

/-- Calibrate via `music`; extend by stationarity and symmetry. -/
theorem sings (b : Book c) (k : Marker)
    (w : WideEnough (c.stringAt (note E k))) (m : Measured (c.stringAt (note E k))) :
    ∃ f, Melody c f := by
  obtain ⟨f,h⟩ := (b.spinning k).music w m
  have yes {z} (lo : 0 ≤ z) (hi : z ≤ U) :
      Sounds f (riff (c.stringAt (note E k)) 0)
        (riff (c.stringAt (note E k)) (notate z)) z := by
    rw [Sounds,abs_of_nonneg lo]
    exact h z lo (by trop)
  refine ⟨f, fun j z a => Sounds.echo ?_ (voice_echo c _ (lead k) _ _)⟩
  let x : Notes := ⟨_,snapping a⟩
  rw [snap,snap,Locked.zero.notate, show (0:ℝˢ)=(0:Notes).val from rfl, show notate z = x.val from rfl,
    ← aligned k c le_rfl 0, ← aligned k c le_rfl x]
  rcases le_total 0 z with p|p
  · exact yes p (by trop)
  · have e := b.stationary k le_rfl le_rfl 0 (-x) x
    rw [zero_add, neg_add_cancel] at e
    have s := yes (z:= -z) (by trop) (by trop)
    rw [notate_neg] at s
    exact Sounds.flip_neg (s.echo e.symm)
