module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pin.Pivot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Match

/-!
# Soft radial lemma (contract)

ADS dann; F.D9–10. Estimates and identities used on a day of
axial acquisition. The wedge estimates are available also on a
sector of the corridor for divergence recovery and rigidity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place

variable [Request] [Design] [Forecast] [Zoom]

namespace Pin

variable (b : Book) (T B : ℝ)

structure Weather (f : MF) : Prop where
  lift : Lifts f
  test : G.Wx.Test b.ann (G.Wx.day b.yr T B) (fun _ => f)
  symm (x) : (f x).IsSymm

structure Front (w : ℝ) (f : KV 3 → MF) : Prop where
  joint : UniformZ w (Function.uncurry f)
  test : G.Wx.Test b.ann (G.Wx.day b.yr T B) f
  symm (v x) : (f v x).IsSymm

variable {b} (a : Atlas b)

structure Upper (U : Set K4) : Prop where
  wide : WideZ U
  reaches {p q} : p ∈ b.ann.pocketBand → q ∈ b.ann.pocketBand →
    b.ann.pocketChart p ∈ (home a).zone → b.ann.pocketChart q ∈ (home a).zone →
    p 3 = q 3 → Fuzzy (p 2) (q 2) →
    b.ann.pocketChart p ∈ U → b.ann.pocketChart q ∈ U

structure Sectorial (U tail : Set K4) (boxes : Set (Set K4)) : Prop where
  good : (spindle a U boxes).Good
  path : (spindle a U boxes).Pathal tail
  wx {f} : Weather b T B f → (spindle a U boxes).WX f
  calm (Λ) : Price (-(b.d/10000)) Λ →
    ∀ x ∈ U, (spindle a U boxes).Calm Λ (backdrop b) x

variable {T B}

structure Lesson (a : Atlas b) (T B : ℝ) : Prop where
  window : (Pin.window a T B).Good
  sector {l u U} : (Pin.window a T B).Sector l u U →
    ∃ boxes, Sectorial T B a U {x ∈ U | b.ann.level x = u} boxes
  cover : Visor a (Pin.cover a)
  wx {w d f} : 100 * b.d ≤ w → Front b T B w d → Front b T B w f →
    Front b T B w (fun v => pull a (d v) (f v))
  sub {d f d' f'} :
    Weather b T B d → Weather b T B f → Weather b T B d' → Weather b T B f' →
    pull a (d - d') (f - f') = pull a d f - pull a d' f'
  price {d f p} :
    Weather b T B d → Weather b T B f → Price p d → Price p f →
    Price (p - 10 * b.d) (pull a d f)
  symbol {Λ d f p} : Price (-(b.d/10000)) Λ →
    Weather b T B d → Weather b T B f → Price p d →
    Raw.PriceOn (home a).zone p (f - Raw.L Λ (backdrop b) d) →
    Price (p + b.d/2) (pull a d f)

  arc {d f : K → MF} {p} : Arc d → Arc f →
    (∀ t ∈ delta, Weather b T B (d t) ∧ Weather b T B (f t) ∧ Price p (d t) ∧ Price p (f t)) →
    Arc (fun t => pull a (d t) (f t))
  zero_on {d f U} : Weather b T B d → Weather b T B f →
    Upper a U → Set.EqOn d 0 U → Set.EqOn f 0 U →
    Set.EqOn (pull a d f) 0 U
  match_global {d f d' f' φ} :
    Weather b T B d → Weather b T B f → Weather b T B d' → Weather b T B f' →
    Rotate.FieldMatch φ Set.univ d d' → Rotate.FieldMatch φ Set.univ f f' →
    (∃ t z, φ.iso = .az t z) →
    Rotate.FieldMatch φ Set.univ (pull a d f) (pull a d' f')
  fixed {d f} : WideZ (fund a) → Weather b T B d → Weather b T B f →
    d = pull a d f → ∀ x ∈ fund a,
      Normal a d x ∧ ((frame a).ful x).test (f x) = 0

end Pin

class PinTheory : Prop where
  lesson [Zoom] {b : Book} {a : Atlas b} {T B} : Shelter a →
    b.blank ≤ T → b.blank ≤ B → T ≤ b.d → B ≤ b.d / 1000 →
    Pin.Lesson a T B

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
