module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Paced

/-!
# Depth price of a jump via unit tiles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

variable {p : ℕ} [Fact p.Prime]

variable {E : Point}
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {deep : ℝ → Submodule E.R X} {ℓ : Lens Intpt}
variable {P : Pens Intpt E.R X}
variable {i N : ℕ} {a b d : ℝ} {x y : X}

/-- Read the unit frequency tile beginning at k. -/
def Pens.fetch (P : Pens Intpt E.R X) (i k : ℕ) (x : X) : X :=
  P.read i 1 1 ((P.cut i).clip k (k+1) x)

namespace UnaryJet

variable (j : UnaryJet (E:=E) ℓ P deep)
include j

theorem read_deep (h : x ∈ deep d) (i z t) :
    P.read i z t x ∈ deep d :=
  j.run_deep i (.read z t) h

theorem put_deep (h : x ∈ deep d) (i l w) :
    P.put i l w x ∈ deep d :=
  j.run_deep i (.put l w) h

theorem fetch_low (i k) (x : X) :
    P.fetch i k x ∈ (P.cut i).low 1 :=
  j.read_low i 1 1 _

theorem fetch_deep (h : x ∈ deep d) (i k) :
    P.fetch i k x ∈ deep d :=
  j.read_deep (sub_mem (j.read_deep h i 0 _) (j.read_deep h i 0 _)) i 1 1

theorem deep_of_fetch (eq : aperture i = N)
    (h : ∀ k < N, P.fetch i k x ∈ deep d) :
    x ∈ deep d := by
  suffices ∀ k : ℕ, k ≤ N → P.cut i k x ∈ deep d by
    simpa only [(j.cut i).top_apply eq.le] using this N le_rfl
  intro k le
  induction k with
  | zero =>
    rw [Nat.cast_zero,(j.cut i).bot_apply le_rfl]
    exact zero_mem _
  | succ k ih =>
    rw [Nat.cast_succ,← (P.cut i).plus_clip k]
    refine add_mem (ih (Nat.le_of_succ_le le)) ?_
    have fit : FitsMark i k 1 :=
      ⟨by positivity,by positivity,by rw [eq]; exact_mod_cast le⟩
    rw [← j.put_read_apply fit ((j.cut i).band (le_add_of_nonneg_right zero_le_one) x)]
    exact j.put_deep (h k le) _ _ _

end UnaryJet

/-- Gain a and toll b on this pair. -/
structure Gait (t : ℝ) (deep : ℝ → Submodule E.R X) (a b : ℝ) (x y : X) : Prop where
  gain {d : ℝ} : 0 ≤ d → x ∈ deep d → y ∈ deep (d+a)
  toll {d : ℝ} : d ≤ t → y ∈ deep d → x ∈ deep (d-b)

namespace JumpData

def Dialogue (J : JumpData p) (φ : ScriptWord p →+* Module.End E.R X) (x y : X) : Prop :=
  ∀ w, φ (J.left ScriptWord.pen * w) x = φ (J.right ScriptWord.pen * w) y

/-- Jump out of width one; estimated costs in both directions. -/
structure Stride (J : JumpData p) (ℓ : Lens Intpt) (a b : ℝ) : Prop where
  l : J.l = 0
  w : J.w = 1
  read : J.r = J.w'
  wide : 1 ≤ J.w'
  high : J.w' ≤ J.l'
  whole : ∃ N : ℕ, aperture J.i = N
  center :
    ∃ σ, 0 ≤ σ ∧ ℓ.ge J.z σ ∧ ℓ.le J.z σ ∧
      a ≤ (J.l' - J.w') * σ ∧ (J.l' + J.w') * σ ≤ b

namespace Stride
variable {J : JumpData p} (s : J.Stride ℓ a b)
variable (j : UnaryJet (E:=E) ℓ P deep)
include s j

theorem unclipped (hx : x ∈ (P.cut J.i).low 1) : J.clip P.run x = x := by
  rw [clip,l s,w s,zero_add,LinearMap.sub_apply]
  change P.cut J.i 1 x - P.cut J.i 0 x = _
  rw [(j.cut J.i).bot_apply le_rfl, sub_zero]
  exact hx

theorem gait_low
    (hx : x ∈ (P.cut J.i).low 1) (hy : y ∈ (P.cut J.i).low 1)
    (eq : J.left P.run x = J.right P.run y) :
    Gait ℓ.depth deep a b x y := by
  obtain ⟨σ,hσ,lo,hi,A,B⟩ := s.center
  have band := j.put_band J.fits' x
  rw [left,right,Module.End.mul_apply,Module.End.mul_apply,Module.End.mul_apply,
    s.unclipped j hx,s.unclipped j hy,s.read,P.run_read,P.run_put,
    j.read_fix J.z ((j.cut J.i).low_mono s.wide hy)] at eq
  subst y
  constructor
  · intro d h hd
    have lo' : ℓ.ge (J.z - 0) σ := by rwa [sub_zero]
    exact j.deep_antitone (by linarith : d+a ≤ d+(J.l'-J.w')*σ)
      (j.gain lo' hσ s.high h band.1 (j.put_deep hd _ _ _))
  · intro d h hd
    have x' := j.read_deep (j.pay J.fits' hi hσ h band hd) J.i 1 J.w'
    rw [j.read_put_apply J.fits', j.read_fix 1 ((j.cut J.i).low_mono s.wide hx)] at x'
    exact j.deep_antitone (sub_le_sub_left B d) x'

theorem gait {φ : ScriptWord p →+* Module.End E.R X}
    (pen : ∀ i n, φ (ScriptWord.pen i n) = P.run i n)
    (h : J.Dialogue φ x y) :
    Gait ℓ.depth deep a b x y := by
  have g k : Gait ℓ.depth deep a b (P.fetch J.i k x) (P.fetch J.i k y) := by
    let c := ScriptWord.pen (p:=p) J.i
    have r := h (c (.read 1 1) * (c (.read 0 (k+1)) - c (.read 0 k)))
    simp only [c,map_mul,map_sub,J.map_left,J.map_right,pen] at r
    exact s.gait_low j (j.fetch_low ..) (j.fetch_low ..) r
  obtain ⟨N,e⟩ := s.whole
  exact ⟨fun hd hx => j.deep_of_fetch e (fun k _ => (g k).gain hd (j.fetch_deep hx _ _)),
    fun hd hy => j.deep_of_fetch e (fun k _ => (g k).toll hd (j.fetch_deep hy _ _))⟩
