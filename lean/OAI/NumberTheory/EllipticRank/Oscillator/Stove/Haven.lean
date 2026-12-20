module
public import OAI.NumberTheory.EllipticRank.Oscillator.Stove.Chart

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Stove
open Arena.Pt

variable {A : Arena topS} {V : A.Obj} {I : Obj.{0}}

/-- A move on leaf data. -/
structure Move (f g : I → ℕˢ → V.Pt) (T : V.Pt → V.Pt) : Prop where
  legal : Legal T
  lip (x y) : (T x).d (T y) ≤ x.d y
  hits i j : j < 2^short → T (f i j) = g i j

theorem Move.frame {f g : I → ℕˢ → V.Pt} {T}
    (t : Move f g T) {x} (lx : Frame f x) :
    Frame g (fun p => T (x p)) := by
  have lt : Legal T := t.legal
  have : Legal x := lx.legal
  refine ⟨by legal,fun p hp => ?_⟩
  rw [lx.fixed _ hp]
  exact t.hits _ _ (by
    have i := (spot p).lt
    rwa [eq_of_le_of_not_lt (spot p).le hp] at i)

/-- Approximate preservation of distances within the entire horizontal forest. -/
def Stable (f : I → ℕˢ → V.Pt) (T : V.Pt → V.Pt) : Prop :=
  ∀ p q, (map f p).d (map f q) ≤ (T (map f p)).d (T (map f q)) + (cQ 941)⁻¹

variable [Compact I] [Oven V]

omit [Oven V] in
private theorem motion (a b x y : V.Pt) : |x.d y - a.d b| ≤ x.d a + y.d b := by
  cash [abs_d_sub x a y,abs_d_sub y b a,d_comm y a,d_comm b a]

theorem stable_of_floor {f g : I → ℕˢ → V.Pt} {x} {z : V.Pt}
    (lf : Legal f) (hx : Fit f x 0) (h : Close z f)
    (floor : ∀ y, Frame g y → bill x ≤ bill y + (cQ 980)⁻¹)
    {T} (t : Move f g T) : Stable f T := by
  intro p q
  have a := hx.watch lf h zero_le_one p
  have b := hx.watch lf h zero_le_one q
  have d := t.frame hx.toFrame
  have rise := le_trans (bill_drop hx.legal d.legal (fun _ _ => t.lip ..) p q)
    (sub_le_iff_le_add'.mpr (floor _ d))
  beta_reduce at rise
  have c : 0 ≤ (cQ 945)⁻¹ ∧ (cQ 980)⁻¹ ≤ ((cQ 945)⁻¹)^2 ∧
      5*(cQ 945)⁻¹ ≤ (cQ 941)⁻¹ := by rtrop
  have gap : (x p).d (x q) ≤ (T (x p)).d (T (x q)) + (cQ 945)⁻¹ := by
    cash [d_nonneg (T (x p)) (T (x q))]
  clear rise
  cash [motion (map f p) (map f q) (x p) (x q),
    motion (T (map f p)) (T (map f q)) (T (x p)) (T (x q)),
    t.lip (x p) (map f p),t.lip (x q) (map f q)]

abbrev limit := QN 990

variable [Forge V]

theorem haven {P : Obj.{0}} [Testable P]
    (f : P → I → ℕˢ → V.Pt) (lf : Legal f) (close : ∀ p, ∃ z, Close z (f p))
    (len : P → ℕˢ) (ll : Legal len)
    (small : ∀ p, len p ≤ limit) (root : ∃ p, len p = 0) :
    ∃ p, len p < limit ∧ ∀ q, len q = len p + 1 → ∀ T, Move (f p) (f q) T → Stable (f p) T := by
  obtain ⟨x,lx,k⟩ := Forge.solve f lf
  have md p : topS.Mod (len p) := by
    have : (len p : ℝˢ) ≤ limit := by exact_mod_cast small p
    trop
  have r : Legal (fun p => topS.res (len p)) := Scale.legal_res_of_mod (by legal) md
  obtain ⟨o,ho⟩ := root
  have : Nonempty P := ⟨o⟩
  have : Legal (fun p => bill (x p) + topS.res (len p) * (cQ 980)⁻¹) := by legal
  obtain ⟨p,h⟩ := this.exists_min
  refine ⟨p,lt_of_le_of_ne (small _) ?_,fun q l T t => ?_⟩
  · intro e
    obtain ⟨z,c⟩ := close o
    have u := c.fit_bill (by legal) (k o)
    specialize h o
    rw [e,ho,hnatCast_zero,Scale.res_zero,zero_mul,add_zero] at h
    rtrop [bill_nonneg (k p).legal]

  · obtain ⟨z,c⟩ := close p
    refine stable_of_floor (by legal) (k p) c (fun y d => ?_) t
    specialize h q
    rw [l,hnatCast_add,hnatCast_one,Scale.res_add (md p) topS.mod_one, Scale.res_one] at h
    cash [(k q).bound d]
