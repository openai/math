module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Slice
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Luster
public import OAI.NumberTheory.Langlands.Probe.Slot
public import OAI.NumberTheory.Langlands.Price.IntegralSplit
import OAI.NumberTheory.Langlands.DG.Db.IntegerProjective

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph

open _root_.CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay DG
open Laureate Galley Supply

/-! ## Bounds furnished by a single probe slice

Uses the probe model budget directly at safe prices; no
global budget is needed for these slots.
-/

variable {C T : TriCat.{0}} {P : ℍ → Price C} {Q : Price T}
  {Γ : ℚ → C ⥤ T} {d : ℕ}

structure Sharp (d : ℕ) (X : RatSlot) : Prop where
  integral : X.Q.IsIntegral
  split : X.Q.OrthoSplit
  exact (u) : TriCat.Exact (X.Γ u)
  mass (u) {z : ℍ} (hz : 1 ≤ z.im) :
    ∃ K : ℝ, 0 < K ∧ ∀ V, X.Q.mass ((X.Γ u).obj V) ≤ K * (X.P z).mass V
  ge (u : ℚ) {z : ℍ} (hz : 1 ≤ z.im) {p V} : (X.P z).Ge p V →
    X.Q.Ge (p - d * angle z u) ((X.Γ u).obj V)
  low (u : ℚ) {z : ℍ} (hz : 1 ≤ z.im) {p V} : (X.P z).Low p V →
    X.Q.Low (p + d * (1 - angle z u)) ((X.Γ u).obj V)

theorem Sharp.bound {X} (h : Sharp d X) (u) {z : ℍ} (hz : 1 ≤ z.im) :
    (X.P z).MapBounded X.Q (X.Γ u) where
  phase := by
    let a := d * angle z u
    let b := d * (1 - angle z u)
    refine ⟨max a b, ?_, ?_⟩
    · intro p V hp t lt; exact h.ge u hz hp (lt.trans_le (sub_le_sub_left (le_max_left a b) _))
    · intro p V hp; exact X.Q.low_mono (h.low u hz hp) (by gcongr; exact le_max_right a b)
  mass := by
    obtain ⟨k,-,m⟩ := h.mass u hz
    exact ⟨k,m⟩

open scoped Ac in
theorem stock_split {K : Ac.{0}} [Tensor K] [Db.Law] {S : Store}
    (W : Stock K S) [W.Sound] : (Db.price W.C).OrthoSplit :=
  Db.split fun _ _ p epi => Stock.Sound.split p epi

open Probe

theorem sharp_of_display
    {D : TriCat.{0}} {V : (Unit → ℂ) → Price D} {g : (Unit → ℚ) → D ⥤ T}
    {i : C ⥤ D}
    (view : View (one d) g Q V)
    (di : ∀ z : ℍ, 1 ≤ z.im → (P z).Display (V (here z)) i)
    (iso : ∀ u, Nonempty ((i ⋙ g (pt u)) ≅ Γ u))
    (int : Q.IsIntegral) (split : Q.OrthoSplit) :
    Sharp d ⟨C,P,T,Q,Γ⟩ where
  integral := int
  split := split
  exact u := ((di I le_rfl).exact.comp (view.exact _)).of_iso (iso u).some
  mass u {z} hz := by
    obtain ⟨k,p,m⟩ := view.eval_mass (here_mem z) (pt u)
    refine ⟨k,p,fun X => ?_⟩
    change Q.mass _ ≤ _ * (P z).mass X
    rw [← Q.mass_iso ((iso u).some.app X), ← (di z hz).mass]
    exact m _
  ge u {z} hz {p X} hp := by
    have h := view.eval_ge (here_mem z) (pt u) ((di z hz).ge_iff.mpr hp)
    rw [show real (pt u) = pt (u:ℝ) from rfl,right_pt] at h
    intro t ht
    exact Q.high_iso (h ht) ((iso u).some.app X)
  low u {z} hz {p X} hp := by
    have h := view.eval_low (here_mem z) (pt u) ((di z hz).low hp)
    rw [show real (pt u) = pt (u:ℝ) from rfl,left_pt] at h
    exact Q.low_iso h ((iso u).some.app X)

section Slot

open Probe.AxisSum
open Functor

variable {B A : DGCat.{0}} {κ : Type} {e : κ → ℕ}

abbrev pic (f : Enh B (cat ℚ (Sum.elim (one d) e) A)) (u : ℚ) :
    Enh B A :=
  (vert A (corner _ (Sum.elim (pt u) 0))).enh.comp f

variable {f : Enh B (cat ℚ (Sum.elim (one d) e) A)}

theorem read_pic (u : ℚ) :
    Nonempty ((sl (DMap.mk f)).h ⋙ Probe.eval ℚ (one d) A (pt u) ≅ (pic f u).h) := by
  let a := resL (one d) e (0 : κ → ℚ) A
  let b := Probe.eval ℚ (one d) A (pt u)
  let i : (sl (DMap.mk f)).h ≅ f.h ⋙ a.h :=
    DMap.hComp _ _ ≪≫ isoWhiskerRight (DMap.hMk f) _ ≪≫ isoWhiskerLeft _ a.hArr
  unfold pic
  rw [DGCat.Obj.comp_h, Strict.enh_h]
  exact ⟨isoWhiskerRight i b ≪≫ Functor.associator .. ≪≫
    isoWhiskerLeft _ (eqToIso (eval_resL (one d) e 0 A (pt u)))⟩

variable [Stable B] [Stable A] [PricingAPI]
  {P : ℍ → Price B.triCat}
  {Q : {q : Price A.triCat // q.Complete}}

/-- The angle and cost estimates from unary probe pricing. -/
theorem sharp_of_slice
    (h : ∀ z : ℍ, 1 ≤ z.im →
      (sl (DMap.mk f)).Shows (P z) (price (one d) Q (here z)) 1)
    (int : Q.val.IsIntegral) (split : Q.val.OrthoSplit) :
    Sharp d ⟨B.triCat,P,A.triCat,Q.val,fun u => (pic f u).h⟩ :=
  sharp_of_display (model (one d) Q).toView (fun z hz => DMap.shows_one.mp (h z hz))
    read_pic int split

/-- Driver with a final coefficient embedding. -/
theorem drives {T : TriCat.{0}}
    {Γ : ℚ → B.triCat ⥤ T} {D : Price T}
    {N : TriCat.{0}} {n : Price N}
    {j : A.triCat ⥤ N} {see : ℚ → B.triCat ⥤ N}
    {G : Grid} (le : d ≤ G.d)
    (h : (sl (DMap.mk f)).Shows (P I) (price (one d) Q (here I)) 1)
    (a : Q.val.Display n j)
    (iso : ∀ u, Nonempty ((pic f u).h ⋙ j ≅ see u)) :
    Camera.Driven G (Y := ⟨B.triCat,P,T,D,Γ⟩) ⟨N,n,see⟩ :=
  ⟨_, inferInstance, _, _, _, _, _, le, Q.property, model (one d) Q,
    DMap.shows_one.mp h, a,
    fun u => ⟨isoWhiskerRight (read_pic u).some j ≪≫ (iso u).some⟩⟩

end Slot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph
