module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Eventual
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Extras
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Pullback
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain

/-!
# Rank ultraproduct of wall systems

Assume pointwise eventual laws on a fixed domain, and bounded
length for each valid width.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Filter Topology

variable {J : Type} {T : Tower} {ι : Type*} {C : ι → Sheet} [∀ i, (C i).Length]

section

variable (U : Ultrafilter ι) (W : ∀ i, WallRep (C i) J)
  (D : WallDom) (P : HMat ℕ → Prop) (m : ∀ i, MarkMap T (C i))

namespace WallRep

structure ULaws : Prop extends ELaws U W D where
  closed : D.Closed
  fits {A} : D.Valid A → UP.Fits U (fun i => (W i).X A)

/-- Like `ULaws`, with additional marker laws except multiplicativity. -/
structure UAdd : Prop extends ULaws U W D where
  markClosed : D.MarkClosed P
  markAdd : EMarkAdd U W D P m

end WallRep

variable [Small.{1} ι] [UPTheory]

def WallRep.ultra : WallRep (UP U C) J where
  X A := UP.ob U (fun i => (W i).X A)
  d p A := UP.arr U (fun i => (W i).d p A)

def MarkMap.ultra : MarkMap T (UP U C) :=
  fun H A s => UP.arr U (fun i => m i H A s)

end

variable {U : Ultrafilter ι}

namespace Sheet.UP

variable [Small.{1} ι] [UPTheory]
variable {X : ∀ i, (C i).Ob} {f g : ∀ i, (C i).Arr}

theorem eventually_full_ne (hx : Fits U X) (h : (ob U X).full ≠ ⊥) :
    ∀ᶠ i in (U : Filter ι), (X i).full ≠ ⊥ := by
  by_contra he
  apply h
  rw [← cut_full hx, ← cut_bot U C]
  apply cut_congr
  exact Ultrafilter.frequently_iff_eventually.mp he

theorem arr_cover (hx : Fits U X) (hf : FitsArr U f) (hg : FitsArr U g)
    (h : ∀ᶠ i in (U : Filter ι), (f i).im ⊔ (g i).im = (X i).full) :
    (arr U f).im ⊔ (arr U g).im = (ob U X).full := by
  rw [← cut_im hf, ← cut_im hg, ← cut_sup hf.im hg.im, ← cut_full hx]
  exact cut_congr h

end Sheet.UP

namespace WallRep

variable {W : ∀ i, WallRep (C i) J} {D : WallDom} {P : HMat ℕ → Prop}
  {m : ∀ i, MarkMap T (C i)} {A H : HMat ℕ} {s : T.A} {p : Wall J}

theorem ULaws.fits_d (h : ULaws U W D) (a : D.Valid A) (b : D.Step p) :
    UP.FitsArr U (fun i => (W i).d p A) :=
  .of_on (h.fits a) (h.fits (h.closed.step a b)) (h.on a b)

theorem ULaws.fits_into (h : ULaws U W D) (a : D.Valid A) (b : D.Step p) :
    UP.FitsArr U (fun i => (W i).into p A) :=
  h.fits_d (h.closed.back a b) b

theorem UAdd.fits_mark (h : UAdd U W D P m) (a : D.Valid A) (b : P H) (g : s ∈ T.H H) :
    UP.FitsArr U (fun i => m i H A s) :=
  .of_on (h.fits a) (h.fits (h.markClosed.valid a b)) (h.markAdd.on a b g)

variable [Small.{1} ι] [UPTheory]

theorem ultra_X (U W A) : (ultra (C := C) (J := J) U W).X A =
    UP.ob U (fun i => (W i).X A) := rfl

theorem ultra_d (U W p A) : (ultra (C := C) (J := J) U W).d p A =
    UP.arr U (fun i => (W i).d p A) := rfl

theorem ultra_rk {r : ℝ} (h : Tendsto (fun i => ((W i).X A).rk) U (𝓝 r)) :
    ((ultra U W).X A).rk = r :=
  tendsto_nhds_unique (UP.ob_rk (.of_tendsto h)) h

namespace ULaws

variable (h : ULaws U W D)
include h

theorem laws : (ultra U W).Laws D where
  on a b := UP.arr_on (h.on a b)
  zero a b z := (UP.arr_congr (h.zero a b z)).trans (UP.arr_id (h.fits a))
  add a b c e := (UP.arr_congr (h.add a b c e)).trans
    (UP.arr_comp (h.fits_d (h.closed.step a b) c) (h.fits_d a b))
  comm a b c := by
    simp only [ultra_d]
    rw [← UP.arr_comp (h.fits_d (h.closed.step a b) c) (h.fits_d a b),
        ← UP.arr_comp (h.fits_d (h.closed.step a c) b) (h.fits_d a c)]
    exact UP.arr_congr (h.comm a b c)

theorem im (a : D.Valid A) (b : D.Step p) :
    (ultra U W).im p A = UP.cut U (fun i => (W i).im p A) :=
  (UP.cut_im (h.fits_into a b)).symm

theorem im_le_sup {q r : Wall J} (a : D.Valid A) (b : D.Step p)
    (c : D.Step q) (d : D.Step r)
    (g : ∀ᶠ i in (U : Filter ι), (W i).im p A ≤ (W i).im q A ⊔ (W i).im r A) :
    (ultra U W).im p A ≤ (ultra U W).im q A ⊔ (ultra U W).im r A := by
  have fits (x : Wall J) (e : D.Step x) : UP.FitsCut U (fun i => (W i).im x A) :=
    (h.fits_into a e).im
  rw [h.im a b, h.im a c, h.im a d, ← UP.cut_sup (fits q c) (fits r d)]
  exact UP.cut_mono ((fits q c).sup (fits r d)) g

theorem cover (g : ECover U W D) : (ultra U W).Cover D := by
  intro A p q a b c e v
  have ab := h.closed.step a b
  have ac := h.closed.step a c
  exact UP.arr_cover (h.fits (h.closed.step ab c)) (h.fits_d ab c) (h.fits_d ac b)
    ((UP.eventually_full_ne (h.fits a) v).mp (g a b c e))

theorem lex (g : ELex U W D) : (ultra U W).Lex D :=
  fun _ _ _ a b c e =>
    UP.arr_isPullback (h.fits_d a b) (h.fits_d a c)
      (h.fits_d (h.closed.step a b) c) (h.fits_d (h.closed.step a c) b) (g a b c e)

theorem markLinear [∀ i, (C i).Reg] [∀ i, (C i).Linear KB] (g : EMarkLinear U W D m) :
    (ultra U W).MarkLinear D (MarkMap.ultra U m) :=
  fun _ a x => (UP.arr_congr (g a x)).trans (UP.arr_sca (h.fits a) x)

end ULaws

/-- Multiplicativity up to rank zero. -/
def MarkMulAtLimit (U : Ultrafilter ι) (D : WallDom) (P : HMat ℕ → Prop)
    (m : ∀ i, MarkMap T (C i)) : Prop :=
  ∀ ⦃A H K s t⦄, D.Valid A → P H → P K → s ∈ T.H H → t ∈ T.H K →
    UP.arr U (fun i => m i (H + K) A (t * s)) =
      UP.arr U (fun i => m i K (A + H) t ⊚ m i H A s)

theorem EMarkLaws.markMulAtLimit (h : EMarkLaws U W D P m) :
    MarkMulAtLimit U D P m :=
  fun _ _ _ _ _ a b c x y => UP.arr_congr (h.mul a b c x y)

namespace UAdd

variable (h : UAdd U W D P m)
include h

theorem markLaws (g : MarkMulAtLimit U D P m) :
    (ultra U W).MarkLaws D P (MarkMap.ultra U m) where
  on a b x := UP.arr_on (h.markAdd.on a b x)
  one a := (UP.arr_congr (h.markAdd.one a)).trans (UP.arr_id (h.fits a))
  add a b x y := (UP.arr_congr (h.markAdd.add a b x y)).trans
    (UP.arr_add (h.fits_mark a b x) (h.fits_mark a b y))
  mul a b c x y := (g a b c x y).trans
    (UP.arr_comp (h.fits_mark (h.markClosed.valid a b) c y) (h.fits_mark a b x))
  comm a b x c := by
    simp only [MarkMap.ultra, ultra_d]
    rw [← UP.arr_comp (h.fits_mark (h.closed.step a c) b x) (h.fits_d a c),
        ← UP.arr_comp (h.fits_d (h.markClosed.valid a b) c) (h.fits_mark a b x)]
    exact UP.arr_congr (h.markAdd.comm a b x c)

theorem markCover (g : EMarkCover U W D P m) :
    (ultra U W).MarkCover D P (MarkMap.ultra U m) := by
  intro A H s t a b k e v
  have ab := h.markClosed.valid a b
  exact UP.arr_cover (h.fits (h.markClosed.valid ab b))
    (h.fits_mark ab b e.right) (h.fits_mark ab b e.left)
    ((UP.eventually_full_ne (h.fits a) v).mp (g a b k e))

theorem markLex (g : MarkMap.ELex U D P m) :
    (MarkMap.ultra U m).Lex D P := by
  intro A H s t a b k e
  have ab := h.markClosed.valid a b
  exact UP.arr_isPullback (h.fits_mark a b e.left) (h.fits_mark a b e.right)
    (h.fits_mark ab b e.right) (h.fits_mark ab b e.left) (g a b k e)

end UAdd

theorem ULaws.markLaws (h : ULaws U W D) (c : D.MarkClosed P)
    (g : EMarkLaws U W D P m) :
    (ultra U W).MarkLaws D P (MarkMap.ultra U m) :=
  UAdd.markLaws ⟨h, c, g.toEMarkAdd⟩ g.markMulAtLimit

end WallRep
end OAI.NumberTheory.BSD.RADCOM
