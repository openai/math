module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Rod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MixedWheel
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SheetMaps

/-!
# Fitting V via exactness of sensor sequences
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Sense
open P2 P3 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p Unit)

lemma chordX_ses {x y z : Wrd Unit} {i q} (hi : S.Rings x y i) (hq : S.Rings y z q)
    (sp : Matrix.Splitting i q) (hr : S.Rings y x sp.r) (hs : S.Rings z y sp.s) :
    IsSES (S.chordX x y i) (S.chordX y z q) := by
  have u := S.chordX_writes hi
  have v := S.chordX_writes hq
  have r := S.chordX_writes hr
  have s := S.chordX_writes hs
  have acc := S.accurate_arch (V := ∅) (ps := []) (fun _ e => nomatch e)
  let C := ShortComplex.mk _ _ ((u.comp v).eq .zero acc
    (by intro _ _; rw [← Matrix.castInt_mul,sp.zero,Matrix.castInt_zero]; rfl))
  let split : C.Splitting :=
    ⟨_,_,
      (u.comp r).eq .id acc (by intro _ _; rw [← Matrix.castInt_mul,sp.ri,Matrix.castInt_one]; rfl),
      (s.comp v).eq .id acc (by intro _ _; rw [← Matrix.castInt_mul,sp.ps,Matrix.castInt_one]; rfl),
      ((r.comp u).add (v.comp s)).eq .id acc (by
        intro _ _; rw [Pi.add_apply, ← Matrix.castInt_mul, ← Matrix.castInt_mul,
          ← Matrix.castInt_add,sp.id,Matrix.castInt_one]; rfl)⟩
  exact split.shortExact.ses

end BSD.P4.Sense

namespace BSD.P4.Mixed
open P2 Log SharedCat

variable {R : Realization} [R.World] {a b c : UW} {s : Rod a b c}

namespace Test
open _root_.CategoryTheory.Subobject CategoryTheory.Subobject

variable (u : Test R)

@[expose] def Exact (s : Rod a b c) : Prop :=
  IsSES (u.chord a b s.i.matrix) (u.chord b c s.p.matrix)

lemma fits_of {x y z} {i : x ⟶ y} {p : y ⟶ z}
    {f : x ⟶ u.reel a.ι} {g : y ⟶ u.reel b.ι} {h : z ⟶ u.reel c.ι}
    (e : IsSES i p)
    (A : u.V a = imageSubobject f) (B : u.V b = imageSubobject g)
    (C : u.V c = imageSubobject h)
    (left : f ≫ u.mat s.i.matrix = i ≫ g)
    (right : g ≫ u.mat s.p.matrix = p ≫ h)
    (mono : Mono h) : u.Fits s := by
  have ex : imageSubobject i = kernelSubobject p := e.sc.exact_iff_image_eq_kernel.mp e.exact
  constructor
  · erw [B,A,← push_pull,← kernel_comp,right,kernel_comp,
      kernel_eq_bot_iff.mpr mono,pull_bot,← ex,← image_comp,← left,image_comp]
  · erw [B,C,← image_comp,right,image_comp,image_eq_top_iff.mpr e.epi,push_top]

lemma fits (e : u.Exact s)
    (conc : -((u.r.w a).margin Letter.lo ()) ≤ u.r.h)
    (mono : Mono (u.slide c)) : u.Fits s := by
  have v : Concentrated (u.room.X (u.r.w a)) (STw.path u.p u.r.D) :=
    u.room.conc_path _ (by simpa [Band.D,Pole.H] using conc)
  exact u.fits_of ((IsSES.ses_Γ e v).map u.room.apply)
    (u.plate _) (u.plate _) (u.plate _) (u.square ..) (u.square ..) mono

lemma exact_good (h : s.Good) : u.Exact s := by
  obtain ⟨lo,hi,hb,t⟩ := h
  obtain ⟨d⟩ := s.split
  obtain ⟨r,k⟩ := WOp.splitting_general_avail a b c s.i s.p d hb t () u.r.c
  exact u.room.chordX_ses (u.rolls_map a b s.i) (u.rolls_map b c s.p) d
    (r.ready _) (k.ready _)

open scoped Kronecker in
private lemma times_ready (x y z : Wrd Unit) {f : Matrix y.ι x.ι ℤ}
    (h : (WAtom.coeff x y f).op.Avail) :
    u.room.Rings (x*z) (y*z) (f ⊗ₖ (1 : Matrix z.ι z.ι ℤ)) := by
  rw [Sense.Rings, ← WAtom.right_coeff]
  exact (h.right z).ready _

lemma exact_times (h : s.Good) (z : UW) : u.Exact (s.times z) := by
  obtain ⟨lo,hi,hb,t⟩ := h
  obtain ⟨d⟩ := s.split
  obtain ⟨r,k⟩ := WOp.splitting_general_avail a b c s.i s.p d hb t () u.r.c
  let v := s.times z
  exact u.room.chordX_ses (u.rolls_map (a*z) (b*z) v.i) (u.rolls_map (b*z) (c*z) v.p)
    (d.kroneckerOne z.ι) (times_ready u _ _ (u.r.w z) r) (times_ready u _ _ (u.r.w z) k)

lemma mono_slide {a : UW} (h : (u.r.w a).margin Letter.hi () ≤ u.r.t) :
    Mono (u.slide a) := by
  have l : u.r.D.Loads u.r.s := by rw [← u.dover]; exact P3.Odd.Backdrop.loads _ _
  rw [slide, Seed.peek,u.atPane.eq]
  refine u.room.mono_roll (t := u.r.t) (u.r.w a) l ?_
  simpa [Band.D,Band.s, Pole.H, add_comm] using
    (le_trans (add_le_add (le_refl u.r.h) h) (le_posPart _))

end Test

variable {α : Type}

lemma far_mono (R : Realization) [R.World] (a : UW) {r : Reel α} {t : ℝ}
    (c : r.Center t) (h : (a.focus () 0).margin Letter.hi () ≤ t) (i p n) :
    Mono ((r.test R i p n).slide a) := by
  apply Test.mono_slide
  change (a.focus () (r.c i)).margin Letter.hi () ≤ r.z i
  rw [margin_focus _ _ (r.c i), c.far i]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

namespace Rod

/-- Exact on relevant sensor sheaves. -/
@[expose] def SensorExact (s : Rod a b c) (R : Realization) [R.World] : Prop :=
  ∀ u : Test R, u.Exact s

open Filter in
lemma SensorExact.wide (e : s.SensorExact R) :
    ∀ᶠ t in atTop, ∀ {α : Type} (r : Reel α), r.Center t → s.Fit R α r := by
  filter_upwards [eventually_ge_atTop ((c.focus () 0).margin Letter.hi ()),
    eventually_ge_atTop (- ((a.focus () 0).margin Letter.lo ()))]
    with t ht hk α r k i p n
  refine Test.fits _ (e _) ?_ (far_mono R c k ht i p n)
  change -((a.focus () (r.c i)).margin Letter.lo ()) ≤ r.h i
  rw [margin_focus _ _ (r.c i), k.high, ← neg_mul]
  exact mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le

lemma SensorExact.fit (e : s.SensorExact R) {U : Scope} : Green U (s.Fit R) :=
  ⟨0,e.wide.mono fun _ h _ r c _ => h r c⟩

lemma Good.sensor (h : s.Good) (R : Realization) [R.World] : s.SensorExact R :=
  fun _ => Test.exact_good _ h

lemma Good.sensor_times (h : s.Good) (R : Realization) [R.World] (z : UW) :
    (s.times z).SensorExact R :=
  fun _ => Test.exact_times _ h z

end BSD.P4.Mixed.Rod

end OAI.NumberTheory.BirchSwinnertonDyer
