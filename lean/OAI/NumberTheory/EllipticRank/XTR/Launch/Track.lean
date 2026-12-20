module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Wind
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Projector

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

open Dither

namespace Stock

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C} {V : C.Obj}
variable {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    {pos : 0 < V.dim} (z : Stock T pos)

omit [Deep G] in
private theorem over_sq (U W : E.Ray) : (U.over W)^2 ≤ U.d2 W := by
  rw [← mul_one (U.d2 W)]
  apply cs_of_quad
  intro t; pilot E; intro w; stage (U w) (W w)
  intro x y _ _
  rcases le_total (x-y) 0 with e|e
  · rw [max_eq_right e]; xtrop
  rw [max_eq_left e]
  linarith only [sq_nonneg (t.val*(x-y)-1)]

@[internal] def repeatOn (p : HPerm T) : HPerm (Samples T) :=
  ★(Equiv.prodCongr p (Equiv.refl _))

omit [HFinite T] [Testable T] [Nonempty T] in
theorem repeatOn_fst (p : HPerm T) (w) :
    ifst (repeatOn p w) = p (ifst w) := by standardize; rfl
omit [HFinite T] [Testable T] [Nonempty T] in
theorem repeatOn_snd (p : HPerm T) (w) :
    isnd (repeatOn p w) = isnd w := by standardize; rfl

variable (hi : Bool) (U W : (room T pos).Ray)

def endpiece (t : T) (i : Throw) (j : Level) : V.Sub :=
  if hi then ((bins G).part i (U t) j).hi else ((bins G).part i (U t) j).lo

@[legal] theorem legal_end : Legal (endpiece (pos:=pos) (T:=T) hi) := by
  unfold endpiece; cases hi <;> simp <;> legal

def corner : (room (Samples T) pos).Cut :=
  ⟨fun w => endpiece hi U (ifst w) (ifst (isnd w)) (level w), by unfold level; legal⟩

theorem corner_leak (e : U ≈ᵣ[rich G] W) :
    (corner hi U).leak (corner hi W) ≺ₐ[peak G] (countR G)⁻¹ := by
  suffices h : (bins G).ht * (countR G * (corner hi U).leak (corner hi W)) ≤
      U.over W + 2*((bins G).err*1) by
    xrtrop only [e,h,over_sq U W]
  have a := pay_room pos (fun t i j _ => (endpiece hi U t i j).leak (endpiece hi W t i j))
  change countR G * (corner hi U).leak (corner hi W) = _ at a
  rw [a]; pilot (room T pos); intro t
  simp only [ravg_const, ← mul_assoc]
  cases hi
  · exact Bins.lo_leak ..
  · exact Bins.hi_leak ..

theorem pull_corner (p) :
    (corner hi U).pull (repeatOn p) = corner hi (U.pull p) := by
  ext1; funext w
  change endpiece hi U (ifst (repeatOn p w)) (ifst (isnd (repeatOn p w))) (level _) = _
  rw [repeatOn_fst]; unfold level; rw [repeatOn_snd]; rfl

/-- Tray endpoints follow tape permutation since grading thresholds are
uniformly shifted (thickening error fine here). -/
theorem edges (p) (fix : (z.X full).pull p ≈ᵣ[rich G] z.X full) :
    (z.tray.lo.pull (repeatOn p)).gap z.tray.lo ≺ₐ[peak G] z.tray.share ∧
    (z.tray.hi.pull (repeatOn p)).gap z.tray.hi ≺ₐ[peak G] z.tray.share := by
  have b hi : ((corner hi (z.X full)).pull (repeatOn p)).gap (corner hi (z.X full))
        ≺ₐ[peak G] z.tray.share := by
    rw [pull_corner,Cut.gap,z.share]
    trop only [corner_leak hi _ _ fix,corner_leak hi _ _ fix.symm]
  exact ⟨b false, b true⟩

omit [Deep G] in
private theorem shift (X : V.Flag) (a) (m : G.Mod a) :
    X + V.const a m = X.shift a m := by stage X X; intros; rfl

theorem dress_see (P : V.Sector) (f s j k) (X : V.Flag) :
    P.see (dress f s j k X) = dress f s j k (P.see X) := by
  unfold dress Sector.see
  rw [shift,shift,CutMap.map_rescore,CutMap.map_shift]

open Notch

def raw (s : Bit) : (room (Samples T) pos).Ray :=
  ⟨fun w => dress (dial G s) s (level w) (notch w) (U (ifst w)), by unfold level notch; legal⟩

/-- Factor quantization via applying to input with layer parameter,
then clamping. -/
theorem wrap (s) : z.tune U s = z.tray.see (raw U s) := by
  pilot z.tray.lab; intro
  exact (dress_see ..).symm

theorem raw_pull (s p) : (raw U s).pull (repeatOn p) = raw (U.pull p) s := by
  unfold raw level notch
  pilot (room (Samples T) pos); intro
  rw [repeatOn_snd,repeatOn_fst]

omit [Deep G] in
private theorem slide (A B C D F : E.Cut) :
    (A ⊓ B ⊔ C).gap (A ⊓ D ⊔ F) ≤ B.gap D + C.gap F := by
  have e : A.gap A = 0 := by rw [Cut.gap,Cut.leak_zero le_rfl,zero_add]
  trop only [(A ⊓ B).gap_sup C (A ⊓ D) F,A.gap_inf B A D,e]

/-- Exact permutation of input: matching follows since at worst the
clamping endpoints don't match. -/
theorem follow_pull (s p) (fix : (z.X full).pull p ≈ᵣ[rich G] z.X full) :
    z.tray.Follows (peak G) (repeatOn p) (z.tune U s) (z.tune (U.pull p) s) := by
  intro i
  let A := ((raw U s).cut i).pull (repeatOn p)
  rw [wrap,wrap,Tray.see_cut,Tray.see_cut,Tray.up_down,Tray.up_down,← raw_pull]
  change (A ⊓ (z.tray.hi.pull (repeatOn p)) ⊔ z.tray.lo.pull (repeatOn p)).gap
    (A ⊓ z.tray.hi ⊔ z.tray.lo) ≺ₐ[_] _
  trop only [slide A (z.tray.hi.pull (repeatOn p)) (z.tray.lo.pull (repeatOn p))
    z.tray.hi z.tray.lo,z.edges p fix]

omit [Deep G] in
private theorem triangle (A B C : E.Cut) : A.gap C ≤ A.gap B + B.gap C := by
  unfold Cut.gap; trop only [A.triangle B C,C.triangle B A]

/-- Approximate case: two close inputs give close tunes within same tray
by soft quantization and grading contraction. -/
theorem follows (s p) (fix : (z.X full).pull p ≈ᵣ[rich G] z.X full)
    (e : U.pull p ≈ᵣ[rich G] W) :
    z.tray.Follows (peak G) (repeatOn p) (z.tune U s) (z.tune W s) := by
  intro i
  let a := (z.tray.up ((z.tune U s).cut i)).pull (repeatOn p)
  let b := (z.tune (U.pull p) s).cut i
  let c := (z.tune W s).cut i
  change a.gap (z.tray.up c) ≺ₐ[_] _
  have h : a.gap (z.tray.up b) ≺ₐ[peak G] z.tray.share := z.follow_pull U s p fix i
  have g : b.gap c ≺ₐ[peak G] 1 :=
    Cut.gap_wall.mpr ((z.tune_near s (e.mono (by rtrop))).high
      (z.tune_whole ..).integral (z.tune_whole ..).integral i)
  have u : (z.tray.up b).gap (z.tray.up c) = z.tray.share * b.gap c := by
    rw [Cut.gap,Tray.leak_up,Tray.leak_up,← mul_add]; rfl
  trop only [g,h,u,triangle a (z.tray.up b) (z.tray.up c)]
