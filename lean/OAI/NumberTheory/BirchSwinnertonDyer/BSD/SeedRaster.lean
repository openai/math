module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OddArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.Tidy
public import OAI.NumberTheory.BirchSwinnertonDyer.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Place
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Eye
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TidyMask

/-! # Helpers on amplifications -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P4.Seed.Amp

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive Log

variable {A : Type*} [Ring A] {m : BSD.Shape} {X Y Z : Raw A}

abbrev arr (m : BSD.Shape) (X : Raw A) := (Raw.copies m).obj X
abbrev addCopy (m : BSD.Shape) (f : X ⟶ Y) := (Raw.copies m).map f

def build (m : BSD.Shape) (f : m → m → (X ⟶ Y)) : arr m X ⟶ arr m Y :=
  Raw.sumDesc fun j => Raw.sumLift fun i => f i j

@[reassoc] lemma build_entry (f : m → m → (X ⟶ Y)) (i j) :
    Raw.sumIncl _ j ≫ build m f ≫ Raw.sumProj _ i = f i j := by
  rw [build, Raw.sumIncl_desc_assoc, Raw.lift_sumProj]

lemma square {X' Y' : Raw A}
    {f : m → m → (X ⟶ Y)} {f' : m → m → (X' ⟶ Y')}
    {a : X ⟶ X'} {b : Y ⟶ Y'}
    (sq : ∀ i j, f i j ≫ b = a ≫ f' i j) :
    build m f ≫ addCopy m b = addCopy m a ≫ build m f' := by
  refine Raw.sumIncl_ext fun j => Raw.sumProj_ext fun i => ?_
  simp only [assoc]
  rw [Raw.map_sumProj, build_entry_assoc, Raw.sumIncl_map_assoc, build_entry, sq]

variable {D : Type*} [Category* D] [Preadditive D] {U V : D}
variable (F : Raw A ⥤ D) [F.Additive]

abbrev pin (m : BSD.Shape) (X : Raw A) (j : m) : F.obj X ⟶ F.obj (arr m X) :=
  F.map (Raw.sumIncl (fun _ => X) j)

abbrev tip (m : BSD.Shape) (X : Raw A) (i : m) : F.obj (arr m X) ⟶ F.obj X :=
  F.map (Raw.sumProj _ i)

lemma total (m) (X) : ∑ i, (tip F m X i ≫ pin F m X i) = 𝟙 _ := by
  simp only [pin, tip, ← F.map_comp, ← F.map_sum]
  rw [Raw.sum_total,F.map_id]

@[reassoc] lemma pin_tip (X) (i j : m) :
    pin F m X j ≫ tip F m X i = if i = j then 𝟙 _ else 0 := by
  rw [pin, tip, ← F.map_comp]
  split_ifs with h
  · subst j; rw [Raw.sumIncl_proj,F.map_id]
  · rw [Raw.sumIncl_proj_ne (Ne.symm h),F.map_zero]

lemma pin_ext {f g : F.obj (arr m X) ⟶ U}
    (h : ∀ j, pin F m X j ≫ f = pin F m X j ≫ g) : f = g := by
  rw [← id_comp f, ← id_comp g, ← total F m X]
  simp only [sum_comp, assoc, h]

lemma tip_ext {f g : U ⟶ F.obj (arr m X)}
    (h : ∀ i, f ≫ tip F m X i = g ≫ tip F m X i) : f = g := by
  rw [← comp_id f, ← comp_id g, ← total F m X]
  simp only [comp_sum, ← assoc, h]

def col (m : BSD.Shape) (f : m → (U ⟶ F.obj X)) : U ⟶ F.obj (arr m X) :=
  ∑ i, (f i ≫ pin F m X i)

def row (m : BSD.Shape) (f : m → (F.obj X ⟶ U)) : F.obj (arr m X) ⟶ U :=
  ∑ j, (tip F m X j ≫ f j)

@[reassoc] lemma col_tip (f : m → (U ⟶ F.obj X)) (i) :
    col F m f ≫ tip F m X i = f i := by
  simp [col, sum_comp, pin_tip, apply_ite]

@[reassoc] lemma pin_row (f : m → (F.obj X ⟶ U)) (j) :
    pin F m X j ≫ row F m f = f j := by
  simp only [row, comp_sum, pin_tip_assoc]; simp [ite_comp]

def entry (f : F.obj (arr m X) ⟶ F.obj (arr m Y)) (i j) :=
  pin F m X j ≫ f ≫ tip F m Y i

lemma ext {f g : F.obj (arr m X) ⟶ F.obj (arr m Y)}
    (h : ∀ i j, entry F f i j = entry F g i j) : f = g := by
  refine pin_ext F fun j => tip_ext F fun i => ?_
  simpa only [entry, assoc] using h i j

lemma via (f : U ⟶ F.obj (arr m X)) (g : F.obj (arr m X) ⟶ V) :
    f ≫ g = ∑ i, (f ≫ tip F m X i ≫ pin F m X i ≫ g) := by
  conv => lhs; rw [← comp_id f, ← total F m X]
  simp only [comp_sum, sum_comp, assoc]

lemma tip_comp (f : U ⟶ F.obj (arr m X))
    (g : F.obj (arr m X) ⟶ F.obj (arr m Y)) (i) :
    f ≫ g ≫ tip F m Y i = ∑ j, (f ≫ tip F m X j ≫ entry F g i j) :=
  via F f _

lemma entry_comp (f : F.obj (arr m X) ⟶ F.obj (arr m Y))
    (g : F.obj (arr m Y) ⟶ F.obj (arr m Z)) (i j) :
    entry F (f ≫ g) i j = ∑ k, (entry F f k j ≫ entry F g i k) := by
  rw [entry, assoc, tip_comp]
  simp only [comp_sum, entry, assoc]

lemma entry_id (X) (i j : m) :
    entry F (𝟙 (F.obj (arr m X))) i j = if i = j then 𝟙 _ else 0 := by
  rw [entry,id_comp,pin_tip]

section
omit [Preadditive D] [F.Additive]
lemma entry_build (f : m → m → (X ⟶ Y)) (i j) :
    entry F (F.map (build m f)) i j = F.map (f i j) := by
  rw [entry, pin, tip, ← F.map_comp, ← F.map_comp, build_entry]

@[reassoc] lemma pin_addCopy (f : X ⟶ Y) (j : m) :
    pin F m X j ≫ F.map (addCopy m f) = F.map f ≫ pin F m Y j := by
  rw [pin,pin,← F.map_comp,Raw.sumIncl_map,F.map_comp]

@[reassoc] lemma addCopy_tip (f : X ⟶ Y) (i : m) :
    F.map (addCopy m f) ≫ tip F m Y i = tip F m X i ≫ F.map f := by
  rw [tip,tip,← F.map_comp,Raw.map_sumProj,F.map_comp]

end

lemma entry_addCopy (f : X ⟶ Y) (i j : m) :
    entry F (F.map (addCopy m f)) i j = if i = j then F.map f else 0 := by
  rw [entry, pin_addCopy_assoc, pin_tip]
  split_ifs <;> simp

end BSD.P4.Seed.Amp

namespace BSD.Log.Plot
open P4.Seed _root_.CategoryTheory CategoryTheory

variable {A : Type*} [Ring A] (m : BSD.Shape)
variable {I : Type} {b : Budget I} {S : I → Subring A} {L : Plot A}
variable {X Y : I → Raw A}

lemma Tidy.addCopy {f : ∀ i, X i ⟶ Y i} (h : L.Tidy b S f) :
    L.Tidy b S (fun i => Amp.addCopy m (f i)) :=
  ⟨good_copies (b.room m) f h.good, fun i => Raw.sumMap_over fun _ => h.over i⟩

lemma Clean.arr (h : L.Clean b S X) : L.Clean b S (fun i => Amp.arr m (X i)) :=
  h.addCopy m

lemma Tidy.build (hx : b.Fits (fun i => (X i).shape))
    (hy : b.Fits (fun i => (Y i).shape))
    {f : ∀ i, m → m → (X i ⟶ Y i)}
    (h : ∀ u v, L.Tidy b S (fun i => f i u v)) :
    L.Tidy b S (fun i => Amp.build m (f i)) := by
  refine ⟨Good.test ((b.room m).copies hy) ((b.room m).copies hx) ?_, ?_⟩
  · intro J r u v
    refine Tame.cover (fun z : m × m => {j | (u j).1 = z.1 ∧ (v j).1 = z.2})
      (fun _ => ⟨(_, _),rfl,rfl⟩) ?_
    intro z
    refine ((h z.1 z.2).good.entry_reindex (fun j => r (Subtype.val j)) .rfl
      (fun j => (u j.val).2) (fun j => (v j.val).2)).congr fun j => ?_
    exact congrArg (fun w => w.matrix (u j).2 (v j).2)
      (congrArg₂ (f (r j)) j.property.1.symm j.property.2.symm)
  · intro i
    exact Raw.sumDesc_over fun v => Raw.sumLift_over fun u => (h u v).over i

end BSD.Log.Plot

end

/-!
# Archimedean change of basis

On arch bands on any axis. We work modulo `p^n` here, so all required
matrices are locally constant in the sector. Thus each direction of the change of
basis lifts to the integral Raw ring by sector masks. Coefficients, count
exponential in n for fixed p.
-/

@[expose] public noncomputable section

namespace BSD.P4.Seed

open P2 P3 Log Columns
open TopologicalSpace _root_.CategoryTheory CategoryTheory Category Limits Preadditive
structure Raster where
  C : Coeff
  p : Nat.Primes
  n : ℕ

namespace Raster
variable (r : Raster)

abbrev m := r.C.ι
abbrev Tone := Matrix r.m r.m (ZMod (r.p.val^r.n))
abbrev Colors := (r.Tone)ˣ

def rho : MatRep ℤ_[r.p] (GalAbs ℚ) r.m :=
  ⟨r.C.act r.p, r.C.continuous_act r.p⟩

def tint : LocallyConstant (PlaceOver arch) r.Colors where
  toFun x := (r.rho.clip r.n).act.toHomUnits (ArchSector.toPlace.symm x).gal
  isLocallyConstant := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    have h : Continuous (fun x => (ArchSector.toPlace.symm x).gal) :=
      continuous_subtype_val.comp ArchSector.toPlace.symm.continuous
    filter_upwards [((r.rho.clip_act_lc r.n).comp_continuous h).eventually_eq x]
      with _ e using Units.ext e

def ink (plus : Bool) (k : r.Colors) : Matrix r.m r.m ℤ :=
  ((if plus then k else k⁻¹).val).map fun x => (x.val : ℤ)

lemma ink_cast (plus : Bool) (k : r.Colors) :
    (r.ink plus k).castInt (ZMod (r.p.val^r.n)) = (if plus then k else k⁻¹).val := by
  ext; simp [ink]

lemma ink_bound (plus : Bool) (k : r.Colors) (i j) :
    |(r.ink plus k i j : ℝ)| ≤ (r.p.val : ℝ)^r.n := by
  simp only [ink, Matrix.map_apply, Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt _).le

abbrev cell (k : r.Colors) := LC.fiber r.tint k

lemma match_ink (k : r.Colors) (x : PlaceOver arch) (hx : x ∈ r.cell k)
    (γ : ArchSector) (hγ : Here x γ)
    {n : ℕ} (le : n ≤ r.n) :
    (r.ink true k).castInt (ZMod (r.p.val^n)) =
      (r.C.act r.p γ.gal).map (PadicInt.toZModPow n) := by
  have e : ArchSector.toPlace γ = x :=
    Subtype.ext (AbsPlace.ext_abs fun z => (γ.toPlace_abs z).trans (hγ _))
  subst x
  have ek : r.tint (ArchSector.toPlace γ) = k := hx
  subst k
  have a := r.ink_cast true (r.tint (ArchSector.toPlace γ))
  change _ = (r.rho.clip r.n).act (ArchSector.toPlace.symm (ArchSector.toPlace γ)).gal at a
  rw [Homeomorph.symm_apply_apply] at a
  change _ = (r.rho.clip n).act γ.gal
  rw [← r.rho.cast_clip_act r.n le, ← a]
  ext; simp

lemma card_colors :
    Fintype.card r.Colors ≤
      (r.p.val ^ r.n) ^ (Fintype.card r.m * Fintype.card r.m) := by
  calc _ ≤ Fintype.card r.Tone :=
           Fintype.card_le_of_injective _ Units.val_injective
       _ = _ := by
         refine (Fintype.card_congr (Matrix.of.symm)).trans ?_
         rw [Fintype.card_fun,Fintype.card_fun,ZMod.card,pow_mul]

lemma top : Finset.univ.sup r.cell = ⊤ := by
  refine top_unique fun x _ => Finset.le_sup
    (f := r.cell) (Finset.mem_univ (r.tint x)) ?_
  exact rfl

variable {D : Type*} [Category* D] [Preadditive D] (W : Pole ⥤ D) (S : Pane arch)

abbrev dot (k : r.Colors) := S.mask W (r.cell k)

/-- Entries of the matrix. -/
def adj (plus : Bool) (i j : r.m) : S.obj W ⟶ S.obj W :=
  ∑ k, r.ink plus k i j • r.dot W S k

variable {W} (hW : Rect.Binary 0 W)
include hW

lemma dot_total : ∑ k : r.Colors, r.dot W S k = 𝟙 _ := by
  change ∑ k, (S.measure hW).val (r.cell k) = 1
  rw [← LC.Measure.finset_sup, r.top, S.measure_one]
  exact fun _ _ _ _ h => LC.disjoint_fiber _ h

@[reassoc] lemma adj_dot (plus : Bool) (i j) (k) :
    r.adj W S plus i j ≫ r.dot W S k = r.ink plus k i j • r.dot W S k := by
  simp only [adj, sum_comp, zsmul_comp, dot, Pane.mask_mask hW]
  rw [Finset.sum_eq_single k, inf_idem]
  · intro k' _ h
    rw [(LC.disjoint_fiber r.tint h).eq_bot, Pane.mask_zero hW (fun _ _ => id), smul_zero]
  · simp

lemma move_adj {S T : Pane arch} (h : S.CanMove 0 T) (plus : Bool) (i j) :
    S.move T W ≫ r.adj W T plus i j = r.adj W S plus i j ≫ S.move T W := by
  simp only [adj, sum_comp, zsmul_comp, comp_sum, comp_zsmul, dot, Pane.move_mask hW h]

variable {E : Type*} [Category* E] [Preadditive E] (F : D ⥤ E) [F.Additive]

lemma ext_dot {X : E} {a b : X ⟶ F.obj (S.obj W)}
    (h : ∀ k, a ≫ F.map (r.dot W S k) = b ≫ F.map (r.dot W S k)) : a = b := by
  rw [← comp_id a, ← comp_id b, ← F.map_id, ← r.dot_total S hW,
    F.map_sum, comp_sum, comp_sum]
  simp_rw [h]

variable (kill : r.p.val ^ r.n • 𝟙 (F.obj (S.obj W)) = 0)
include kill

omit hW [Preadditive D] [F.Additive] in
lemma kill_map {Z} (f : Z ⟶ S.obj W) : r.p.val ^ r.n • F.map f = 0 := by
  rw [← comp_id (F.map f), ← comp_nsmul, kill, comp_zero]

lemma inverse (plus : Bool) (i j) :
    F.map (∑ t, r.adj W S plus t j ≫ r.adj W S (!plus) i t)
      = if i = j then 𝟙 _ else 0 := by
  apply r.ext_dot S hW F
  intro k
  have e : ((r.ink (!plus) k * r.ink plus k).castInt (ZMod (r.p.val^r.n))) = 1 := by
    rw [Matrix.castInt_mul, r.ink_cast, r.ink_cast]
    cases plus <;> simp
  have ee := Matrix.ext_iff.mpr e i j
  rw [Matrix.castInt_apply, Matrix.mul_apply, Matrix.one_apply] at ee

  rw [← F.map_comp, sum_comp]
  simp only [assoc, r.adj_dot S hW, comp_zsmul]
  have sum : ∀ A B : r.m → ℤ, ∀ d : S.obj W ⟶ S.obj W,
      ∑ t, A t • B t • d = (∑ t, A t * B t) • d := by
    intro _ _ _; simp_rw [← mul_smul, Finset.sum_smul]
  rw [sum, F.map_zsmul]
  generalize (∑ t, r.ink (!plus) k i t * r.ink plus k t j) = z at *
  have d : ((r.p.val ^ r.n : ℕ) : ℤ) ∣ (z - if i = j then 1 else 0 : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (by rw [ee]; simp)
  obtain ⟨l, hl⟩ := d
  rw [sub_eq_iff_eq_add.mp hl, add_smul, mul_comm, mul_smul, natCast_zsmul,
    r.kill_map S F kill, smul_zero, zero_add]
  split_ifs <;> simp

omit kill in
lemma chow {s t} {X : D} (Z : Pole)
    (f : Stream r.C W X s) (wire : r.m → (X ⟶ W.obj Z))
    (hf : f.Lift Z r.p r.n wire)
    (kill' : r.p.val ^ r.n • 𝟙 (F.obj ((archBand s t).obj W)) = 0)
    (i : r.m) :
    F.map (f.entry i t) =
      F.map (∑ j, wire j ≫ (archBand s t).read W Z ≫ r.adj W _ true i j) := by

  apply r.ext_dot _ hW F
  intro k
  obtain ⟨v, e⟩ := hf t (r.cell k) (r.ink true k)
    (fun x hx γ hγ => r.match_ink k x hx γ hγ le_rfl) i
  rw [← F.map_comp, ← F.map_comp, sum_comp]
  simp only [assoc, r.adj_dot _ hW, comp_zsmul]
  rw [← sub_eq_zero, ← F.map_sub, dot, e, F.map_nsmul, r.kill_map _ F kill']

end Raster
end BSD.P4.Seed

end

/-! # Raster on raw archimedean slots -/

@[expose] public noncomputable section
namespace BSD.P4.Seed.Raster

open _root_.CategoryTheory CategoryTheory Category Preadditive
open P2 P3 Columns Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable (r : Raster) (R : Realization) [R.World] (x : ℝ)

def disk (s t : ℝ) (plus : Bool) :
    R.archL x r.m s t ⟶ R.archL x r.m s t :=
  Amp.build _ fun i j => (r.adj (R.sWire (realAxis x)) (archBand s t) plus i j).raw

lemma disk_crop {a b c d} (h : c ≤ a) (k : d ≤ b) (plus) :
    r.disk R x a b plus ≫ R.cropL x r.m a b c d =
      R.cropL x r.m a b c d ≫ r.disk R x c d plus := by
  rw [Realization.cropL, Pane.crop_move _ (R.binary_sWire _) h]
  refine Amp.square (fun i j => ?_)
  exact congrArg (RawOver.forget _).map
    (r.move_adj (R.binary_sWire _) (Pane.canMove_band _ h k) plus i j).symm


omit [R.World] in
lemma kills {n} (le : n ≤ r.n) (X) :
    r.p.val ^ r.n • 𝟙 ((R.eye r.p n).obj X) = 0 := by
  have h : r.p.val ^ n • 𝟙 ((R.eye r.p n).obj X) = 0 :=
    CoeffMod.map_char (R.eval.flip.obj X) _
  obtain ⟨a,e⟩ := pow_dvd_pow r.p.val le
  rw [e, mul_comm, mul_smul, h, smul_zero]

@[reassoc] lemma disk_inverse (s t plus) {n} (le : n ≤ r.n) :
    (R.eye r.p n).map (r.disk R x s t plus) ≫
    (R.eye r.p n).map (r.disk R x s t (!plus)) = 𝟙 _ := by
  apply Amp.ext
  intro i j
  rw [Amp.entry_comp, Amp.entry_id]
  simp only [disk, Amp.entry_build]
  have e := r.inverse (archBand s t) (R.binary_sWire (realAxis x))
    (RawOver.forget _ ⋙ R.eye r.p n) (r.kills R le _) plus i j
  simp only [Functor.map_sum, Functor.map_comp] at e
  exact e

variable (C : Coeff) (p : Nat.Primes) {I : Type} {u : I → ℝ}
    {x s t : I → ℝ} {n : I → ℕ}
    (hw : Moderate u (fun i => (t i - s i)⁺))
    (hn : Poly u (fun i => n i))


include hw hn in
theorem tidy_disk {S : I → Set ℝ} (hx : ∀ i, x i ∈ S i) (plus) :
    R.plot.Tidy (.basic u) (fun i => R.live (S i))
      (fun i => (mk C p (n i)).disk R (x i) (s i) (t i) plus) := by
  let r i := mk C p (n i)
  have clean := (R.good_arch x (b := .basic u) (hw.scaled _)).row
  have hp : Moderate u (fun i => (p.val:ℝ)^n i) :=
    (hn.mul (Poly.const _ (Real.log p.val))).exp.congr fun i => by
      rw [Real.exp_nat_mul, Real.exp_log]
      exact_mod_cast p.property.pos
  have card : Moderate u (fun i => Fintype.card (r i).Colors) :=
    (hp.pow (Fintype.card C.ι * Fintype.card C.ι)).of_le' fun i => by
      rw [Nat.abs_cast]
      exact_mod_cast (r i).card_colors
  unfold disk
  refine Plot.Tidy.build C.ι clean clean fun a b => Plot.Tidy.enlarge ?_
    (fun i => R.live_of_mem (hx i))
  refine (Plot.Tidy.sum clean clean (card.scaled _) (fun i k =>
    (r i).ink plus k a b • ((r i).dot (R.sWire (realAxis (x i))) (archBand (s i) (t i)) k).raw) ?_).congr ?_
  · let q : (Σ i, (r i).Colors) → I := Sigma.fst
    exact Plot.Tidy.zsmul
      ((R.tidy_sWire _ _).pane_mask (WidthOK.band_iff.mpr ((hw.comp q).scaled _))).tidy
      (((hp.comp q).of_le' fun j => (r _).ink_bound plus j.2 a b).scaled _)
  · intro i
    change _ = (RawOver.forget _).map ((r i).adj _ _ _ _ _)
    rw [adj,Functor.map_sum]; simp only [Functor.map_zsmul]

end BSD.P4.Seed.Raster

end
end OAI.NumberTheory.BirchSwinnertonDyer
