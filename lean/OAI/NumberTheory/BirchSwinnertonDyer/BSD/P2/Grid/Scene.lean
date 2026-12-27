module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Site.Twill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Glue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Spread

/-!
# Field-side setup

Canvas reference objects with notation for reading actual sections.
Finding sufficiently high fields with an abundant supply of sites.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Subobject Filter Topology

namespace BSD.P2.Grid

open SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat

section
variable {K : Type} [Fintype K] [DecidableEq K] {F : Level} {pens : K → Pencil}

structure Scene (F : Level) (pens : K → Pencil) where
  a : K → ℚ
  wide : Wide a
  u : Factorial
  arith (k : K) : (pens k).IsArith
  spare (k : K) : ∃ x, Ready F (pens k) x

def base (p : Pole) := p.width • Pole.H

lemma base_valid (F : Level) (p) : (base p).Valid F := Pole.Valid.H.smul _

@[simp] lemma width_base (p) : (base p).width = p.width := by simp [base]

namespace Scene

variable (B : Scene F pens)

abbrev canvas : Canvas := ⟨B.u,F,1,by norm_num⟩

abbrev Box := Canvas.Box pens B.a

abbrev coords := B.canvas.coords pens B.a

abbrev σ := B.canvas.scale K

abbrev room (p : Pole) := B.canvas.obj pens B.a (base p)

abbrev Lists (I : Index) := Count.Lists I B.Box

abbrev read (p) {I : Index} (x : B.Lists I) := B.canvas.read pens B.a (base p) I x

def Fits (p : Pole) {I : Index} (x : B.Lists I) : Prop := BB B.σ F (base p) x

lemma surj {p} {I : Index} (z : (B.room p).Test I) :
    ∃ x, B.Fits p x ∧ B.read p x = z := roomRead_surj (base_valid F p) z

namespace Fits

variable {B} {p : Pole} {I : Index} {x : B.Lists I}

lemma charge (hx : B.Fits p x) :
    Reduced.charge (B.read p x) = cost B.σ x := charge_roomRead (base_valid F p) hx

lemma pairs_zero (hx : B.Fits p x) (h : B.read p x = 0) :
    ∀ᶠ r in pairs B.σ I, delta x r = 0 := by
  apply (cost_zero_iff_delta x).mp
  rw [← hx.charge,h]
  simp

lemma exact (hx : B.Fits p x) :
    ∀ᶠ r in pairs B.σ I, ∀ j, Exact B.σ F (base p) r.n (delta x r j) :=
  BB.pairs_exact B.coords hx (base_valid F p)

end Fits

omit [DecidableEq K] in
lemma volume : Canvas.volume B.a = area B.a := by
  rw [Canvas.volume_eq_prod,area_eq B.wide.nonneg]; rfl

lemma len (p) : SharedCat.len (B.room p) = area B.a * p.width⁺ := by
  rw [room,Canvas.len_obj,posPart_eq_self.mpr B.wide.nonneg,B.volume,width_base]
  rw [show B.canvas.c = 1 by rfl, div_one]

lemma volume_coords : B.coords.volume * F.degree = area B.a := by
  rw [coords,Canvas.volume_coords,posPart_eq_self.mpr B.wide.nonneg,B.volume,
    show B.canvas.c = 1 by rfl,mul_one]
  exact div_mul_cancel₀ _ (by exact_mod_cast F.degree_pos.ne')

end Scene
end

section
open Ops
variable {F : Level}

open NumberField in
lemma integral_of_abs {a : Qbar} (h : ∀ x : AbsPlace, ¬x.IsArch → x.abs a ≤ 1) :
    IsIntegral ℤ a := by
  obtain ⟨F,b,rfl⟩ := Level.exists_coe a
  apply (isIntegral_algebraMap_iff (A := F) (B := Qbar)).mpr
  have hb : b ∈ (algebraMap (𝓞 F) F).range := by
    apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    obtain ⟨x,hx⟩ := AbsPlace.surjective_res F (.finite v)
    apply (v.norm_le_one_iff _).mp
    have hb := h x (AbsPlace.not_isArch_of_res hx)
    dsimp only at hx
    rw [AbsPlace.abs_coe,hx] at hb
    exact hb
  obtain ⟨z,rfl⟩ := hb
  exact z.prop

lemma integral_of_exact {σ : Scale} {p : Pole} {n} {a : Qbar}
    (h : Exact σ F (base p) n a) : IntAt F a := by
  refine ⟨h.1, integral_of_abs (fun x hx ↦ (h.2 x).trans ?_)⟩
  simp [base,Pole.H_inl,hx,Scale.rad_zero]

variable {K : Type} [Fintype K] [DecidableEq K] {pens : K → Pencil}

namespace Scene

variable (B : Scene F pens)

abbrev deg := Canvas.degrees pens B.a

abbrev Row (n : ℕ) := B.Box n → Qbar

abbrev sec (n) := Canvas.inflate pens (B.deg n)

variable {n : ℕ}

def Natural (x : B.Row n) : Prop := ∀ i, IntAt F (x i)

omit [Fintype K] [DecidableEq K] in
lemma natural {p} {x : B.Row n} (h : ∀ i, Exact B.σ F (base p) n (x i)) :
    B.Natural x := fun i ↦ integral_of_exact (h i)

variable {B}
lemma Natural.entire {x : B.Row n} (h : B.Natural x) :
    (B.sec n x).Entire := (Canvas.entire_inflate ..).mpr fun i ↦ (h i).2

lemma Natural.level {x : B.Row n} (h : B.Natural x) :
    (B.sec n x).AtLevel F :=
  (Canvas.all_coeff_inflate _ _ _ _ (zero_mem _)).mpr fun i ↦ (h i).1

end Scene

variable (B : Scene F pens)

/-! ## Scale bookkeeping -/

def mag (n : ℕ) : ℚ := n.factorial

lemma mag_pos (n : ℕ) : 0 < mag n := Nat.cast_pos.mpr (Nat.factorial_pos n)

@[simp] lemma cast_mag (n) : (mag n : ℝ) = n.factorial := Rat.cast_natCast _

namespace Scene

omit [DecidableEq K] in
lemma eventually_mag :
    ∀ᶠ n in B.u.f, breadth pens (B.deg n) = mag n • B.a := by
  apply Eventually.filter_mono B.u.toFilter_le
  filter_upwards [Canvas.eventually_degrees_mul pens B.wide.nonneg] with n hn
  funext k
  change (Canvas.degrees pens B.a n k:ℚ) * (pens k).deg = (n.factorial:ℚ) * B.a k
  exact_mod_cast hn k

omit [DecidableEq K] in
lemma eventually_dvd (L : Site F pens) :
    ∀ᶠ n in B.u.f, ∀ k : K, (L.A k).d ∣ B.deg n k := by
  apply eventually_all.mpr
  intro k
  have dpos := Nat.cast_pos (α := ℚ) |>.mpr (L.A k).pos
  have gpos := Nat.cast_pos (α := ℚ) |>.mpr (pens k).deg_pos
  have apos := B.wide k
  have h : 0 ≤ B.a k / (pens k).deg / (L.A k).d := by positivity
  filter_upwards [B.eventually_mag,(Factorial.eventually_nat h).filter_mono B.u.toFilter_le]
    with n he hn
  obtain ⟨m,hm⟩ := hn
  refine ⟨m,Nat.cast_injective (R := ℚ) (mul_right_cancel₀ gpos.ne' ?_)⟩
  refine (show (B.deg n k : ℚ) * (pens k).deg = n.factorial * B.a k from congrFun he k).trans ?_
  rw [Nat.cast_mul,hm]
  field_simp

end Scene
end

/-! ## Abundance -/

variable {K : Type} {F : Level} {pens : K → Pencil}

attribute [local instance] Spread.large_neBot

lemma Spot.eventually_touch (F : Level) (p : Pole) :
    ∀ᶠ S in Spot.large F, S.Touch p 0 := by
  filter_upwards [Spread.eventually_off (F := F) p] with S h
  rw [touch_iff]; simpa

lemma Spot.mass_lower (S : Spot F) : 1 / F.degree ≤ S.mass := by
  unfold mass Level.mass
  gcongr
  have h : 0 < (S.place.localDegree : ℝ) :=
    (div_pos_iff_of_pos_right (by exact_mod_cast F.degree_pos)).mp S.mass_pos
  exact_mod_cast (show 1 ≤ S.place.localDegree from by exact_mod_cast h)

def Prepared (F : Level) : Marker pens → Prop
  | .jet k x => Ready F (pens k) x
  | .pin d => (d.IsPin ∧ 0 < d) → d.AtLevel F

lemma Prepared.atLevel {m : Marker pens} (h : Prepared F m) : m.AtLevel F := by
  cases m with
  | jet => exact Ready.good h
  | pin => exact h

lemma eventually_prepared [∀ k, (pens k).IsArith] (full : ∀ k, (pens k).IsFull)
    (m : Marker pens) :
    ∀ᶠ F in atTop, Prepared F m := by
  cases m with
  | jet k x => exact eventually_ready (full k) x
  | pin d => exact d.eventually_atLevel.mono fun _ h _ ↦ h

variable [Fintype K]

lemma eventually_site (pt : (k : K) → (pens k).Point) (h : ∀ k, Ready F (pens k) (pt k)) :
    ∀ᶠ S in Spot.large F, ∃ L : Site F pens, L.S = S ∧ L.pt = pt := by
  filter_upwards [eventually_all.mpr (fun k ↦ (h k).adapt)] with S g
  exact ⟨⟨S,pt,fun k ↦ Classical.choice (g k)⟩,rfl,rfl⟩

lemma Scene.auxiliary (B : Scene F pens) (p : Pole) :
    ∃ L : Site F pens, L.S.Touch p 0 := by
  choose pt hp using B.spare
  obtain ⟨_,h,L,rfl,-⟩ := ((Spot.eventually_touch F p).and (eventually_site pt hp)).exists
  exact ⟨L,h⟩

variable [DecidableEq K]
variable {k : K} {x : (pens k).Point}

def Spare (F : Level) (pens : K → Pencil) := ∀ i, ∃ z, Ready F (pens i) z

omit [DecidableEq K] in
lemma eventually_spare [∀ k, (pens k).IsArith] (full : ∀ k, (pens k).IsFull) :
    ∀ᶠ F in atTop, Spare F pens :=
  eventually_all.mpr fun i ↦ (eventually_ready (full i) (Classical.ofNonempty)).mono
    fun _ g ↦ ⟨_,g⟩

/-- Defining fields. -/
structure High (F : Level) {pens : K → Pencil} (k : K) (x : (pens k).Point) : Prop where
  spare : Spare F pens
  ready : Ready F (pens k) x

omit [DecidableEq K] in
lemma eventually_high [∀ k, (pens k).IsArith] (full : ∀ k, (pens k).IsFull)
    (k : K) (x : (pens k).Point) :
    ∀ᶠ F in atTop, High F k x := by
  filter_upwards [eventually_spare full,eventually_ready (full k) x] with F h g using ⟨h,g⟩

def Scene.change (B : Scene F pens) {F'} (s : Spare F' pens) : Scene F' pens :=
  ⟨B.a,B.wide,B.u,B.arith,s⟩

structure Abundant (k : K) (x : (pens k).Point) (A : Set (Site F pens)) : Prop where
  focus (L) : L ∈ A → L.pt k = x
  escape (p : Pole) : ∃ L ∈ A, L.S.Touch p 0

omit [Fintype K] [DecidableEq K] in
lemma Abundant.touch {A : Set (Site F pens)} (h : Abundant k x A) (p : Pole) :
    Abundant k x {L | L ∈ A ∧ L.S.Touch p 0} := by
  refine ⟨fun L hL ↦ h.focus L hL.1, fun q ↦ ?_⟩
  obtain ⟨L,l,t⟩ := h.escape ((p ⊔ -p) ⊔ (q ⊔ -q))
  refine ⟨L,⟨l,?_⟩,?_⟩ <;> intro a ha <;> have e := (t a ha).le
  all_goals simp only [Pole.sup_apply,Pole.neg_apply,max_le_iff] at e; linarith

lemma High.abundant (h : High F k x) : Abundant k x {L : Site F pens | L.pt k = x} := by
  choose f hf using h.spare
  let pt := Function.update f k x
  have hg (j : K) : Ready F (pens j) (pt j) := by
    obtain rfl|hn := eq_or_ne j k
    · simpa [pt] using h.ready
    · simpa [pt,hn] using hf j
  refine ⟨fun _ e ↦ e, fun p ↦ ?_⟩
  obtain ⟨_,hs,L,rfl,hL⟩ := ((Spot.eventually_touch F p).and (eventually_site pt hg)).exists
  exact ⟨L,by simp [hL,pt],hs⟩

abbrev Scene.jet (B : Scene F pens) (p : Pole) :=
  B.canvas.jetScore pens B.a (base p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid
