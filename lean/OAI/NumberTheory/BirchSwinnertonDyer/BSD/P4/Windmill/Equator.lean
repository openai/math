module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill.Vary
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill.Reef
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Flutter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.KerCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Dollar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Tray.Grid


noncomputable section

/-!
## Clearing with polynomial degree costs
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Windmill
open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open Annulus Probe SharedCat Adic P3 Paired Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{0}}

section

variable {p : ℕ} {R S : ℤ → P.RAb} {s : Sums R} {t : Sums S}
variable {A : Lot s} {B : Lot t}

private lemma schedule (G : Growth) :
    ∃ c : ℤ → ℤ, Poly degree (fun i => c i) ∧ ∀ i,
      c (i+1) ≤ c i + -(⌈G |degree i|⌉₊ : ℤ) := by
  let a (i : ℤ) : ℤ := ⌈G |degree i|⌉₊
  refine ⟨fun i => -(i * a i), ?_, fun i => ?_⟩
  · have q : Poly degree (fun i => a i) :=
      ⟨G+1,fun i => by simpa [a] using (Nat.ceil_lt_add_one (G.nonneg |degree i|)).le⟩
    simpa [degree] using ((Poly.refl degree).mul q).neg
  · have u (i j : ℤ) (h : |i| ≤ |j|) : a i ≤ a j := by
      apply Int.ofNat_le.mpr
      apply Nat.ceil_mono
      apply G.mono
      simp only [degree]
      exact_mod_cast h
    suffices (i+1) * a i ≤ (i+1) * a (i+1) by
      change -( (i+1) * a (i+1)) ≤ -(i * a i) + -a i
      linarith
    rcases lt_or_ge i 0 with h|h
    · apply mul_le_mul_of_nonpos_left (u _ _ _) (by omega)
      rw [abs_of_nonpos (by omega : i+1 ≤ 0), abs_of_nonpos h.le]; omega
    · apply mul_le_mul_of_nonneg_left (u _ _ _) (by omega)
      rw [abs_of_nonneg h, abs_of_nonneg (by omega : 0 ≤ i+1)]; omega

theorem stable {d e : Chain s} (h : BoundD p s A d) (k : BoundD p s A e) :
    ∃ L : Lot s, (∃ c : ℤ → ℤ, Poly degree (fun i => c i) ∧
      ∀ i, L i = scale p (c i) (A i)) ∧
      (∀ i, MapsTo (d i) (L i) (L (i+1))) ∧ (∀ i, MapsTo (e i) (L i) (L (i+1))) := by
  obtain ⟨G,g⟩ := (Bounded.big h).and (Bounded.big k)
  obtain ⟨c,poly,sched⟩ := schedule G
  have shift (d : Chain s) (i)
      (h : (A i).push (d i) ≤ scale p (-⌈G |degree i|⌉₊) (A (i+1))) :
      MapsTo (d i) (scale p (c i) (A i)) (scale p (c (i+1)) (A (i+1))) :=
    (push_scale_le ..).trans ((scale_mono _ _ h).trans
      ((scale_scale_neg_le ..).trans (scale_anti _ (sched i) _)))
  exact ⟨_,⟨c,poly,fun _ => rfl⟩,fun i => shift d i (g i _ (Nat.le_ceil _)).1,
    fun i => shift e i (g i _ (Nat.le_ceil _)).2⟩

variable {d e : Chain s}

/-- Differential projected to the smaller slots. -/
def compress (ρ : ∀ i, Retract (S i) (R i)) (d : Chain s) : Chain t :=
  fun i => (whole s t ρ i).i ≫ d i ≫ (whole s t ρ (i+1)).r

lemma Project.bound_compress {f : Chain t} (c : Project p s t A B d f)
    (h : BoundD p s A e) : BoundD p t B (compress c.ρ e) := by
  refine c.up.comp (Bounded.comp h (c.down.reindex (· + 1) ?_))
  simpa [degree] using (Poly.refl degree).add (.const _ 1)

end

variable {p : ℕ}

lemma carry_of_bound {X Y : ℤ → Tray P.RAb p}
    {f : ∀ i, (X i).space ⟶ (Y i).space}
    (h : Bounded p degree (fun i => mk (X i).i) (fun i => mk (Y i).i) f)
    (i) : Tray.Carry (f i) := by
  obtain ⟨k,-,b⟩ := h.lighter.big.choose_poly
  have a := b i
  rw [scale_nat, ← push_comp, Preadditive.comp_nsmul, comp_id] at a
  change MapsTo _ _ _ at a
  refine ⟨k i,(underlyingIso _).inv ≫ a.restrict ≫ (underlyingIso _).hom,?_⟩
  simp [Tray.Lifts]

variable {S : ℤ → P.RAb} {t : Sums S}

/-- Tray family for a lattice lot. -/
abbrev loaded (p : ℕ) (L : Lot t) (i : ℤ) : Tray P.RAb p where
  space := (t i).pt
  lat := L i
  i := (L i).arrow

open Weft

lemma meet (L : Lot t) (D : Ink (loaded p L))
    (h₀ : ∀ i, MapsTo (Tray.view.map (D.d₀ i)) (L i) (L (i+1)))
    (h₁ : ∀ i, MapsTo (Tray.view.map (D.d₁ i)) (L i) (L (i+1))) :
    ∃ K, Tray.Meets D K := by
  have u (i) : Tray.Lifts (Tray.view.map (D.d₀ i)) 0 (h₀ i).restrict :=
    Tray.Lifts.zero_iff.mpr (h₀ i).restrict_arrow
  have v (i) : Tray.Lifts (Tray.view.map (D.d₁ i)) 0 (h₁ i).restrict :=
    Tray.Lifts.zero_iff.mpr (h₁ i).restrict_arrow
  refine ⟨{
    d₀ i := (h₀ i).restrict
    d₁ i := (h₁ i).restrict
    sq₀ i := by
      apply ((u i).comp (u _)).unique
      rw [← Tray.view.map_comp, D.sq₀, Tray.view.map_zero]
      exact Tray.Lifts.zero ..
    sq₁ i := by
      apply ((v i).comp (v _)).unique
      rw [← Tray.view.map_comp, D.sq₁, Tray.view.map_zero]
      exact Tray.Lifts.zero ..
    cross i := by
      apply (((u i).comp (v _)).add ((v i).comp (u _))).unique
      rw [← Tray.view.map_comp, ← Tray.view.map_comp, ← Tray.view.map_add, D.cross, Tray.view.map_zero]
      exact Tray.Lifts.zero ..
  },u,v⟩

end BSD.P4.Windmill

/-!
## Small lattices on tray retracts
-/

namespace BSD.P4.Windmill

open _root_.CategoryTheory CategoryTheory Category Preadditive Limits
open Annulus Probe SharedCat P3 Vol Adic

variable {P : Probe.{0}} [P.Saturated]

section

variable {p : ℕ} {A B : P.RAb}

private lemma complete (k : ℕ) (f : A ⟶ B) (g : B ⟶ A) (e : f ≫ g = p^k • 𝟙 _)
    (h : Complete p B) (m : Mono (p^k • 𝟙 A)) : Complete p A := by
  let r := h.desc f ≫ g
  have w : ι p A ≫ r = p^k • 𝟙 A := by simp [r,e]
  have z : r ≫ mk (p^k) A = 0 := (separated_of_killed k (Red.nsmul_id _ _)).hat_ext (by
    rw [← assoc, w, comp_zero, nsmul_comp, id_comp, nsmul_mk])
  apply complete_of_retraction (Abelian.monoLift (p^k • 𝟙 A) r z)
  rw [← cancel_mono (p^k • 𝟙 A), assoc, Abelian.monoLift_comp, w, id_comp]

omit [P.Saturated] in
private lemma red_le (k : ℕ) (f : A ⟶ B) (g : B ⟶ A) (e : f ≫ g = p^k • 𝟙 _)
    (m : Mono (p^k • 𝟙 A)) : elen (Red p A) ≤ elen (Red (p^(k+1)) B) := by
  let b := f ≫ mk (p^(k+1)) B
  have z : KerLE b (mk p A) := by
    intro T x hx
    obtain ⟨U,a,ha,y,w⟩ := comp_mk_eq_zero (f := x ≫ f)
      (show (x ≫ f) ≫ mk (p^(k+1)) B = 0 from by rw [assoc]; exact hx)
    have t := w =≫ g
    rw [assoc, assoc, e] at t
    have u : a ≫ x = p • (y ≫ g) := by
      rw [← cancel_mono (p^k • 𝟙 A), assoc, t, nsmul_comp,
        comp_nsmul, comp_id, pow_succ, mul_smul]
    rw [← cancel_epi a, ← assoc, u, nsmul_comp_mk, comp_zero]
  rw [← erk_of_epi (mk p A)]
  refine (erk_le_add_kerCost b _).trans ?_
  rw [(kerCost_eq_zero ..).mpr z, add_zero]
  exact erk_le_elen_target b

end

/-- A retract of a lattice object in the tray again has small lattice. -/
private theorem light_retract (p : Nat.Primes) {X : Tray P.RAb p}
    {Z : Lat P} (r : Retract X (cup p Z)) : Light p X.lat := by
  obtain ⟨l,f,hf⟩ := Tray.carry r.i
  obtain ⟨k,g,hg⟩ := Tray.carry r.r
  have h := hf.comp hg
  rw [← Tray.view.map_comp, r.retract, Tray.view.map_id] at h
  have e := h.unique (Tray.Lifts.ident X (k+l))
  have m : TF p X.lat := by
    let a : X.lat ⟶ Z.adic p := X.i ≫ (r.map Tray.view).i
    have : Mono a := by unfold a; infer_instance
    have : IsIso (p.val • 𝟙 (Z.adic p)) := (Frac.isLocal_obj (some p.val) (Z.unit p)) 0
    exact mono_of_mono_fac
      (show (p.val • 𝟙 _) ≫ a = a ≫ (p.val • 𝟙 _) from by simp)
  refine ⟨m, ne_top_of_le_ne_top ?_ (red_le _ _ _ e (m.pow _)),
    complete _ _ _ e (Hat.complete p.val _) (m.pow _)⟩
  let b := p.val^(k+l+1) • 𝟙 (Z.unit p)
  have u := Parity.adm_unit p Z
  have c : Comparable ((Frac.functor (some p.val)).map b) :=
    ⟨u,u,Parity.invert_scale ..⟩
  exact c.lengths.2.1

end BSD.P4.Windmill

/-!
## Projecting a flowing glide
-/

namespace BSD.P4.Windmill

open _root_.CategoryTheory CategoryTheory Category Preadditive Limits
open Annulus Probe SharedCat Adic P3 Paired Vol Weft Log

section

variable {C : Type*} [Category* C] [Preadditive C]
    {X Y : ℤ → C} (s : Sums X) (t : Sums Y)
    (ρ : ∀ i, Retract (Y i) (X i))

private lemma contract (i) :
    reverse s i ≫ basic s i + basic s (i+1) ≫ reverse s (i+1) = 𝟙 _ := by
  simpa [reverse,basic] using echo_total s i

private lemma whole_basic (i) :
    basic s i ≫ (whole s t ρ (i+1)).r = (whole s t ρ i).r ≫ basic t i := by
  simp [basic,whole,echo_map s t (fun i => (ρ i).r)]

private lemma whole_reverse (i) :
    reverse s i ≫ (whole s t ρ i).r = (whole s t ρ (i+1)).r ≫ reverse t i := by
  simp [reverse,whole,map_πecho_assoc s t (fun i => (ρ i).r)]

private lemma edge {X Y Z : C} (r : Retract Y X) (f : Y ⟶ Z) :
    (𝟙 _ - r.r ≫ r.i) ≫ r.r ≫ f = 0 := by simp

private lemma mild_descend
    (d : ∀ i, (s i).pt ⟶ (s (i+1)).pt)
    (e : ∀ i, (t i).pt ⟶ (t (i+1)).pt)
    (h : ∀ i, (whole s t ρ i).r ≫ e i = d i ≫ (whole s t ρ (i+1)).r) (i)
    (m : IsNilpotent ((Blocks.ofD s d).p i - 𝟙 _ : End (X i))) :
    IsNilpotent ((Blocks.ofD t e).p i - 𝟙 _ : End (Y i)) := by
  let a : End (X i) := (Blocks.ofD s d).p i - 𝟙 _
  let b : End (Y i) := (Blocks.ofD t e).p i - 𝟙 _
  have w : (ρ i).r ≫ b = a ≫ (ρ i).r := by
    have hh := (s i).inr ≫= (h i =≫ πecho t i)
    dsimp only [a,b]
    rw [comp_sub, sub_comp, comp_id, id_comp]
    apply congrArg (· - _)
    simpa [whole,map_πecho s t (fun i => (ρ i).r)] using hh
  have wp (n : ℕ) : (ρ i).r ≫ (b^n : End _) = (a^n : End _) ≫ (ρ i).r := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, End.mul_def, End.mul_def, ← assoc, w, assoc, ih, assoc]
  obtain ⟨n,m⟩ := m
  change a^n = 0 at m
  refine ⟨n,?_⟩
  change b^n = 0
  rw [← cancel_epi (ρ i).r, wp, m]
  change (0 : X i ⟶ X i) ≫ _ = (ρ i).r ≫ (0 : Y i ⟶ Y i)
  rw [zero_comp, comp_zero]

end

section

private lemma mild_after {C : Type*} [Category* C] [Preadditive C]
    {D : Type*} [Category* D] [Preadditive D]
    {X : ℤ → C} (s : Sums X) (G : C ⥤ D) [G.Additive]
    (d : ∀ i, (s i).pt ⟶ (s (i+1)).pt)
    {Y : ℤ → D} (t : Sums Y)
    (ρ : ∀ i, Retract (Y i) (G.obj (X i))) (e : ∀ i, (t i).pt ⟶ (t (i+1)).pt)
    (comm :
      let π := whole (X := fun i => G.obj (X i)) (fun i => (s i).image G) t ρ
      ∀ i, (π i).r ≫ e i = G.map (d i) ≫ (π (i+1)).r)
    (i) (h : IsNilpotent ((Blocks.ofD s d).p i - 𝟙 _ : End _)) :
    IsNilpotent ((Blocks.ofD t e).p i - 𝟙 _ : End _) := by
  apply mild_descend (X := fun i => G.obj (X i)) (fun i => (s i).image G) t
    ρ (fun i => G.map (d i)) e comm i
  rw [← Blocks.map_ofD]
  change IsNilpotent (G.map ((Blocks.ofD s d).p i) - 𝟙 _ : End _)
  rw [← G.map_id, ← G.map_sub]
  obtain ⟨n,h⟩ := h
  refine ⟨n,?_⟩
  change (G.mapEnd _ ((Blocks.ofD s d).p i - 𝟙 _))^n = 0
  rw [← map_pow, h]
  exact G.map_zero _ _

end

variable {P : Probe.{0}} [P.Saturated] {W : Lat P} (p : Nat.Primes)
    {R : ℤ → Raw W.AQ} (s : Sums R)

/-- Wing slots in RAb. -/
public abbrev slots : Sums (fun i => (space W p).obj (R i)) :=
  fun i => (s i).image (space W p)

/-- Unit lattice lot for the Wing. -/
public abbrev shelf : Lot (slots p s) :=
  fun i => Subobject.mk (unit W p (s i).pt)

variable {J : Raw W.AQ} {b : J ⟶ J}
    (G : Glide (fun i => (s i).pt) (𝟙 J) b)

public abbrev still : Chain (slots p s) := fun i => (space W p).map (G.d₀ i)

private abbrev wing := fun i => (stock W p).obj (s i).pt
private abbrev arm := paint (stock W p) G ((stock W p).map_id J).symm
private abbrev baseD (i) : wing p s i ⟶ wing p s (i+1) := (stock W p).map (basic s i)
private abbrev baseH (i) : wing p s (i+1) ⟶ wing p s i := (stock W p).map (reverse s i)

private lemma view_d (i) : Tray.view.map (baseD p s i) = basic (slots p s) i := by
  change (space W p).map ((s _).snd ≫ _) = _
  rw [Functor.map_comp,image_echo]
  rfl

private lemma view_h (i) : Tray.view.map (baseH p s i) = reverse (slots p s) i := by
  change (space W p).map (πecho s i ≫ _) = _
  rw [Functor.map_comp,image_πecho]
  rfl

variable {p s}
variable {S : ℤ → P.RAb} {t : Sums S}
variable {B : Lot t} {d : Chain (slots p s)} {e : Chain t}
    (u : Project p (slots p s) t (shelf p s) B d e)
    {L : Lot t} (h : Close p degree L B)

local notation "rr" => whole (slots p s) t u.ρ

include h in
private def band (i) : Retract (loaded p L i) (wing p s i) where
  i := ⟨(rr i).i,carry_of_bound (X := loaded p L) (Y := wing p s)
    (f := fun j => (rr j).i) (by
      simp only [loaded,Subobject.mk_arrow]
      exact u.up.mono h.1 (.refl ..)) i⟩
  r := ⟨(rr i).r,carry_of_bound (X := wing p s) (Y := loaded p L)
    (f := fun j => (rr j).r) (by
      simp only [loaded,Subobject.mk_arrow]
      exact u.down.mono (.refl ..) h.2) i⟩
  retract := Subtype.ext (rr i).retract

private lemma band_r (i) : Tray.view.map (band u h i).r = (rr i).r := rfl

private lemma band_i (i) : Tray.view.map (band u h i).i = (rr i).i := rfl

variable (total : ∀ i, (space W p).map (G.d₀ i + G.d₁ i) = d i)
    (ker : Echo (slots p s) t u.ρ (still p s G))

include total in
private lemma amount (i) : Tray.view.map ((arm p s G).d₁ i) = d i - still p s G i := by
  rw [← total, Functor.map_add, still, add_sub_cancel_left]
  rfl

attribute [local instance_reducible] Nat.Primes

private def reef (total : ∀ i, (space W p).map (G.d₀ i + G.d₁ i) = d i)
    (ker : Echo (slots p s) t u.ρ (still p s G)) :
    Reef (arm p s G).toInk (band u h) where
  d := baseD p s
  h := baseH p s
  contract i := by
    unfold baseD baseH
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
      contract, (stock W p).map_id]
  down i := by
    apply Tray.view.map_injective
    simp only [Functor.map_comp, Functor.map_sub, Tray.view.map_id, Functor.map_zero,
      band_r, band_i, view_d]
    rw [whole_basic]
    exact edge ..
  back i := by
    apply Tray.view.map_injective
    simp only [Functor.map_comp, Functor.map_sub, Tray.view.map_id, Functor.map_zero,
      band_r, band_i, view_h]
    rw [whole_reverse]
    exact edge ..
  plain i := by
    apply Tray.view.map_injective
    simp only [Functor.map_comp, Functor.map_sub, Tray.view.map_id, Functor.map_zero,
      band_r, band_i, view_d]
    exact ker i
  tilt i := by
    apply Tray.view.map_injective
    simp only [Functor.map_comp, Functor.map_sub, Tray.view.map_id, Functor.map_zero,
      band_r, band_i]
    rw [amount G total,
      ← sub_sub_sub_cancel_right (d i) (still p s G i) (basic (slots p s) i),
      comp_sub]
    exact sub_eq_zero.mpr ((u.echo i).trans (ker i).symm)

local notation "paper" => Reef.ink (reef G u h total ker)
local notation "cold" => compress (t := t) u.ρ (still p s G)

private lemma low (i) : Tray.view.map ((paper).d₀ i) = cold i := rfl

private lemma high (i) : Tray.view.map ((paper).d₁ i) = e i - cold i := by
  change (rr i).i ≫ Tray.view.map ((arm p s G).d₁ i) ≫ (rr (i+1)).r = _
  rw [amount G total]
  change (rr i).i ≫ (d i - still p s G i) ≫ (rr (i+1)).r = _
  rw [sub_comp, comp_sub, u.comm, Retract.retract_assoc]
  rfl

include h total ker in
private lemma low_comm (i) : (rr i).r ≫ cold i = still p s G i ≫ (rr (i+1)).r :=
  congrArg Tray.view.map ((reef G u h total ker).ink₀ i)

include u in
private lemma bound_high : BoundD p t B e := by
  refine Bounded.congr (u.bound_compress u.bound) (fun i => ?_)
  rw [compress, u.comm, Retract.retract_assoc]

open Subobject

variable (odd : p.val ≠ 2) (flow : Glide.Flows.{1,1} G)
    (mild : ∃ m : ℕ, ∀ i, ((Blocks.ofD s G.d₀).p i - 𝟙 _ : End (R i)) ^ m = 0)
    (iso : IsIso (𝟙 _ + (stock W p).map b))

include total ker odd flow mild iso

set_option maxHeartbeats 50000

include h in
private lemma stage (sc : ∃ c : ℤ → ℤ, Bound.Poly degree (fun i => c i) ∧
      ∀ i, L i = Adic.scale p (c i) (B i))
    (h₀ : ∀ i, MapsTo (cold i) (L i) (L (i+1)))
    (h₁ : ∀ i, MapsTo (e i) (L i) (L (i+1))) :
    Nonempty (Vary p t e B (logDet (𝟙 _ + (space W p).map b))) := by
  obtain ⟨K,m⟩ := meet L paper
    (fun i => by rw [low]; exact h₀ i)
    (fun i => by rw [high]; exact (h₁ i).sub (h₀ i))
  let R := (reef G u h total ker).glide
  have f : Glide.Flows.{1,1} R := Reef.flows _ (flows_paint _ G _ flow)
  have sq (i) : cold i ≫ cold (i+1) = 0 := congrArg Tray.view.map ((paper).sq₀ i)
  have lo (i) : K.d₀ i ≫ (L (i+1)).arrow = (L i).arrow ≫ cold i :=
    Tray.Lifts.zero_iff.mp (m.d₀ i)
  have hi (i) : K.d₁ i ≫ (L (i+1)).arrow = (L i).arrow ≫ (e i - cold i) := by
    have he := Tray.Lifts.zero_iff.mp (m.d₁ i)
    rw [high] at he
    exact he
  exact ⟨{
    L := L
    scale := sc
    D := K
    d₀ := cold
    sq := sq
    mild := fun i => mild_after s (space W p) G.d₀ t u.ρ cold
      (low_comm G u h total ker) i (mild.imp (fun _ h => h i))
    low i := by rw [Ink.sat0_d, lo]
    high i := by rw [Ink.sat1_d, add_comp, lo, hi, comp_sub, add_sub_cancel]
    killed := Tray.sat1_killed p R K m f iso
    cost := charge p odd R f K m (fun i => light_retract p (band u h i)) iso
  }⟩

/-- Variation via the polynomial model. -/
public theorem varies (cost : BoundD p _ (shelf p s) (still p s G)) :
    Nonempty (Vary p t e B (logDet (𝟙 _ + (space W p).map b))) := by
  obtain ⟨L,⟨c,poly,eq⟩,h₀,h₁⟩ := stable (u.bound_compress cost) (bound_high u)
  have h : Close p degree L B := by
    rw [funext eq]
    exact (Close.scaled p B poly).symm
  exact stage G u h total ker odd flow mild iso ⟨c,poly,eq⟩ h₀ h₁

end BSD.P4.Windmill

end OAI.NumberTheory.BirchSwinnertonDyer
