module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageInverse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FormsSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LinearSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Types

/-!
# Kähler metrics

Definition and metric API. In particular chart bounds on forms.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Function
open scoped Topology ComplexConjugate

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Positivity test on the real part. -/
@[expose] def Scene.Strict (C : Scene X) (a : C.Form) (x : X) : Prop :=
  ∀ v, v ≠ 0 → 0 < (Blade.eval [v,(C.J x).i v] (a x)).re

/-- A Kähler metric, given by its closed positive (1,1)-form. -/
structure Kahler (C : Scene X) where
  ω : C.Form
  good : ∀ x, C.Good ω x
  closed : C.d ω = 0
  real : C.bar ω = ω
  type : ∀ x, (C.J x).Both 1 1 (ω x)
  pos : ∀ x, C.Strict ω x

variable {C : Scene X} {D : Scene Y} {x : X}

namespace Scene.Strict

lemma congr {a b : C.Form} (ha : C.Strict a x) (e : a x = b x) : C.Strict b x := by
  unfold Strict
  rw [← e]
  exact ha

lemma add {a b : C.Form} (ha : C.Strict a x) (hb : C.Strict b x) :
    C.Strict (a+b) x := by
  intro v hv
  rw [Pi.add_apply, map_add, Complex.add_re]
  exact add_pos (ha v hv) (hb v hv)

lemma smul {a : C.Form} (ha : C.Strict a x) {r : ℝ} (hr : 0 < r) :
    C.Strict ((r:ℂ) • a) x := by
  intro v hv
  simpa using (mul_pos hr (ha v hv))

lemma pull {f : X → Y} (hf : C.HolAt D f x) (hinj : Injective (C.D D f x))
    {a : D.Form} (ha : D.Strict a (f x)) : C.Strict (C.pull D f a) x := by
  intro v hv
  rw [Stage.pull_apply, Blade.eval_pull, List.map_cons, List.map_cons, List.map_nil,
    hf.respects v]
  exact ha _ (fun e ↦ hv (hinj (e.trans (map_zero _).symm)))

end Scene.Strict

namespace Kahler
variable (g : Kahler C)

@[ext] lemma ext {g g' : Kahler C} (he : g.ω = g'.ω) : g = g' := by
  cases g; cases g'; cases he; rfl

@[expose] def herm (x) : Herm (C.J x) where
  ω := g.ω x
  deg := ((C.J x).invariant_iff_both.mpr (g.type x)).1
  invariant := ((C.J x).invariant_iff_both.mpr (g.type x)).2
  real := congrFun g.real x
  pos := g.pos x

lemma deg : C.Deg 2 g.ω := funext fun x ↦ (g.herm x).deg

lemma odd_omega : C.odd g.ω = g.ω := funext fun x ↦ (g.herm x).odd_omega

@[expose] def vol : C.Form := fun x ↦ (g.herm x).vol

@[expose] def pair (a b : C.Form) : C.Form := fun x ↦ (g.herm x).pair (a x) (b x)

@[expose] def h (a b : C.Form) (x : X) := (g.herm x).h (a x) (b x)

@[expose] def length (a : C.Form) (x : X) := (g.herm x).length (a x)

@[expose] def density (a : C.Form) := g.pair a a

lemma vol_def (x) :
    g.vol x = ((C.cdim x).factorial : ℂ)⁻¹ • g.ω x ^ C.cdim x :=
  (g.herm x).vol_eq

lemma deg_vol (x) : Blade.Deg (C.dim x) (g.vol x) := (g.herm x).deg_vol

lemma vol_ne_zero (x) : g.vol x ≠ 0 := (g.herm x).vol_ne_zero

lemma pair_vol (a b x) : g.pair a b x = g.h a b x • g.vol x :=
  (g.herm x).pair_vol _ _

lemma h_self (a x) : g.h a a x = ((g.length a x ^ 2 : ℝ) : ℂ) :=
  (g.herm x).h_self _

lemma density_vol (a x) : g.density a x = ((g.length a x ^ 2 : ℝ) : ℂ) • g.vol x := by
  rw [density,pair_vol,h_self]

lemma length_nonneg (a x) : 0 ≤ g.length a x := (g.herm x).length_nonneg _

lemma length_zero_iff (a x) : g.length a x = 0 ↔ a x = 0 :=
  (g.herm x).length_eq_zero_iff

lemma length_smul (z : ℂ) (a x) : g.length (z • a) x = ‖z‖ * g.length a x :=
  (g.herm x).length_smul _ _

lemma length_bar (a x) : g.length (C.bar a) x = g.length a x := by
  change Real.sqrt ((g.herm x).h (Blade.bar _) (Blade.bar _)).re = _
  rw [(g.herm x).h_bar, Complex.conj_re]; rfl

lemma bar_pair (a b) : C.bar (g.pair a b) = g.pair b a :=
  funext fun x ↦ (g.herm x).bar_pair _ _

lemma supp_pair_left (a b) : C.supp (g.pair a b) ⊆ C.supp a :=
  C.supp_mono fun x h0 ↦ by
    change (g.herm x).pair (a x) _ = 0
    rw [h0,Herm.pair_zero_left]

lemma supp_pair_right (a b) : C.supp (g.pair a b) ⊆ C.supp b :=
  C.supp_mono fun x h0 ↦ by
    change (g.herm x).pair _ (b x) = 0
    rw [h0,Herm.pair_zero_right]

lemma supp_density (a) : C.supp (g.density a) = C.supp a := by
  refine (g.supp_pair_left ..).antisymm (C.supp_mono fun x e ↦ ?_)
  change g.density a x = 0 at e
  rw [density_vol,smul_eq_zero, or_iff_left (g.vol_ne_zero x), Complex.ofReal_eq_zero,
    sq_eq_zero_iff, length_zero_iff] at e
  exact e

/-- Isometric at a point; only a condition on D (including complex linearity). -/
@[expose] def Iso (g' : Kahler D) (f : X → Y) (x : X) : Prop :=
  (g.herm x).Isometry (g'.herm (f x)) (C.D D f x)

lemma iso {g' : Kahler D} {f : X → Y} (hf : C.HolAt D f x)
    (hd : Bijective (C.D D f x)) (he : C.pull D f g'.ω x = g.ω x) :
    g.Iso g' f x := ⟨hf.respects,hd,he⟩

namespace Iso
variable {g} {g' : Kahler D} {f : X → Y} (h : g.Iso g' f x)
include h

lemma isometry : (g.herm x).Isometry (g'.herm (f x)) (C.D D f x) := h

lemma pull_vol : C.pull D f g'.vol x = g.vol x := h.isometry.pull_vol

lemma pull_pair (a b) :
    C.pull D f (g'.pair a b) x = g.pair (C.pull D f a) (C.pull D f b) x :=
  h.isometry.pull_pair _ _

lemma pull_density (a) :
    C.pull D f (g'.density a) x = g.density (C.pull D f a) x :=
  h.pull_pair ..

lemma length_pull (a) :
    g.length (C.pull D f a) x = g'.length a (f x) :=
  congrArg (fun s : ℂ ↦ Real.sqrt s.re) (h.isometry.h_pull _ _)

end Iso

@[expose] def pull {f : Y → X} (hf : D.Hol C f) (hd : ∀ y, Injective (D.D C f y)) :
    Kahler D where
  ω := D.pull C f g.ω
  good y := (g.good _).pull (hf y).smooth
  closed := funext fun y ↦ by
    rw [(g.good _).d_pull (hf y).smooth,g.closed,map_zero]
  real := by rw [← Stage.pull_bar,g.real]
  type y := (hf y).respects.both (g.type _)
  pos y := (g.pos _).pull (hf y) (hd y)

lemma pull_omega {f : Y → X} (hf : D.Hol C f) hd :
    (g.pull hf hd).ω = D.pull C f g.ω := rfl

@[expose] def scale {r : ℝ} (hr : 0 < r) : Kahler C where
  ω := (r:ℂ) • g.ω
  good x := (g.good x).smul _
  closed := by rw [map_smul,g.closed,smul_zero]
  real := by rw [Stage.bar_smul,g.real,Complex.conj_ofReal]
  type x := (g.type x).smul _
  pos x := (g.pos x).smul hr

lemma scale_omega {r : ℝ} (hr : 0 < r) : (g.scale hr).ω = (r:ℂ) • g.ω := rfl

@[expose] def add (g' : Kahler C) : Kahler C where
  ω := g.ω + g'.ω
  good x := (g.good x).add (g'.good x)
  closed := by rw [map_add,g.closed,g'.closed,add_zero]
  real := by rw [map_add,g.real,g'.real]
  type x := (g.type x).add (g'.type x)
  pos x := (g.pos x).add (g'.pos x)

lemma add_omega (g' : Kahler C) : (g.add g').ω = g.ω + g'.ω := rfl

theorem exists_invariant {σ : X → X} (h : C.Hol C σ) (hi : Involutive σ) :
    ∃ g' : Kahler C, C.pull C σ g'.ω = g'.ω ∧
      ∀ x, C.pull C σ g.ω x = g.ω x → g'.ω x = g.ω x := by
  have hd x : Bijective (C.D C σ x) := by
    have hl : C.toStage.LocalIso C σ σ x :=
      ⟨⟨.of_forall hi,.of_forall hi⟩,(h x).smooth,(h _).smooth⟩
    exact hl.bijective
  have hpp : C.pull C σ (C.pull C σ g.ω) = g.ω := by
    funext x
    rw [(h x).smooth.pull_pull (h _).smooth,
      show (fun x ↦ σ (σ x)) = fun x ↦ x from funext hi, Stage.pull_id]
  refine ⟨(g.add (g.pull h fun x ↦ (hd x).1)).scale (r := 2⁻¹) (by norm_num), ?_⟩
  rw [scale_omega, add_omega, pull_omega]
  constructor
  · rw [map_smul,map_add,hpp,add_comm g.ω]
  · intro x e
    rw [Pi.smul_apply, Pi.add_apply, e, Complex.ofReal_inv, Complex.ofReal_ofNat,
      ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

section Charts
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (f : E → X)

private def Étale (C : Scene X) (f : E → X) (z : E) :=
  (Salon E).HolAt C f z ∧ Bijective ((Room E).D C f z)

private lemma eventually_etale {z} (h : Étale C f z) : ∀ᶠ w in 𝓝 z, Étale C f w := by
  obtain ⟨q,hq⟩ := h.1.smooth.localIso h.2
  filter_upwards [h.1.eventually,hq.eventually] with w hw hd
  exact ⟨hw,hd.bijective⟩

private lemma chart (hex : ∃ z, Étale C f z) :
    ∃ m : E → Herm (Turn.std E), ∀ z, Étale C f z →
      (Room E).SmoothAt (Room (Blade E)) (fun w ↦ (m w).ω) z ∧
      (m z).Isometry (g.herm (f z)) ((Room E).D C f z) := by
  have H z (hz : Étale C f z) : ∃ m : Herm (Turn.std E),
      m.Isometry (g.herm (f z)) ((Room E).D C f z) :=
    (g.herm (f z)).exists_pull _ hz.1.respects hz.2
  have : Nonempty (Herm (Turn.std E)) := by
    obtain ⟨z,hz⟩ := hex; exact ⟨(H z hz).choose⟩
  choose! m hm using H
  refine ⟨m,fun z hz ↦ ⟨?_,hm z hz⟩⟩
  apply Stage.good_room_iff.mp
  refine ((g.good _).pull hz.1.smooth).congr ?_
  filter_upwards [eventually_etale f hz] with w hw
  exact (hm w hw).omega

/-- Uniform comparison with chart blade norms in holomorphic charts. -/
theorem length_bound {K : Set E} (hK : IsCompact K)
    (hf : ∀ z ∈ K, (Salon E).HolAt C f z)
    (hd : ∀ z ∈ K, Bijective ((Room E).D C f z)) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ K, ∀ a,
      g.length a (f z) ≤ B * ‖((Room E).pull C f a z : Blade E)‖ ∧
      ‖((Room E).pull C f a z : Blade E)‖ ≤ B * g.length a (f z) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
  · exact ⟨1, zero_lt_one, fun _ h ↦ h.elim⟩
  have hE w (hw : w ∈ K) : Étale C f w := ⟨hf w hw, hd w hw⟩
  obtain ⟨m,hm⟩ := g.chart f ⟨z,hE z hz⟩
  obtain ⟨B,hB,hmB⟩ := Herm.length_bound m (n := ∞) hK
    (fun w hw ↦ (hm w (hE w hw)).1.contDiffAt)
  refine ⟨B,hB,fun w hw a ↦ ?_⟩
  rw [show g.length a (f w) = (m w).length ((Room E).pull C f a w) from
    congrArg (fun s : ℂ ↦ Real.sqrt s.re) ((hm w (hE w hw)).2.h_pull _ _).symm]
  exact hmB w hw _

variable {a b : C.Form}

private lemma in_chart {q : X → E} {z : E}
    (h : (Salon E).LocalIso C f q z) (ha : C.Good a (f z)) (hb : C.Good b (f z)) :
    C.Good g.vol (f z) ∧
    C.Good (fun x ↦ (g.herm x).lam (a x)) (f z) ∧
    C.SmoothAt (Room ℂ) (g.h a b) (f z) := by
  have h0 : (Room E).LocalIso C f q z := h.toLocalIso
  have he : Étale C f z := ⟨h.hol,h0.bijective⟩
  obtain ⟨m,hm⟩ := g.chart f ⟨z,he⟩
  let p := (Room E).pull C f
  have hs := Stage.smoothAt_room_iff.mp (hm z he).1
  have hsa :=
    Stage.smoothAt_room_iff.mp (Stage.good_room_iff.mp (ha.pull h0.smooth))
  have hsb :=
    Stage.smoothAt_room_iff.mp (Stage.good_room_iff.mp (hb.pull h0.smooth))
  refine ⟨h0.good_iff.mpr ?_, h0.good_iff.mpr ?_, h0.smoothAt_iff.mpr ?_⟩
  · have ht : (Room E).Good (fun w ↦ (m w).vol) z :=
      Stage.good_room_iff.mpr (Stage.smoothAt_room_iff.mpr
        (hs.mono fun _ hw ↦ Herm.contDiffAt_vol m hw))
    exact ht.congr ((eventually_etale f he).mono fun w hw ↦
      (hm w hw).2.pull_vol.symm)
  · have ht : (Room E).Good (fun w ↦ (m w).lam (p a w)) z :=
      Stage.good_room_iff.mpr (Stage.smoothAt_room_iff.mpr
        ((hs.and hsa).mono fun _ hw ↦ Herm.contDiffAt_lam m hw.1 hw.2))
    exact ht.congr ((eventually_etale f he).mono fun w hw ↦
      ((hm w hw).2.pull_lam _).symm)
  · have ht : (Room E).SmoothAt (Room ℂ) (fun w ↦ (m w).h (p a w) (p b w)) z :=
      Stage.smoothAt_room_iff.mpr
        ((hs.and (hsa.and hsb)).mono fun _ hw ↦ Herm.contDiffAt_h m hw.1 hw.2.1 hw.2.2)
    exact ht.congr ((eventually_etale f he).mono fun w hw ↦
      (hm w hw).2.h_pull _ _)

end Charts

variable {a b : C.Form}

private lemma smooth_aux (ha : C.Good a x) (hb : C.Good b x) :
    C.Good g.vol x ∧
    C.Good (fun y ↦ (g.herm y).lam (a y)) x ∧
    C.SmoothAt (Room ℂ) (g.h a b) x := by
  obtain ⟨q,f,h,-⟩ := C.exists_chart x
  rw [← h.eq]
  exact g.in_chart f h.symm (by rw [h.eq];exact ha) (by rw [h.eq];exact hb)

lemma good_vol (x) : C.Good g.vol x := (g.smooth_aux (g.good x) (g.good x)).1

lemma good_lam (ha : C.Good a x) :
    C.Good (fun y ↦ (g.herm y).lam (a y)) x :=
  (g.smooth_aux ha ha).2.1

lemma smoothAt_h (ha : C.Good a x) (hb : C.Good b x) :
    C.SmoothAt (Room ℂ) (g.h a b) x :=
  (g.smooth_aux ha hb).2.2

lemma good_pair (ha : C.Good a x) (hb : C.Good b x) :
    C.Good (g.pair a b) x := by
  rw [show g.pair a b = g.h a b • g.vol from funext (fun _ ↦ g.pair_vol ..)]
  exact (g.good_vol x).smul_fn (g.smoothAt_h ha hb)

lemma good_density (ha : C.Good a x) : C.Good (g.density a) x :=
  g.good_pair ha ha

lemma continuousAt_length (ha : C.Good a x) : ContinuousAt (g.length a) x :=
  (Complex.continuous_re.continuousAt.comp (g.smoothAt_h ha ha).continuousAt).sqrt

end Kahler
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
