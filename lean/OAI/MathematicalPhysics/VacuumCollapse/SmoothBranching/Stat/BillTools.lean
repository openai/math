module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic

/-!
# Packet costs: torus calculus

Among other things:
* field costs `Stamp`, `Slip`, `Tariff.Bill` have spatial or temporal
  derivative `.pd` at cost frequency;
* a stamped coefficient applied by pointwise multiplication costs its
  stamp amplitude, with naive Fourier support arithmetic (`.clm`, `.rclm`,
  `.bilinear`, `.rbilinear`);
* the two deterministic costs compare via Bernstein
  (`Stamp.slip`, `Slip.stamp`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open Ultra Micro
open scoped FastInstances FastInstances.Normed

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {n : ℕ} {p q r A B : Hy ℝ} {b b' : Budget} {α β γ : Prop}

variable [Freq]

/-! ## Hyperfinite sums -/

section

variable {J : Hy Type} [Testable J] {s : Family (Finset J)} {w : Family (J → ℝ)}

theorem Bundle.hsum {f : Family (J → V n → E)}
    (hs : ↑s.card ≲[poly] 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → Bundle α p (f j)) : Bundle α p (∑ j ∈ s, f j) :=
  ⟨.hsum hs (fun j hj => (h j hj).low),
    fun ha hp => .hsum hs (fun j hj => (h j hj).packet ha hp)⟩

omit [Freq] in
theorem Slice.hsum_weighted {f : Family (J → V (n+1) → E)}
    (hw : (∑ j ∈ s, |w j|) ≲[b] A)
    (h : ∀ j : Family J, Ev (j ∈ s) → Slice b (f j) (w j)) :
    Slice b (∑ j ∈ s, f j) A := by
  intro L t
  have hu := RBall.hsum (w := w)
    (f := fun j => analyze (fun x => L (f j (tx t x))))
    (fun j hj => h j hj L t)
  refine (hu.trans hw).congr (.of_forall ?_)
  intro
  rw [← map_sum]
  refine congrArg _ (funext fun x => ?_)
  simp only [Finset.sum_apply, map_sum]

theorem CBundle.hsum {f : Family (J → V 4 → E)}
    (hs : ↑s.card ≲[poly] 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → CBundle α p (f j)) : CBundle α p (∑ j ∈ s, f j) := by
  apply of_spot
  · simp only [Finset.sum_apply]
    have hz : Ev (∀ j ∈ s, f j 0 = 0) :=
      Testable.ev_all fun j => ev_imp.mpr fun hj => (h j hj).at_zero
    exact hz.mono Finset.sum_eq_zero
  intro k
  simp only [map_sum]
  exact .hsum hs fun j hj => (h j hj).spot k

omit [Freq] in
theorem CSlice.hsum_weighted {f : Family (J → V 4 → E)}
    (hw : (∑ j ∈ s, |w j|) ≲[b] A)
    (h : ∀ j : Family J, Ev (j ∈ s) → CSlice b (f j) (w j)) :
    CSlice b (∑ j ∈ s, f j) A := by
  intro k
  simp only [map_sum]
  exact .hsum_weighted hw fun j hj => (h j hj).spot k

omit [Freq] in
theorem CSlice.hsum {f : Family (J → V 4 → E)}
    (hs : ↑s.card ≲[b] 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → CSlice b (f j) A) :
    CSlice b (∑ j ∈ s, f j) A := by
  intro k
  simp only [map_sum]
  exact .hsum hs fun j hj => (h j hj).spot k

namespace Stamp

variable {f : Family (J → V n → E)}

theorem hsum_weighted (hp : Scale p) (hA : Tame A) (hs : ↑s.card ≲[poly] 1)
    (hw : (∑ j ∈ s, |w j|) ≲ₛ A)
    (h : ∀ j : Family J, Ev (j ∈ s) → Stamp α p (f j) (w j)) :
    Stamp α p (∑ j ∈ s, f j) A where
  scale := hp
  tame := hA
  bundle := .hsum hs fun j hj => (h j hj).bundle
  sup x := by
    simp only [Finset.sum_apply]
    exact .trans (GRel.norm_hsum (fun j hj => (h j hj).sup x)) hw

theorem hsum (hp : Scale p) (hA : Tame A) (hs : ↑s.card ≲ₛ 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → Stamp α p (f j) A) :
    Stamp α p (∑ j ∈ s, f j) A := by
  refine .hsum_weighted (w := fun _ => A) hp hA (hs.mono subpow_le_poly) ?_ h
  simp only [Finset.sum_const, nsmul_eq_mul]
  fgrow [hs]

end Stamp

namespace CStamp

variable {f : Family (J → V 4 → E)}

theorem hsum_weighted (hp : Scale p) (hA : Tame A) (hs : ↑s.card ≲[poly] 1)
    (hw : (∑ j ∈ s, |w j|) ≲ₛ A)
    (h : ∀ j : Family J, Ev (j ∈ s) → CStamp α p (f j) (w j)) :
    CStamp α p (∑ j ∈ s, f j) A where
  scale := hp
  tame := hA
  bundle := .hsum hs fun j hj => (h j hj).bundle
  sup x := by
    simp only [Finset.sum_apply]
    exact .trans (GRel.norm_hsum (fun j hj => (h j hj).sup x)) hw

theorem hsum (hp : Scale p) (hA : Tame A) (hs : ↑s.card ≲ₛ 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → CStamp α p (f j) A) :
    CStamp α p (∑ j ∈ s, f j) A := by
  refine .hsum_weighted (w := fun _ => A) hp hA (hs.mono subpow_le_poly) ?_ h
  simp only [Finset.sum_const, nsmul_eq_mul]
  fgrow [hs]

end CStamp

namespace Slip

variable {f : Family (J → V (n+1) → E)}

theorem hsum_weighted (hp : Scale p) (hA : Tame A) (hs : ↑s.card ≲[poly] 1)
    (hw : (∑ j ∈ s, |w j|) ≲ₛ A)
    (h : ∀ j : Family J, Ev (j ∈ s) → Slip α p (f j) (w j)) :
    Slip α p (∑ j ∈ s, f j) A where
  scale := hp
  tame := hA
  bundle := .hsum hs fun j hj => (h j hj).bundle
  slice := .hsum_weighted hw fun j hj => (h j hj).slice

theorem hsum (hp : Scale p) (hA : Tame A) (hs : ↑s.card ≲ₛ 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → Slip α p (f j) A) :
    Slip α p (∑ j ∈ s, f j) A := by
  refine .hsum_weighted (w := fun _ => A) hp hA (hs.mono subpow_le_poly) ?_ h
  simp only [Finset.sum_const, nsmul_eq_mul]
  fgrow [hs]

end Slip

namespace CSlip

variable {f : Family (J → V 4 → E)}

theorem hsum_weighted (hp : Scale p) (hA : Tame A) (hs : ↑s.card ≲[poly] 1)
    (hw : (∑ j ∈ s, |w j|) ≲ₛ A)
    (h : ∀ j : Family J, Ev (j ∈ s) → CSlip α p (f j) (w j)) :
    CSlip α p (∑ j ∈ s, f j) A where
  scale := hp
  tame := hA
  bundle := .hsum hs fun j hj => (h j hj).bundle
  slice := .hsum_weighted hw fun j hj => (h j hj).slice

theorem hsum (hp : Scale p) (hA : Tame A) (hs : ↑s.card ≲ₛ 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → CSlip α p (f j) A) :
    CSlip α p (∑ j ∈ s, f j) A := by
  refine .hsum_weighted (w := fun _ => A) hp hA (hs.mono subpow_le_poly) ?_ h
  simp only [Finset.sum_const, nsmul_eq_mul]
  fgrow [hs]

end CSlip

namespace Tariff.Bill

variable {I : Hy Type} {ι : Type} [Fintype ι] {t : Tariff subpow I}
variable {f : Family (J → I → V (n+1) → ι → ℂ)}

theorem hsum_weighted (hp : Scale p) (hA : Tame A) (hs : ↑s.card ≲[poly] 1)
    (hw : (∑ j ∈ s, |w j|) ≲ₛ A)
    (h : ∀ j : Family J, Ev (j ∈ s) → t.Bill α p (f j) (w j)) :
    t.Bill α p (∑ j ∈ s, f j) A where
  scale := hp
  tame := hA
  bundle i := by
    simp only [Finset.sum_apply]
    exact .hsum hs fun j hj => (h j hj).bundle i
  cost := .hsum hA.nz hw fun j hj => (h j hj).cost

theorem hsum (hp : Scale p) (hA : Tame A) (hs : ↑s.card ≲ₛ 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → t.Bill α p (f j) A) :
    t.Bill α p (∑ j ∈ s, f j) A := by
  refine .hsum_weighted (w := fun _ => A) hp hA (hs.mono subpow_le_poly) ?_ h
  simp only [Finset.sum_const, nsmul_eq_mul]
  fgrow [hs]

end Tariff.Bill

namespace Tariff.CBill

variable {I : Hy Type} {ι : Type} [Fintype ι] {t : Tariff subpow I}
variable {f : Family (J → I → V 4 → ι → ℂ)}

theorem hsum_weighted (hp : Scale p) (hA : Tame A) (hs : ↑s.card ≲[poly] 1)
    (hw : (∑ j ∈ s, |w j|) ≲ₛ A)
    (h : ∀ j : Family J, Ev (j ∈ s) → t.CBill α p (f j) (w j)) :
    t.CBill α p (∑ j ∈ s, f j) A where
  scale := hp
  tame := hA
  bundle i := by
    simp only [Finset.sum_apply]
    exact .hsum hs fun j hj => (h j hj).bundle i
  cost := .hsum hA.nz hw fun j hj => (h j hj).cost

theorem hsum (hp : Scale p) (hA : Tame A) (hs : ↑s.card ≲ₛ 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → t.CBill α p (f j) A) :
    t.CBill α p (∑ j ∈ s, f j) A := by
  refine .hsum_weighted (w := fun _ => A) hp hA (hs.mono subpow_le_poly) ?_ h
  simp only [Finset.sum_const, nsmul_eq_mul]
  fgrow [hs]

end Tariff.CBill

end

variable {I : Hy Type} {ι κ : Type}

/-! ## Tariff pullbacks -/

namespace Tariff

variable {J K : Hy Type} [Testable K] {s : Family (Finset K)}

section

variable {t : Tariff b I} {f : Family (J → V 4 → ι → ℂ)}

theorem ccost_pull {φ : Family (I → J)} :
    (t.pull φ).CCost f A ↔ t.CCost (fun i => f (φ i)) A :=
  .rfl

theorem ccost_pullSum {φ : Family (I → K → J)} {hs : ↑s.card ≲[poly] 1} :
    (t.pullSum s φ hs).CCost f A ↔
      t.CCost (fun i => ∑ k ∈ s, f (φ i k)) A := by
  simp only [CCost, sliceCost_pullSum, map_sum]

end

variable [Fintype ι] {t : Tariff subpow I}

namespace Bill

variable {f : Family (J → V (n+1) → ι → ℂ)}

theorem unpull {φ : Family (I → J)}
    (h : (t.pull φ).Bill α p f A) :
    t.Bill α p (fun i => f (φ i)) A :=
  ⟨h.scale, h.tame, fun i => h.bundle (φ i), h.cost⟩

theorem pull {φ : Family (I → J)}
    (h : t.Bill α p (fun i => f (φ i)) A)
    (k : ∀ j : Family J, Bundle α p (f j)) :
    (t.pull φ).Bill α p f A :=
  ⟨h.scale, h.tame, k, h.cost⟩

variable {φ : Family (I → K → J)} {hs : ↑s.card ≲[poly] 1}

theorem unpullSum (h : (t.pullSum s φ hs).Bill α p f A) :
    t.Bill α p (fun i => ∑ k ∈ s, f (φ i k)) A :=
  ⟨h.scale, h.tame, fun i => .hsum hs (fun k _ => h.bundle (φ i k)),
    sliceCost_pullSum.mp h.cost⟩

theorem pullSum (h : t.Bill α p (fun i => ∑ k ∈ s, f (φ i k)) A)
    (k : ∀ j : Family J, Bundle α p (f j)) :
    (t.pullSum s φ hs).Bill α p f A :=
  ⟨h.scale, h.tame, k, sliceCost_pullSum.mpr h.cost⟩

end Bill

namespace CBill

variable {f : Family (J → V 4 → ι → ℂ)}

theorem unpull {φ : Family (I → J)}
    (h : (t.pull φ).CBill α p f A) :
    t.CBill α p (fun i => f (φ i)) A :=
  ⟨h.scale, h.tame, fun i => h.bundle (φ i), h.cost⟩

theorem pull {φ : Family (I → J)}
    (h : t.CBill α p (fun i => f (φ i)) A)
    (k : ∀ j : Family J, CBundle α p (f j)) :
    (t.pull φ).CBill α p f A :=
  ⟨h.scale, h.tame, k, h.cost⟩

variable {φ : Family (I → K → J)} {hs : ↑s.card ≲[poly] 1}

theorem unpullSum (h : (t.pullSum s φ hs).CBill α p f A) :
    t.CBill α p (fun i => ∑ k ∈ s, f (φ i k)) A :=
  ⟨h.scale, h.tame, fun i => .hsum hs (fun k _ => h.bundle (φ i k)),
    ccost_pullSum.mp h.cost⟩

theorem pullSum (h : t.CBill α p (fun i => ∑ k ∈ s, f (φ i k)) A)
    (k : ∀ j : Family J, CBundle α p (f j)) :
    (t.pullSum s φ hs).CBill α p f A :=
  ⟨h.scale, h.tame, k, ccost_pullSum.mpr h.cost⟩

end CBill

end Tariff

variable [PacketAPI]

/-! ## Pay deterministic costs at a basic tariff -/

namespace Tariff

variable [Fintype ι]

theorem slices_basic {f : Family (I → V (n+1) → ι → ℂ)} :
    (basic b I).SliceCost f A ↔ Ev (A ≠ 0) ∧ ∀ i : Family I, Slice b (f i) A :=
  sliceCost_basic.trans (and_congr_right' ⟨fun h i L s => vanalyze_oball_iff.mp (h s i) L,
    fun h s i => vanalyze_oball_iff.mpr fun L => h i L s⟩)

theorem cslices_basic {f : Family (I → V 4 → ι → ℂ)} :
    (basic b I).CCost f A ↔ Ev (A ≠ 0) ∧ ∀ i : Family I, CSlice b (f i) A :=
  ⟨fun h => ⟨h.nz, fun i k => (slices_basic.mp (h k)).2 i⟩,
    fun h k => slices_basic.mpr ⟨h.1, fun i => h.2 i k⟩⟩

namespace Bill

variable {f : Family (I → V (n+1) → ι → ℂ)}

theorem slip (h : (basic subpow I).Bill α p f A) (i : Family I) :
    Slip α p (f i) A :=
  ⟨h.scale, h.tame, h.bundle i, (slices_basic.mp h.cost).2 i⟩

theorem of_slip (hp : Scale p) (hA : Tame A) (h : ∀ i : Family I, Slip α p (f i) A) :
    (basic subpow I).Bill α p f A :=
  ⟨hp, hA, fun i => (h i).bundle, slices_basic.mpr ⟨hA.nz, fun i => (h i).slice⟩⟩

end Bill

namespace CBill

variable {f : Family (I → V 4 → ι → ℂ)}

theorem slip (h : (basic subpow I).CBill α p f A) (i : Family I) :
    CSlip α p (f i) A :=
  ⟨h.scale, h.tame, h.bundle i, (cslices_basic.mp h.cost).2 i⟩

theorem of_slip (hp : Scale p) (hA : Tame A) (h : ∀ i : Family I, CSlip α p (f i) A) :
    (basic subpow I).CBill α p f A :=
  ⟨hp, hA, fun i => (h i).bundle, cslices_basic.mpr ⟨hA.nz, fun i => (h i).slice⟩⟩

end CBill

end Tariff

section

open Tariff

variable [Fintype ι]

theorem Slice.pay {f : Hy (V (n+1) → ι → ℂ)}
    (h : Slice b f A) (hA : Ev (A ≠ 0)) :
    (basic b Unit).SliceCost (fun _ => f) A :=
  slices_basic.mpr ⟨hA, fun _ => h⟩

theorem Slip.pay {f : Hy (V (n+1) → ι → ℂ)} (h : Slip α p f A) :
    (basic subpow Unit).Bill α p (fun _ => f) A :=
  .of_slip h.scale h.tame fun _ => h

theorem CSlice.pay {f : Hy (V 4 → ι → ℂ)}
    (h : CSlice b f A) (hA : Ev (A ≠ 0)) :
    (basic b Unit).CCost (fun _ => f) A :=
  cslices_basic.mpr ⟨hA, fun _ => h⟩

theorem CSlip.pay {f : Hy (V 4 → ι → ℂ)} (h : CSlip α p f A) :
    (basic subpow Unit).CBill α p (fun _ => f) A :=
  .of_slip h.scale h.tame fun _ => h

end

omit [Freq] [PacketAPI] in
theorem Pay.frame (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ (ι : Type) (_ : Fintype ι) (L : E →L[ℝ] ι → ℂ) (R : (ι → ℂ) →L[ℝ] E),
      ∀ x, R (L x) = x := by
  let ι := Fin (Module.finrank ℝ E)
  let e : E ≃L[ℝ] (ι → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let inj : (ι → ℝ) →L[ℝ] ι → ℂ := .pi fun j => Complex.ofRealCLM.comp (.proj j)
  let proj : (ι → ℂ) →L[ℝ] ι → ℝ := .pi fun j => Complex.reCLM.comp (.proj j)
  exact ⟨ι, inferInstance, inj.comp e.toContinuousLinearMap,
    e.symm.toContinuousLinearMap.comp proj, e.symm_apply_apply⟩

theorem Slip.of_bill [FiniteDimensional ℝ E] {f : Hy (V (n+1) → E)}
    (h : ∀ (ι : Type) [Fintype ι] (L : E →L[ℝ] ι → ℂ),
      (Tariff.basic subpow Unit).Bill α p (fun _ x => L (f x)) A) :
    Slip α p f A := by
  obtain ⟨ι, _, L, R, e⟩ := Pay.frame E
  exact (((h ι L).slip ()).map R).congr (.of_forall (funext fun _ => e _))

theorem CSlip.of_bill [FiniteDimensional ℝ E] {f : Hy (V 4 → E)}
    (h : ∀ (ι : Type) [Fintype ι] (L : E →L[ℝ] ι → ℂ),
      (Tariff.basic subpow Unit).CBill α p (fun _ x => L (f x)) A) :
    CSlip α p f A := by
  obtain ⟨ι, _, L, R, e⟩ := Pay.frame E
  exact (((h ι L).slip ()).map R).congr (.of_forall (funext fun _ => e _))

/-! ## Bundles and stamps -/

namespace Bundle

variable {f g : Hy (V n → E)}

theorem shift (h : Bundle α p f) (a : Hy (V n)) : Bundle α p (fun x => f (a + x)) :=
  ⟨h.low.shift a, fun ha hp => (h.packet ha hp).shift a⟩

protected theorem pd (h : Bundle α p f) (i : Fin n) : Bundle α p (pd i f) :=
  ⟨h.low.pd i, fun ha hp => (h.packet ha hp).pd i⟩

protected theorem pds (h : Bundle α p f) (l : List (Fin n)) : Bundle α p (pds l f) :=
  ⟨h.low.pds l, fun ha hp => (h.packet ha hp).pds l⟩

variable [FiniteDimensional ℝ E]

theorem fuzz (h : Bundle α p f) (k : TReg g) (e : f ≋ g) :
    Bundle α p g :=
  ⟨h.low.fuzz k e, fun ha hp => (h.packet ha hp).fuzz k e⟩

theorem bilinear [FiniteDimensional ℝ F] (L : E →L[ℝ] F →L[ℝ] G)
    {g : Hy (V n → F)}
    (h : Bundle α p f) (k : Bundle β q g) (w : BandMix α p β q γ r) :
    Bundle γ r (fun x => L (f x) (g x)) := by
  refine ⟨(h.low.mono w.le_left).bilinear L (k.low.mono w.le_right), ?_⟩
  intro hγ hr
  rcases w.back hγ hr with ⟨ha, hp, hle, hgap⟩ | ⟨hb, hq, hle, hgap⟩
  · exact ((h.packet ha hp).bilinear L k.low hgap le_rfl).mono ⟨w.le_left, hle⟩
  · exact ((k.packet hb hq).bilinear L.flip h.low hgap le_rfl).mono ⟨w.le_right, hle⟩

theorem tiny_of_separated (h : Bundle α p f) (k : Bundle β q f)
    (ha : α) (hp : High p) (hg : q ≺ₛ p) : f ≋ 0 :=
  h.low.reg.fuzz_iff.mpr fun _ he => hg (((h.packet ha hp).spect he).2.trans (k.low.spect he))

end Bundle

theorem Nice.stamp {f : Hy (V n → E)}
    (h : Nice subpow p A f) (hp : Scale p) (hA : Tame A) (hper : Ev (TPer f)) :
    Stamp False p f A :=
  ⟨hp, hA, (h.low hp hA.1 hper).bundle, h.val⟩

namespace Stamp

variable {f g : Hy (V n → E)}

theorem const (hp : Scale p) (hA : Tame A) {v : Hy E}
    (hv : ‖v‖ ≲ₛ A) :
    Stamp False p (fun _ : V n => v) A :=
  ⟨hp, hA, (Low.const hp (Pay.polyBound hv hA)).bundle, fun _ => hv⟩

theorem shift (h : Stamp α p f A) (a : Hy (V n)) :
    Stamp α p (fun x => f (a + x)) A :=
  ⟨h.scale, h.tame, h.bundle.shift a, fun x => h.sup (a + x)⟩

variable [FiniteDimensional ℝ E]

theorem nice (h : Stamp α p f A) : Nice subpow p A f :=
  h.low.nice h.scale h.tame h.sup

protected theorem pd (h : Stamp α p f A) (i : Fin n) : Stamp α p (pd i f) (p * A) := by
  refine ⟨h.scale, h.scale.tame.mul h.tame, h.bundle.pd i, fun x => ?_⟩
  exact ((h.nice.pd h.scale.tame.nz i).val x).trans (by fgrow [])

protected theorem pds (h : Stamp α p f A) (l : List (Fin n)) :
    Stamp α p (pds l f) (p ^ l.length * A) := by
  refine ⟨h.scale, (h.scale.tame.pow _).mul h.tame, h.bundle.pds l, fun x => ?_⟩
  exact ((h.nice.pds h.scale.tame.nz l).val x).trans (by fgrow [])

theorem fuzz (h : Stamp α p f A) (k : TReg g) (e : f ≋ g) :
    Stamp α p g A := by
  refine ⟨h.scale, h.tame, h.bundle.fuzz k e, fun x => ?_⟩
  simpa only [sub_add_cancel] using Pay.add ((e.symm.norm_sub x).small h.tame) (h.sup x)

theorem bilinear [FiniteDimensional ℝ F] (L : E →L[ℝ] F →L[ℝ] G)
    {g : Hy (V n → F)}
    (h : Stamp α p f A) (k : Stamp β q g B) (w : BandMix α p β q γ r) :
    Stamp γ r (fun x => L (f x) (g x)) (A * B) :=
  ⟨w.scale, h.tame.mul k.tame, h.bundle.bilinear L k.bundle w,
    fun x => Pay.app (Pay.map L (h.sup x)) (k.sup x)⟩

end Stamp

/-! ## Deterministic slices -/

namespace Slice

open Tariff ContinuousLinearMap

variable {f g : Hy (V (n+1) → E)}

theorem of_pay (h : ∀ L : E →L[ℝ] Unit → ℂ,
    (basic b Unit).SliceCost (fun _ x => L (f x)) A) :
    Slice b f A :=
  fun L s => (slices_basic.mp (h (.pi fun _ => L))).2 () (.proj ()) s

omit [Freq] [PacketAPI] in
theorem const {x : Hy E} (h : ‖x‖ ≲[b] A) :
    Slice b (fun _ : V (n+1) => x) A := by
  intro L s
  have hu : OBall b 1 (unit (0 : Λ n)) 1 := .of_ball (.of_forall (ball_unit _ _))
  have hs := hu.smul (Pay.map L h)
  simp only [mul_one] at hs
  refine hs.congr (.of_forall (funext fun k => ?_))
  rw [Pi.smul_apply, smul_eq_mul, analyze_const, mul_comm]

theorem clm [FiniteDimensional ℝ E]
    {m : Hy (V (n+1) → E →L[ℝ] F)}
    (h : Slice b f A) (hA : Ev (A ≠ 0)) (hB : Ev (B ≠ 0))
    (hc : Ev (Continuous f)) (hmc : Ev (Continuous m))
    (hm : ∀ x : Hy (V (n+1)), ‖m x‖ ≲[b] B) :
    Slice b (fun x => m x (f x)) (B * A) := by
  obtain ⟨ι, _, L, R, e⟩ := Pay.frame E
  apply of_pay
  intro P
  let M : (E →L[ℝ] F) →L[ℝ] ((ι → ℂ) →L[ℝ] Unit → ℂ) :=
    (compL ℝ _ _ _ P).comp ((compL ℝ _ _ _).flip R)
  have hf := (h.map L).pay hA
  refine (hf.rclm (m := fun x => M (m x)) isReal_basic hB ?_ ?_
    (fun x => Pay.map M (hm x))).congr ?_
  · exact fun _ => hc.mono (L.continuous.comp ·)
  · exact hmc.mono (M.continuous.comp ·)
  · apply Ev.of_forall
    intro
    funext i x
    change P (m x (R (L (f x)))) = _
    rw [e]

theorem of_sup (hA : Ev (A ≠ 0)) (hc : Ev (Continuous f))
    (h : ∀ x : Hy (V (n+1)), ‖f x‖ ≲[b] A) : Slice b f A := by
  let L : E →L[ℝ] ℝ →L[ℝ] E := (lsmul ℝ ℝ).flip
  have hu : Slice b (fun _ : V (n+1) => (1:ℝ)) 1 := .const (by simp; exact .rfl)
  have hk := hu.clm (m := fun x => L (f x)) (.of_forall one_ne_zero) hA
    (.of_forall continuous_const) (hc.mono (L.continuous.comp ·))
    (fun x => Pay.map L (h x))
  simp only [mul_one] at hk
  exact hk.congr (.of_forall (funext fun _ => one_smul ℝ _))

theorem fuzz (h : Slice b f A) (hA : Tame A)
    (hf : TReg f) (hg : TReg g) (e : f ≋ g) :
    Slice b g A := by
  apply of_pay
  intro L
  refine ((h.map L).pay hA.nz).fuzz hA (fun _ => hf.map L) (fun _ => hg.map L) ?_
  intro _ x
  simp only [dist_eq_norm, ← map_sub]
  exact (e.norm_sub x).of_bound (Pay.map L (.refl _))

theorem shift (h : Slice b f A) (hA : Ev (A ≠ 0))
    (hf : TReg f) (a : Hy (V (n+1))) :
    Slice b (fun x => f (a + x)) A :=
  of_pay fun L => ((h.map L).pay hA).shift (fun _ => hf.map L) a

end Slice

theorem Stamp.slip {f : Hy (V (n+1) → E)} (h : Stamp α p f A) : Slip α p f A :=
  ⟨h.scale, h.tame, h.bundle, .of_sup h.tame.nz h.low.reg.cont h.sup⟩

namespace Slip

variable {f g : Hy (V (n+1) → E)}

theorem shift (h : Slip α p f A) (a : Hy (V (n+1))) :
    Slip α p (fun x => f (a + x)) A :=
  ⟨h.scale, h.tame, h.bundle.shift a, h.slice.shift h.tame.nz h.low.reg a⟩

variable [FiniteDimensional ℝ E]

theorem stamp (h : Slip α p f A) :
    Stamp α p f (p ^ ((n : ℝ) / 2) * A) := by
  refine ⟨h.scale, (h.scale.tame.rpow_posBase h.scale.pos _).mul h.tame,
    h.bundle, fun x => ?_⟩
  have hh := (h.low.slice (x 0)).bernstein h.scale h.tame (fun L => h.slice L (x 0)) (sp x)
  simpa using hh

theorem fuzz (h : Slip α p f A) (k : TReg g) (e : f ≋ g) :
    Slip α p g A :=
  ⟨h.scale, h.tame, h.bundle.fuzz k e, h.slice.fuzz h.tame h.low.reg k e⟩

variable [FiniteDimensional ℝ F]

theorem clm {m : Hy (V (n+1) → E →L[ℝ] F)}
    (h : Slip α p f A) (k : Stamp β q m B) (w : BandMix β q α p γ r) :
    Slip γ r (fun x => m x (f x)) (B * A) :=
  ⟨w.scale, k.tame.mul h.tame,
    k.bundle.bilinear (.id ℝ (E →L[ℝ] F)) h.bundle w,
    h.slice.clm h.tame.nz k.tame.nz h.low.reg.cont k.low.reg.cont k.sup⟩

omit [FiniteDimensional ℝ F] in
theorem bilinear [FiniteDimensional ℝ G] (L : F →L[ℝ] E →L[ℝ] G)
    {g : Hy (V (n+1) → F)}
    (h : Slip α p f A) (k : Stamp β q g B) (w : BandMix β q α p γ r) :
    Slip γ r (fun x => L (g x) (f x)) (B * A) :=
  h.clm (k.map L) w

end Slip

/-! ## Bills -/

namespace Tariff

variable [Fintype ι] [Fintype κ] {t : Tariff subpow I}
  {f g : Family (I → V (n+1) → ι → ℂ)}

namespace Bill

theorem fuzz (h : t.Bill α p f A) (k : ∀ i : Family I, TReg (g i))
    (e : ∀ i : Family I, f i ≋ g i) :
    t.Bill α p g A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).fuzz (k i) (e i),
    h.cost.fuzz h.tame (fun i => (h.low i).reg) k e⟩

variable [Testable I]

theorem shift (h : t.Bill α p f A) (a : Hy (V (n+1))) :
    t.Bill α p (fun i x => f i (a + x)) A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).shift a,
    h.cost.shift (fun i => (h.low i).reg) a⟩

protected theorem pd [SliceFeeAPI]
    (h : t.Bill α p f A) (j : Fin (n+1)) :
    t.Bill α p (fun i => pd j (f i)) (p * A) :=
  ⟨h.scale, h.scale.tame.mul h.tame, fun i => (h.bundle i).pd j,
    SliceFeeAPI.sliceCost_pd h.cost h.tame h.scale h.low j⟩

protected theorem pds [SliceFeeAPI]
    (h : t.Bill α p f A) (l : List (Fin (n+1))) :
    t.Bill α p (fun i => pds l (f i)) (p ^ l.length * A) := by
  induction l with
  | nil => simpa using h
  | cons j l ih =>
    simpa only [pds_cons, List.length_cons, pow_succ', mul_assoc] using ih.pd j

theorem clm {m : Hy (V (n+1) → (ι → ℂ) →L[ℂ] κ → ℂ)}
    (h : t.Bill α p f A) (k : Stamp β q m B)
    (w : BandMix β q α p γ r) :
    t.Bill γ r (fun i x => m x (f i x)) (B * A) :=
  ⟨w.scale, k.tame.mul h.tame,
    fun i => (k.bundle.map (.restrictScalarsL ℂ _ _ ℝ ℝ)).bilinear
      (.id ℝ _) (h.bundle i) w,
    h.cost.clm k.tame.nz (fun i => (h.low i).reg.cont) k.low.reg.cont k.sup⟩

theorem bilinear (L : E →L[ℝ] (ι → ℂ) →L[ℂ] κ → ℂ)
    {g : Hy (V (n+1) → E)}
    (h : t.Bill α p f A) (k : Stamp β q g B)
    (w : BandMix β q α p γ r) :
    t.Bill γ r (fun i x => L (g x) (f i x)) (B * A) :=
  h.clm (k.map L) w

theorem clm_comp {L : Hy ((ι → ℂ) →L[ℂ] κ → ℂ)}
    (h : t.Bill α p f A) (hL : ‖L‖ ≲ₛ B) (hB : Tame B) :
    t.Bill α p (fun i x => L (f i x)) (B * A) :=
  h.clm (m := fun _ => L) (.const .one hB hL) (.mul_left h.scale .rfl)

theorem map (L : (ι → ℂ) →L[ℂ] κ → ℂ)
    (h : t.Bill α p f A) :
    t.Bill α p (fun i x => L (f i x)) A := by
  simpa only [one_mul] using h.clm_comp (L := L) (.const _) .one

theorem rclm {m : Hy (V (n+1) → (ι → ℂ) →L[ℝ] κ → ℂ)}
    (h : t.Bill α p f A) (ht : t.IsReal) (k : Stamp β q m B)
    (w : BandMix β q α p γ r) :
    t.Bill γ r (fun i x => m x (f i x)) (B * A) :=
  ⟨w.scale, k.tame.mul h.tame,
    fun i => k.bundle.bilinear (.id ℝ _) (h.bundle i) w,
    h.cost.rclm ht k.tame.nz (fun i => (h.low i).reg.cont) k.low.reg.cont k.sup⟩

theorem rbilinear (L : E →L[ℝ] (ι → ℂ) →L[ℝ] κ → ℂ)
    {g : Hy (V (n+1) → E)}
    (h : t.Bill α p f A) (ht : t.IsReal) (k : Stamp β q g B)
    (w : BandMix β q α p γ r) :
    t.Bill γ r (fun i x => L (g x) (f i x)) (B * A) :=
  h.rclm ht (k.map L) w

theorem rclm_comp {L : Hy ((ι → ℂ) →L[ℝ] κ → ℂ)}
    (h : t.Bill α p f A) (ht : t.IsReal) (hL : ‖L‖ ≲ₛ B) (hB : Tame B) :
    t.Bill α p (fun i x => L (f i x)) (B * A) :=
  h.rclm ht (m := fun _ => L) (.const .one hB hL) (.mul_left h.scale .rfl)

theorem rmap (L : (ι → ℂ) →L[ℝ] κ → ℂ)
    (h : t.Bill α p f A) (ht : t.IsReal) :
    t.Bill α p (fun i x => L (f i x)) A := by
  simpa only [one_mul] using h.rclm_comp ht (L := L) (.const _) .one

omit [Testable I]

theorem apply (h : t.Bill α p f A) (j : ι) :
    t.Bill α p (fun i x (_ : Unit) => f i x j) A where
  scale := h.scale
  tame := h.tame
  bundle i := .pi fun _ => (h.bundle i).apply j
  cost s := fieldCost_iff.mpr ⟨h.tame.nz, fun _ => (h.cost s).component j⟩

theorem pi (hp : Scale p) (hA : Tame A)
    (h : ∀ j, t.Bill α p (fun i x (_ : Unit) => f i x j) A) :
    t.Bill α p f A where
  scale := hp
  tame := hA
  bundle i := .pi fun j => ((h j).bundle i).apply ()
  cost s := fieldCost_iff.mpr ⟨hA.nz, fun j => ((h j).cost s).component ()⟩

theorem untwist (h : t.twist.Bill α p f A) : t.Bill α p (star f) A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).map (starL' ℝ).toContinuousLinearMap,
    sliceCost_twist.mp h.cost⟩

theorem twist (h : t.Bill α p f A) : t.twist.Bill α p (star f) A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).map (starL' ℝ).toContinuousLinearMap,
    sliceCost_twist.mpr (by simpa only [star_star] using h.cost)⟩

protected theorem star (h : t.Bill α p f A) (ht : t.IsReal) :
    t.Bill α p (star f) A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).map (starL' ℝ).toContinuousLinearMap, h.cost.star ht⟩

end Bill

end Tariff

namespace Slip

variable [FiniteDimensional ℝ E] [SliceFeeAPI] {f : Hy (V (n+1) → E)}

protected theorem pd (h : Slip α p f A) (j : Fin (n+1)) :
    Slip α p (pd j f) (p * A) := by
  apply of_bill
  intro _ _ L
  refine ((h.map L).pay.pd j).congr ((h.low.reg.cd 1).mono fun hd => ?_)
  exact funext fun _ => funext fun x => pd_clm_comp L (hd.differentiable (by simp) x)

protected theorem pds (h : Slip α p f A) (l : List (Fin (n+1))) :
    Slip α p (pds l f) (p ^ l.length * A) := by
  induction l with
  | nil => simpa using h
  | cons j l ih =>
    simpa only [pds_cons, List.length_cons, pow_succ', mul_assoc] using ih.pd j

end Slip

/-! ## Direct consequences on the physical cylinder -/

open Cyl

section

variable {f g : Hy (V 4 → E)}

theorem CNice.low (h : CNice subpow p A f) (hp : Scale p) (hA : A ≲[poly] 1) :
    CLow p f :=
  ⟨h.zero, fun j => (h.spot hp.lower j).low hp hA (.of_forall (tPer_spot _ _))⟩

theorem CNice.stamp (h : CNice subpow p A f) (hp : Scale p) (hA : Tame A) :
    CStamp False p f A :=
  ⟨hp, hA, (h.low hp hA.1).bundle, h.val⟩

theorem CStamp.const (hp : Scale p) (hA : Tame A) {v : Hy E} (hv : ‖v‖ ≲ₛ A) :
    CStamp False p (puncture (fun _ => v)) A :=
  (CNice.const hv).stamp hp hA

theorem CStamp.nice [FiniteDimensional ℝ E] (h : CStamp α p f A) : CNice subpow p A f :=
  .of_spot h.scale.lower h.bundle.at_zero fun j => (h.spot j).nice

theorem CStamp.slip (h : CStamp α p f A) : CSlip α p f A :=
  .of_spot h.bundle.at_zero fun j => (h.spot j).slip

theorem CSlip.stamp [FiniteDimensional ℝ E] (h : CSlip α p f A) :
    CStamp α p f (p ^ ((3 : ℝ) / 2) * A) := by
  refine .of_spot h.bundle.at_zero fun j => ?_
  simpa only [Nat.cast_ofNat] using (h.spot j).stamp

theorem CSlice.of_sup (hA : Ev (A ≠ 0)) (hc : CReg f)
    (h : ∀ x : Hy (V 4), ‖f x‖ ≲[b] A) : CSlice b f A :=
  fun j => .of_sup hA ((cReg_iff.mp hc).2 j).cont (look_bound mask_spotIn h j)

end

section

variable {f : Hy (V 4 → E)}

omit [PacketAPI] in
theorem Bundle.exists_stamp {f : Hy (V n → E)} (h : Bundle α p f) (hp : Scale p) :
    ∃ A : Hy ℝ, Stamp α p f A :=
  let ⟨A, hA, he⟩ := h.low.reg.mod.envelope
  ⟨A, hp, hA, h, he⟩

omit [PacketAPI] in
theorem CReg.envelope (h : CReg f) : ∃ A : Hy ℝ, Tame A ∧ ∀ x : Hy (V 4), ‖f x‖ ≲ₛ A := by
  obtain ⟨C, hC, _, he⟩ := uniform_norm f 1 h.val
  obtain ⟨A, hA, hh⟩ := exists_envelope hC
  exact ⟨A, hA, fun x => .trans (.of_le (.of_forall (norm_nonneg _)) (he.all x)) hh⟩

omit [PacketAPI] in
theorem CBundle.exists_stamp (h : CBundle α p f) (hp : Scale p) :
    ∃ A : Hy ℝ, CStamp α p f A :=
  let ⟨A, hA, he⟩ := h.low.reg.envelope
  ⟨A, hp, hA, h, he⟩

theorem CLow.nice [FiniteDimensional ℝ E] (h : CLow p f) (hp : Scale p) (hA : Tame A)
    (hv : ∀ x : Hy (V 4), ‖f x‖ ≲ₛ A) :
    CNice subpow p A f :=
  CStamp.nice ⟨hp, hA, h.bundle, hv⟩

theorem CNice.improve (h : CNice subpow p A f) (hp : 1 ≲ₛ p) (hA : A ≲[poly] B)
    (hv : ∀ x : Hy (V 4), ‖f x‖ ≲ₛ B) :
    CNice subpow p B f :=
  .of_spot hp h.zero fun j => (h.spot hp j).improve (hp.nz (.of_forall one_ne_zero)) hA
    (look_bound mask_spotIn hv j)

end

/-! ## Cylinder costs ignore negligible (regular) errors -/

namespace Fuzz

omit [PacketAPI]

variable {f g : Hy (V n → E)}

protected theorem look {η : V n → ℝ} (e : f ≋ g) (hη : Mask η) (j : Hy ℤ) :
    look j η f ≋ look j η g := by
  intro y
  simp only [look_apply, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  exact (e.norm_sub _).mul_left (by fgrow [mask_bound (b := poly) hη (wrap y)])

protected theorem spot (e : f ≋ g) (j : Hy ℤ) : spot j f ≋ spot j g :=
  e.look mask_spotIn j

theorem of_spot (hz : Ev (f 0 = g 0)) (h : ∀ j : Hy ℤ, spot j f ≋ spot j g) : f ≋ g := by
  intro x
  by_cases hx : Ev (x = 0)
  · exact Tiny.of_zero ((hx.and hz).mono fun h => by simp only [h.1, h.2, dist_self])
  obtain ⟨j, y, hy, hm⟩ := exists_good_spot (ev_not.mpr hx) poly
  have e : Ev (dist (spot j f y) (spot j g y) = |spotIn y| * dist (f x) (g x)) :=
    hy.mono fun he => by
      have hs : ‖y‖ < 1/2 := (spotBand_region he.2).2.trans (by norm_num)
      rw [spot, look_eq _ _ _ hs, look_eq _ _ _ hs, he.1]
      simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  exact (h j y).of_bound (by fgrow [e, hm])

end Fuzz

section

variable {f g : Hy (V 4 → E)}

theorem CSlice.fuzz (h : CSlice b f A) (hA : Tame A) (hf : CReg f) (hg : CReg g)
    (e : f ≋ g) : CSlice b g A :=
  fun j => (h j).fuzz hA ((cReg_iff.mp hf).2 j) ((cReg_iff.mp hg).2 j) (e.spot j)

variable [FiniteDimensional ℝ E]

theorem CLow.fuzz (h : CLow p f) (k : CReg g) (e : f ≋ g) :
    CLow p g :=
  ⟨k.zero, fun j => (h.spot j).fuzz ((cReg_iff.mp k).2 j) (e.spot j)⟩

theorem CPacket.fuzz (h : CPacket p f) (k : CReg g) (e : f ≋ g) :
    CPacket p g :=
  ⟨k.zero, fun j => (h.spot j).fuzz ((cReg_iff.mp k).2 j) (e.spot j)⟩

theorem CBundle.fuzz (h : CBundle α p f) (k : CReg g) (e : f ≋ g) :
    CBundle α p g :=
  .of_spot k.zero fun j => (h.spot j).fuzz ((cReg_iff.mp k).2 j) (e.spot j)

theorem CStamp.fuzz (h : CStamp α p f A) (k : CReg g) (e : f ≋ g) :
    CStamp α p g A :=
  .of_spot k.zero fun j => (h.spot j).fuzz ((cReg_iff.mp k).2 j) (e.spot j)

theorem CSlip.fuzz (h : CSlip α p f A) (k : CReg g) (e : f ≋ g) :
    CSlip α p g A :=
  .of_spot k.zero fun j => (h.spot j).fuzz ((cReg_iff.mp k).2 j) (e.spot j)

theorem CBundle.tiny_of_separated (h : CBundle α p f) (k : CBundle β q f)
    (ha : α) (hp : High p) (hg : q ≺ₛ p) : f ≋ 0 := by
  refine Fuzz.of_spot h.at_zero fun j => ?_
  simpa only [map_zero] using (h.spot j).tiny_of_separated (k.spot j) ha hp hg

end

namespace Tariff

variable [Fintype ι] {f g : Family (I → V 4 → ι → ℂ)}

theorem CCost.fuzz {t : Tariff b I} (h : t.CCost f A) (hA : Tame A)
    (hf : ∀ i : Family I, CReg (f i)) (hg : ∀ i : Family I, CReg (g i))
    (e : ∀ i : Family I, f i ≋ g i) : t.CCost g A :=
  fun j => (h j).fuzz hA (fun i => (cReg_iff.mp (hf i)).2 j)
    (fun i => (cReg_iff.mp (hg i)).2 j) (fun i => (e i).spot j)

theorem CBill.fuzz {t : Tariff subpow I} (h : t.CBill α p f A)
    (k : ∀ i : Family I, CReg (g i)) (e : ∀ i : Family I, f i ≋ g i) :
    t.CBill α p g A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).fuzz (k i) (e i),
    h.cost.fuzz h.tame (fun i => (h.low i).reg) k e⟩

end Tariff

/-! ## More cylinder corollaries -/

section

omit [Freq] [PacketAPI]

theorem spot_clm (L : E →L[ℝ] F) (j : ℤ) (f : V n → E) :
    spot j (fun x => L (f x)) = fun x => L (spot j f x) :=
  look_map _ _ _ L.toLinearMap

theorem spot_pi_apply [Fintype ι] (j : ℤ) (f : V n → ι → ℂ) (i : ι) :
    spot j (fun x (_ : Unit) => f x i) = fun x _ => spot j f x i :=
  spot_clm (E := ι → ℂ) (F := Unit → ℂ) (.pi fun _ => .proj i) j f

theorem spot_star [Fintype ι] (j : ℤ) (f : V n → ι → ℂ) :
    spot j (star f) = star (spot j f) :=
  spot_clm (starL' ℝ).toContinuousLinearMap _ _

end

namespace Tariff

variable [Fintype ι] {f : Family (I → V 4 → ι → ℂ)}

theorem ccost_twist {t : Tariff b I} :
    t.twist.CCost f A ↔ t.CCost (star f) A := by
  simp only [CCost, Pi.star_apply, sliceCost_twist, spot_star]
  rfl

theorem CCost.star {t : Tariff b I} (h : t.CCost f A) (ht : t.IsReal) :
    t.CCost (star f) A := by
  intro j
  simp only [Pi.star_apply, spot_star]
  exact (h j).star ht

namespace CBill

variable {t : Tariff subpow I}

theorem apply (h : t.CBill α p f A) (i : ι) :
    t.CBill α p (fun j x (_ : Unit) => f j x i) A :=
  ⟨h.scale, h.tame, fun j => .pi fun _ => (h.bundle j).apply i,
    fun k => by simp only [spot_pi_apply]; exact ((h.spot k).apply i).cost⟩

theorem pi (hp : Scale p) (hA : Tame A)
    (h : ∀ i, t.CBill α p (fun j x (_ : Unit) => f j x i) A) :
    t.CBill α p f A :=
  ⟨hp, hA, fun j => .pi fun i => ((h i).bundle j).apply (), fun k =>
    (Bill.pi (f := fun j => Cyl.spot k (f j)) (α := α) hp hA fun i =>
      by simpa only [spot_pi_apply] using (h i).spot k).cost⟩

theorem untwist (h : t.twist.CBill α p f A) : t.CBill α p (star f) A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).map (starL' ℝ).toContinuousLinearMap,
    ccost_twist.mp h.cost⟩

theorem twist (h : t.CBill α p f A) : t.twist.CBill α p (star f) A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).map (starL' ℝ).toContinuousLinearMap,
    ccost_twist.mpr (by simpa only [star_star] using h.cost)⟩

protected theorem star (h : t.CBill α p f A) (ht : t.IsReal) :
    t.CBill α p (star f) A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).map (starL' ℝ).toContinuousLinearMap, h.cost.star ht⟩

variable [Testable I] [Fintype κ]

theorem clm_comp {L : Hy ((ι → ℂ) →L[ℂ] κ → ℂ)}
    (h : t.CBill α p f A) (hL : ‖L‖ ≲ₛ B) (hB : Tame B) :
    t.CBill α p (fun i x => L (f i x)) (B * A) := by
  refine of_spot (fun i => (h.bundle i).at_zero.mono fun hi => by simp only [hi, map_zero]) ?_
  intro j
  exact ((h.spot j).clm_comp hL hB).congr
    (.of_forall (funext fun i => (spot_clm (L.restrictScalars ℝ) j (f i)).symm))

theorem map (L : (ι → ℂ) →L[ℂ] κ → ℂ)
    (h : t.CBill α p f A) :
    t.CBill α p (fun i x => L (f i x)) A := by
  simpa only [one_mul] using h.clm_comp (L := L) (.const _) .one

theorem rclm_comp {L : Hy ((ι → ℂ) →L[ℝ] κ → ℂ)}
    (h : t.CBill α p f A) (ht : t.IsReal) (hL : ‖L‖ ≲ₛ B) (hB : Tame B) :
    t.CBill α p (fun i x => L (f i x)) (B * A) := by
  refine of_spot (fun i => (h.bundle i).at_zero.mono fun hi => by simp only [hi, map_zero]) ?_
  intro j
  exact ((h.spot j).rclm_comp ht hL hB).congr
    (.of_forall (funext fun i => (spot_clm L j (f i)).symm))

theorem rmap (L : (ι → ℂ) →L[ℝ] κ → ℂ)
    (h : t.CBill α p f A) (ht : t.IsReal) :
    t.CBill α p (fun i x => L (f i x)) A := by
  simpa only [one_mul] using h.rclm_comp ht (L := L) (.const _) .one

end CBill

end Tariff

section

omit [PacketAPI]

variable {f : Hy (V 4 → E)}

omit [Freq] in
theorem Pay.recenter_zero (h : Ev (f 0 = 0)) (j : Hy ℤ) :
    Ev (recenter j f 0 = 0) :=
  h.mono fun he => by simpa [recenter_apply, dy] using he

protected theorem CLow.recenter (h : CLow p f) (j : Hy ℤ) :
    CLow p (recenter j f) := by
  refine ⟨Pay.recenter_zero h.zero j, fun i => ?_⟩
  simp only [spot_recenter]
  exact h.spot (i + j)

protected theorem CPacket.recenter (h : CPacket p f) (j : Hy ℤ) :
    CPacket p (recenter j f) := by
  refine ⟨Pay.recenter_zero h.zero j, fun i => ?_⟩
  simp only [spot_recenter]
  exact h.spot (i + j)

protected theorem CBundle.recenter (h : CBundle α p f) (j : Hy ℤ) :
    CBundle α p (recenter j f) := by
  refine of_spot (Pay.recenter_zero h.at_zero j) fun i => ?_
  simp only [spot_recenter]
  exact h.spot (i + j)

protected theorem CStamp.recenter (h : CStamp α p f A) (j : Hy ℤ) :
    CStamp α p (recenter j f) A := by
  refine of_spot (Pay.recenter_zero h.bundle.at_zero j) fun i => ?_
  simp only [spot_recenter]
  exact h.spot (i + j)

protected theorem CSlip.recenter (h : CSlip α p f A) (j : Hy ℤ) :
    CSlip α p (recenter j f) A := by
  refine of_spot (Pay.recenter_zero h.bundle.at_zero j) fun i => ?_
  simp only [spot_recenter]
  exact h.spot (i + j)

omit [Freq] in
protected theorem CSlice.recenter (h : CSlice b f A) (j : Hy ℤ) :
    CSlice b (recenter j f) A := by
  intro i
  simp only [spot_recenter]
  exact h (i + j)

namespace Tariff

variable {f : Family (I → V 4 → ι → ℂ)}

protected theorem CCost.recenter {t : Tariff b I} (h : t.CCost f A) (j : Hy ℤ) :
    t.CCost (fun i => recenter j (f i)) A := by
  intro k
  simp only [spot_recenter]
  exact h (k + j)

protected theorem CBill.recenter [Fintype ι] {t : Tariff subpow I}
    (h : t.CBill α p f A) (j : Hy ℤ) :
    t.CBill α p (fun i => recenter j (f i)) A :=
  ⟨h.scale, h.tame, fun i => (h.bundle i).recenter j, h.cost.recenter j⟩

end Tariff

end

/-! ## Cost conveniences for multipliers -/

namespace Stamp

variable {f g : Hy (V n → E)}

variable [FiniteDimensional ℝ E]

section

variable [FiniteDimensional ℝ F]

theorem clm {u : Hy (V n → E →L[ℝ] F)}
    (h : Stamp α p f A) (k : Stamp β q u B) (w : BandMix β q α p γ r) :
    Stamp γ r (fun x => u x (f x)) (B * A) :=
  k.bilinear (.id ℝ _) h w

theorem clm₁ {u : Hy (V n → E →L[ℝ] F)}
    (h : Stamp α p f A) (k : Stamp β 1 u 1) :
    Stamp α p (fun x => u x (f x)) A := by
  simpa only [one_mul] using h.clm k (.mul_left h.scale .rfl)

end

theorem times {u : Hy (V n → ℝ)}
    (h : Stamp α p f A) (k : Stamp β q u B) (w : BandMix β q α p γ r) :
    Stamp γ r (fun x => u x • f x) (B * A) :=
  h.clm (k.map (.lsmul ℝ ℝ)) w

theorem times₁ {u : Hy (V n → ℝ)}
    (h : Stamp α p f A) (k : Stamp β 1 u 1) :
    Stamp α p (fun x => u x • f x) A := by
  simpa only [one_mul] using h.times k (.mul_left h.scale .rfl)

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

theorem ctimes {u : Hy (V n → ℂ)}
    (h : Stamp α p f A) (k : Stamp β q u B) (w : BandMix β q α p γ r) :
    Stamp γ r (fun x => u x • f x) (B * A) :=
  h.clm (k.map (.lsmul ℝ ℂ)) w

theorem ctimes₁ {u : Hy (V n → ℂ)}
    (h : Stamp α p f A) (k : Stamp β 1 u 1) :
    Stamp α p (fun x => u x • f x) A := by
  simpa only [one_mul] using h.ctimes k (.mul_left h.scale .rfl)

end Stamp

namespace Slip

variable {f g : Hy (V (n+1) → E)}

variable [FiniteDimensional ℝ E]

section

variable [FiniteDimensional ℝ F]

theorem clm₁ {u : Hy (V (n+1) → E →L[ℝ] F)}
    (h : Slip α p f A) (k : Stamp β 1 u 1) :
    Slip α p (fun x => u x (f x)) A := by
  simpa only [one_mul] using h.clm k (.mul_left h.scale .rfl)

end

theorem times {u : Hy (V (n+1) → ℝ)}
    (h : Slip α p f A) (k : Stamp β q u B) (w : BandMix β q α p γ r) :
    Slip γ r (fun x => u x • f x) (B * A) :=
  h.clm (k.map (.lsmul ℝ ℝ)) w

theorem times₁ {u : Hy (V (n+1) → ℝ)}
    (h : Slip α p f A) (k : Stamp β 1 u 1) :
    Slip α p (fun x => u x • f x) A := by
  simpa only [one_mul] using h.times k (.mul_left h.scale .rfl)

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

theorem ctimes {u : Hy (V (n+1) → ℂ)}
    (h : Slip α p f A) (k : Stamp β q u B) (w : BandMix β q α p γ r) :
    Slip γ r (fun x => u x • f x) (B * A) :=
  h.clm (k.map (.lsmul ℝ ℂ)) w

theorem ctimes₁ {u : Hy (V (n+1) → ℂ)}
    (h : Slip α p f A) (k : Stamp β 1 u 1) :
    Slip α p (fun x => u x • f x) A := by
  simpa only [one_mul] using h.ctimes k (.mul_left h.scale .rfl)

end Slip

namespace Tariff.Bill

variable {I : Hy Type} {ι : Type} [Fintype ι] {t : Tariff subpow I}

variable {f g : Family (I → V (n+1) → ι → ℂ)}

variable [Testable I] [Fintype κ]

theorem clm₁ {u : Hy (V (n+1) → (ι → ℂ) →L[ℂ] κ → ℂ)}
    (h : t.Bill α p f A) (k : Stamp β 1 u 1) :
    t.Bill α p (fun i x => u x (f i x)) A := by
  simpa only [one_mul] using h.clm k (.mul_left h.scale .rfl)

theorem rclm₁ {u : Hy (V (n+1) → (ι → ℂ) →L[ℝ] κ → ℂ)}
    (h : t.Bill α p f A) (ht : t.IsReal) (k : Stamp β 1 u 1) :
    t.Bill α p (fun i x => u x (f i x)) A := by
  simpa only [one_mul] using h.rclm ht k (.mul_left h.scale .rfl)

theorem times {u : Hy (V (n+1) → ℝ)}
    (h : t.Bill α p f A) (k : Stamp β q u B) (w : BandMix β q α p γ r) :
    t.Bill γ r (fun i x => u x • f i x) (B * A) := by
  refine (h.bilinear ((ContinuousLinearMap.lsmul ℂ ℂ).restrictScalars ℝ)
    (k.map Complex.ofRealCLM) w).congr ?_
  exact .of_forall (funext fun _ => funext fun _ => Complex.coe_smul ..)

theorem times₁ {u : Hy (V (n+1) → ℝ)}
    (h : t.Bill α p f A) (k : Stamp β 1 u 1) :
    t.Bill α p (fun i x => u x • f i x) A := by
  simpa only [one_mul] using h.times k (.mul_left h.scale .rfl)

theorem ctimes {u : Hy (V (n+1) → ℂ)}
    (h : t.Bill α p f A) (k : Stamp β q u B) (w : BandMix β q α p γ r) :
    t.Bill γ r (fun i x => u x • f i x) (B * A) :=
  h.bilinear ((ContinuousLinearMap.lsmul ℂ ℂ).restrictScalars ℝ) k w

theorem ctimes₁ {u : Hy (V (n+1) → ℂ)}
    (h : t.Bill α p f A) (k : Stamp β 1 u 1) :
    t.Bill α p (fun i x => u x • f i x) A := by
  simpa only [one_mul] using h.ctimes k (.mul_left h.scale .rfl)

end Tariff.Bill

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
