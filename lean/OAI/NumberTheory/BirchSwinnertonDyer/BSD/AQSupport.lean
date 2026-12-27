module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.AQFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Reduction

/-!
# Ordinary support of fixed-denominator and tower operators

Realization-compatible and reflected. In particular AQ support can be
tested at one p. Tower support on integral operators means exactly support
on every reduction. This uses ordinary support; such saturation is not
required here for other palettes (plus support).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Realization

open P3 Log

variable (R : Realization) (p : Nat.Primes) {S T : Set ℝ}

theorem charZero_nsmul_mem {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    (S : Subalgebra K A) (x : A) {n : ℕ} (hn : 0 < n) :
    n • x ∈ S ↔ x ∈ S := by
  rw [← Nat.cast_smul_eq_nsmul K]
  refine ⟨fun h => ?_, fun h => S.smul_mem h _⟩
  simpa [inv_smul_smul₀ (show (n:K) ≠ 0 from by exact_mod_cast hn.ne')] using
    S.smul_mem h (n : K)⁻¹

/-- Support on fixed-denominator operators. -/
def aqSupport (S : Set ℝ) : Subalgebra ℚ R.AQ :=
  (R.realPullbackΛ S).comap (R.W.aq.val.comp R.W.aqEquiv.toAlgHom)

theorem mem_aqSupport {f : R.AQ} :
    f ∈ R.aqSupport S ↔ R.W.archAQ f ∈ R.realSupport S := .rfl

@[simp] theorem aqΛ_mem_Λsupport {f : R.AQ} :
    R.W.aqΛ f ∈ R.Λsupport S ↔ f ∈ R.aqSupport S := by
  obtain ⟨n,hn,hf⟩ := R.W.clears_iAQ f
  obtain ⟨y,hy⟩ := R.W.mem_iAQ_iff.mp hf
  rw [← charZero_nsmul_mem _ (R.W.aqΛ f) hn, ← charZero_nsmul_mem _ f hn, ← map_nsmul, ← hy]
  exact R.toΛ_mem_Λsupport (f := y)

@[simp] theorem aAQ_mem_aqSupport {f : R.A} :
    R.W.aAQ f ∈ R.aqSupport S ↔ f ∈ R.Asupport S := .rfl

theorem aqSupport_mono : Monotone R.aqSupport :=
  fun _ _ h _ hf => R.realSupport_mono h (R.mem_aqSupport.mp hf)

theorem aqSupport_inter (S T : Set ℝ) :
    R.aqSupport (S ∩ T) = R.aqSupport S ⊓ R.aqSupport T := by
  ext
  rw [← aqΛ_mem_Λsupport, Λsupport_inter]
  exact and_congr R.aqΛ_mem_Λsupport R.aqΛ_mem_Λsupport

theorem aqSupport_comm (h : Disjoint S T) {x y : R.AQ}
    (hx : x ∈ R.aqSupport S) (hy : y ∈ R.aqSupport T) : Commute x y := by
  apply R.W.archAQ_injective
  rw [map_mul,map_mul]
  exact R.realSupport_comm h (R.mem_aqSupport.mp hx) (R.mem_aqSupport.mp hy)

theorem aqSupport_countable {x : R.AQ} (hx : x ∈ R.aqSupport S) :
    ∃ U ⊆ S, U.Countable ∧ x ∈ R.aqSupport U :=
  R.realSupport_countable (R.mem_aqSupport.mp hx)

def paletteAQ : Log.Support ℝ R.AQ where
  atSet S := (R.aqSupport S).toSubring
  mono _ _ h := R.aqSupport_mono h
  commute h _ hx _ hy := R.aqSupport_comm h hx hy

end BSD.P2.Realization

/-! ### Tower palettes in general -/

namespace BSD.P3.FTower

variable {p : Nat.Primes} {d : FDiagram p} (T : FTower d)
variable {ι : Type*} (P : ∀ k, Log.Support ι (d.R k))

def paletteInt : Log.Support ι T.Fi where
  atSet S := T.intSupport (fun k => P k S)
  mono _ _ h := T.intSupport_mono (fun k => (P k).mono h)
  commute h := T.intSupport_commute (fun k => (P k).commute h)


def palette : Log.Support ι T.F where
  atSet S := (T.support (fun k => P k S)).toSubring
  mono _ _ h := T.support_mono (fun k => (P k).mono h)
  commute h := T.support_commute (fun k => (P k).commute h)

theorem mem_paletteInt {S : Set ι} (x : T.Fi) :
    x ∈ T.paletteInt P S ↔ ∀ k, T.red k x ∈ P k S := .rfl

theorem mem_palette_of_int {S : Set ι} (x : T.Fi) (hx : x ∈ T.paletteInt P S) :
    (x : T.F) ∈ T.palette P S :=
  T.mem_support_of_int (s := fun k => P k S) hx

theorem palette_inter (S U : Set ι) (h : ∀ k, P k (S ∩ U) = P k S ⊓ P k U) :
    T.palette P (S ∩ U) = T.palette P S ⊓ T.palette P U := by
  let r (S : Set ι) := fun k => P k S
  change (T.support (r _)).toSubring = _
  rw [show r (S ∩ U) = r S ⊓ r U from funext h, T.support_inf]; rfl

theorem paletteInt_inter (S U : Set ι) (h : ∀ k, P k (S ∩ U) = P k S ⊓ P k U) :
    T.paletteInt P (S ∩ U) = T.paletteInt P S ⊓ T.paletteInt P U := by
  ext x
  rw [mem_paletteInt, Subring.mem_inf, mem_paletteInt, mem_paletteInt]
  simp_rw [h,Subring.mem_inf,forall_and]

end BSD.P3.FTower

namespace BSD.P2.Realization

open P3 Log

variable (R : Realization) (p : Nat.Primes) {S T : Set ℝ}

/-- Rational supported tower operators. -/
def Fsupport (S : Set ℝ) : Subalgebra ℚ_[p] (R.F p) :=
  (R.tower p).support (fun k => R.finiteSupport (p.val ^ k) S)

def paletteF : Log.Support ℝ (R.F p) :=
  (R.tower p).palette (fun k => R.paletteMod (p.val ^ k))

def paletteFi : Log.Support ℝ (R.Fi p) :=
  (R.tower p).paletteInt (fun k => R.paletteMod (p.val ^ k))

theorem mem_paletteF (x : R.F p) :
    x ∈ R.paletteF p S ↔ x ∈ R.Fsupport p S := .rfl

theorem mem_paletteFi (x : R.Fi p) :
    x ∈ R.paletteFi p S ↔ ∀ k, R.redF p k x ∈ R.finiteSupport (p.val ^ k) S := .rfl

theorem Fsupport_saturated (S) :
    (R.tower p).Saturated (fun k => R.finiteSupport (p.val ^ k) S) := by
  intro x a h
  apply R.finiteSupport_of_smul p (fun k => R.redF p k x)
    (fun _ _ h => R.red_redF p h x) a
  intro k
  rw [← map_nsmul]
  exact h k

theorem mem_Fsupport (x : R.Fi p) :
    (x : R.F p) ∈ R.Fsupport p S ↔
      ∀ k, R.redF p k x ∈ R.finiteSupport (p.val ^ k) S :=
  (R.Fsupport_saturated p S).iff x


@[simp] theorem coe_mem_paletteF (x : R.Fi p) :
    (x : R.F p) ∈ R.paletteF p S ↔ x ∈ R.paletteFi p S :=
  R.mem_Fsupport p x

theorem Fsupport_mono : Monotone (R.Fsupport p) :=
  fun _ _ h => (R.paletteF p).mono h

theorem Fsupport_comm (h : Disjoint S T)
    {x y : R.F p} (hx : x ∈ R.Fsupport p S) (hy : y ∈ R.Fsupport p T) :
    Commute x y :=
  (R.paletteF p).commute h _ hx _ hy

theorem paletteF_inter (S T : Set ℝ) :
    R.paletteF p (S ∩ T) = R.paletteF p S ⊓ R.paletteF p T :=
  (R.tower p).palette_inter _ _ _ (fun _ => R.finiteSupport_inter _ _ _)

theorem paletteFi_inter (S T : Set ℝ) :
    R.paletteFi p (S ∩ T) = R.paletteFi p S ⊓ R.paletteFi p T :=
  (R.tower p).paletteInt_inter _ _ _ (fun _ => R.finiteSupport_inter _ _ _)

theorem Fsupport_inter (S T : Set ℝ) :
    R.Fsupport p (S ∩ T) = R.Fsupport p S ⊓ R.Fsupport p T := by
  ext
  rw [← mem_paletteF, paletteF_inter]
  rfl

@[simp] theorem afi_mem_paletteFi (x : R.A) :
    R.afi p x ∈ R.paletteFi p S ↔ x ∈ R.Asupport S := by
  rw [mem_paletteFi]
  simp_rw [redF_afi]
  exact ⟨R.Asupport_of_reduce p, fun hx _ => R.reduce_Asupport _ hx⟩


@[simp] theorem af_mem_Fsupport (x : R.AQ) :
    R.af p x ∈ R.Fsupport p S ↔ x ∈ R.aqSupport S := by
  obtain ⟨n,hn,hx⟩ := R.W.clears_iAQ x
  obtain ⟨y,hy⟩ := R.W.mem_iAQ_iff.mp hx
  rw [← charZero_nsmul_mem _ (R.af p x) hn, ← charZero_nsmul_mem _ x hn, ← map_nsmul,
    ← hy, aAQ_mem_aqSupport, af_aAQ, ← mem_paletteF, coe_mem_paletteF, afi_mem_paletteFi]

@[simp] theorem af_mem_paletteF (x : R.AQ) :
    R.af p x ∈ R.paletteF p S ↔ x ∈ R.paletteAQ S :=
  R.af_mem_Fsupport p x


theorem paletteFi_countable {x : R.Fi p} (hx : x ∈ R.paletteFi p S) :
    ∃ U ⊆ S, U.Countable ∧ x ∈ R.paletteFi p U := by
  rw [mem_paletteFi] at hx
  choose U hU hUc h using fun k => R.finiteSupport_countable _ (hx k)
  exact ⟨⋃ k, U k,Set.iUnion_subset hU,Set.countable_iUnion hUc,
    (R.mem_paletteFi p _).mpr fun k =>
      R.finiteSupport_mono _ (Set.subset_iUnion U k) (h k)⟩

theorem Fsupport_countable {x : R.F p} (hx : x ∈ R.Fsupport p S) :
    ∃ U ⊆ S, U.Countable ∧ x ∈ R.Fsupport p U := by
  obtain ⟨k,y,hy,e⟩ := hx
  obtain ⟨U,hU,hUc,h⟩ := R.paletteFi_countable p (x := y) hy
  exact ⟨U,hU,hUc,k,y,h,e⟩

/-! ### Plots through integral towers -/

abbrev plotFi : Plot (R.Fi p) := Plot.any _

@[instance_reducible] def afiHom : PlotHom R.plot (R.plotFi p) :=
  .toAny (R.afi p) _

@[instance_reducible] def fiHom : PlotHom (R.plotFi p) (R.plotF p) :=
  .of (R.fi p).subtype fun {_ _ x} _ => R.plotF_tame_integral p (fun i => (x i).property)

@[simp] theorem afiHom_f : (R.afiHom p).f = R.afi p := rfl
@[simp] theorem fiHom_f : (R.fiHom p).f = (R.fi p).subtype := rfl


theorem afiHom_trans_fiHom :
    (R.afiHom p).trans (R.fiHom p) = R.W.aAQHom.trans (R.afHom p) :=
  PlotHom.ext rfl

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
