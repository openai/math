module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Separate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Fan.Switch

@[expose] public section
noncomputable section

/-!
# Assembling six-axis patches

An atlas of slope boxes on six axes has small diameter in the following
sense: frequency fractions compatible with the same fuzzy averages
are within h. We can split arbitrary triples into leaves each having
such slope constraints.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

abbrev Auxiliary := Slot × Bool

def patchAxis (i : Auxiliary) : Fin 7 :=
  ⟨i.1.val*2 + i.2.toNat, by
    rcases i with ⟨⟨i,h⟩,_|_⟩ <;> simp at * <;> omega⟩

lemma patchAxis_injective : Function.Injective patchAxis := by
  rintro ⟨⟨i,hi⟩,_|_⟩ ⟨⟨j,hj⟩,_|_⟩ <;> simp [patchAxis] <;> omega

lemma patchAxis_ne (i) : patchAxis i ≠ 6 := by
  rcases i with ⟨⟨i,hi⟩,_|_⟩ <;>
    simp [patchAxis,Fin.ext_iff] at * <;> omega

/-- Patch metadata; independent of tests. -/
structure Patch (h T : ℝ) where
  line : Auxiliary → Line
  axis (j) : (line j).axis = patchAxis j
  cell : Auxiliary → Triple Span
  bound (j i) : (cell j i).bound T
  sep (z) : Separates h T z (cell (z,false)) (cell (z,true))

namespace Patch

variable {h T : ℝ} (p : Patch h T)

def chart : Set Line := Set.range p.line

lemma mem (j) : p.line j ∈ p.chart := ⟨_,rfl⟩

lemma compat : Compat p.chart := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
  rw [p.axis,p.axis] at e
  rw [patchAxis_injective e]

lemma free : Free p.chart {6} := by
  rintro _ ⟨i,rfl⟩
  rw [p.axis]
  exact patchAxis_ne i

def Accept (c : Auxiliary → ℝ) (f : Frac) :=
  ∀ j, Fuzzy T (p.cell j) (c j) f

lemma close {c f g} (hf : p.Accept c f) (hg : p.Accept c g) (i) :
    |f i - g i| ≤ h :=
  frac_close (p.Accept c)
    (fun z _ _ a b => p.sep z _ _ _ _ (a _) (b _) (a _) (b _)) hf hg i

open Classical in
def nominal (c : Auxiliary → ℝ) : Frac :=
  if e : ∃ f, p.Accept c f then e.choose else default

lemma nominal_close {c f} (hf : p.Accept c f) (i) :
    |f i - p.nominal c i| ≤ h := by
  have e : ∃ f, p.Accept c f := ⟨_,hf⟩
  rw [nominal,_root_.dite_eq_left e]
  exact p.close hf e.choose_spec i

variable {R : Type} [CommRing R] [Spectra R]

def Inside (i : Slot) (x : R) :=
  ∀ j, Zone (p.line j) x (p.cell j i).a (p.cell j i).b

variable {p} {x : R} {i : Slot}

lemma Inside.of_live {y : R} (hx : p.Inside i x)
    (v : ∀ L z, Live L y z → Live L x z) : p.Inside i y :=
  fun j => (hx j).of_live (v _)

variable [Spectral R]

lemma Inside.zero (p : Patch h T) (i) : p.Inside i (0 : R) :=
  fun _ => .zero _ _ _

lemma Inside.lo (hx : p.Inside i x) (b) : p.Inside i (lo b x) :=
  hx.of_live fun _ _ v => (Spectral.live_lo v).1

lemma Inside.upper (hx : p.Inside i x) (b) : p.Inside i (upper b x) :=
  hx.of_live fun _ _ v => (Spectral.live_upper v).1

lemma Inside.listen (hx : p.Inside i x) (I) : p.Inside i (listen I x) :=
  hx.of_live fun _ _ v => (live_listen v).1

lemma Inside.sub {y : R} (hx : p.Inside i x) (hy : p.Inside i y) :
    p.Inside i (x-y) :=
  fun j => (hx j).sub (hy j)
end Patch

namespace Fan

variable {W : Type} [CommRing W] {α : Type}
variable {s : Scene W α} {h T : ℝ}

def FitsPatch (s : Scene W α) (p : Patch h T) :=
  ∀ t ∈ s.tests, ∀ i a, p.Inside i (t (s.data i a))

private def Certs (s : Scene W α) (h T : ℝ) (i : Slot) :=
  Certificate s h T i (patchAxis (i,false)) (patchAxis (i,true))

private lemma pack (c : ∀ i, Certs s h T i) :
    ∃ p : Patch h T, FitsPatch s p := by
  choose l n a b A B ba bb wa wb sep using c
  let L (j : Auxiliary) := if j.2 then n j.1 else l j.1
  let C (j : Auxiliary) := if j.2 then B j.1 else A j.1
  have ax (j) : (L j).axis = patchAxis j := by
    rcases j with ⟨i,_|_⟩
    · exact a i
    · exact b i
  have bd (j i) : (C j i).bound T := by
    rcases j with ⟨k,_|_⟩
    · exact ba k i
    · exact bb k i
  refine ⟨⟨L,ax,C,bd,sep⟩,fun t ht i q j => ?_⟩
  rcases j with ⟨k,_|_⟩
  · exact wa k i t ht q
  · exact wb k i t ht q

private lemma Certs.keep {i j} (c : Certs s h T i)
    (ne : i ≠ j) (hp : 0 < T) {U} (e : T ≤ U) {t}
    (k : Away s t (patchAxis (j,false)) (patchAxis (j,true))) :
    Certs t h U i :=
  have p (x y) : patchAxis (i,x) ≠ patchAxis (j,y) :=
    patchAxis_injective.ne (by simp [ne])
  Certificate.keep c hp e (fun _ => k _ _ (p _ _) (p _ _))
    (fun _ => k _ _ (p _ _) (p _ _))

theorem Fit.patch [Shop W] [Fintype α] {M : Clock W} {D : α → ℝ} {d : ℕ}
    (f : Fit M D d s) (hh : 1 / M d ≤ h) :
    Spread M D d (d+125) s (fun t => ∃ p : Patch h (M (d+125)), FitsPatch t p) := by
  have ne (i) : patchAxis (i,false) ≠ patchAxis (i,true) :=
    patchAxis_injective.ne (by simp)
  have small {e} (he : d ≤ e) :=
    (one_div_le_one_div_of_le (M.pos d) (M.mono he)).trans hh
  refine (f.certificate 0 (ne 0) hh).bind (by omega) ?_
  rintro u fu ⟨-,c⟩
  refine (fu.certificate 1 (ne 1) (small (by omega))).bind (by omega) ?_
  rintro v fv ⟨o,c'⟩
  have c0 : Certs v h (M (d+83)) 0 :=
    Certs.keep c (by decide) (M.pos _) (M.mono (by omega)) o
  refine (fv.certificate 2 (ne 2) (small (by omega))).map ?_
  rintro t ⟨k,c''⟩
  apply pack
  intro i
  fin_cases i
  · exact c0.keep (by decide) (M.pos _) (M.mono (by omega)) k
  · exact Certs.keep c' (by decide) (M.pos _) (M.mono (by omega)) k
  · exact c''

end Fan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
