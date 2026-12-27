module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.DVR.Coins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Kappa
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineEval

/-!
# Propagating primitivity across the special fiber

For a system of four sections with quartic doubling law on the generic fiber,
once we detect that the quartics applied to the system are nonvanishing
*somewhere* on the special fiber, they are in fact nonvanishing everywhere.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.DVR

open CategoryTheory Function Common LineBundle IsLocalRing

variable {R : Type} [CommRing R] {X : Sch R} {L : LineBundle X}

def Shows (s : Fin 4 → L.Section) {A : Type} [CommRing A]
    {b : R →+* A} (x : X.pt b) (v : Fin 4 → A) : Prop :=
  ∃ e : (L.fiber x).Frame, ∀ i, e.coord ((s i).app x) = v i

namespace Shows

variable {s : Fin 4 → L.Section} {A B : Type} [CommRing A] [CommRing B]
  {b : R →+* A} {x : X.pt b} {v : Fin 4 → A}

lemma mul (h : Shows s x v) {c : A} (hc : IsUnit c) : Shows s x (c • v) := by
  obtain ⟨e, he⟩ := h
  use hc.unit⁻¹ • e
  intro i
  rw [LineMod.Frame.coord_smul, he, inv_inv]
  rfl

lemma ratio (h : Shows s x v) {w} (hw : Shows s x w) :
    ∃ c : A, IsUnit c ∧ c • v = w := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := hw
  use ↑((f.ratio e)⁻¹), Units.isUnit _
  funext i
  rw [Pi.smul_apply, smul_eq_mul, ← he, ← hf, ← LineMod.Frame.coord_smul,
    LineMod.Frame.ratio_smul]

lemma map (h : Shows s x v) {c : R →+* B} (f : A →+* B) (hf : f.comp b = c) :
    Shows s (X.map f hf x) (f ∘ v) := by
  obtain ⟨e, he⟩ := h
  use (L.map f hf rfl).frame e
  intro i
  rw [comp_apply, ← he, (L.map f hf rfl).coord, (s i).naturality]

lemma iso (h : Shows s x v) {M : LineBundle X} (d : L.Iso M)
    (t : Fin 4 → M.Section) (ht : ∀ i, d.sections (s i) = t i) :
    Shows t x v := by
  obtain ⟨e, he⟩ := h
  use e.map (d.app x)
  intro i
  rw [← ht]
  exact (e.coord_map _ _).trans (he i)

lemma exists_nonzero (h : Shows s x v) (nv : v ≠ 0) : ∃ i, (s i).app x ≠ 0 := by
  obtain ⟨e, he⟩ := h
  by_contra! z
  exact nv (funext fun i => by rw [← he, z, map_zero]; rfl)

lemma ne {A : Type} [Field A] {b : R →+* A} {x : X.pt b} {v}
    (h : Shows s x v) (hs : Generated s) : v ≠ 0 := by
  obtain ⟨e, he⟩ := h
  obtain ⟨i, hi⟩ := hs.field x
  intro hv
  exact hi (e.coord.injective (by rw [he, hv, map_zero]; rfl))

lemma of_generic [IsLocalRing A] {F : Type} [Field F] {c : R →+* F}
    (f : A →+* F) (hf : f.comp b = c) (inj : Injective f)
    (h : Shows s (X.map f hf x) (f ∘ v))
    (hv : residue A ∘ v ≠ 0)
    (hx : ∃ i, (s i).app (X.map (residue A) rfl x) ≠ 0) :
    Shows s x v := by
  let e : (L.fiber x).Frame := Classical.ofNonempty
  let w i := e.coord ((s i).app x)
  have hw : Shows s x w := ⟨e, fun _ => rfl⟩
  obtain ⟨i, hi⟩ := hx
  have hui : IsUnit (w i) := by
    obtain ⟨e', he'⟩ := hw.map (residue A) rfl
    by_contra hz
    exact hi (e'.coord.injective (by
      rw [he', comp_apply, map_zero]
      exact (residue_eq_zero_iff _).mpr hz))
  obtain ⟨d, -, he⟩ := (hw.map f hf).ratio h
  let r := v i * (↑(hui.unit⁻¹) : A)
  have hr : f r = d := by
    dsimp only [r]
    rw [map_mul, ← (show d * f (w i) = f (v i) from congrFun he i),
      mul_assoc, ← map_mul, hui.mul_val_inv, map_one, mul_one]
  have eq : r • w = v := funext fun j => inj (by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, hr]; exact congrFun he j)
  have hu : IsUnit r := by
    by_contra hz
    apply hv
    rw [← eq]
    funext j
    rw [comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, (residue_eq_zero_iff r).mpr hz, zero_mul]
    rfl
  rw [← eq]
  exact hw.mul hu

end Shows

def termSection (s : Fin 4 → L.Section) (m : Term) : (L ^ 4).Section :=
  ((((Section.const (m.c : R)).mul (s m.i)).mul
      (s m.j)).mul (s m.k)).mul (s m.l)

def valSections (s : Fin 4 → L.Section) : Quartic → (L ^ 4).Section :=
  fun q => q.foldr (fun m z => termSection s m + z) 0

lemma read_val (s : Fin 4 → L.Section) {S : Type} [CommRing S] {b : R →+* S}
    (u : L.Total b) (q : Quartic) :
    u.read (valSections s q) = value q (fun i => u.coord (s i)) := by
  induction q with
  | nil => exact map_zero u.read
  | cons m q ih =>
    change u.read (_ + valSections s q) = _
    rw [value_cons, map_add, ih]
    unfold termSection
    erw [u.read_mul (m := 3), u.read_mul (m := 2),
      u.read_mul (m := 1), u.read_mul (m := 0), u.read_const, map_intCast]

def rolls (s : Fin 4 → L.Section) (i : Fin 4) : (L ^ 4).Section :=
  valSections s (deltaForm i)

lemma Shows.delta {s : Fin 4 → L.Section} {S : Type} [CommRing S]
    {b : R →+* S} {x : X.pt b} {v : Fin 4 → S}
    (h : Shows s x v) : Shows (rolls s) x (δ v) := by
  obtain ⟨e, he⟩ := h
  rw [← funext he]
  exact ⟨_, fun i => read_val s ⟨x, e⟩ (deltaForm i)⟩

lemma value_mem {S : Type} [CommRing S] (J : Ideal S)
    {v : Fin 4 → S} (hv : ∀ i, v i ∈ J) (q : Quartic) :
    value q v ∈ J ^ 2 := by
  induction q with
  | nil => exact Ideal.zero_mem _
  | cons m q ih =>
    rw [value_cons, mul_assoc]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) ih
    rw [sq]
    exact Ideal.mul_mem_mul (hv _) (hv _)

theorem propagate [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (G : GS R) [G.IsSmooth] [G.GeomConnected] [G.FiniteType]
    [(G.bc (algebraMap R K)).IsAV]
    (d : G.space ⟶ G.space)
    {L : LineBundle G.space} (s : Fin 4 → L.Section)
    (h : ∀ {F : Type} [Field F] (f : K →+* F)
      (x : G.space.pt (f.comp (algebraMap R K))),
      ∃ v : Fin 4 → F, Shows s x v ∧ v ≠ 0 ∧
        Shows s (d.app _ x) (δ v) ∧ δ v ≠ 0)
    (ht : Survives (rolls s)) :
    Generated s ∧ Generated (rolls s) := by
  let t := fun i => (s i).pull d
  obtain ⟨e, c, hc⟩ := compare K G t _ (by
    intro F _ f x
    obtain ⟨v, hv, _, hd, hn⟩ := h f x
    obtain ⟨_, he⟩ := hv.delta
    obtain ⟨_, he'⟩ := hd
    exact ⟨_, hn, _, _, he', he⟩) ht
  have hg : Generated s := by
    apply dynamical K G
    · apply Generated.of_field
      intro F _ f x
      obtain ⟨v, hv, hn, _⟩ := h f x
      exact hv.exists_nonzero hn
    intro S _ b u J hu
    obtain ⟨w, hw⟩ := e.total.surjective (u.pow 4)
    use Total.ofPull d w
    intro i
    change w.coord (t i) ∈ _
    rw [← e.total_coord, hw, hc, Total.coord_smul]
    refine Ideal.mul_mem_left _ _ ?_
    change u.read (valSections s (deltaForm i)) ∈ _
    rw [read_val]
    exact value_mem J hu _
  refine ⟨hg, Generated.of_field _ fun {F} _ {f} x => ?_⟩
  obtain ⟨i, hi⟩ := hg.field (d.app _ x)
  refine ⟨i, fun hz => hi ((e.app x).injective ?_)⟩
  change (e.sections (t i)).app x = _
  rw [hc, map_zero]
  exact show f c • _ = _ by rw [hz, smul_zero]

/-! ### Detecting a surviving roll on an open of the pair chart -/

open BSDSpec.P8.VII Polynomial

def strike (p q : Cpt R) : Fin 4 → R :=
  let s := p.x + q.x
  let t := p.x * q.x
  let d := s^2 - 4*t
  ![d, d*s, d*t, 2+s+2*t+s*t+s*t^2-2*p.y*q.y]

lemma strike_map (p q : Cpt R) {S : Type} [CommRing S] (f : R →+* S) :
    strike (p.map f) (q.map f) = f ∘ strike p q := by
  funext i; fin_cases i <;> simp [strike, Cpt.map, map_ofNat]

lemma strike_zero (p q : Cpt R) : strike p q 0 = (p.x-q.x)^2 := by
  simp [strike]; ring

lemma strike_eq {F : Type} [Field F] [CharZero F]
    (p q : Cpt F) (ne : p.x ≠ q.x) :
    strike p q = (p.x-q.x)^2 • κ (onePt p + onePt q) := by
  have nz := sub_ne_zero.mpr ne
  let a := (p.y - q.y)/(p.x - q.x)
  have ha : (p.x-q.x)*a = p.y-q.y := mul_div_cancel₀ _ nz
  let b := p.y - a*p.x
  have hp : (PairPt.lin a b).eval p.x = p.y := by simp [PairPt.lin, b]
  have hq : (PairPt.lin a b).eval q.x = q.y := by
    simp [PairPt.lin, b]; linear_combination -ha
  have hquad : PairPt.quad (p.x+q.x) (p.x*q.x) =
      (Polynomial.X - C p.x) * (Polynomial.X - C q.x) := by
    simp [PairPt.quad]; ring
  let r : PairPt F := ⟨p.x+q.x, p.x*q.x, a, b, by
    rw [hquad]
    apply (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr nz)).mul_dvd
    · simp [dvd_iff_isRoot, IsRoot, hp, p.eqn]
    · simp [dvd_iff_isRoot, IsRoot, hq, q.eqn]⟩
  have hr : rep r = onePt p + onePt q := by
    have h : r.u = _ := hquad
    rw [rep, h, J.α.rep_mul _ (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))]
    exact congrArg₂ _ (J.α.rep_linear _ p hp) (J.α.rep_linear _ q hq)
  rw [← hr, κ_rep]
  funext i
  fin_cases i <;> simp [strike, mainVec, r, fourth]
  · ring
  · left; ring
  · left; ring
  · have ep := p.eqn
    have eq := q.eqn
    simp [quintic] at ep eq
    have h := congrArg (· ^ 2) ha
    linear_combination -h - ep - eq

lemma sample (i : R) (hi : i^2 = -1) :
    δ ![1, -1, 0, 1-2*i] 0 = -72*i ∧ δ ![1, -1, 0, 1-2*i] 3 = -15+136*i := by
  simp [δ, deltaForm]
  constructor <;> ring_nf
  · linear_combination (64-32*i)*hi
  · linear_combination (16*i^2-32*i-32)*hi

lemma certificate (i : R) (hi : i^2 = -1) (p q : Cpt R)
    (hx : p.x = 0) (hy : p.y = 1) (hx' : q.x = -1) (hy' : q.y = i) :
    -260*i*δ (strike p q) 0 + (-15-136*i)*δ (strike p q) 3 = 1 := by
  have v : strike p q = ![1, -1, 0, 1-2*i] := by
    simp [strike, hx, hy, hx', hy']
    ring
  rw [v, (sample i hi).1, (sample i hi).2]
  linear_combination 224*hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.DVR
