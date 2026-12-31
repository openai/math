module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.Glyph
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.Streamer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Single
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Regalia
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Wire.Warranty
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.PiRank
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Iso
import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Harbor

/-!
# Lower bound before saturation

Read toward the end of the file:

* `ChimeIn` (key input to both lower and stable in our reconstruction,
  changed model).
* `chimeIn_of` uses `Streamer` and `Conduct` as hypotheses here
  (see `LowerClosure` for the activation).
* `ChimeIn.lower` gives a lower bound on rank of *packet* solutions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX

set_option autoImplicit false

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

/-!
## Supply of columns for stable form

Some mono/rank lemmas.

`Supply` is how we get to both the rank lower bound and `Stable`.
We will use paired marker columns to obtain the injection from copies
of the scalar wire; to rebatch it to start instead with copies of
the elliptic wire we'll use `Supply.pairs`.
-/

section
open Scale Palace Function
open scoped ENNReal

variable {E : Point} {V W : Type} [AddCommGroup V] [Module E.R V]
  [AddCommGroup W] [Module E.R W]

section

variable (Ω : Zoom E)
  (X : ACloud E V) (Y : ACloud E W)
  (f : X.tame →ₗ[E.R] Y.tame)

include Ω in
theorem rank_le_of_mono (hx : X.rank ≠ ⊤) (mono : Injective f) : X.rank ≤ Y.rank := by
  by_cases h : Y.rank = ⊤
  · rw [h]; exact le_top
  exact (injective_temp Ω Y X f h hx mono).1

theorem rank_powers {ι : Type} [Fintype ι] (e : (ι → X.tame) ≃ₗ[E.R] Y.tame) :
    Y.rank = Fintype.card ι * X.rank := by
  rw [← ACloud.rank_congr (ACloud.pi fun _ : ι => X) Y ((ACloud.piFinite _).trans e)]
  simp [ACloud.pi_rank]

include Ω in
theorem rank_card_le {ι : Type} [Fintype ι] (g : (ι → X.tame) →ₗ[E.R] Y.tame)
    (hx : X.rank = 1) (hg : Injective g) : ↑(Fintype.card ι) ≤ Y.rank := by
  let A (_ : ι) := X
  let a := ACloud.piFinite A
  have rk : (ACloud.pi A).rank = ↑(Fintype.card ι) := by
    simp [A, ACloud.pi_rank, hx]
  rw [← rk]
  exact rank_le_of_mono Ω _ _ (g ∘ₗ a.toLinearMap) (by rw [rk]; exact ENNReal.natCast_ne_top _)
    (hg.comp a.injective)

theorem copies_rank (m) : (copies X m).rank = (m:ℝ≥0∞) * 2 * X.rank := by
  simp [copies, ACloud.pi_rank]

end

/-- Actual mono from m complexified wires, respecting complex structures. -/
def Supply (X : ACloud E V) (j : X.tame →ₗ[E.R] X.tame) (L : ACloud E W) (m : ℕ) : Prop :=
  ∃ f : (Fin m × Bool → L.tame) →ₗ[E.R] X.tame,
    Injective f ∧ Rotates quarter j f

namespace Supply

variable {X : ACloud E V} {j : X.tame →ₗ[E.R] X.tame} {L : ACloud E W} {m : ℕ}

theorem supplies (h : Supply X j L m) :
    ∃ g : (copies L m).tame →ₗ[E.R] X.tame, Injective g ∧
      Rotates quarter j (g ∘ₗ (ACloud.piFinite _).symm.toLinearMap) := by
  obtain ⟨f,hf,r⟩ := h
  exact ⟨f ∘ₗ (ACloud.piFinite _).toLinearMap, hf.comp (ACloud.piFinite _).injective, r⟩

theorem scalar_lower (h : Supply X j L (2*m)) (Ω : Zoom E) (hL : L.rank = 1) :
    ↑(4*m : ℕ) ≤ X.rank := by
  obtain ⟨g,hg,_⟩ := h
  have e : Fintype.card (Fin (2*m) × Bool) = 4*m := by simp; omega
  rw [← e]
  exact rank_card_le Ω _ _ g hL hg

variable {W' : Type} [AddCommGroup W'] [Module E.R W'] {Y : ACloud E W'}

/-- Rebatch by a change of wires. -/
theorem pairs (h : Supply X j L (2*m)) (β : Y.tame ≃ₗ[E.R] L.tame × L.tame) :
    Supply X j Y m := by
  obtain ⟨f,hf,r⟩ := h
  let read : Bool → (Y.tame →ₗ[E.R] L.tame)
    | false => LinearMap.fst .. ∘ₗ β.toLinearMap
    | true => LinearMap.snd .. ∘ₗ β.toLinearMap
  let rel : Fin (2*m) ≃ Bool × Fin m := Fintype.equivOfCardEq (by simp)
  let g : (Fin m × Bool → Y.tame) →ₗ[E.R] (Fin (2*m) × Bool → L.tame) :=
    LinearMap.pi fun i => read (rel i.1).1 ∘ₗ LinearMap.proj ((rel i.1).2,i.2)
  refine ⟨f ∘ₗ g, hf.comp ?_, ?_⟩
  · intro u v e
    have hit (i) (p) (b) : read p (u (i,b)) = read p (v (i,b)) := by
      obtain ⟨k,hk⟩ := rel.surjective (p,i)
      have key : read (rel k).1 (u ((rel k).2,b)) = read (rel k).1 (v ((rel k).2,b)) :=
        congrFun e (k,b)
      rwa [hk] at key
    funext ⟨i,b⟩
    exact β.injective (Prod.ext (hit i false b) (hit i true b))
  · intro u
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← r]
    apply congrArg f
    funext ⟨i,b⟩
    cases b
    · exact (read (rel i).1).map_neg _
    · rfl

end Supply

end

/-!
## Rank lower bound on solutions, before arithmetic determination

`Threshold` links `Supply` to coefficient action; we prove this
condition attainable using paired marker columns. We thus get the
raw rank lower bound 4m for a single mode; also a lower bound for
the packet via actual assembly.
-/

section

open Studio Gait Palace
open scoped NNReal ENNReal

attribute [local instance] ACloud.real

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment}
  {I J : Type} [Fintype I] [Fintype J]

open Scale Pendulum

variable (B : Braid D dye) (T : TanShift D.E)

/-- At baseline. -/
abbrev solutions (r : Echo.Radar K I) (A : Finset ℕ) :=
  (family B T r (D.baseline r.S)).auditorium A

/-- Mode with access by paired marker columns. -/
def Threshold (M : Matrix I I ℝ) (r : Echo.Radar K I) (m : ℕ) (A : Finset ℕ) : Prop :=
  ∃ (good : Legal (D.baseline r.S) D.b r.S A) (j : Spin (family B T r) D.b r.S),
    Turn B T M j ∧
    Supply (solutions B T r A) (j _ _ good) (B.keys.cloud T 0) (2*m)

variable {B T} {M : Matrix I I ℝ} {m : ℕ} {A : Finset ℕ}

section
variable {r : Echo.Radar K I}

theorem threshold [DecidableEq I] {d : Type} {y : Fin (2*m) × Bool → Bard K d I}
    (good : Legal (D.baseline r.S) D.b r.S A)
    (act : Conduct B T r.R r.S r.X r.X)
    (inter : ∀ z, r.X z * M = M * r.X z) (sq : M * M = -1)
    (mates : ∀ i, Bard.Mates M (y (i,false)) (y (i,true)))
    (played : Played (B.keys.cloud T 0).tame ((D.baseline r.S).chord B T r A) y) :
    Threshold B T M r m A := by
  obtain ⟨j,it⟩ := Conduct.spin B T (r := r) act inter sq
  obtain ⟨f,hf,w⟩ := played
  exact ⟨good,j,it,f,hf,w.rotates ((D.baseline r.S).chord_injective ..) sq (it _ _ good).1 mates⟩

theorem Threshold.lower (h : Threshold B T M r m A)
    (Ω : Zoom T.target) (hL : (B.keys.cloud T 0).rank = 1) :
    ↑(4*m : ℕ) ≤ (solutions B T r A).rank := by
  obtain ⟨_,_,_,supply⟩ := h
  exact supply.scalar_lower Ω hL

end

variable {R : Rates K} {S : Finset (Place ℚ)}
  {X : TimeGroup K → Matrix I I ℝ} {Y : TimeGroup K → Matrix J J ℝ} {n : ℕ}
  {ins : Fin n → Matrix J I ℝ} {test : Fin n → Matrix I J ℝ}

theorem assembly [DecidableEq I] [DecidableEq J]
    (act : Conduct B T R S X Y)
    (back : Conduct B T R S Y X)
    (hi : ∀ i z, Y z * ins i = ins i * X z)
    (ht : ∀ i z, X z * test i = test i * Y z)
    (split : ∀ i j, test i * ins j = if i = j then 1 else 0)
    (full : ∑ i, ins i * test i = 1) :
    Assembly B T R S X Y ins test := by
  refine ⟨act,back,hi,ht,?_⟩
  intro d gd A
  exact Palace.ensemble (d.chord_injective ..) (fun _ => d.chord_injective ..)
    split full (fun i => (act _ (hi i) d gd).2 A) (fun i => (back _ (ht i) d gd).2 A)

theorem Assembly.rank (h : Assembly B T R S X Y ins test) (gd : (D.baseline S).Plays D S)
    (A) :
    (solutions B T ⟨R, S, Y⟩ A).rank = n * (solutions B T ⟨R, S, X⟩ A).rank := by
  obtain ⟨e,_⟩ := h.2.2.2.2 _ gd A
  simpa only [Fintype.card_fin] using rank_powers (solutions B T ⟨R, S, X⟩ A)
    (solutions B T ⟨R, S, Y⟩ A) e

theorem Assembly.lower (h : Assembly B T R S X Y ins test)
    (Ω : Zoom T.target) (hL : (B.keys.cloud T 0).rank = 1)
    (t : Threshold B T M ⟨R, S, X⟩ m A) :
    ↑(n * (4*m)) ≤ (solutions B T ⟨R, S, Y⟩ A).rank := by
  have gd : (D.baseline S).Plays D S := by
    obtain ⟨g,_⟩ := t
    exact ⟨g.valid, g.base, g.stamp⟩
  rw [h.rank gd, Nat.cast_mul]
  exact mul_le_mul_right (t.lower Ω hL) _

end

/-!
## Attaining the threshold condition (no Jubilee yet)

`chimeIn_of` uses paired marker columns from the
arithmetic setting (`Single`); also assembles. In particular we
get a lower bound on raw rank of packet solutions.
-/

section

open Studio Gait Scale Crown Solo Fanfare
open scoped ENNReal

theorem warm {p : ℕ} [Fact p.Prime] {S : Finset (Place ℚ)} (safe : Armor.Safe p S) :
    (window S).Nonempty := by
  classical
  obtain ⟨v,hv⟩ := FinPlace.p_surjective (K := ℚ) ⟨p,Fact.out⟩
  have e := safe.prime v (congrArg Subtype.val hv)
  exact ⟨_, Finset.mem_erase.mpr ⟨(by intro h; cases h), e⟩⟩

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K}
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
  {B : Braid D dye} {T : TanShift D.E} {S : Finset (Place ℚ)}
  [PeriodRings] [LocalWDData]
  {p : ℕ} [Fact p.Prime]
  {Δ I d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype I] [DecidableEq I] [Fintype d]
  {c : Cargo K p Δ I d}
  {H : HilbRep (TimeGroup K)} {ι : QpBar p ≃+* ℂ} {V : FRep (QpBar p) (AbsGal ℚ)}
  {U : K → Matrix Δ Δ ℂ} {n : ℕ}
  {w : Solo.Word c n} {t : Toy 2} {u : Toy p} {r : ℕ}

/-- Key input to both rank arguments, in our arithmetic setting. -/
def ChimeIn (B : Braid D dye) (T : TanShift D.E) (R : Rates K) (S : Finset (Place ℚ))
    (w : Solo.Word c n) (A : Finset ℕ) : Prop :=
  Threshold B T (modeI Δ) (w.R.radar R S) w.order A ∧
  Assembly B T R S w.R.X c.R.X w.ins w.test

theorem chimeIn_of
    (stream : Streamer R)
    (pw : Powered R) (ch : Charged R W c.q S) (one : Single H ι V U w t u r)
    (song : Song B c.χ R)
    (sx : Sailing w.R c.q)
    (rx : w.R.rate = 1 / 2)
    (xx : Conduct B T R S w.R.X w.R.X)
    (xy : Conduct B T R S w.R.X c.R.X)
    (yx : Conduct B T R S c.R.X w.R.X)
    (safe : Armor.Safe p S) (a : Axes D.b) :
    ChimeIn B T R S w a.J := by
  refine ⟨?_, assembly xy yx one.ins_X one.test_X one.setup.split one.setup.full⟩
  obtain ⟨y,hy,mates⟩ := one.duet
  have valid := (D.baseline_plays (warm safe)).toValid
  exact threshold ⟨rfl,rfl,valid,le_trans (by decide : 2 ≤ 4) a.card.ge⟩ xx one.modeI_X modeI_sq
    mates (stream.play pw ch sx rx B T ⟨_,a.hx⟩ a.wide ⟨_,a.hz,a.bz⟩ valid (safe.arch _) c.χ song y hy)

omit [Fintype d] [PeriodRings] [LocalWDData] in
theorem ChimeIn.lower {A} (h : ChimeIn B T R S w A)
    (Ω : Zoom T.target) (hL : (B.keys.cloud T 0).rank = 1) :
    ↑(total w.mode) ≤ (solutions B T (c.R.radar R S) A).rank := by
  have eq : total w.mode = n * (4*w.order) := by
    change ∑ _ : Fin n, (4*w.order) = _
    simp
  rw [eq]
  exact h.2.lower Ω hL h.1

end

section

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  (D : Cadre K) {dye : D.Pigment} {B : Braid D dye} {T : TanShift D.E}

theorem vol_base : boxVol D.b (K := K) 0 = 1 := by
  simp [boxVol, boxWidth, max_eq_left (D.pos _).le, (D.pos _).ne']

variable {D}

theorem scalar_rank (h : Wire.Warranty B T) :
    (B.keys.cloud T 0).rank = 1 := by
  rw [h.simple.rank, vol_base]
  simp

theorem elliptic_rank (h : Wire.Warranty B T) :
    (B.cloud T 0).rank = 2 := by
  rw [h.elliptic.rank, vol_base]
  norm_num

end

section
open Studio Gait Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K}
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
  {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J] {rot : Rotor K p J}

/-- Plain scalar lower bound (no quarter turns needed). -/
theorem Streamer.lower (s : Streamer R)
    (pw : Powered R) (ch : Charged R W ℓ S) (sail : Sailing rot ℓ)
    (half : rot.rate = 1 / 2)
    (B : Braid D dye) (T : TanShift D.E) {A : Finset ℕ}
    (ne : A.Nonempty) (wide : ∀ x ∈ A, D.b x = 1) (more : ∃ z ∉ A, D.b z = 1)
    (valid : (D.baseline S).Valid) (arch : Place.infinite default ∈ S)
    {d : Type} [Fintype d] (χ : Chime K d) (song : Song B χ R)
    {H : Type} [Fintype H] (y : H → Bard K d J) (sound : Yoke.Sound y χ rot.U)
    (Ω : Zoom T.target) (hL : (B.keys.cloud T 0).rank = 1) :
    ↑(Fintype.card H) ≤ (solutions B T (rot.radar R S) A).rank := by
  obtain ⟨g,hg,_⟩ := s.play pw ch sail half B T ne wide more valid arch χ song y sound
  exact rank_card_le Ω _ _ g hL hg

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX
