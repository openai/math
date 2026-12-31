module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Shoal
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Spin

/-!
# Frobenius contact criterion for matched resonance
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter

def noteAt (S : Finset (Place ℚ)) (Δ : ℝ) : Place ℚ → ℤ := by
  classical
  exact fun
    | .infinite _ => 0
    | .finite u =>
      if u.toPlace ∈ S then 0
      else if h : ∃ k : ℤ, |Δ - k*u.toPlace.period| ≤ 1/2 then
        u.q ^ h.choose.toNat else 0

lemma noteAt_zero {S : Finset (Place ℚ)} (Δ) {v} (h : v ∈ S) :
    noteAt S Δ v = 0 := by
  cases v <;> simp [noteAt,h]

lemma noteAt_finite {S : Finset (Place ℚ)} {Δ} {u : FinPlace ℚ}
    (h : u.toPlace ∈ shore Δ) (n : u.toPlace ∉ S) :
    ∃ j : ℕ, |Δ - j*u.toPlace.period| ≤ 1/2 ∧ noteAt S Δ u.toPlace = u.q ^ j := by
  have pe := Place.finite_period_pos u
  obtain ⟨d,r⟩ := h
  have k := r.resolve_left pe.ne'
  have p := k.choose_spec
  refine ⟨k.choose.toNat,?_,by simp only [noteAt,ite_eq_right n,dite_eq_left k]⟩
  have pc : (0:ℝ) < k.choose := pos_of_mul_pos_left (by linarith [(abs_le.mp p).2]) pe.le
  rw [show (k.choose.toNat:ℝ) = (k.choose:ℝ) by
    exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast pc.le : 0 ≤ k.choose)]
  exact p

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]

namespace Whistle
variable {S : Finset (Place ℚ)} {k c : ℝ} {f : Flint K} {g : Gauge K} {l h H : ℝ}
    (w : Whistle S k c f g l h H)
    {x y : ℕ}

abbrev note (v : w.Shore) := noteAt S (gap f l h) v

include w in
lemma nn (pos : 0 < k) (x y) : 0 ≤ Curl.fee S k x y f g :=
  add_nonneg (toll_nn x (mul_nonneg pos.le f.pos.le))
    (toll_nn y w.toGlare.pos.le)

abbrev sub (x y) (v : w.Shore) := Set.subset_insert (w.reef x v) (Curl.cuts x y f g)

variable {E : Point}

def OnNote (pos : 0 < k) (D : Day K E) (x y : ℕ) (v : w.Shore) (m : ℕ) : Prop :=
  (Curl.op S k x y f g D c m).cut (w.sub x y v) =
    w.note v •
      (((D.beam y g.δ (Curl.cuts x y f g)).op m).pay (w.nn pos x y)).cut (w.sub x y v)

end Whistle

variable {E : Point}

/-- Single-reed wind criterion. -/
def Twirl (D : Day K E) (S : Finset (Place ℚ)) (k : ℝ) : Prop :=
  ∀ ⦃c f g l h H⦄ (w : Whistle S k c f g l h H),
    ∀ pos ⦃x y⦄, x ≠ y → 0 < f.e → ∀ v m, w.OnNote pos D x y v m

variable {S : Finset (Place ℚ)} {k c : ℝ} {x y : ℕ} {d : Paint K}
  {T : Zoom E} {L : Fabric T.target.R (Paint K)} {D D' : Day K E}
  {M : Mallet T L D.scalar} {M' : Mallet T L D'.scalar}

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {q : Floor K}

namespace Whistle
variable {f : Flint K} {g : Gauge K} {l h H : ℝ} (w : Whistle S k c f g l h H)
variable (n : x ≠ y) (era : Pixel.EraAPI K) (lo : q.P.Deck q.b L)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
include w in
lemma up (pos : 0 < k) (x y d) :
    f.inputD S k x y d ≤ Curl.endD S x y f g d :=
  (le_add_of_nonneg_right (w.nn pos x y)).trans (Curl.pay S k x y f g d)

@[no_expose]
def tune (n : x ≠ y) (era : Pixel.EraAPI K) (lo : q.P.Deck q.b L)
    (pos : 0 < k) (z : f.Seed S k x y T L d) :=
  (w.pierce n lo.toWeft (g.outD S y d)).δ
    (((L.up _ (w.up pos x y d)).H 0)
      ((w.prism era n lo.loom.covered lo.toWeft).swirl w.note (Curl.seed S k x y f g z)))

lemma formula (m : M.Aligned) (a : Dawn D q k) (tw : Twirl D S k)
    (live : 0 < f.e) (z) :
    g.read S x y D c ∅ d (f.gen S k x y M c d z) =
      shine M y g.δ _ _ 1 (w.tune n era lo a.pos z) := by
  have cx := a.bulb x w.src
  have cy := a.bulb y w.toGlare.pos.le
  have b : Bits (Curl.cuts x y f g) :=
    (Bits.empty.insert (seam_nonneg w.sash.nonneg)).insert (seam_nonneg f.sash.nonneg)
  have hit : Hits (Curl.tgt x y g) (f.mark x y) := by
    simpa [Curl.tgt,Gauge.cuts] using
      Hits.apart n w.live live w.sash.compact f.sash.compact w.apart.symm
  rw [Curl.read_gen _ _ _ _ _ _ m b
      (fun _ => w.pierce n (cx.weft _) _)
      (fun _ => w.pierce n (cy.weft _) _),
    tune, ← spike_shine m hit _ (fun _ => w.pierce n (a.base.weft _) _)
      (fun _ => w.pierce n (cy.weft _) _)]
  apply congrArg
  rw [shine_run]
  exact (w.prism era n lo.loom.covered lo.toWeft).wind_turn w.note m b
    (fun _ => w.prism era n (cy.woven _).covered (cy.weft _)) _ _ (w.nn a.pos x y)
    (fun _ v => tw w a.pos n live v _) _ _ _

end Whistle

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma spark_zero (s : Spark L S k x y c d) (h : s.f.e = 0) : s.burn M = 0 := by
  have g : L.Guard (s.f.cuts x y) 0 :=
    L.guard_mem (by simp [Flint.cuts,Flint.mark,h]) le_rfl
  have z : s.seed = 0 := by
    generalize s.seed = v
    obtain ⟨w,p,r,rfl⟩ := DC.exists_cls _ v
    exact (DC.cls_eq_zero _ p r).mpr ⟨0,by
      rw [map_zero]
      exact ((L.up_self _ _ w).symm.trans (g.zero le_rfl (add_zero _).le w)).symm⟩
  rw [Spark.burn,z,map_zero]

lemma hears_of_twirl (era : Pixel.EraAPI K) (lo : q.P.Deck q.b L)
    (m : M.Aligned) (m' : M'.Aligned)
    (a : Dawn D q k) (a' : Dawn D' q k)
    (tw : Twirl D S k) (tw' : Twirl D' S k) :
    Hears M M' S k := by
  intro x y c d n s r rc
  refine (whistle S k s.short s.affordable rc).imp ?_
  rintro g ⟨_,_,_,w⟩
  rcases s.f.sash.nonneg.eq_or_lt with h | live
  · refine ⟨0,?_,?_⟩ <;> rw [spark_zero _ h.symm,map_zero,map_zero]
  exact ⟨_,w.formula n era lo m a tw live s.seed,w.formula n era lo m' a' tw' live s.seed⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
