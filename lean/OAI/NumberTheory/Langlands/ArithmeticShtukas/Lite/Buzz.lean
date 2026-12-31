module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Spike
public import OAI.NumberTheory.Langlands.UltraFunctional
import OAI.NumberTheory.Langlands.BUP.Matches.BandUltra
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Lite: sample through bounded ultraproduct

`Peg` is a warm wire match across a sample arrow into BUP. If it ticks
(play matches through it) and spans the sensor spokes, we hear the spike:
the column cone also matches. This works via a spokes diagram in the raw
pre category. Thus for compatible uniformly capped charges, the score
converges across the sample arrow.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open CategoryTheory
open DG Filter Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    {K : BUP U C} {P : BUP.Prices C} {y : ∀ i, (C i).triCat → ℂ} {k : ℝ}

section
variable [BUP.Law] [U.CI] (m : K.MatchesNow P)
  (hy : ∀ᶠ i in U.f, (P i).Capped (y i) k)
include m hy

lemma descends : K.Descends y :=
  m.descends (k := k) (hy.mono fun _ h => h.charge) (hy.mono fun _ h => h.bound)

lemma functional_cap : (K.nowPrice P m.priced).Capped (K.functional y) k :=
  let d := descends m hy
  ⟨d.isCharge, hy.exists.choose_spec.nn, d.bound m (hy.mono fun _ h => h.bound)⟩

lemma measure_bup (x : K.pre.Obj) :
    Tendsto (fun i => SSP.measure (P i) (y i) (x.1 i)) U.f
      (𝓝 (SSP.measure (K.nowPrice P m.priced) (K.functional y) (K.ob x))) := by
  have hx := m.aligned_now x
  have d := descends m hy
  unfold SSP.measure
  refine (m.mass_limit hx).prodMk_nhds (tendsto_pi_nhds.mpr fun b => ?_)
  exact ((d.tendsto x).const_smul _).sub
    (m.tendsto_bandHigh (functional_cap m hy) hy (fun _ h => d.tendsto (m.run h)) hx _ _)
end

variable {S : TriCat.{0}} (F : S ⥤ K.cat.triCat)

structure Peg (W : S) (V : ∀ i, (C i).triCat) where
  w : K.pre.Obj
  top : F.obj W ≅ K.q.h.obj w
  good : I → Prop
  evt : ∀ᶠ i in U.f, good i
  side (i) (h : good i) : (K.eval i).h.obj w ≅ V i

variable {F} {W : S} {V : ∀ i, (C i).triCat}

def Peg.Ticks (p : Peg F W V) (x : W ⟶ W) (z : ∀ i, V i ⟶ V i) : Prop :=
  ∃ a : p.w ⟶ p.w,
    F.map x ≫ p.top.hom = p.top.hom ≫ K.q.h.map a ∧
    ∀ᶠ i in U.f, ∀ h : p.good i,
      (K.eval i).h.map a ≫ (p.side i h).hom = (p.side i h).hom ≫ z i

def Peg.Spans (p : Peg F W V) {J : S} {L : ∀ i, (C i).triCat}
    (u : W ⟶ J) (v : ∀ i, V i ⟶ L i) : Prop :=
  ∃ (j : K.pre.Obj) (b : p.w ⟶ j),
    (∃ e : F.obj J ≅ K.q.h.obj j, F.map u ≫ e.hom = p.top.hom ≫ K.q.h.map b) ∧
    ∀ᶠ i in U.f, ∀ h : p.good i,
      ∃ e : (K.eval i).h.obj j ≅ L i,
        (K.eval i).h.map b ≫ e.hom = (p.side i h).hom ≫ v i

variable (F)

/-- Realized sample object match in BUP. -/
def Hears (X : S) (T : ∀ i, (C i).triCat) : Prop :=
  ∃ s : K.pre.Obj, Nonempty (F.obj X ≅ K.q.h.obj s) ∧
    ∀ᶠ i in U.f, Nonempty ((K.eval i).h.obj s ≅ T i)

variable {F} {Λ : Type} [Finite Λ]

theorem Peg.hears [Stable K.pre] (p : Peg F W V) (f : TriCat.Exact F)
    {A : Spokes Λ W} {B : ∀ i, Spokes Λ (V i)}
    (s : ∀ l, p.Spans (A.u l) (fun i => (B i).u l))
    {x : Λ → (W ⟶ W)} {z : ∀ i, Λ → (V i ⟶ V i)}
    (t : ∀ l, p.Ticks (x l) (fun i => z i l)) :
    Hears F (A.spike x) (fun i => (B i).spike (z i)) := by
  choose j b hb hs using s
  choose a ha ht using t
  let R : Spokes Λ (C := K.pre.triCat) p.w := ⟨j, b⟩
  refine ⟨R.spike a, ?_, ?_⟩
  · let M : Spokes Λ (C := K.cat.triCat) (K.q.h.obj p.w) :=
      ⟨fun l => K.q.h.obj (j l), fun l => K.q.h.map (b l)⟩
    let m := fun l => K.q.h.map (a l)
    have h : A.Follows M F p.top := hb
    have r : R.Follows M K.q.h (.refl _) := by
      intro l
      refine ⟨.refl _, ?_⟩
      simp
      rfl
    obtain ⟨e⟩ := h.spike f (y := m) ha
    obtain ⟨g⟩ := r.spike K.q.exact (x := a) (y := m) (by simp [m])
    exact ⟨e ≪≫ g.symm⟩
  · filter_upwards [p.evt, eventually_all.mpr hs, eventually_all.mpr ht] with i gi si ti
    have c : R.Follows (B i) (K.eval i).h (p.side i gi) := fun l => si l gi
    exact c.spike (K.eval i).exact fun l => ti l gi

theorem Hears.measure [BUP.Law] [U.CI] {X : S} {T : ∀ i, (C i).triCat} (h : Hears F X T)
    {Q : Price S} {z : S → ℂ} (m : K.MatchesNow P)
    (d : Q.Display (K.nowPrice P m.priced) F)
    (hy : ∀ᶠ i in U.f, (P i).Capped (y i) k) (r : ∀ a, K.functional y (F.obj a) = z a) :
    Tendsto (fun i => SSP.measure (P i) (y i) (T i)) U.f (𝓝 (SSP.measure Q z X)) := by
  obtain ⟨s, ⟨e⟩, g⟩ := h
  rw [← measure_display d (functional_cap m hy).charge r e]
  exact (measure_bup m hy s).congr' (by
    filter_upwards [g, hy] with i gi hi
    exact measure_iso hi.charge gi.some)
