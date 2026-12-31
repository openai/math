module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Choirmaster
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.OK.Fade

/-!
# Peering through the fog

To see that a tap is low (lies in some scale ball) on an edge slot,
we test after marking the edge, widening for free, and asking for a low
tap agreeing with the given tap on incidences of individual teeth and
mark cell pairs. The anchor lemma shows it agrees on the marked slot
itself after silencing the gap.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale
open Filter Lens Fabric
open scoped ENNReal

private theorem peer
    {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    {F : Fabric R T} {a : Dust F} (h : a.OK) {s : HR}
    {K L : Set T} (i : (a.fog s).Covers K L)
    {u} (m : (a.fog s).Monic L u) {d} {x : F.A} (hx : x ∈ (F.w d).space)
    {y} (hy : y ∈ (F.w (d+u)).space)
    (low : y ∈ (a.b s).space) (den : x - y ∈ (F.den L (d+u)).space) :
    (i.map d).f (((h.fade s K).diag d).f ((F.rf K d).f ⟨x,hx⟩)) = 0 := by
  rw [h.fade_rf,Covers.map_rf,← h.fade_rf]
  apply m.inj_add d
  let le : d ≤ d + u := le_add_of_nonneg_right m.nonneg
  have eq : (F.up L le).f ((F.rf L d).f ⟨x,hx⟩) = (F.rf L _).f ⟨y,hy⟩ := by
    rw [up_rf,← sub_eq_zero,← map_sub,rf_zero]
    exact den
  rw [map_zero,Op.diag,Op.post_apply,← Op.pre_apply _ le (add_zero _).le,eq]
  exact (h.fade_zero ..).mpr (h.rf_mem_ball low)

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]

/-- At each spot (lace cells meeting a trimmed tooth),
agree modulo the joint kernel. -/
def Folio.Near {P : Packets K} {E : Point} (S : Signed P E) (x y : ℕ)
    (c : Light.Comb K) (a b : Light.Lace K) (t : Paint K) (X Y : S.A) : Prop :=
  ∀ i j k, Light.Spots (a.cell j) (b.cell k) (c.F i) →
    Y - X ∈ Folio.joint S x y (a.pole j) (b.pole k) (c.F i) t

variable {R : Rates K}

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
variable {U : Raw P b T}
variable {a : Dust (U.F I)} {l : Line U I R}

local notation "bar₀" => P.hbar I b
local notation "sc₀" => hyperScore I K

namespace Entry
variable (p : Entry I K)

def Nearby (l : Line U I R) (q : Duo I K) (t : HD I K)
    (X Y : U.ambient I) : Prop :=
  ∀ᶠ ω in T.env, ∀ i,
    Folio.Near (l.pen _) p.x p.y (p.brush.c _ i)
      (q.a.lace q.u _ i) (q.b.lace q.u _ i)
      (reps t _ i) (T.rep X ω i) (T.rep Y ω i)

/-- The test: for each focused pair, when widened enough,
one can find a nearby low vector. -/
def MirrorsLow (l : Line U I R) (o : Opacity a) (s : HR) (t : HD I K) (X : U.ambient I) : Prop :=
  ∀ q, p.Aligned q → p.Clear q →
    ∀ t', t ≤ t' → t'.2 = t.2 → p.Spacious P b q.a.pole q.b.pole t' →
      (P.hbar I b).High (t'-q.A-q.B) →
      ∃ Y ∈ U.w t', Y ∈ o.low s ∧ p.Nearby l q t' X Y

variable {p} {t d : HD I K} {X Y : U.ambient I} {q : Duo I K}

theorem Nearby.spoiled (f : p.Nearby l q t X Y) (v : p.Valid R)
    (h : p.Spacious P b q.a.pole q.b.pole t) (x : X ∈ U.w t) (y : Y ∈ U.w t) :
    p.Spoiled l q.a.pole q.b.pole t (X-Y) := by
  unfold Nearby at f
  filter_upwards [f,U.mem_w.mp x,U.mem_w.mp y,T.rep_sub X Y,
    T.eventually v.2.ok,T.eventually h.room,T.eventually (((draw t).high P b).mp h.high),
    T.eventually q.a.draw_pole.eventually,T.eventually q.b.draw_pole.eventually]
    with ω f x y e ok r hi a b i
  specialize r i
  rw [a i,b i,← q.a.total_lace q.u,← q.b.total_lace q.u] at r ⊢
  rw [e,Pi.sub_apply]
  exact Folio.anchor (l.signed _) l.glue v.1 (hi i).1 (ok i).1
    (v := fun _ => T.rep X ω i)
    ⟨(lt_add_of_pos_left _ one_pos).trans r.1,(lt_add_of_pos_left _ one_pos).trans r.2⟩
    ⟨x i,fun _ => by rw [sub_self]; exact zero_mem _⟩ (y i) (f i)

theorem MirrorsLow.ball {o : Opacity a} {s : HR}
    (f : p.MirrorsLow l o s t X)
    (v : p.Valid R) (r : p.Ready a) (foot : (a.fog s).Covered) (api : FocusAPI K)
    {m} {j : Dot m} (e : d + (sc₀).bill j = t)
    (hi : (bar₀).High t) (x : X ∈ U.w t) :
    ((U.F I).rf {p.wall} d).f ⟨_,U.tap_mem l.seed e hi x⟩ ∈
      (r.good.toOK.ball _ _).b s := by
  have := l.finiteI
  obtain ⟨mesh,c⟩ := (v.eventually_clear api).exists
  rw [← r.good.toOK.fade_zero]
  apply r.fog mesh s
  rintro _ ⟨q,a,me,rfl⟩ i
  obtain ⟨u,w,h,g⟩ := v.widen P b a l.seed.ok hi
  have le : t ≤ t + u := le_add_of_nonneg_right w.nonneg
  obtain ⟨Y,y,low,near⟩ := f q a (c q me) _ le (by simp [w.rect]) h g
  have e' : d+u+(sc₀).bill j = t+u := by rw [add_right_comm,e]
  apply peer _ i ((w.waive foot).cut (p.cuts_subset q)).monic _ (U.tap_mem l.seed e' h.high y)
  · rwa [o.warp_eq,Envelope.tap_warp]
  · rw [← map_sub]
    exact (near.spoiled v h (l.mono hi h.high le x) y).den v h (v.clearBill q)
      q.a.pole_nonneg q.b.pole_nonneg e'
      (Set.mem_insert _ _)
      (by rw [← a.1]; exact p.cuts_subset q (Set.mem_insert _ _))
      (by rw [← a.2]; exact p.cuts_subset q (Set.mem_insert_of_mem _ rfl))

end Entry
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
