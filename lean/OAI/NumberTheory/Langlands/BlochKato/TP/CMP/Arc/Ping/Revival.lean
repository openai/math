module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Arc.Ping

/-!
# Recovering an uncut nominal value at each color
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Arc.Ping

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} {J : Spine S}
variable {i j : ℕ} {X Y : Test}
variable {N : Level} {P : Finset VPlace} {B : ℝ} {M : Coef}
variable (p : Ping J N P B M)

include p in
lemma place : Nonempty ↥P := ⟨⟨_,p.sc.arch (Classical.arbitrary _)⟩⟩

variable (h : Edge X i j)

/-- A slot representative for the discrepancy. -/
structure Buoy (x : ((S.F M).w 0).space) : Prop where
  cycle : ((S.F M).rf (X.cut K) 0).f x ∈ ((S.F M).slot _ 0).cycles 0
  passes : ∃ z, (∀ v : P, (J.curve M X).ev v z = p.gap h v) ∧
    J.stamp M X z = ((J.port M X).emb 0).f (((S.F M).rf _ 0).f x)

lemma buoy (ne : i ≠ j) (short : X.Short B) (g)
    (gray : ∀ φ ∈ X.labels, chip N (φ i * (φ j)⁻¹) = chip N g) :
    ∃ x, p.Buoy h x := by
  obtain ⟨z,m,t⟩ := p.regular h ne short g gray
  obtain ⟨l,r⟩ := J.low_exists M X 0 (by simp)
  obtain ⟨⟨y,u⟩,e⟩ := l.surjective ⟨z,m⟩
  obtain ⟨x,rfl⟩ := (S.F M).rf_surj _ _ y
  refine ⟨x,u,z,t,?_⟩
  simpa [e] using r ⟨_,u⟩

lemma buoy_res (k : Edge Y i j) (l : X ≤ Y) {x y}
    (a : p.Buoy h x) (b : p.Buoy k y) :
    ((S.F M).rf (X.cut K) 0).f y = ((S.F M).rf (X.cut K) 0).f x := by
  obtain ⟨z,t,r⟩ := a.passes
  obtain ⟨w,u,s⟩ := b.passes
  have e : (J.thin M l).glob w = z := by
    obtain ⟨v⟩ := p.place
    apply (J.on M X).good.inj v
    rw [← Curve.Hom.comm,u,t,p.thin_gap h]
  apply (J.port M X).inj .zero
  rw [← r,← e,← (J.sync_plain M l).stamp,s,J.fits_plain M l .zero _]
  rfl

lemma buoy_nom {x} (a : p.Buoy h x) (y : (S.F M).W 0)
    (e : ((S.F M).rf (X.cut K) 0).f ⟨y.val,y.property.1⟩ = ((S.F M).rf (X.cut K) 0).f x)
    (v : P) :
    p.gap h v = J.note M X v y := by
  obtain ⟨z,t,r⟩ := a.passes
  have k : z = J.nom M X y := by
    apply (J.on M X).mono
    rw [r,J.opens,← e]
    rfl
  rw [← t,k]
  rfl

variable (ne : i ≠ j) (u : Chip N)

include ne in
lemma pinwheel (hinge : S.P.Hinge (cask K N) (back K u) B)
    (cross : Mast.Cross (S.F M) i j) :
    ∃ δ > 0, ∃ y : S.nominal.val M, ∀ w : Win, w.Short δ → ∀ v : P,
      p.gap (oarEdge i j (wheel u) w) v = J.note M _ v y := by
  let t (a : Bottle K u B) := oarEdge i j (wheel u) (glass a)
  choose x a using fun d => p.buoy (t d) ne (oar_short ne (glass_short d)) u.out
    (fun φ m => ((wheel_Labels _ ne φ).mp m).trans (Quotient.out_eq u).symm)
  let s : Mast (S.F M) i j (cask K N) (back K u) B :=
    ⟨x,fun d => by rw [← in_cut ne d]; exact (a d).cycle,fun c d l => by
      have e := p.buoy_res (t c) (t d) (oar_mono ne (fun _ => l _)) (a c) (a d)
      rw [in_cut ne] at e
      exact (Arc.gap (seam_nonneg c.property.1.nonneg) ..).mp e⟩
  obtain ⟨δ,r,y,m,f⟩ := s.float (p.live.r.loom M).toAligned ne hinge cross
  refine ⟨min δ B,lt_min r p.sc.pos,⟨y,m⟩,fun w hw v => ?_⟩
  obtain ⟨d,rfl⟩ := fill K u (hw.mono (min_le_right ..))
  have l : d.val.Short δ := by
    rw [← in_glass d]
    exact tint_short K _ (hw.mono (min_le_left ..))
  apply p.buoy_nom (t d) (a d)
  rw [in_cut ne]
  exact (Arc.gap (seam_nonneg d.property.1.nonneg) ..).mpr (f d l)

def answer (N : Level) {α : Type} (y : Chip N → α) (g : AbsGal ℚ) := y (chip N g)
lemma answer_lc {α : Type} (y : Chip N → α) : IsLocallyConstant (answer N y) := (chip_lc N).comp _

/-- The Laurent discrepancy equals the showing from the paired answers, on a test. -/
def Tuned (y : Chip N → S.nominal.val M) :=
  ∀ v : P, p.gap h v = p.whistle h v (answer N y)

lemma tune_res (k : Edge Y i j) (l : X ≤ Y) (y) (t : p.Tuned k y) : p.Tuned h y :=
  fun v => by rw [← p.whistle_res h k l v (answer_lc y),←t,p.gap_res h]

include ne in
theorem tiny_tune (hinge : ∀ g, S.P.Hinge (cask K N) g B)
    (cross : Mast.Cross (S.F M) i j) :
    ∃ δ > 0, ∃ y, ∀ w : Win, w.Short δ → p.Tuned (oarEdge i j ⊤ w) y := by
  choose r a y t using fun u => p.pinwheel ne u (hinge _) cross
  obtain ⟨u,l⟩ := Finite.exists_min r
  refine ⟨_,a u,y,fun w hw v => ?_⟩
  apply Album.Shows.unique _ p.live.op.toBasic (p.whistle_at _ v (answer_lc y))
  intro φ
  let c := chip N (φ i * (φ j)⁻¹)
  have q : (oar i j (wheel c) w).Patch (oar i j ⊤ w) := ⟨rfl,fun _ _ _ _ => trivial⟩
  have m : φ ∈ (oar i j (wheel c) w).labels := (wheel_Labels _ ne φ).mpr rfl
  change _ - J.note M _ v (y c) ∈ J.shade M _ v φ
  apply J.shade_patch q m
  erw [map_sub,p.thin_gap (oarEdge ..),t c w (hw.mono (l c)),J.thinner_note,sub_self]
  exact Submodule.zero_mem _

end Arc.Ping
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
