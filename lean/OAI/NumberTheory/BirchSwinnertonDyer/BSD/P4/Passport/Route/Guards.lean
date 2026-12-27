module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route.Border
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Lights.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands

/-!
# Guarded kiosks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route

open Common TruncPath
open scoped Analytic

open Columns Stamp Interp Lights

variable {D : Desk} {B : Book D} {F : Sheet D.XΩ} {S : Set (F.V.pts Ω)}
    {K : Kiosk B.system F S} {p : Bool → S} {L : Gauge (Loop D.src)}
    {γ : ArchSector} {t : Trial} {k β : ℝ}

lemma dist_pos {U V : DivTable K.s.T} {n : ℕ+} {i : U.Index n} {j : V.Index n}
    {x y : D.Pose} {r : ℝ} (h : Near L K.along.target γ r i j x y) :
    (L.tag D.d n).dist (pos B K.along γ y j) (pos B K.along γ x i) ≤ r := by
  obtain ⟨g,hg,P,q,s,h⟩ := h
  have he : pos B K.along γ x i * Image.loop g = pos B K.along γ y j :=
    B.pos_sync K.along _ _ D.pose_cover.isCoveringMap g P q s
      (fun u => by rw [← (h u).1, D.sect_project]) (fun u => (h u).2)
  rw [← he, Gauge.dist_comm, Gauge.dist, inv_mul_cancel_left]
  apply le_trans _ hg
  rw [Gauge.size, Nat.cast_le]
  exact L.map_le _ g

lemma windows {s : Stand} (f : Fork s) (hβ : ∀ x, |s.b x| ≤ β)
    (γ : ArchSector) (i : Entry) (n : ℕ+) :
    (f.table i).Windows s.S n (em γ) s.M β := by
  apply ((f.windows i n).arch _ _ (fun z => (ArchSector.toPlace_abs γ z).symm)).mono
  have h : 1 ≤ (ArchSector.toPlace γ).1.abs (n:ℕ) := by
    rw [ArchSector.toPlace_abs, map_natCast, Complex.norm_natCast]
    exact_mod_cast n.pos
  rw [Stand.cost, level_bound _ _ _ _ h]
  exact (le_abs_self _).trans (hβ _)


section Aperture

variable {W : Set D.Pose}
    (p) (x : K.s.S.Index t.N → D.Pose)
    (y : ∀ w i, (span K p).Row t.N w i → D.Pose)

def tag (γ : ArchSector) : Stampede D (span K p) t where
  center u := pos B K.along γ (x u) u
  wing w i u := pos B K.along γ (y w i u) u

lemma aperture (hβ : ∀ z, |K.s.b z| ≤ β)
    (beam : Beam L K.along.target γ K.s.S K.s.M β W k)
    (hx : Based K.along.target γ W x)
    (hy : ∀ w i, Based K.along.target γ W (y w i)) :
    (tag p x y γ).Aperture L k γ := by
  let X := tag p x y γ
  intro q η d c ε bad hη mass size loss mask local_test i j
  let J := 4^q
  have hJ : 1 ≤ J := one_le_pow₀ (by decide)
  have rJ : (J : ℝ) = 4^q := by simp [J]
  have probe (w i) :
      Probe L K.along.target γ (k * J^2) x {u | mask (X.center u)} bad
        (y w i) {v | mask (X.wing w i v)} := by
    rw [rJ]
    exact fun _ _ near good => (local_test _ good _ (dist_pos near)).symm
  refine ⟨ℂ,inferInstance,inferInstance,em γ,
    fun z => (ArchSector.toPlace_abs γ z).symm, ?_⟩
  rw [← rJ] at size
  exact beam t.pos hJ hη
    ((K.wing _ _).paired _) ((K.wing _ _).paired _)
    (windows _ hβ ..) (windows _ hβ ..)
    hx (hy _ _) (hy _ _) (probe false i) (probe true j) mass size loss

end Aperture

variable (K)

theorem guarded (W : Set D.Pose) (hW : IsCompact W) :
    ∃ C, 1 ≤ C ∧ Guarded K W C := by
  obtain ⟨L⟩ : Nonempty (Gauge (Loop D.src)) := inferInstance
  obtain ⟨Z,hZ,cover⟩ := Safe.exists_compact D K.safe
  obtain ⟨β,-,hβ⟩ := K.s.b.exists_bound
  obtain ⟨k,hk,beam⟩ := lights L K.along.target K.finite K.s.branch K.s.M β (hZ.union hW)
  obtain ⟨C,hC,h⟩ := guard D L k hk
  refine ⟨C,hC,?_⟩
  intro p t γ v hv hv'
  choose x hx hx' using fun u : K.s.S.Index t.N => cover γ _ (K.source u.base)
  have H (w i) (u : (span K p).Row t.N w i) :
      ∃ z ∈ Z ∪ W, z.proj = D.spot γ (B.tip K.along u) ∧ ((span K p).ok u → z = v w) := by
    by_cases ok : (span K p).ok u
    · exact ⟨v w, Or.inr (hv w),
        (hv' w).trans (congrArg _ (K.over _ _ _ _ ok).symm), fun _ => rfl⟩
    obtain ⟨z,hz,hz'⟩ := cover γ _ (K.bound _ _ _ u.base)
    exact ⟨z,Or.inl hz,hz',fun h => (ok h).elim⟩
  choose y hy hy' ey using H
  apply h K p _ (aperture p x y hβ (beam k le_rfl γ)
    (fun u => ⟨.inl (hx u),hx' u⟩)
    (fun w i u => ⟨hy w i u, hy' w i u⟩))

  intro w i u ok
  rw [← ey w i u ok]
  rfl

variable {K}

theorem Guarded.mono {W : Set D.Pose} {c C : ℝ}
    (h : Guarded K W c) (hle : c ≤ C) : Guarded K W C := by
  intro p t γ v hv hv'
  obtain ⟨s,hs,l⟩ := h p t γ v hv hv'
  exact ⟨s,hs.mono hle,l⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route
