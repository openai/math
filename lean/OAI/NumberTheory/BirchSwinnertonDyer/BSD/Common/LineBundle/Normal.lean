module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Saturation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Section.ZeroLocus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Ample

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Filter PowerSpan MvPolynomial AlgebraicGeometry CategoryTheory

namespace LineBundle

variable {R : Type} [CommRing R] {Y : Sch R}
variable {ι : Type} {L : LineBundle Y} {s : ι → L.Section}
variable {n d : ℕ}

section Eta

variable [AlgebraicGeometry.IsIntegral Y.scheme.left]

def etaFrame (L : LineBundle Y) : L.Total (algebraMap R Y.ff) :=
  ⟨Y.eta,Classical.ofNonempty⟩

@[simp] lemma etaFrame_point : L.etaFrame.point = Y.eta := rfl

lemma Section.eq_zero_of_eta (s : L.Section) (h : s.app Y.eta = 0) : s = 0 := by

  by_contra hs
  obtain ⟨p,hp⟩ := s.exists_mem_basicOpen hs
  apply (s.mem_basicOpen_field Y.eta).mp _ h
  rw [Sch.OpenSub.contains_local, Sch.support_eta]
  exact (genericPoint_specializes p).mem_open s.basicOpen.opens.isOpen hp

lemma Total.injective {u : L.Total (algebraMap R Y.ff)} (hu : u.point = Y.eta) (n : ℕ) :
    Function.Injective (u.readLinear n) := by
  rw [injective_iff_map_eq_zero]
  intro y h
  apply y.eq_zero_of_eta
  -- dependent point
  have h' : y.app u.point = 0 := (map_eq_zero_iff _ (u.frame.pow n).coord.injective).mp h
  rwa [hu] at h'

lemma eta_injective (L : LineBundle Y) (n : ℕ) :
    Function.Injective (L.etaFrame.readLinear n) :=
  Total.injective rfl _

/-- In high powers, all sections are homogeneous polynomials. -/
lemma Separates.eventually_realize [IsNoetherianRing R] [IsProper Y.scheme.hom] [Finite ι]
    (h : Separates s) :
    ∀ᶠ n in atTop, ∀ y : (L ^ n).Section,
      ∃ (p : MvPolynomial ι R) (hp : p.IsHomogeneous n), realize s p hp = y := by
  filter_upwards [h.presents.eventually_pow_mem L.etaFrame] with n hn y
  exact (L.etaFrame.mem_pow_iff (L.eta_injective n) s y).mp (hn y)

/-- In high powers, all sections are spanned by words. -/
lemma Separates.eventually_word [IsNoetherianRing R] [IsProper Y.scheme.hom] [Finite ι]
    (h : Separates s) :
    ∀ᶠ n in atTop, Submodule.span R (Set.range (word s (n := n))) = ⊤ := by
  filter_upwards [h.presents.eventually_pow_mem L.etaFrame] with n hn
  apply L.etaFrame.span_top (L.eta_injective n)
  simpa only [Total.read_word, pow_hull] using hn

lemma Separates.eventually_mixed [IsNoetherianRing R] [IsProper Y.scheme.hom] [Finite ι]
    (h : Separates s) {κ : Type*} (t : κ → (L ^ d).Section) (ht : Generated t) :
    ∀ᶠ n in atTop, ∀ j : ℕ, Submodule.span R (Set.range
      (fun w : (Fin n → ι) × (Fin j → κ) =>
        (word s w.1).gmul (gword t w.2))) = ⊤ := by
  filter_upwards [h.presents.eventually_mixed L.etaFrame t ht] with n hn j
  apply L.etaFrame.span_top (L.eta_injective _)
  intro y
  simpa only [Total.read_gmul, Total.read_word, Total.read_gword, pow_hull, mul_hull] using
    hn j (show L.etaFrame.read y ∈ (L.etaFrame.readLinear _).range from ⟨y,rfl⟩)

end Eta

/-- Normally generated embedding (positive degrees). -/
structure NormallyGenerated (s : ι → L.Section) : Prop where
  separates : Separates s
  normal {n : ℕ} (hn : 0 < n) (y : (L ^ n).Section) :
    ∃ (p : MvPolynomial ι R) (hp : p.IsHomogeneous n), realize s p hp = y

lemma Separates.eventually_normal [IsNoetherianRing R] [IsProper Y.scheme.hom] [Finite ι]
    [AlgebraicGeometry.IsIntegral Y.scheme.left]
    (h : Separates s) :
    ∀ᶠ n in atTop, ∀ (M : LineBundle Y), Iso (L ^ n) M →
      ∃ (r : ℕ) (t : Fin r → M.Section), NormallyGenerated t := by
  let u := L.etaFrame
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.presents.eventually_pow_mem u)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0, h.eventually_word]
    with n hn hn' hw M e
  let := Fintype.ofFinite (Fin n → ι)
  let f := (Fintype.equivFin (Fin n → ι)).symm
  let t := fun i => word s (f i)
  have hw' : Submodule.span R (Set.range t) = ⊤ := by
    change Submodule.span R (Set.range (word s ∘ f)) = ⊤
    rwa [f.surjective.range_comp]
  have ht : Separates t := (h.isVeryAmpleClosed.pow n hn').separates.of_span _ (fun i => by rw [hw']; trivial)
  refine ⟨_, _, ht.of_iso e, ?_⟩
  intro m hm y
  obtain ⟨z,rfl⟩ := (e.pow m).sections.surjective y
  refine ((e.total (u.pow n)).mem_pow_iff (Total.injective rfl m) _ _).mp ?_
  rw [Total.iso_read, ← Total.read_powMul]
  simp only [Function.comp_apply, Iso.total_coord, t, ← Total.read_eq, Total.read_word]

  change _ ∈ hull R ((fun w => ∏ i, u.coord (s (w i))) ∘ f) ^ m
  rw [hull, f.surjective.range_comp (fun w => ∏ i, u.coord (s (w i))), ← hull,
    ← pow_hull R (fun i => u.coord (s i)) n, ← pow_mul]
  exact hN _ (le_trans hn (Nat.le_mul_of_pos_right _ hm)) _

theorem IsAmpleClosed.exists_normal [IsNoetherianRing R]
    [AlgebraicGeometry.IsIntegral Y.scheme.left] (h : L.IsAmpleClosed) :
    ∃ (m r : ℕ) (s : Fin r → (L ^ m).Section), 0 < m ∧ NormallyGenerated s := by
  have := h.isProper
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨_,s,hs⟩ := h.exists_separates
  obtain ⟨m,hm,H⟩ := ((eventually_gt_atTop 0).and hs.eventually_normal).exists
  obtain ⟨r,t,ht⟩ := H _ (Iso.powMul L n m)
  exact ⟨_,_,_, mul_pos hn hm, ht⟩

/-- A self-map pulling back the line to its dth power has a polynomial
formula valid everywhere. -/
theorem NormallyGenerated.exists_tuple (h : NormallyGenerated s)
    (v : Y ⟶ Y) (hd : 0 < d) (e : Iso (L.pull v) (L ^ d)) :
    ∃ p : ι → MvPolynomial ι R, (∀ i, (p i).IsHomogeneous d) ∧
      ∀ {S : Type} [CommRing S] (f : R →+* S) (x : Y.pt f) (a : ι → S),
        ((Generated.toPS h.separates.generated).app f x).Coords a →
        ((Generated.toPS h.separates.generated).app f (v.app f x)).Coords (fun i => eval₂ f a (p i)) := by

  choose p hp he using fun i => h.normal hd (e.sections ((s i).pull v))
  refine ⟨p,hp,?_⟩
  intro S _ f x a ha
  obtain ⟨u,rfl,hu⟩ := Generated.exists_total h.separates.generated x a ha
  let w := e.symm.total (u.pow d)
  have hc := Generated.coords_toPS h.separates.generated (w.ofPull v)
  have eh (i) : (w.ofPull v).coord (s i) = eval₂ f a (p i) := by
    rw [← funext hu, ← u.read_realize s _ (hp i), he, Total.read_eq]
    change w.coord ((s i).pull v) = _
    rw [← e.total_coord w]
    simp [w]
  rw [funext eh] at hc
  exact hc

end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
