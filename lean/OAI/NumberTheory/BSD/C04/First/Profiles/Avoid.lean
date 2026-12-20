module

public import OAI.NumberTheory.BSD.C04.First.Profiles.Labels
public import OAI.NumberTheory.BSD.C04.B.Complete.Contact

/-!
# Moving labels versus fixed labels, locally

At any fixed good prime all sufficiently deep dyadic points have zero
contact with any one fixed algebraic point at *every* place. Indeed after
Galois action we can fix the place while the fixed point acquires only
finitely many conjugates. And there is at most one dyadic point with
positive contact there with each conjugate.
-/

public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter

namespace OAI.NumberTheory.BSD.C04.First.Label

variable {E : Geo} {P Q : Pt} {p : Nat.Primes}

lemma finite_range_auto (hP : P ∈ Algebraic E) :
    (Set.range (fun g : AutC => E.auto g P)).Finite := by
  obtain ⟨K, _nfK, hK⟩ := exists_defined hP
  obtain ⟨hx, hy⟩ := mem_defined.mp hK
  let f (g : AutC) : K →ₐ[ℚ] ℂ := g.toRingHom.toRatAlgHom.comp K.val
  have hfg (g h) (e : f g = f h) : E.auto g P = E.auto h P :=
    E.auto_congr (DFunLike.congr_fun e ⟨_, hx⟩) (DFunLike.congr_fun e ⟨_, hy⟩)
  let r (x : Set.range f) := E.auto x.prop.choose P
  refine (Set.finite_range r).subset ?_
  rintro _ ⟨g, rfl⟩
  let x : Set.range f := ⟨f g, g, rfl⟩
  exact ⟨x, hfg _ _ x.prop.choose_spec⟩

variable (good : E.Good p)
include good

lemma not_dvd_two_pow_of_good (n : ℕ) : ¬ p.val ∣ 2 ^ n := by
  intro h
  have h' : p.val ≤ 2 := Nat.le_of_dvd (by decide) (p.prop.dvd_of_dvd_pow h)
  have := good.1
  omega

lemma contact_eq_zero_dyad (e : ℂ ≃+* Cp p) (hP : P ∈ dyad) (hQ : Q ∈ dyad) :
    contact E (.fin e) P Q = 0 := by
  obtain ⟨n, hn, hn'⟩ := ((Dyad.eventually_mem_grid ⟨_,hP⟩).and
    (Dyad.eventually_mem_grid ⟨_,hQ⟩)).exists
  exact contact_grid e good (not_dvd_two_pow_of_good good n) hn hn'

private lemma ev_fixed (e : ℂ ≃+* Cp p) (P : Pt) :
    ∀ᶠ l : ℕ in atTop, ∀ Q ∈ dyad, Q ∉ grid (2^l) → contact E (.fin e) P Q = 0 := by
  by_cases h : ∀ Q ∈ dyad, contact E (.fin e) P Q = 0
  · exact Eventually.of_forall fun _ Q hQ _ => h Q hQ
  push Not at h
  obtain ⟨R, hR, hr⟩ := h
  filter_upwards [Dyad.eventually_mem_grid ⟨R,hR⟩] with l hl Q hQ hn
  change R ∈ grid _ at hl
  have hnr : R ≠ Q := fun hh => hn (hh ▸ hl)
  have ht := contact_triangle e good hnr P
  rw [contact_eq_zero_dyad good e hR hQ, contact_comm _ _ R, min_le_iff] at ht
  exact le_antisymm (ht.resolve_left fun h => hr (h.antisymm (contact_nonneg e good ..)))
    (contact_nonneg e good ..)

lemma ev_contact_dyad (hP : P ∈ Algebraic E) :
    ∀ᶠ l : ℕ in atTop, ∀ Q ∈ dyad, Q ∉ grid (2^l) →
      ∀ e : ℂ ≃+* Cp p, contact E (.fin e) P Q = 0 := by
  cases isEmpty_or_nonempty (ℂ ≃+* Cp p)
  · simp
  rename_i hn
  obtain ⟨e⟩ := hn
  let s := Set.range (fun g : AutC => E.auto g P)
  have h : ∀ᶠ l : ℕ in atTop, ∀ P' ∈ s, ∀ Q ∈ dyad, Q ∉ grid (2^l) →
      contact E (.fin e) P' Q = 0 :=
    (finite_range_auto hP).eventually_all.mpr fun _ _ => ev_fixed good e _
  filter_upwards [h] with l hl Q hQ hq e'
  let g := e'.trans e.symm
  have he : g.trans e = e' := by ext; simp [g]
  have : World.fin e' = wact (.fin e) g := congrArg World.fin he.symm
  rw [this, contact_wact]
  obtain ⟨n,hn⟩ := hQ
  exact hl _ ⟨g,rfl⟩ _ ⟨n, (E.auto_grid g).mpr hn⟩ (mt (E.auto_grid g).mp hq)

lemma ev_contact_divs {ι : Type*} [Fintype ι] (hP : P ∈ Algebraic E)
    (v : Col ι) (k : ℤ) :
    ∀ᶠ l in atTop, ∀ Q ∈ divs l v k, ∀ e : ℂ ≃+* Cp p, contact E (.fin e) P Q = 0 := by
  filter_upwards [target_ev v k, ev_contact_dyad good hP] with l hl h Q hQ
  exact h Q (divs_dyad hQ) (fun hh => hl ((mem_divs.mp hQ).symm.trans hh))

end OAI.NumberTheory.BSD.C04.First.Label
