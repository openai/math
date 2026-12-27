module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Walk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap

/-!
# Paths in bundle space

Chain completeness on the increasing side: allow a finite
initial part where the arrows aren't generic isomorphisms.
Characterize maps from the terminal bundle. See `Touch` for
a consequence of chain completeness for torsion.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped Topology

namespace BSD.P2.H
open SharedCat

variable {A : Arith}

/-- Bundle receiving a sequential diagram, terminal in the sense
of approaching along isogenies with degree gap tending to zero. -/
structure Canopy (X : ℕ → A.C) (f : ∀ n, X n ⟶ X (n+1)) where
  obj : A.C
  bundle : Bundle obj
  ι (n) : X n ⟶ obj
  comp (n) : f n ≫ ι (n+1) = ι n
  large : ∀ᶠ n in atTop, IsIso (A.η.map (ι n))
  tight : Tendsto (fun n => deg (X n)) atTop (𝓝 (deg obj))

attribute [instance] Canopy.bundle
attribute [reassoc] Canopy.comp

namespace Canopy

variable {X : ℕ → A.C} {f : ∀ n, X n ⟶ X (n+1)} (c : Canopy X f)
  {Y : A.C} [Bundle Y]

lemma ext {g h : c.obj ⟶ Y} (he : ∀ n, c.ι n ≫ g = c.ι n ≫ h) : g = h := by
  obtain ⟨n, hn⟩ := c.large.exists
  apply generic_map_injective
  rw [← cancel_epi (A.η.map (c.ι n)), ← Functor.map_comp, ← Functor.map_comp, he]

lemma exists_desc [∀ n, Bundle (X n)] (g : ∀ n, X n ⟶ Y)
    (hg : ∀ n, f n ≫ g (n+1) = g n) :
    ∃ t, ∀ n, c.ι n ≫ t = g n := by
  let u (n) := biprod.lift (c.ι n) (g n)
  let S (n) := imageSubobject (u n)
  have mono : Monotone S := monotone_nat_of_le_succ fun n => by
    have e : f n ≫ u (n+1) = u n := by ext <;> simp [u, c.comp, hg]
    exact le_trans (le_of_eq ((congrArg (fun a => imageSubobject a) e.symm).trans
      (Subobject.image_comp ..))) (Subobject.push_le_image ..)
  obtain ⟨N,h⟩ := eventually_atTop.mp c.large
  have hi (n) (hn : N ≤ n) : Mono (c.ι n) := by
    have := h n hn
    exact Bundle.mono_of_map inferInstance inferInstance
  have m (n) (hn : N ≤ n) : mass (X n) = mass c.obj := by
    have := h n hn
    exact len_iso (asIso (A.η.map (c.ι n)))
  have w (n) (hn : N ≤ n) : size (liftCut (S n)) = mass c.obj := by
    have : Mono (u n ≫ biprod.fst) := by simpa [u] using hi n hn
    have := mono_of_mono (u n) biprod.fst
    rw [size_liftCut]
    unfold S
    rw [imageSubobject_mono, mass_mk, m n hn]
  let T := sat (liftCut (S N))
  have hr := rational_liftCut (S N)
  have mt : mass (T : A.C) = mass c.obj := hr.mass_sat.trans (w _ le_rfl)

  have ht (n) : S n ≤ T := hr.le_sat_iff.mpr (by
    rcases le_total n N with hn|hn
    · exact liftCut_mono (mono hn)
    · exact (eq_of_le_of_size_eq (liftCut_mono (mono hn))
        ((w N le_rfl).trans (w _ hn).symm)).ge)
  let t n := T.factorThru (u n) (Subobject.image_le_iff.mp (ht n))
  let q := T.arrow ≫ biprod.fst
  have tq (n) : t n ≫ q = c.ι n := by simp [t,q,u]
  have : IsIso q := by
    have := h N le_rfl
    have : Epi (A.η.map (t N) ≫ A.η.map q) := by
      rw [← Functor.map_comp, tq]; infer_instance
    have := epi_of_epi (A.η.map (t N)) (A.η.map q)
    have := isIso_of_epi_of_len_le (A.η.map q) mt.le
    have : Mono q := Bundle.mono_of_map inferInstance inferInstance
    refine isIso_of_mono_of_deg_le _ mt (le_of_tendsto c.tight ?_)
    filter_upwards [eventually_ge_atTop N] with n hn
    have : Mono (t n ≫ q) := by rw [tq]; exact hi _ hn
    have := mono_of_mono (t n) q
    exact deg_le_of_mono (t n) ((m n hn).trans mt.symm)
  exact ⟨inv q ≫ T.arrow ≫ biprod.snd, fun n => by
    rw [← tq, Category.assoc, IsIso.hom_inv_id_assoc]
    simp [t,u]⟩

omit [Bundle Y] in
noncomputable def desc (g : ∀ n, X n ⟶ Y) : c.obj ⟶ Y :=
  Classical.epsilon fun t => ∀ n, c.ι n ≫ t = g n

@[reassoc] lemma ι_desc [∀ n, Bundle (X n)] (g : ∀ n, X n ⟶ Y)
    (hg : ∀ n, f n ≫ g (n+1) = g n) (n) :
    c.ι n ≫ c.desc g = g n :=
  Classical.epsilon_spec (c.exists_desc g hg) n

end Canopy

theorem exists_canopy [ChainComplete A] (X : ℕ → A.C) [∀ n, Bundle (X n)]
    (f : ∀ n, X n ⟶ X (n+1)) (h : ∀ᶠ n in atTop, IsIso (A.η.map (f n)))
    {d : ℝ} (hd : Tendsto (fun n => deg (X n)) atTop (𝓝 d)) :
    Nonempty (Canopy X f) := by
  rw [eventually_atTop] at h
  obtain ⟨N,h⟩ := h
  induction N generalizing X with
  | zero =>
    obtain ⟨Y,hY,rfl,g,u,v⟩ := ChainComplete.increasing X f (fun n => h n n.zero_le) hd
    exact ⟨⟨Y,hY,g,u,Eventually.of_forall v,hd⟩⟩
  | succ N ih =>
    obtain ⟨c⟩ := ih (fun n => X (n+1)) (fun n => f (n+1))
      ((tendsto_add_atTop_iff_nat 1).mpr hd) (fun n hn => h _ (Nat.succ_le_succ hn))

    let g : ∀ n, X n ⟶ c.obj
      | 0 => f 0 ≫ c.ι 0
      | n+1 => c.ι n
    refine ⟨⟨c.obj,c.bundle,g,?_,?_,(tendsto_add_atTop_iff_nat 1).mp c.tight⟩⟩
    · rintro (_|n)
      · rfl
      · exact c.comp n
    · obtain ⟨n,hn⟩ := eventually_atTop.mp c.large
      filter_upwards [eventually_ge_atTop (n+1)]
      rintro (_|i) hi
      · omega
      · exact hn i (Nat.le_of_succ_le_succ hi)

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
