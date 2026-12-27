module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Moment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Simple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Impulse.Radical

/-!
# The full translation space; respecting added systems
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped Topology

open Weight (wt Fr)
open Function

/-- One eligible extension with spectral and Galois properties to produce
translations. -/
structure Strand (b : ℕ) where
  A : Rzn.Obj
  u : Extension A.X
  nonsplit : u.Nonsplit
  simple : Simple A.X.rhoC
  filtration : A.X.F 0 = ⊥
  hit : ∀ᶠ f in Fr.filter, ∀ z, (A.X.rhoC f.g).HasEigenvalue z → ¬ ClearOf b (wt f.q z)

variable {b : ℕ} {f : Fr}

open Impulse

/-- Select weights for `b`. -/
def Impulse.targeted (t : Impulse) (b : ℕ) (f : Fr) : Impulse :=
  t.trim f.q (fun w => ¬ ClearOf b w) f.g

theorem Impulse.targeted_zero (t : Impulse)
    {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {r : GalAbs ℚ → End ℂ M} {H : Subgroup (GalAbs ℚ)}
    (ho : ∀ᶠ y in 𝓝 1, y ∈ H) (hr : RepOn r H) (hx : f.g ∈ H)
    (hc : Clear b f.q (r f.g)) : kick r (t.targeted b f) = 0 :=
  t.trim_avoid _ _ ho hr hx (fun z w hz hw hn => hn (hc z w hz hw))

namespace Strand

variable {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}

/-- Make a strand from weight interval. -/
def ofWeight (u : Extension X) (ns : u.Nonsplit) (hF : X.F 0 = ⊥)
    (odd : OddPlane X) {m} (hm : b ≤ m)
    (wt : RangeWt X (target m) (target m)) : Strand b where
  A := X.pack
  u := u
  nonsplit := ns
  simple := odd.simple u.global_left wt
  filtration := hF
  hit := by
    filter_upwards [wt (1/4) (by norm_num)] with fr w z hz h
    obtain ⟨wl, wu⟩ := w z hz
    exact (h m hm).not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)

variable (S : Strand b)

abbrev Space := ℂ ⊗[ℚ] S.A.V
abbrev r := S.A.X.rhoC
abbrev Space' := ℂ ⊗[ℚ] S.u.M.V
abbrev R := S.u.M.X.rhoC

theorem repr : RepOn S.r ⊤ :=
  ⟨rhoC_one _, fun _ _ => S.u.global_left.acts.rhoC_mul⟩

theorem repR : RepOn S.R ⊤ :=
  ⟨rhoC_one _, fun _ _ => S.u.isGlobal.acts.rhoC_mul⟩

theorem kick_i (t : Impulse) (v) :
    kick S.R t (S.u.i v) = S.u.i (kick S.r t v) :=
  (t.intertwine S.r S.R S.u.i (Eventually.of_forall S.u.i_rhoC) v).symm

theorem p_kick (t : Impulse) (x) : S.u.p (kick S.R t x) = 0 := by
  rw [row_kick]
  simp [R]

/-- Infinitesimal translation, the Lie algebra action on the whole extension. -/
def Translates (t : Impulse) (v : S.Space) : Prop :=
  ∀ x, kick S.R t x = S.u.p x • S.u.i v

private theorem all_top : ∀ᶠ y in 𝓝 1, y ∈ (⊤ : Subgroup (GalAbs ℚ)) :=
  Eventually.of_forall fun _ => trivial

variable {S}

theorem Translates.turn {t : Impulse} {v} (h : S.Translates t v) (g) :
    S.Translates (t.turn g) (S.r g v) := by
  intro x
  rw [kick_turn _ _ all_top S.repR trivial, h, map_smul]
  simp [R, r, S.u.i_rhoC]

/-! ## Acting through a semisimple quotient -/

open _root_.Representation Representation
open scoped RepNotation

private abbrev rv (S : Strand b) : Representation ℂ (GalAbs ℚ) S.Space :=
  ⟨⟨S.r, S.repr.one⟩, fun _ _ => S.repr.mul trivial trivial⟩

private theorem ss (S : Strand b) : S.rv.IsSemisimpleRepresentation := by
  refine ⟨fun P => ?_⟩
  rcases S.simple P.toSubmodule (fun g _ hx => P.apply_mem_toSubmodule g hx) with h | h
  · rw [show P = ⊥ from Subrepresentation.toSubmodule_injective h]
    exact ⟨⊤, isCompl_bot_top⟩
  · rw [show P = ⊤ from Subrepresentation.toSubmodule_injective h]
    exact ⟨⊥, isCompl_top_bot⟩

private theorem projected {ι : Type} [Finite ι] (S : ι → Strand b) (i : ι) :
    ∃ t : Impulse, (∀ j, kick (S j).r t = 0) ∧ kick (S i).R t ≠ 0 := by
  by_contra! h
  let s := S i
  let z := s.u.center
  -- Cocycle for U
  choose c hc using (fun g => (s.u.exactC (s.R g z - z)).mp (by simp [R]))
  have coc (g k) : c (g*k) = c g + s.rv g (c k) := by
    apply s.u.i_injective
    change _ = s.u.i (c g + s.A.X.rhoC g (c k))
    rw [map_add, s.u.i_rhoC, hc, hc, hc]
    rw [s.repR.mul trivial trivial, End.mul_apply, map_sub]
    abel
  have hi : ∃ t, Injective (kick s.rv t) := by
    obtain ⟨f, hf⟩ := s.hit.exists
    exact exists_injective f.q s.repr (y := f.g) trivial
      (fun w hw e => hf w hw (e.symm ▸ clearOf_zero _))
  obtain ⟨v,hv⟩ := fixed_lift (fun j => (S j).rv) (fun j => (S j).ss)
    1 i hi c coc (by
      intro t ht _
      apply s.u.i_injective
      rw [map_zero, map_tap]
      simp_rw [hc]
      change t.tap ((fun g => s.R g z) - (fun _ => z)) = 0
      simp [tap_orbit, show kick s.R t = 0 from h t ht])
  obtain ⟨g, hg⟩ := s.nonsplit (z-s.u.i v) (by simp [z])
  have e := hc g
  rw [hv,map_sub] at e
  have e' : s.R g (s.u.i v) = s.u.i (s.rv g v) := (s.u.i_rhoC ..).symm
  refine hg (show s.R g _ = _ from ?_)
  rw [map_sub,e']
  nth_rw 1 [sub_eq_iff_eq_add.mp e.symm]
  abel

theorem translates_of_zero (S : Strand b) (t) (h : kick S.r t = 0) :
    ∃ v, S.Translates t v := by
  obtain ⟨v, hv⟩ := (S.u.exactC _).mp (S.p_kick t S.u.center)
  refine ⟨v, fun x => ?_⟩
  obtain ⟨w, hw⟩ := (S.u.exactC (x - S.u.p x • S.u.center)).mp (by simp)
  rw [← sub_eq_zero, hv, ← map_smul, ← map_sub, ← hw, S.kick_i, h]
  simp

end Strand

namespace Strand

variable {ι : Type*} (S : ι → Strand b)

/-- Distinct simple constituents. -/
def Separate : Prop := Pairwise fun i j => Apart (S i).r (S j).r

variable {S}

theorem Separate.translate_finite [Finite ι] (hd : Separate S) :
    ∀ v : ∀ i, (S i).Space, ∃ t : Impulse, ∀ i, (S i).Translates t (v i) := by
  refine span_orbits (fun i => (S i).simple) hd (fun i => (S i).repr.one)
    (fun i _ _ => (S i).repr.mul trivial trivial) _ ?_ ?_ ?_ ?_
  · exact ⟨0, fun i x => by simp⟩
  · rintro v w ⟨t, h⟩ ⟨u, k⟩
    exact ⟨t+u, fun i x => by simp [h i x, k i x, smul_add]⟩
  · rintro a v ⟨t, h⟩
    exact ⟨a • t, fun i x => by simp [h i x]; exact smul_comm ..⟩
  · intro i
    obtain ⟨n, ⟨e⟩⟩ := _root_.Finite.exists_equiv_fin ι
    obtain ⟨k, rfl⟩ := e.symm.surjective i
    obtain ⟨t, ht, move⟩ := projected (S ∘ e.symm) k
    have hk (j : ι) : kick (S j).r t = 0 := by
      obtain ⟨j, rfl⟩ := e.symm.surjective j
      exact ht j
    choose v h using fun j => (S j).translates_of_zero t (hk j)
    exact ⟨v, fun he => move (LinearMap.ext (by
      change ∀ x, kick (S (e.symm k)).R t x = 0
      intro x; rw [h, he]; simp)), fun g => ⟨_, fun j => (h j).turn g⟩⟩

/-- We get all the translations. -/
theorem Separate.translate (hd : Separate S) (v : ∀ i, (S i).Space) :
    ∃ t : Impulse, ∀ i, (S i).Translates t (v i) := by
  classical
  have hs (s : Finset ι) : Separate (fun i : s => S i) :=
    fun _ _ h => hd (fun e => h (Subtype.ext e))
  choose t ht using (fun s => (hs s).translate_finite (fun i => v i))
  refine ⟨collect (mean atTop) t, fun i x => ?_⟩
  apply kick_collect_eq
  filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
  exact ht s ⟨i, hs (Finset.mem_singleton_self i)⟩ x

end Strand

/-! ## Fixing the added systems -/

/-- Impulse acts by zero on all the representations used for the exhibit field. -/
def Impulse.Quiet (t : Impulse) (b : ℕ) : Prop :=
  ∀ {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {r : GalAbs ℚ → End ℂ M}, LocalRep r → SpectralGood b r → kick r t = 0

namespace Strand

theorem Translates.targeted {s : Strand b} {t : Impulse} {v}
    (h : s.Translates t v)
    (hf : ∀ z, (s.r f.g).HasEigenvalue z → ¬ ClearOf b (wt f.q z)) :
    s.Translates (t.targeted b f) v := by
  intro x
  apply test_rows
  intro e
  rw [Impulse.targeted, Impulse.trim, row_collect]
  simp_rw [show ∀ n : ℕ, kick s.R (t.turn (f.g ^ n)) x =
    s.u.p x • s.u.i ((s.r f.g ^ n) v) from fun n => by
      rw [h.turn, ← s.repr.pow trivial]]
  let e' := s.u.p x • (e ∘ₗ s.u.i)
  simp only [map_smul]
  have he := (wave_pow (s.repr.injective (show f.g ∈ _ from trivial)) e' v).listen_eq
    (a := {z | ¬ ClearOf b (wt f.q z)}.indicator (fun _ => 1)) (c := 1)
    (fun z _ hz => Set.indicator_of_mem (show z ∈ _ from hf z hz) _)
  simpa [e'] using he

/-- We can even get all translations while acting trivially on added systems. -/
theorem Separate.attain {ι : Type*} {S : ι → Strand b} (hd : Separate S)
    (v : ∀ i, (S i).Space) :
    ∃ t : Impulse, t.Quiet b ∧ ∀ i, (S i).Translates t (v i) := by
  obtain ⟨t, ht⟩ := hd.translate v
  refine ⟨collect (mean Fr.filter) (t.targeted b), ?_, fun i x => ?_⟩
  · intro M _ _ _ r hr hs
    obtain ⟨H, h⟩ := hr.exists_repOn
    refine LinearMap.ext fun x => kick_collect_eq _ _ _ _ _ ?_
    filter_upwards [Fr.tendsto_g H.mem_nhds_one, hs] with f hf hc
    rw [t.targeted_zero H.mem_nhds_one h hf hc]
  · apply kick_collect_eq
    filter_upwards [(S i).hit] with f hf using (ht i).targeted hf x

end Strand

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
