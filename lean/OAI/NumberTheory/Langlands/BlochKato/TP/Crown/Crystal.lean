module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.View
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Crystal: native observation through Stone readings

If each individual reading has a Stone target, then we can work right
at the native Point—without completing further. Forming the quotient
by invisible solutions (literal kernel intersection) realizes the
observed length! This holds even with no compactness or separation
assertions on the raw solution space itself.

Key: we can embed the observed module in the countable product of a
cofinal sequence of reading targets. This product is Stone. So now we
can work with compact predicates here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open scoped NNReal ENNReal
open Function

/-- Embeddable into a Stone module. -/
def Glass (E : Point) (X : Type) [AddCommGroup X] [Module E.R X] : Prop :=
  ∃ (Y : Ob E.R) (f : X →ₗ[E.R] Y), E.Stone Y ∧ Injective f

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]

namespace Gaze

variable (g : Gaze E X)

/-- Reading targets Stone (one may choose readings, keeping kernels). -/
def Clear : Prop :=
  ∀ d, ∃ (Y : Ob E.R) (f : X →ₗ[E.R] Y), E.Stone Y ∧ f.ker = g.ker d

/-- Native invisibility kernel. -/
def dark : Submodule E.R X := ⨅ d, g.ker d

theorem mem_dark {x : X} : x ∈ g.dark ↔ ∀ d, x ∈ g.ker d :=
  Submodule.mem_iInf _

/-- Native observed space. -/
abbrev Seen := X ⧸ g.dark

abbrev showing : X →ₗ[E.R] g.Seen := Submodule.mkQ _

variable {g}

private theorem prism (gc : g.Clear) :
    Glass E g.Seen ∧ E.length g.Seen = g.mass := by
  choose Y f stone ker using fun n : ℕ ↦ gc n
  let Z := ∀ n, Y n
  have st : E.Stone Z := Point.Stone.pi stone
  let p : X →ₗ[E.R] Z := LinearMap.pi f
  let k (n : ℕ) := ⨅ i, ⨅ (_ : i ≤ n), (LinearMap.proj i : Z →ₗ[E.R] Y i).ker
  have arch d : ∃ n : ℕ, d ≤ (n : ℝ≥0) := exists_nat_ge d
  have pk : p.ker = g.dark := by
    ext x
    rw [LinearMap.mem_ker, funext_iff, mem_dark]
    change (∀ n, x ∈ (f n).ker) ↔ _
    simp_rw [ker]
    refine ⟨fun h d ↦ ?_, fun h n ↦ h n⟩
    obtain ⟨n, le⟩ := arch d
    exact g.anti le (h n)
  constructor
  · refine ⟨Ob.of _ Z, g.dark.liftQ p pk.ge, st, ?_⟩
    rw [← LinearMap.ker_eq_bot]
    -- by extensionality on the quotient
    refine le_bot_iff.mp fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := g.dark.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (pk.le hx)
  unfold Seen
  rw [E.length_quotient]
  refine le_antisymm ?_ (iSup_le fun d ↦ E.h_mono Set.Subset.rfl (iInf_le g.ker d))
  have kk : p ⁻¹' (⋂ n, (k n : Set Z)) = (g.dark : Set X) := by
    rw [← pk]
    ext x
    simp only [k, Set.mem_preimage, Set.mem_iInter, SetLike.mem_coe, Submodule.mem_iInf,
      LinearMap.mem_ker]
    exact ⟨fun h ↦ funext fun i ↦ h i i le_rfl, fun h _ i _ ↦ congrFun h i⟩
  have dir : Antitone k := fun _ _ le ↦
    iInf_mono fun _ ↦ iInf_mono' fun h ↦ ⟨h.trans le, le_rfl⟩
  rw [← kk, (E.equivar_linearMap p).h_preimage,
      st.h_iInter (show Directed (· ⊇ ·) (fun n ↦ (k n : Set Z)) from dir.directed_ge)
        (fun _ ↦ st.iInf fun i ↦ st.iInf fun _ ↦ st.ker (stone i) _)]
  refine iSup_le fun n ↦ ?_
  rw [← (E.equivar_linearMap p).h_preimage]
  refine le_trans ?_ (g.cost_le n)
  refine E.h_mono Set.Subset.rfl (fun x hx ↦ ?_)
  rw [Set.mem_preimage, SetLike.mem_coe]
  refine (Submodule.mem_iInf _).mpr fun i ↦ (Submodule.mem_iInf _).mpr fun le ↦ ?_
  exact LinearMap.mem_ker.mpr ((ker i).ge (g.anti (by exact_mod_cast le) hx))

theorem Clear.length (gc : g.Clear) : E.length g.Seen = g.mass :=
  (prism gc).2

theorem Clear.glass (gc : g.Clear) : Glass E g.Seen :=
  (prism gc).1

theorem Clear.pull {Y : Type} [AddCommGroup Y] [Module E.R Y]
    (gc : g.Clear) (a : Y →ₗ[E.R] X) : (g.pull a).Clear := by
  intro d
  obtain ⟨Z, p, st, ker⟩ := gc d
  refine ⟨Z, p ∘ₗ a, st, ?_⟩
  rw [LinearMap.ker_comp, ker]
  rfl

end Gaze

namespace Glass

variable {Y : Type} [AddCommGroup Y] [Module E.R Y]

theorem of_stone (h : E.Stone X) : Glass E X :=
  ⟨Ob.of _ X, LinearMap.id, h, injective_id⟩

theorem eq_bot (x : Glass E X) {A : Submodule E.R X}
    (hz : E.length A = 0) : A = ⊥ := by
  obtain ⟨Z, i, st, inj⟩ := x
  have le : A.map i ≤ ⊥ := by
    refine st.reflect E.compact_zero ?_
    refine (E.length_submodule _).symm.trans ?_
    exact le_antisymm ((E.length_map_le A i).trans hz.le) bot_le
  exact le_bot_iff.mp fun u hu ↦ inj ((show i u = 0 from le ⟨_, hu, rfl⟩).trans (map_zero i).symm)

theorem injective (x : Glass E X) (p : X →ₗ[E.R] Y)
    (he : E.length p.range = E.length X) (hf : E.length X ≠ ⊤) :
    Injective p := by
  refine LinearMap.ker_eq_bot.mp (x.eq_bot ?_)
  apply (ENNReal.add_right_inj (he.symm ▸ hf)).mp
  rw [E.length_range_add_length_ker, add_zero, he]

theorem surjective (x : Glass E X) (y : E.Stone Y)
    (p : Y →ₗ[E.R] X) (hp : Injective p)
    (he : E.length X ≤ E.length Y) (hf : E.length Y ≠ ⊤) :
    Surjective p := by
  obtain ⟨Z, i, st, inj⟩ := x
  have r := E.length_range_of_injective (i ∘ₗ p) (inj.comp hp)
  have eq := st.eq_of_length_le (y.linear_range _) (r.trans_ne hf)
    (LinearMap.range_comp_le_range p i)
    (by rw [r, E.length_range_of_injective i inj]; exact he)
  intro t
  obtain ⟨s, hs⟩ := eq.ge (show i t ∈ _ from ⟨_, rfl⟩)
  exact ⟨s, inj hs⟩

end Glass

namespace Gaze

variable {g h : Gaze E X}

theorem Clear.duo (gc : g.Clear) (hc : h.Clear) : (g.duo h).Clear := by
  intro d
  obtain ⟨Y, p, st₁, ker₁⟩ := gc d
  obtain ⟨Z, q, st₂, ker₂⟩ := hc d
  refine ⟨Ob.of _ (Y × Z), p.prod q, st₁.prod st₂, ?_⟩
  change (p.prod q).ker = g.ker d ⊓ h.ker d
  rw [LinearMap.ker_prod, ker₁, ker₂]

theorem Covers.dark_le (le : g.Covers h) : g.dark ≤ h.dark :=
  iInf_mono le

theorem Covers.dark_eq (le : g.Covers h) (gc : g.Clear) (hc : h.Clear)
    (e : g.mass = h.mass) (f : g.mass ≠ ⊤) :
    g.dark = h.dark := by
  let p := g.dark.mapQ h.dark LinearMap.id le.dark_le
  have surj : Surjective p := by
    intro z
    obtain ⟨a, rfl⟩ := h.dark.mkQ_surjective z
    exact ⟨g.showing a, rfl⟩
  have inj := gc.glass.injective p
    (by rw [LinearMap.range_eq_top.mpr surj, E.length_top]
        exact hc.length.trans (e.symm.trans gc.length.symm))
    (gc.length.trans_ne f)
  exact le.dark_le.antisymm fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mp
    (inj (((Submodule.Quotient.mk_eq_zero _).mpr hx).trans (map_zero p).symm))

theorem Same.dark_eq (s : g.Same h) (gc : g.Clear) (hc : h.Clear) (f : g.mass ≠ ⊤) :
    g.dark = h.dark :=
  ((duo_left g h).dark_eq (gc.duo hc) gc s.1.symm (s.1 ▸ f)).symm.trans
    ((duo_right g h).dark_eq (gc.duo hc) hc s.2.symm (s.1 ▸ f))

variable {L : Type} [AddCommGroup L] [Module E.R L]

theorem Clear.wire (gc : g.Clear) (st : E.Stone L) {j : L →ₗ[E.R] X} (wj : g.Wire j)
    (m : g.mass ≤ E.length L) (f : g.mass ≠ ⊤) :
    Bijective (g.showing ∘ₗ j) := by
  have l := wj.le.antisymm m
  let p := g.showing ∘ₗ j
  have k : p.ker = (g.pull j).dark := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, dark, Submodule.comap_iInf]
    rfl
  have r : E.length p.range = E.length L := by
    rw [E.length_range, k, ← E.length_quotient, l]
    exact (gc.pull j).length.trans ((g.pull_mass_le j).antisymm (m.trans wj))
  have i := (Glass.of_stone st).injective p r (l.trans_ne f)
  exact ⟨i, gc.glass.surjective st p i (gc.length.le.trans m) (l.trans_ne f)⟩

end Gaze
end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
