module
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
public import OAI.NumberTheory.BSD.C09.Vol.Section
public import Mathlib.Order.CompleteSublattice
import OAI.NumberTheory.BSD.Cat.Grid.Complete

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Pair
open C09 ShaFiniteness Stage Obj Set

variable {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}
  {ι : Type} [Finite ι]

def Local (a : Arena T ι) (s : Set ι) (u : a.X.Cut) :=
  ∀ L : CompleteSublattice a.X.Cut,
    (∀ i ∈ s, ∀ v, a.cyl i v ∈ L) → u ∈ L

namespace Local
variable {a : Arena T ι} {s : Set ι} {u v : a.X.Cut} {κ : Sort*}

theorem top : Local a s ⊤ := fun _ _ => CompleteSublattice.top_mem
theorem bot : Local a s ⊥ := fun _ _ => CompleteSublattice.bot_mem

theorem cyl {i} (hi : i ∈ s) {x} : Local a s (a.cyl i x) := fun _ h => h i hi x

theorem sup (hu : Local a s u) (hv : Local a s v) : Local a s (u ⊔ v) :=
  fun L h => L.supClosed' (hu L h) (hv L h)

theorem inf (hu : Local a s u) (hv : Local a s v) : Local a s (u ⊓ v) :=
  fun L h => L.infClosed' (hu L h) (hv L h)

theorem iInf {f : κ → a.X.Cut} (h : ∀ j, Local a s (f j)) : Local a s (⨅ j, f j) :=
  fun L hl => L.sInfClosed' (by rintro _ ⟨j,rfl⟩; exact h j L hl)

theorem iSup {f : κ → a.X.Cut} (h : ∀ j, Local a s (f j)) : Local a s (⨆ j, f j) :=
  fun L hl => L.sSupClosed' (by rintro _ ⟨j,rfl⟩; exact h j L hl)

theorem diag {i j} (hi : i ∈ s) (hj : j ∈ s) {p : Profile G} : Local a s (a.diag i j p) :=
  .iInf fun _ => .iInf fun _ => .iInf fun _ => .sup (.cyl hi) (.cyl hj)

theorem mono {s' : Set ι} (h : s ⊆ s') (hu : Local a s u) : Local a s' u :=
  fun _ k => hu _ fun _ hi => k _ (h hi)

end Local

section
variable {C : Stage} [C.Tensor] [C.TensorVol] [C.Full]

def Lc (X Y : C.Obj) : CompleteLatticeHom X.Cut (X ⊗ₒ Y).Cut where
  toFun u := u ⊗ₛ ⊤
  map_sSup' s := by rw [sSup_image, sSup_eq_iSup]; simp_rw [Cut.iSup_tens]
  map_sInf' s := by
    rw [← Cut.cross_bot, sInf_image, sInf_eq_iInf]
    simp_rw [Cut.iInf_cross, Cut.cross_bot]

def Rc (X Y : C.Obj) : CompleteLatticeHom Y.Cut (X ⊗ₒ Y).Cut where
  toFun v := ⊤ ⊗ₛ v
  map_sSup' s := by rw [sSup_image, sSup_eq_iSup]; simp_rw [Cut.tens_iSup]
  map_sInf' s := by
    rw [← Cut.bot_cross, sInf_image, sInf_eq_iInf]
    simp_rw [Cut.cross_iInf, Cut.bot_cross]

variable [C.TensorFlat] {X Y : C.Obj}

private theorem factor {u v w : (X ⊗ₒ Y).Cut}
    (hu : u ∈ (Lc X Y).range) (hv : v ∈ (Lc X Y).range)
    (hw : w ∈ (Rc X Y).range)
    (h : u ⊓ v = ⊥) : u ⊓ (v ⊔ w) ≤ w := by
  obtain ⟨m,rfl⟩ := hu
  obtain ⟨n,rfl⟩ := hv
  obtain ⟨z,rfl⟩ := hw
  rw [← map_inf] at h
  change (m ⊓ n) ⊗ₛ (⊤ : Y.Cut) = ⊥ at h
  change m ⊗ₛ ⊤ ⊓ n.cross z ≤ ⊤ ⊗ₛ z
  rw [Cut.tens_inf_cross, h, bot_sup_eq, top_inf_eq]
  exact Cut.tens_mono le_top le_rfl

end

variable [ArenaAPI] {a : Arena T ι}

set_option backward.isDefEq.respectTransparency false in
theorem separate {s : Set ι} {u v w : a.X.Cut} (hu : Local a s u) (hv : Local a s v)
    (hw : Local a sᶜ w) (h : u ⊓ v = ⊥) :
    u ⊓ (v ⊔ w) ≤ w := by
  classical
  let x := Arena.std T (fun i : s => a.w i)
  let y := Arena.std T (fun i : ↥(sᶜ) => a.w i)
  let f := Equiv.Set.sumCompl s
  obtain ⟨g⟩ := (a.pull f).exists_iso (x.pair y)
    (funext (by rintro (_ | _) <;> rfl))
  let l := Lc x.X.fiber y.X.fiber
  let r := Rc x.X.fiber y.X.fiber
  let j : a.X.Cut ≃o (x.pair y).X.Cut := g.e.fiber.cut
  let k : CompleteLatticeHom a.X.Cut (x.pair y).X.Cut := j
  let L := l.range.comap k
  let R := r.range.comap k
  have hl (i) (hi : i ∈ s) (v) : a.cyl i v ∈ L :=
    ⟨x.cyl ⟨i,hi⟩ v, (g.map_cyl_cast (.inl ⟨i,hi⟩) rfl v).symm⟩
  have hr (i) (hi : i ∈ sᶜ) (v) : a.cyl i v ∈ R :=
    ⟨y.cyl ⟨i,hi⟩ v, (g.map_cyl_cast (.inr ⟨i,hi⟩) rfl v).symm⟩
  rw [← j.le_iff_le, map_inf, map_sup]
  apply factor (hu L hl) (hv L hl) (hw R hr)
  change (k u ⊓ k v : (x.pair y).X.Cut) = ⊥
  exact (map_inf k u v).symm.trans ((congrArg k h).trans (map_bot k))

variable {J : Sort*}

/-- A local witness to distributivity of masking on a family of tests.
At one masked region, one test ("owner") implies a local condition
jointly monic with the mask; all other tests and all other masks are
supported off that region. -/
def Witness {K : Type} (t : J → a.X.Cut) (m : K → a.X.Cut) (k : K) : Prop :=
  m k = ⊥ ∨ ∃ (j : J) (s : Set ι) (u : a.X.Cut),
    t j ≤ u ∧ Local a s u ∧ Local a s (m k) ∧ u ⊓ m k = ⊥ ∧
    (∀ i, i ≠ j → Local a sᶜ (t i)) ∧
    ∀ l, l ≠ k → Local a sᶜ (m l)

private theorem one_step (t : J → a.X.Cut) (j : J)
    {s : Set ι} {u m v : a.X.Cut}
    (hu : Local a s u) (hm : Local a s m) (h : u ⊓ m = ⊥)
    (ht : t j ≤ u) (hw : ∀ i, i ≠ j → Local a sᶜ (t i))
    (hv : Local a sᶜ v) :
    (⨅ i, m ⊔ (v ⊔ t i)) = m ⊔ (⨅ i, v ⊔ t i) := by
  let z := ⨅ i, m ⊔ (v ⊔ t i)
  have hz : m ≤ z := le_iInf fun _ => le_sup_left
  refine le_antisymm ?_ (le_iInf fun i => sup_le_sup le_rfl (iInf_le _ i))
  conv_lhs =>
    change z
    rw [← inf_eq_right.mpr (show z ≤ m ⊔ (v ⊔ t j) from iInf_le _ j),
      sup_inf_assoc_of_le _ hz]
  refine sup_le_sup le_rfl (le_iInf fun i => ?_)
  by_cases hi : i = j
  · exact hi.symm ▸ inf_le_left
  have hi' : z ≤ m ⊔ (v ⊔ t i) := iInf_le _ i
  apply (inf_le_inf (sup_le_sup le_rfl ht) hi').trans
  rw [sup_inf_assoc_of_le _ (le_sup_of_le_right le_sup_left)]
  exact sup_le le_sup_left (separate hu hm (hv.sup (hw i hi)) h)

/-- Gluing distributed local masks. -/
theorem glue {K : Type} [Finite K] (t : J → a.X.Cut) (m : K → a.X.Cut)
    (h : ∀ k, Witness t m k) :
    (⨅ i, (⨆ k, m k) ⊔ t i) = (⨆ k, m k) ⊔ ⨅ i, t i := by
  classical
  cases nonempty_fintype K
  rw [← Finset.sup_univ_eq_iSup]
  generalize (Finset.univ : Finset K) = vs
  induction vs using Finset.induction_on with
  | empty => simp
  | @insert k vs hk ih =>
    rw [Finset.sup_insert]
    rcases h k with hz | ⟨j,s,u,ht,hu,hm,hd,hw,hv⟩
    · rwa [hz, bot_sup_eq]
    have hv' : Local a sᶜ (vs.sup m) := by
      rw [Finset.sup_eq_iSup]
      exact .iSup fun l => .iSup fun hl => hv l (by rintro rfl; contradiction)
    simp_rw [sup_assoc, one_step t j hu hm hd ht hw hv', ih]

end OAI.NumberTheory.BSD.C10.Pair
