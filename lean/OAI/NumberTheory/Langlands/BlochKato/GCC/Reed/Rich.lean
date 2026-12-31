module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Reed.Chimes
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Reed.Cutter
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Panel.Window
import OAI.NumberTheory.Langlands.LieUnits

/-!
# Two refinements by line cuts

Starting from one Lie quotient (on the connected kernel) and reflection
data there, go to a central enlargement allowing fundamental weights;
then enlarge by a permutation module of lines. The latter ensures *all*
lines of the final connected compact Lie group form a single permutation
lattice; this is the key use of Stone-Weierstrass in the argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Reed

open LieTheory.Langlands

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {G : Roof Γ}

/-- All labels available, and full line lattice a permutation module. -/
structure Rich (G : Roof Γ) [IsCompactLie G.ker] [RootGeometry.{0}] : Prop where
  clear {S : SubTor G.ker} (hS : S.IsMax) (P : S.Chamber) : Clear hS P
  plays : Plays (ContinuousMonoidHom.id G.ker)

def pane (w : Panel G) : G.ker →ₜ* w.K.ker := ⟨w.k,w.continuous_k⟩

lemma pane_ker (w : Panel G) (x : G.ker) :
    x ∈ (pane w).ker ↔ x.val ∈ w.f.ker :=
  ⟨fun h => congrArg Subtype.val (show w.k x = 1 from h), fun h => Subtype.ext h⟩

private lemma stable (w : Panel G) (g : G) (x : G.ker) (hx : x ∈ (pane w).ker) :
    MulAut.conjNormal g x ∈ (pane w).ker := by
  rw [pane_ker] at hx ⊢
  exact (inferInstance : w.f.ker.Normal).conj_mem _ hx g

private lemma refines (w v : Panel G) (h : (pane v).ker ≤ (pane w).ker) :
    v.f.ker ≤ w.f.ker := by
  intro x hx
  have a : x ∈ G.ker := by
    rw [MonoidHom.mem_ker, ← v.π_f x, MonoidHom.mem_ker.mp hx, map_one]
  exact (pane_ker w ⟨x,a⟩).mp (h ((pane_ker v _).mpr hx))

private lemma shift_plays (v : Panel G) (h : Plays (pane v)) :
    Plays (ContinuousMonoidHom.id v.K.ker) := by
  obtain ⟨D,d,e,k⟩ := h
  refine ⟨D,d,e,fun g => ?_⟩
  obtain ⟨g,rfl⟩ := v.surjective g
  obtain ⟨σ,hσ⟩ := k g
  refine ⟨σ,fun c l he => hσ c l fun x => ?_⟩
  have eq : pane v (MulAut.conjNormal g x) = MulAut.conjNormal (v.f g) (pane v x) := by
    apply Subtype.ext
    change v.f (g * x.val * g⁻¹) = _
    rw [map_mul,map_mul,map_inv]; rfl
  rw [eq]; exact he _

variable [T1Space Γ]

private lemma initial (X : URep G) :
    ∃ w : Panel G, IsCompactLie w.K.ker ∧ w.f.ker ≤ X.ρ.ker := by
  let f := X.ρ.toHomUnits
  have c : Continuous f := Units.continuous_iff.mpr
    ⟨X.continuous_ρ, X.continuous_ρ.comp continuous_inv⟩
  obtain ⟨w,e⟩ := Panel.by_normal (G.ker ⊓ f.ker)
    ((isClosed_singleton.preimage G.continuous).inter (isClosed_eq c continuous_const))
    inf_le_left
  have : IsLie w.K.ker := w.lie (f.comp G.ker.subtype)
    (c.comp continuous_subtype_val) (by
      ext x
      rw [show w.k.ker = (pane w).ker from rfl, pane_ker, e, Subgroup.mem_inf,
        and_iff_right x.property]; rfl)
  refine ⟨w,IsLie.isCompactLie _,?_⟩
  rw [e]
  exact fun x hx => congrArg Units.val (show f x = 1 from hx.2)

variable (w : Panel G) [IsCompactLie w.K.ker]

private lemma cut_window {s} (h : Dry (pane w) s) :
    ∃ v : Panel G, IsCompactLie v.K.ker ∧ (pane v).ker = cut (pane w) s := by
  obtain ⟨v,e⟩ := Panel.by_stable (cut _ _) (cut_closed _ _) h.stable
  have : IsLie v.K.ker := cut_lie _ _ h.fin (pane v) v.surjective_k e
  exact ⟨v,IsLie.isCompactLie _,e⟩

variable [ConnectedSpace G.ker] [RootGeometry.{0}]

private theorem enrich_from (line : FilteredLine G.ker) {T : SubTor w.K.ker} (hT : T.IsMax)
    {Q : T.Chamber} (C : Chimes (pane w) Q) :
    ∃ v : Panel G, ∃ _ : IsCompactLie v.K.ker, Rich v.K ∧ v.f.ker ≤ w.f.ker := by
  obtain ⟨s,sub,dry⟩ := dry_extend (pane w) (stable w) C.seed C.fin C.invariant
  obtain ⟨u,iu,eu⟩ := cut_window w dry
  have := u.connected
  have : Module.Finite ℤ (Lines u.K.ker) := finite_lines
  obtain ⟨D,d,b,hb⟩ := exists_scale (pane u) line
  have moreDry := dry.more_dry hb
  obtain ⟨v,iv,ev⟩ := cut_window w moreDry
  have := w.connected
  have := v.connected
  have plays := hb.plays _ v.surjective_k
    (hb.more_eq u.surjective_k eu (pane v) v.surjective_k ev)
  refine ⟨v,iv,⟨fun hS P => ?_,shift_plays v plays⟩,
    refines w v (ev ▸ cut_le (pane w) _)⟩
  exact C.clear_cut hT hS P w.surjective_k (fun c hc => Or.inl (sub hc))
    moreDry.inv (pane v) v.surjective_k ev

/-- Every representation test can be refined by a rich window, given
the two inputs: filtered permutation lines on the full kernel and
reflective line data on each Lie stage. -/
theorem rich_window (X : URep G) (line : FilteredLine G.ker)
    (fund : ∀ (w : Panel G) [IsCompactLie w.K.ker] {T : SubTor w.K.ker},
      T.IsMax → ∀ Q : T.Chamber, Nonempty (Chimes (pane w) Q)) :
    ∃ v : Panel G, ∃ _ : IsCompactLie v.K.ker, Rich v.K ∧ v.f.ker ≤ X.ρ.ker := by
  obtain ⟨w₀,iw,le⟩ := initial X
  obtain ⟨T,hT⟩ := SubTor.exists_isMax w₀.K.ker
  obtain ⟨Q⟩ := T.exists_chamber
  obtain ⟨C⟩ := fund w₀ hT Q
  obtain ⟨v,iv,r,l⟩ := enrich_from w₀ line hT C
  exact ⟨v,iv,r,l.trans le⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Reed
