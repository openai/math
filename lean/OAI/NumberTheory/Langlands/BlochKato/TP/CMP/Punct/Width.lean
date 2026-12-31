module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Band
import Mathlib.Basic.ENNReal.Operations

/-!
# Edge-slot width accounting in a band

On a submodule invariant under rewrites and gates in one orientation,
slot mass is additive in width. This uses no volume computation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open scoped ENNReal

section

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  {Y : Type} [AddCommGroup Y] [Module E.R Y]

/-- Relative weight, measured by mapping to the quotient. -/
def mass (p k : Submodule E.R X) := wt (p.map k.mkQ)

variable {p q k l : Submodule E.R X}

theorem mass_mono (h : p ≤ q) (k) : mass p k ≤ mass q k :=
  wt_mono (Submodule.map_mono h)

theorem mass_add (p : Submodule E.R X) (h : k ≤ l) :
    mass p l + mass (p ⊓ l) k = mass p k := by
  let f := k.liftQ l.mkQ (by rwa [Submodule.ker_mkQ])
  have he : (p.map k.mkQ).map f = p.map l.mkQ := by rw [← Submodule.map_comp]; rfl
  have hk : p.map k.mkQ ⊓ f.ker = (p ⊓ l).map k.mkQ := by
    have hker : f.ker.comap k.mkQ = l := l.ker_mkQ
    rw [Submodule.map_inf_eq_map_inf_comap, hker]
  simpa only [he,hk,mass] using wt_map_add (p.map k.mkQ) f

theorem wt_le_mass {u : Submodule E.R Y} (f : Y →ₗ[E.R] X)
    (h : ∀ y ∈ u, f y ∈ p)
    (hk : ∀ y ∈ u, f y ∈ k → y = 0) :
    wt u ≤ mass p k := by
  let g := k.mkQ.comp f
  rw [← wt_map u g]
  · exact wt_mono (by rintro _ ⟨y,hy,rfl⟩; exact ⟨_, h y hy, rfl⟩)
  rw [disjoint_iff]
  refine bot_unique (fun y hy => hk y hy.1 ?_)
  rw [← k.ker_mkQ]
  exact hy.2

theorem wt_prod (p : Submodule E.R X) (q : Submodule E.R Y) :
    wt (p.prod q) = wt p + wt q := by
  unfold wt
  rw [← E.length_prod]
  exact E.length_equiv {
    toFun := fun x => (⟨_, x.2.1⟩, ⟨_, x.2.2⟩)
    invFun := fun x => ⟨(x.1,x.2), x.1.2, x.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

end

namespace Cap

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι} (C : Cap D)
  {i j k l : ι} {a b r t : ℝ} {x y : X}
  {p : Submodule E.R X}

/-- Submodule with edge charts at i. -/
structure Chart (p : Submodule E.R X) (i j : ι) : Prop where
  ne : i ≠ j
  below : p ≤ D.part C.below
  rewrite (r a : ℝ) : Stable p (C.R i j r a)
  slice (a w : ℝ) : Stable p (D.slice (axis i) a w)

/-- Mass of image in slot. -/
def width (p : Submodule E.R X) (i j : ι) (r : ℝ) := mass p (C.K i j r)

namespace Chart

variable {C}

theorem gate_wt (h : C.Chart p i j) (a r) :
    wt (p ⊓ D.part (gate i a r)) = C.width p i j r :=
  C.wt_gate h.below h.ne (h.rewrite r a)

theorem add (h : C.Chart p i j) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    C.width p i j r + C.width p i j t = C.width p i j (r+t) := by
  rw [← h.gate_wt 0 r, ← h.gate_wt (0+r) t, ← h.gate_wt 0 (r+t), ← wt_sup]
  · congr 1
    refine le_antisymm (sup_le ?_ ?_) ?_
    · exact fun _ hx => ⟨hx.1, ((D.mem_part.mp hx.2).widen (by linarith)).mem⟩
    · exact fun _ hx => ⟨hx.1, ((D.mem_part.mp hx.2).expand (by linarith) (by linarith)).mem⟩
    · intro x hx
      have eq : D.slice (axis i) 0 r x + D.slice (axis i) (0+r) t x = x := by
        rw [add_comm, D.slice_eq (cont_axis i) _ ht, D.slice_eq (cont_axis i) _ hr,
          sub_add_sub_cancel, add_assoc, ← D.slice_eq (cont_axis i) _ (add_nonneg hr ht)]
        exact (D.mem_part.mp hx.2).slice_eq
      exact Submodule.mem_sup.mpr ⟨_, ⟨h.slice _ _ hx.1, (D.on_slice ..).mem⟩,
        _, ⟨h.slice _ _ hx.1, (D.on_slice ..).mem⟩, eq⟩
  · rw [disjoint_iff]
    refine bot_unique (fun _ hx => ?_)
    exact ((D.mem_part.mp hx.1.2).right.inter (D.mem_part.mp hx.2.2).left).zero
      (fun _ hp => (mem_low.mp hp.1).not_ge hp.2)

theorem pos (h : C.Chart p i j) (hp : p ≠ ⊥) (hr : 0 < r) :
    0 < C.width p i j r := by
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp hp
  obtain ⟨a,ha⟩ := (D.boxed_axis (D.mem_part.mp (h.below hx)) i).exists_slice
    (cont_axis i) hr hne
  rw [← h.gate_wt a, pos_iff_ne_zero, Ne, wt_eq_zero]
  exact (Submodule.ne_bot_iff _).mpr ⟨_, ⟨h.slice _ _ hx,(D.on_slice ..).mem⟩, ha⟩

theorem lt (h : C.Chart p i j) (hp : p ≠ ⊥) (hr : 0 ≤ r) (hrt : r < t)
    (hf : C.width p i j r < ⊤) : C.width p i j r < C.width p i j t := by
  calc
    _ = _ + (0 : ℝ≥0∞) := (add_zero _).symm
    _ < C.width p i j r + C.width p i j (t-r) :=
      (ENNReal.add_lt_add_iff_left hf.ne).mpr (h.pos hp (by linarith))
    _ = _ := by rw [h.add hr (sub_nonneg.mpr hrt.le), add_sub_cancel]

end Chart
end Cap
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
