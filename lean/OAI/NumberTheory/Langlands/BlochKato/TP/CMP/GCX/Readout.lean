module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Amp.Many
public import OAI.GroupTheory.Langlands.GC.GMod.Cochains
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Readout on amplified homogeneous cochains -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open Function

open GroupTheory.Langlands.GC (GMod Row)

variable {R : Type} [Ring R]
    {G V : Type} [Group G] [TopologicalSpace G] [TopologicalSpace V]

lemma compactRow [CompactSpace V] (n : ℕ) : CompactSpace (Row V n) := by
  induction n with
  | zero => exact inferInstanceAs (CompactSpace Unit)
  | succ n ih => exact inferInstanceAs (CompactSpace (V × Row V n))

def coord (A : GMod G) (s : G → V → V) {i : ℕ} (t : Row V (i+1)) :
    (A.homog s).X i →+ A :=
  AddMonoidHom.mk' (fun x ↦ x.1 t) (fun _ _ ↦ rfl)

lemma coord_cob (A : GMod G) (s : G → V → V) {i : ℕ} (t : Row V (i+2)) :
    (coord A s t).comp ((A.homog s).d i) = Row.cob (coord A s) t := by
  ext x
  exact Row.cob_val (AddMonoidHom.mk' (fun h : _ →+ A ↦ h x) (fun _ _ ↦ rfl))
    (coord A s) t

namespace Amp

variable (F : Amp R) (A : GMod G) (s : G → V → V) {i : ℕ}

def out (i : ℕ) : F.obj ((A.homog s).X i) →ₗ[R] (Row V (i+1) → F.obj A) :=
  .pi fun t ↦ F.map (coord A s t)

lemma out_val (x : F.obj ((A.homog s).X i)) (t) :
    F.out A s i x t = F.map (coord A s t) x := rfl

lemma out_inj (i : ℕ) : Injective (F.out A s i) := by
  intro x y h
  exact F.detect (coord A s) (fun _ e ↦ Subtype.ext (funext e)) (congrFun h)

lemma out_act (x : F.obj ((A.homog s).X i)) (g t) :
    F.out A s i x (Row.map (s g) t) = F.map (A.ρ g) (F.out A s i x t) := by
  rw [out_val, out_val, ← F.comp,
    show coord A s (Row.map (s g) t) = (A.ρ g).comp (coord A s t)
    from AddMonoidHom.ext (fun y ↦ y.2.2 g t)]

lemma out_d (x : F.obj ((A.homog s).X i)) :
    F.out A s (i+1) (F.map ((A.homog s).d i) x) = Row.cob (F.out A s i x) := by
  funext t
  rw [out_val, ← F.comp, coord_cob]
  let h := AddMonoidHom.mk' (fun f : _ →+ A ↦ F.map f x)
    (fun f g ↦ by rw [F.add, LinearMap.add_apply])
  exact (Row.cob_val h (coord A s) t).symm

lemma out_lc [DiscreteTopology A] (x : F.obj ((A.homog s).X i)) :
    IsLocallyConstant (F.out A s i x) := by
  obtain ⟨T,inst,fin,j,t,rfl⟩ := F.gen x
  have lc : IsLocallyConstant (fun u ↦ fun a ↦ (j a).1 u) :=
    (IsLocallyConstant.iff_continuous _).mpr (continuous_pi (fun a ↦ (j a).2.1))
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u
  refine (lc.eventually_eq u).mono fun v e ↦ ?_

  rw [out_val, out_val, ← F.comp, ← F.comp,
    show (coord A s v).comp j = (coord A s u).comp j from AddMonoidHom.ext (congrFun e)]

lemma out_lift [CompactSpace V]
    (y : Row V (i+1) → F.obj A) (lc : IsLocallyConstant y)
    (act : ∀ g u, y (Row.map (s g) u) = F.map (A.ρ g) (y u)) :
    y ∈ Set.range (F.out A s i) := by
  have := compactRow (V := V) (i+1)
  obtain ⟨T,inst,fin,j,t,ht,e⟩ := F.tag_many y lc.range_finite
  have lj : IsLocallyConstant j := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    exact (lc.eventually_eq u).mono fun _ h ↦ ht.detect (by rw [e, e, h])
  have eq g u : j (Row.map (s g) u) = (A.ρ g).comp (j u) :=
    ht.detect (by rw [F.comp, e, e, act])
  let l : T →+ (A.homog s).X i :=
    AddMonoidHom.mk' (fun a ↦ ⟨fun u ↦ j u a, (lj.comp (· a)).continuous, fun g u ↦
      DFunLike.congr_fun (eq g u) a⟩)
      (fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add ..))
  exact ⟨F.map l t, funext fun u ↦ by rw [out_val, ← F.comp]; exact e u⟩

lemma t2Row [T2Space V] (n : ℕ) : T2Space (Row V n) := by
  induction n with
  | zero => exact inferInstanceAs (T2Space Unit)
  | succ n ih => exact inferInstanceAs (T2Space (V × Row V n))

variable {H : Type} [Group H] [TopologicalSpace H] (p : H →ₜ* G)

lemma row_cross (n : ℕ) (g : H) (t : Row H n) :
    Row.map p (Row.map (g * ·) t) = Row.map (p g * ·) (Row.map p t) := by
  rw [Row.map_map, Row.map_map]
  exact Row.map_congr (map_mul p g) _

lemma out_global [CompactSpace H] [CompactSpace G] [T2Space G] (surj : Surjective p)
    (y : Row H (i+1) → F.obj A) (lc : IsLocallyConstant y)
    (act : ∀ g u, y (Row.map (g * ·) u) = F.map (A.ρ (p g)) (y u))
    (desc : ∀ u v, Row.map p u = Row.map p v → y u = y v) :
    ∃ x, ∀ u, F.out A (· * ·) i x (Row.map p u) = y u := by
  obtain ⟨l,hl⟩ := surj.hasRightInverse
  let z := y ∘ Row.map l
  have r (t : Row G (i+1)) : Row.map p (Row.map l t) = t :=
    (Row.map_map ..).trans ((Row.map_congr hl _).trans (Row.map_id t))
  have e (u) : z (Row.map p u) = y u := desc _ _ (r _)
  have sp : Surjective (Row.map p (n := i+1)) := fun t ↦ ⟨_,r t⟩
  have lz : IsLocallyConstant z := by
    have := compactRow (V := H) (i+1)
    have := t2Row (V := G) (i+1)
    have c := Row.continuous_map (n := i+1) (map_continuous p)
    let : TopologicalSpace (F.obj A) := ⊥
    let : DiscreteTopology (F.obj A) := ⟨rfl⟩
    rw [IsLocallyConstant.iff_continuous,
      (c.isClosedMap.isQuotientMap c sp).continuous_iff,
      show z ∘ Row.map p = y from funext e]
    exact lc.continuous
  have h (g : G) (t) : z (Row.map (g * ·) t) = F.map (A.ρ g) (z t) := by
    obtain ⟨g,rfl⟩ := surj g
    obtain ⟨t,rfl⟩ := sp t
    rw [← row_cross, e, e, act]
  obtain ⟨x,hx⟩ := F.out_lift A _ z lz h
  exact ⟨x,by rw [hx]; exact e⟩

end Amp
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
