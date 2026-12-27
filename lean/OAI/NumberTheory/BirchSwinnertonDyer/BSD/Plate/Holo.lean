module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Expansion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlgebraicSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Frame

/-!
# Holomorphic forms and analytic log frames

Empty boundary: validity on slices is exactly holomorphicity.
Compare via inclusion to smooth forms.


-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


variable {r : R →+* ℂ} {x : X.space.pt r} {α : X.Raw}

namespace Boundary

variable {D : Boundary X}

lemma Valid.holo (ha : (none X).Valid (.hol r) α x) :
    (X.space.scene r).Holo (X.slice r α) x := by
  refine ha.induct_none (fun α => (X.space.scene r).Holo (X.slice r α) x)
    (fun hf => ((X.reg_hol ..).mp hf).holo_fn) ?_ ?_ ?_
  · intro a b h k
    rw [map_add]
    exact h.add k
  · intro f a hf h
    rw [map_mul, QP.slice_df]
    exact ((X.reg_hol ..).mp hf).holo_df.mul h
  · intro a b h e
    exact h.congr ((X.thread_match r x a b).mp e.symm)

lemma Valid.holo_alg (ha : (none X).Valid .alg α ⟨r,x⟩) :
    (X.space.scene r).Holo (X.slice r α) x :=
  ha.of_alg.holo

lemma Valid.holo_inner (ha : D.Valid (.hol r) α x) (hx : ⟨r,x⟩ ∈ D.Inner) :
    (X.space.scene r).Holo (X.slice r α) x :=
  ((valid_inner hx).mp ha).holo

private lemma lift_holo {a : (X.space.scene r).Form} (ha : (X.space.scene r).Holo a x) :
    ∃ α, (none X).Valid (.hol r) α x ∧ X.slice r α = a := by
  induction ha using Scene.holo_induction with
  | fn u hu =>
    obtain ⟨_,rfl⟩ := (Sch.All.injective_mk r).surjective_comp_right u
    exact ⟨_, .fn ((X.reg_hol ..).mpr hu), rfl⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨_,h,rfl⟩ := ih
    obtain ⟨_,k,rfl⟩ := ik
    exact ⟨_, h.add k, map_add ..⟩
  | more _ u _ hu ih =>
    obtain ⟨_,h,rfl⟩ := ih
    obtain ⟨_,rfl⟩ := (Sch.All.injective_mk r).surjective_comp_right u
    exact ⟨_, h.mul (.df ((X.reg_hol ..).mpr hu)), by rw [map_mul, QP.slice_df]; rfl⟩
  | congr _ b _ e ih =>
    obtain ⟨_,h,rfl⟩ := ih
    obtain ⟨β,rfl⟩ := X.slice_surjective r b
    refine ⟨β,h.congr ?_,rfl⟩
    rw [punct_none]
    exact (X.thread_match ..).mpr e.symm

lemma valid_holo :
    (none X).Valid (.hol r) α x ↔ (X.space.scene r).Holo (X.slice r α) x := by
  refine ⟨Valid.holo, fun h => ?_⟩
  obtain ⟨_,k,e⟩ := lift_holo h
  refine k.congr ?_
  rw [punct_none]
  exact (X.thread_match r x ..).mpr (by rw [e]; exact Eventually.of_forall fun _ => rfl)

lemma valid_holo_inner (hx : ⟨r,x⟩ ∈ D.Inner) :
    D.Valid (.hol r) α x ↔ (X.space.scene r).Holo (X.slice r α) x :=
  (valid_inner hx).trans valid_holo

end Boundary

namespace QP

variable (X r)

/-- The image of inclusion is the holomorphic forms. -/
lemma holSmooth_range {a} (ha : (X.space.scene r).Good a x) :
    (X.space.scene r).germ x a ∈ (X.holSmooth r).range x ↔
      (X.space.scene r).Holo a x := by
  constructor
  · rintro ⟨b,e⟩
    obtain ⟨β,h,rfl⟩ := (Boundary.none X).exists_germ (.hol r) b
    exact h.holo.congr (((X.space.scene r).germ_eq h.good_slice ha).mp
      ((X.holSmooth_germ r h).symm.trans e))
  · intro h
    obtain ⟨_,k,rfl⟩ := Boundary.lift_holo h
    exact ⟨_, X.holSmooth_germ r k⟩

end QP

namespace Boundary.Plaque

variable {D : Boundary X} (p : D.Plaque)

lemma holo_coord (hx : p.c.contains x) (i : p.ι) :
    (X.space.scene r).HolAt (Salon ℂ) (fun y => p.coordFn i ⟨r,y⟩) x :=
  X.holAt_of_algAt _ (p.coord_algAt (x := ⟨r,x⟩) hx _)

lemma holo_eqn (hx : p.c.contains x) (i : D.I) :
    (X.space.scene r).HolAt (Salon ℂ) (fun y => p.eqn i ⟨r,y⟩) x :=
  X.holAt_of_algAt _ (p.clears (x := ⟨r,x⟩) hx _).algAt

lemma cdim (hx : p.c.contains x) : (X.space.scene r).cdim x = Fintype.card p.ι :=
  (X.space.scene_cdim r x).trans (p.card_eq_finrank (y := ⟨r,x⟩) hx).symm

lemma frame_atom (hx : p.c.contains x) (hin : ⟨r,x⟩ ∈ D.Inner) :
    (X.space.scene r).Frame (fun i => X.slice r (p.atom i)) x := by
  refine .mk' (fun i => (p.valid_atom (v := .hol r) (x := x) hx i).holo_inner hin)
    (fun i => Eventually.of_forall fun y => (X.deg_iff.mp (p.deg_atom i)) ⟨r,y⟩)
    (by rw [p.cdim hx, Nat.card_eq_fintype_card]) ?_
  have h := (p.independent_mono (y := ⟨r,x⟩) hx hin).comp (fun i => {i}) Finset.singleton_injective
  simpa only [Function.comp_def, mono_singleton] using! h

lemma frame_coord (hx : p.c.contains x) :
    (X.space.scene r).Frame
      (fun i => (X.space.scene r).df (fun y => p.coordFn i ⟨r,y⟩)) x := by
  let q := plain p.coord
  have e (i : p.ι) : (X.space.scene r).df (fun y => p.coordFn i ⟨r,y⟩) =
      X.slice r (q.atom i) := by
    have hi : i ∉ Set.range q.slot := by rintro ⟨j,_⟩; exact (j.val : Empty).elim
    rw [q.atom_free hi, QP.slice_df]; rfl
  simp only [e]
  exact q.frame_atom hx (mem_inner_none _)

variable (r)

lemma slice_mono (s : Finset p.ι) :
    X.slice r (p.mono s) = pword (fun i => X.slice r (p.atom i)) s :=
  map_pword ..

lemma slice_atom (i : p.ι) :
    X.slice r (p.atom i) =
      (fun y => p.denom i ⟨r,y⟩)⁻¹ •
        (X.space.scene r).df (fun y => p.coordFn i ⟨r,y⟩) := by
  rw [p.atom_eq, ← X.slice_df]; rfl

variable {r}

/-- Analytic form of the log expansion theorem. -/
lemma valid_hol_iff [GoodBase R] (hx : p.c.contains x) :
    D.Valid (.hol r) α x ↔
      ∃ c : Finset p.ι → X.space.pt r → ℂ,
        (∀ s, (X.space.scene r).HolAt (Salon ℂ) (c s) x) ∧
        ∀ᶠ y in 𝓝 x, ⟨r,y⟩ ∈ D.Inner →
          X.slice r α y = ∑ s, c s y • X.slice r (p.mono s) y := by
  rw [p.valid_iff (v := .hol r) (x := x) hx]
  constructor
  · rintro ⟨a,ha,e⟩
    refine ⟨fun s y => a s ⟨r,y⟩, fun s => (X.reg_hol ..).mp (ha s), ?_⟩
    filter_upwards [(D.eventually_punct _).mp e] with y he hy
    exact (he hy).trans (Finset.sum_apply ..)
  · rintro ⟨c,hc,e⟩
    choose a ha using fun s => (Sch.All.injective_mk r).surjective_comp_right (c s)
    change ∀ s, (fun y => a s ⟨r,y⟩) = c s at ha
    refine ⟨a, fun s => (X.reg_hol ..).mpr (by rw [ha]; exact hc s),
      (D.eventually_punct _).mpr ?_⟩
    filter_upwards [e] with y he hy
    refine (he hy).trans ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun s _ => by rw [← ha]; rfl

end Boundary.Plaque
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
