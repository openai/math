module
public import OAI.NumberTheory.Beal.Cone.Leg
public import OAI.NumberTheory.Beal.Cone.Tap
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Leg
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y I J : Type}
variable {M N : Leg L X} {f : I → X → L.K} {g : J → X → L.K}

theorem Gen.sim [Finite I] [Finite J] (hf : M.Gen f) (a : Plane)
    (hg : ∀ j, g j ∈ M.space) : (Fam.atom a f).Sim L.int (Fam.atom a g) := by
  let := Fintype.ofFinite I
  rw [← hf] at hg
  choose k hk using fun j => (Submodule.mem_span_range_iff_exists_fun _).mp (hg j)
  refine Fam.sim_iff.mpr ⟨(fun p => k p.2 p.1), Layout.At.pure (s := a) ?_, ?_⟩
  · intro p q h; dsimp only; rw [h.1 rfl, h.2 rfl]
  · intro x j
    dsimp only [Fam.atom]
    rw [← hk,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm (k j i : L.K) _

theorem Gen.init [Finite I] (hf : M.Gen f) (a : Plane) : (Fam.atom a f).Init L.int :=
  (hf.sim (g := fun _ : Unit => 1) a (fun _ => M.one)).trans
    (Fam.init_coord () (fun _ => rfl))

private theorem exists_body (M : Leg L X) (a : Plane) :
    ∃ b : Body L X, ∀ (I : Type) [Finite I] (f : I → X → L.K),
      M.Gen f → b.Gen (Fam.atom a f) := by
  obtain ⟨_,_,hg⟩ := M.exists_gen
  exact ⟨Body.ofFam L _ (hg.init a), fun _ _ _ hf =>
    (Body.ofFam_gen _).change (hg.sim a hf.mem) (hf.sim a hg.mem)⟩

/-- Place a leg at `a`. -/
def atSite (M : Leg L X) (a : Plane) : Body L X := (exists_body M a).choose

theorem Gen.atSite [Finite I] (hf : M.Gen f) (a : Plane) :
    (M.atSite a).Gen (Fam.atom a f) :=
  (exists_body M a).choose_spec _ _ hf

theorem atSite_mono (h : M ≤ N) (a : Plane) : M.atSite a ≤ N.atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  obtain ⟨_,_,hg⟩ := N.exists_gen
  exact ((hf.atSite a).le_iff (hg.atSite a)).mpr (hg.sim a (fun i => h (hf.mem i)))

@[simp] theorem atSite_zero (a : Plane) : (0 : Leg L X).atSite a = 0 :=
  ((gen_zero.atSite a).eq_iff Body.zero_gen).mpr <|
    Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => rfl⟩)
      (fun _ _ => rfl)

@[simp] theorem atSite_add (M N : Leg L X) (a : Plane) :
    (M+N).atSite a = M.atSite a + N.atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  obtain ⟨_,_,hg⟩ := N.exists_gen
  refine (((hf.add hg).atSite a).eq_iff ((hf.atSite a).add (hg.atSite a))).mpr <|
    Fam.sim_equiv (Equiv.refl _) ?_ (fun _ _ => rfl)
  rintro _ ⟨i,j⟩ ⟨i',j'⟩
  simp [Fam.atom,Fam.tmul,imp_and]

@[simp] theorem comap_atSite (M : Leg L X) (a : Plane) (v : Y → X) :
    (M.atSite a).comap v = (M.comap v).atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  exact ((hf.atSite a).comap v).unique ((hf.comap v).atSite a)

@[simp] theorem map_atSite (M : Leg L X) (a : Plane) (p : Plane → Plane) :
    (M.atSite a).map p = M.atSite (p a) := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  apply ((hf.atSite a).map p).unique
  dsimp only [Fam.map,Fam.atom]
  rw [Layout.map_atom]
  exact hf.atSite (p a)

@[simp] theorem shift_atSite (M : Leg L X) (a p : Plane) :
    (M.atSite a).shift p = M.atSite (a+p) := map_atSite ..

@[simp] theorem tap_atSite [Finite X] (a : Plane) (v : X → Y) :
    (tap L v).atSite a = Body.tap L a v := by
  let D := Layout.atom a (Set.range v)
  let e := Set.rangeFactorization v
  have h : (Body.tap L a v).Gen (Fam.basis D e) :=
    Body.view_gen_basis _ _ _ _ (by ext; simp [D,e])
  refine ((gen_tap_range.atSite a).eq_iff h).mpr <|
    Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  simp [Fam.atom,Fam.basis,e,Subtype.ext_iff]

end OAI.NumberTheory.Beal.Cone.Leg
