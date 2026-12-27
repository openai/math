module
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Loop

/-!
# Existence of universal covering spaces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace TruncPath

variable {X : Type} [TopologicalSpace X] {a : X}
open Topology Path.Homotopic.Quotient

structure Univ (a : X) where
  proj : X
  q : Arc a proj


namespace Univ

def push (u : Univ a) {b} (p : Path u.proj b) : Univ a :=
  ⟨b, u.q.trans (.mk p)⟩

instance : TopologicalSpace (Univ a) where
  IsOpen A := ∀ u ∈ A, ∃ V ∈ 𝓝 u.proj,
    ∀ b (p : Path u.proj b), (∀ t, p t ∈ V) → u.push p ∈ A
  isOpen_univ := fun _ _ => ⟨_, Filter.univ_mem, fun _ _ _ => trivial⟩
  isOpen_inter _ _ h k := by
    rintro u ⟨hx,hy⟩
    obtain ⟨_,hx',rx⟩ := h u hx
    obtain ⟨_,hy',ry⟩ := k u hy
    exact ⟨_, Filter.inter_mem hx' hy', fun _ _ ht =>
      ⟨rx _ _ fun t => (ht t).1, ry _ _ fun t => (ht t).2⟩⟩
  isOpen_sUnion _ h := by
    rintro u ⟨A,ha,hu⟩
    obtain ⟨_,hv,r⟩ := h A ha u hu
    exact ⟨_,hv,fun _ _ ht => ⟨A,ha,r _ _ ht⟩⟩

theorem continuous_proj : Continuous (proj (a:=a)) :=
  continuous_def.mpr fun _ hs u hu => ⟨_,hs.mem_nhds hu, fun b p ht => by
    simpa [Set.mem_preimage,push] using ht 1⟩


theorem surjective_proj [PathConnectedSpace X] :
    Function.Surjective (proj (a:=a)) :=
  fun b => ⟨⟨_, .mk (PathConnectedSpace.somePath a b)⟩, rfl⟩

theorem open_proj [LocallyPathConnectedSpace X] : IsOpenMap (proj (a:=a)) := by
  intro A hA; apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨V,hV,r⟩ := hA u hu
  obtain ⟨S,⟨hS,hc⟩,hl⟩ := (path_connected_basis _).mem_iff.mp hV
  apply Filter.mem_of_superset hS
  intro b hb
  obtain ⟨p,hp⟩ := hc.joinedIn _ (mem_of_mem_nhds hS) _ hb
  exact ⟨_,r b p (fun t => hl (hp t)),rfl⟩

instance : MulAction (Loop a) (Univ a) where
  smul g u := ⟨u.proj, g • u.q⟩
  one_smul := by rintro ⟨b,q⟩; exact congrArg (mk b) (one_smul _ q)
  mul_smul := by rintro g h ⟨b,q⟩; exact congrArg (mk b) (mul_smul g h q)

theorem smul_mk (g : Loop a) (b) (q : Arc a b) : g • mk b q = mk b (g • q) := rfl

instance : ContinuousConstSMul (Loop a) (Univ a) where
  continuous_const_smul g := continuous_def.mpr fun A h u hu => by
    obtain ⟨V,hV,r⟩ := h (g • u) hu
    exact ⟨V,hV,fun b p ht => by
      change g • mk b _ ∈ A
      rw [smul_mk, smul_def, ← trans_assoc]
      exact r b p ht⟩

def sheet (u : Univ a) (V : Set X) : Set (Univ a) :=
  {v | ∃ p : Path u.proj v.proj, (∀ t, p t ∈ V) ∧ u.q.trans (.mk p) = v.q}

theorem mem_sheet (u : Univ a) {V : Set X} (hu : u.proj ∈ V) :
    u ∈ sheet u V := ⟨.refl _, fun _ => hu, trans_refl _⟩

theorem open_sheet (u : Univ a) {V : Set X} (hV : IsOpen V) :
    IsOpen (sheet u V) := by
  rintro v ⟨p,hp,e⟩
  refine ⟨V,hV.mem_nhds (by simpa using hp 1), fun _ p' hp' => ⟨p.trans p',?_,?_⟩⟩
  · intro t; rw [Path.trans_apply]; split
    · exact hp _
    · exact hp' _
  · rw [mk_trans, ← trans_assoc, e]; rfl


theorem disjoint_sheet (u : Univ a) {V : Set X} (hc : IsSimplyConnected V)
    (g : Loop a) {v} (hv : v ∈ sheet u V) (hg : g • v ∈ sheet u V) : g = 1 := by
  have : SimplyConnectedSpace V := hc
  obtain ⟨p,hp,e⟩ := hv
  obtain ⟨p',hp',e'⟩ := hg
  let x : V := ⟨u.proj, by simpa using hp 0⟩
  let y : V := ⟨v.proj, by simpa using hp 1⟩
  let sub (p : Path u.proj v.proj) (hp : ∀ t, p t ∈ V) : Path x y :=
    ⟨⟨fun t => ⟨p t,hp t⟩, by fun_prop⟩, Subtype.ext p.source, Subtype.ext p.target⟩
  let inc : C(V,X) := ⟨_,continuous_subtype_val⟩
  have eq : Path.Homotopic.Quotient.mk p = .mk p' :=
    congrArg (fun r : Arc x y => r.map inc)
      (Subsingleton.elim (.mk (sub p hp) : Arc x y) (.mk (sub p' hp')))
  have he : (Loop.arc g).trans v.q = v.q :=
    e'.symm.trans ((congrArg _ eq.symm).trans e)
  apply Loop.arc.injective
  simpa [trans_assoc] using congrArg (fun z : Arc a v.proj => z.trans v.q.symm) he

theorem covering [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hl : ∀ x : X, ∃ V, x ∈ V ∧ IsOpen V ∧ IsSimplyConnected V) :
    IsQuotientCoveringMap (proj (a:=a)) (Loop a) where
  toIsQuotientMap := open_proj.isQuotientMap continuous_proj surjective_proj
  apply_eq_iff_mem_orbit := by
    rintro ⟨b,p⟩ ⟨c,q⟩
    rw [MulAction.mem_orbit_iff]
    change b = c ↔ _
    constructor
    · rintro rfl
      obtain ⟨g,h⟩ := transitive q p
      exact ⟨g, congrArg (mk b) h⟩
    · rintro ⟨_,h⟩; exact congrArg proj h.symm
  disjoint := by
    intro u; obtain ⟨V,hv,ho,hc⟩ := hl u.proj
    refine ⟨_, (open_sheet u ho).mem_nhds (mem_sheet u hv), ?_⟩
    rintro g ⟨_, ⟨v,hv,rfl⟩,hg⟩
    exact disjoint_sheet u hc g hv hg

open unitInterval

theorem lift_continuous {Z : Type} [TopologicalSpace Z] [LocallyPathConnectedSpace Z]
    (f : C(Z,X)) (q : ∀ z, Arc a (f z))
    (hq : ∀ z z' (p : Arc z z'), (q z).trans (p.map f) = q z') :
    Continuous (fun z => mk (f z) (q z)) := by
  apply continuous_def.mpr
  intro A hA; apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨V,hV,r⟩ := hA (mk (f z) (q z)) hz
  obtain ⟨S,⟨hS,hc⟩,hl⟩ := (path_connected_basis z).mem_iff.mp
    (f.continuous.continuousAt.preimage_mem_nhds hV)
  apply Filter.mem_of_superset hS
  intro z' hz'
  obtain ⟨p,hp⟩ := hc.joinedIn _ (mem_of_mem_nhds hS) _ hz'
  change mk (f z') (q z') ∈ A
  rw [← hq z z' (.mk p)]
  exact r _ (p.map f.continuous) (fun t => hl (hp t))


theorem lift_path_aux (f : C(I,X)) {x y : X} (hx : x = f 0) (hy : y = f 1)
    (q : Arc a x) :
    ∃ F : C(I,Univ a), F 0 = mk x q ∧ proj ∘ F = f ∧
      F 1 = mk y (q.trans (((Path.Homotopic.Quotient.mk Path.id).map f).cast hx hy)) := by
  subst_vars
  have : ContractibleSpace I := (convex_Icc _ _).contractibleSpace
    (Set.nonempty_Icc.mpr zero_le_one)
  have : LocallyPathConnectedSpace I := (convex_Icc _ _).locallyPathConnectedSpace
  let r (t : I) : Arc 0 t := .mk (PathConnectedSpace.somePath 0 t)
  refine ⟨⟨_, lift_continuous f (fun t => q.trans ((r t).map f)) ?_⟩, ?_, rfl, ?_⟩

  · intro z z' p; rw [trans_assoc, ← map_trans, Subsingleton.elim ((r z).trans p) (r z')]
  · apply congrArg (mk (f 0))
    rw [Subsingleton.elim (r 0) (.refl _)]
    exact trans_refl _
  · apply congrArg (mk (f 1))
    rw [Subsingleton.elim (r 1) (.mk Path.id)]
    simp

theorem lift_path (u : Univ a) {x} (p : Path u.proj x) :
    ∃ F : C(I,Univ a), F 0 = u ∧ proj ∘ F = p ∧ F 1 = u.push p :=
  lift_path_aux p.toContinuousMap p.source.symm p.target.symm u.q

instance : PathConnectedSpace (Univ a) := by
  let u := mk a (.refl a)
  have h : ∀ v : Univ a, Joined u v := by
    rintro ⟨x,q⟩
    induction q using Path.Homotopic.Quotient.ind with
    | _ p =>
      obtain ⟨F,h₀,_,h₁⟩ := lift_path u p
      exact ⟨⟨F,h₀,h₁.trans (congrArg (mk x) (refl_trans _))⟩⟩
  exact ⟨⟨u⟩, fun x y => (h x).symm.trans (h y)⟩


theorem simply_connected (h : IsCoveringMap (proj (a:=a))) : SimplyConnectedSpace (Univ a) := by
  refine simply_connected_iff_paths_homotopic.mpr ⟨inferInstance, fun u v => ?_⟩
  have key (p : Arc u v) :
      p.map ⟨proj,h.continuous⟩ = u.q.symm.trans v.q := by
    induction p using Path.Homotopic.Quotient.ind with
    | _ p =>
      obtain ⟨F,h₀,hF,h₁⟩ := lift_path u (p.map h.continuous)
      have eq : u.push (p.map h.continuous) = v :=
        h₁.symm.trans ((congrFun (h.eq_of_comp_eq F.continuous p.continuous hF 0
          (h₀.trans p.source.symm)) 1).trans p.target)
      have q : u.q.trans (.mk (p.map h.continuous)) = v.q :=
        eq_of_heq (mk.inj (show mk _ _ = mk v.proj v.q from eq)).2
      rw [← q, symm_trans_assoc]
      rfl
  exact ⟨fun p q => h.injective_path_homotopic_map _ _ ((key p).trans (key q).symm)⟩

end Univ
end TruncPath
open TruncPath

theorem locallyPathConnected_of_localHomeo {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [LocallyPathConnectedSpace Y]
    {p : X → Y} (h : IsLocalHomeomorph p) : LocallyPathConnectedSpace X := by
  constructor
  intro x; constructor
  intro U
  refine ⟨fun hu => ?_, fun ⟨_,⟨hv,_⟩,hs⟩ => Filter.mem_of_superset hv hs⟩
  obtain ⟨e,hex,-⟩ := h x
  rw [← e.symm_map_nhds_eq hex, Filter.mem_map] at hu
  obtain ⟨V,⟨hv,hc⟩,hs⟩ := (path_connected_basis _).mem_iff.mp (Filter.inter_mem hu
    (e.open_target.mem_nhds (e.map_source hex)))
  refine ⟨_, ⟨?_, hc.image' (e.continuousOn_symm.mono (fun _ h => (hs h).2))⟩,
    Set.image_subset_iff.mpr (fun _ h => (hs h).1)⟩
  rw [← e.symm_map_nhds_eq hex, Filter.mem_map]
  exact Filter.mem_of_superset hv (Set.subset_preimage_image _ _)

/-- Existence of the universal covering space. -/
theorem exists_universal_cover (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hl : ∀ x : X, ∃ V, x ∈ V ∧ IsOpen V ∧ IsSimplyConnected V) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → X), SimplyConnectedSpace Y ∧
      LocallyPathConnectedSpace Y ∧ IsCoveringMap p ∧ Function.Surjective p := by
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  have c := (Univ.covering (a:=a) hl).isCoveringMap
  exact ⟨Univ a, inferInstance, Univ.proj, Univ.simply_connected c,
    locallyPathConnected_of_localHomeo c.isLocalHomeomorph, c, Univ.surjective_proj⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
