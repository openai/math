module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
# Fibered cochains

Push singular cochains along a bundle. For now abstract the
pushed sheaf (`Vertical`) through its global cochain map and germ
criterion: a cochain gives the zero germ iff it vanishes over a
base neighborhood. Here we show its cohomology sheaves are local
systems, and stalks compute cohomology of fibers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin

open Sing Set Function Filter _root_.Topology Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Type} [AddCommGroup M]

/-- Restriction commutes with pullback. -/
lemma res_pull {s : Set X} {t : Set Y} {g : X → Y}
    (hg : Continuous g) (h : MapsTo g s t) (a : Co Y M) :
    res s M (pull hg M a) = pull (hg.restrict h) M (res t M a) :=
  (pull_pull ..).trans (pull_pull (hg.restrict h) continuous_subtype_val a).symm

abbrev sub {s t : Set X} (h : s ⊆ t) (M : Type) [AddCommGroup M] :=
  pull (continuous_inclusion h) M

lemma sub_res {s t : Set X} (h : s ⊆ t) (a : Co X M) :
    sub h M (res t M a) = res s M a :=
  pull_pull ..

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
  {p : E → X} {x : X}

abbrev small (p : E → X) {U : Set X} (hx : x ∈ U) (M : Type) [AddCommGroup M] :=
  sub (preimage_mono (f := p) (singleton_subset_iff.mpr hx)) M

/-- Neighborhood with cohomology of fibers. -/
abbrev GoodOpen (p : E → X) (M : Type) [AddCommGroup M] (U : Set X) : Prop :=
  IsOpen U ∧ ∀ x (hx : x ∈ U), (small p hx M).QI

variable (M) in
private lemma res_prod_qi (hp : IsProduct p) [ContractibleSpace X] (x : X) :
    (res (p ⁻¹' {x}) M).QI := by
  obtain ⟨e,_,he⟩ := hp.exists_trivialization x
  let hr := continuous_snd.comp e.continuous
  have b : Bijective (bPull hr M) := by
    rw [bPull_comp continuous_snd e.continuous]
    exact (pull_qi_homeomorph ..).bijective.comp (pull_qi_snd ..).bijective
  have h : LeftInverse (bRes (p ⁻¹' {x}) M) (bPull hr M) := by
    intro a
    rw [bPull_bPull,bPull_congr (hr.comp (continuous_subtype_val (p:= fun y => y ∈ p ⁻¹' {x}))) continuous_id M
      (fun z => congrArg Prod.snd (he z)),bPull_id]
    rfl
  exact ⟨(h.rightInverse_of_surjective b.2).injective,h.surjective⟩

variable (M) in
lemma exists_good [OpenLC X] (hp : IsBundle p) {S : Set X} (h : S ∈ 𝓝 x) :
    ∃ U, x ∈ U ∧ GoodOpen p M U ∧ U ⊆ S := by
  obtain ⟨V,hv,tr⟩ := hp.locally x
  obtain ⟨U,⟨hx,ho,_⟩,hu⟩ := (OpenLC.basis x).mem_iff.mp (inter_mem hv h)
  change U ⊆ V ∩ S at hu
  have prod := tr.mono hp.continuous (hu.trans inter_subset_left)
  refine ⟨U,hx,⟨ho,?_⟩,hu.trans inter_subset_right⟩
  intro y hy
  let e := (TopPB.restrictPreimage hp.continuous U).fiber ⟨y,hy⟩
  have qi := res_prod_qi M prod (⟨y,hy⟩ : U)
  let hj := continuous_inclusion (preimage_mono (f := p) (singleton_subset_iff.mpr hy))
  change (pull hj M).QI
  have t : ((pull e.continuous M).comp (pull hj M)).QI := by
    rw [← pull_comp,pull_congr (hj.comp e.continuous) continuous_subtype_val M
      (fun _ => Subtype.ext rfl)]
    exact qi
  exact (pull_qi_homeomorph e M).comp_left_iff.mp t

/-- Weak specification of the pushforward of the singular
cochain sheaf along p. -/
structure Vertical (p : E → X) (M : Type) [AddCommGroup M] where
  V : Sheaf X
  pack : (Co E M).Hom V.Γ
  onto (x : X) : Surjective ((V.eval x).comp pack)
  test (x : X) (a : Co E M) : pack a x = 0 ↔ ∃ U ∈ 𝓝 x, res (p ⁻¹' U) M a = 0

namespace Vertical

variable (v : Vertical p M)

abbrev ev (x) := (v.V.eval x).comp v.pack

lemma vanishes {a} (h : v.ev x a = 0) :
    res (p ⁻¹' {x}) M a = 0 := by
  obtain ⟨U,hx,ha⟩ := (v.test x _).mp h
  rw [← sub_res (preimage_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hx))),ha,map_zero]

def fiber (x) : (v.V.stalk x).Hom (Co (p ⁻¹' {x}) M) :=
  (v.ev x).desc (res _ M) (v.onto x) (fun _ => v.vanishes)

lemma fiber_ev (x a) : v.fiber x (v.ev x a) = res (p ⁻¹' {x}) M a :=
  DG.Hom.desc_apply ..

private lemma near_cycle {U : Set X} (h : U ∈ 𝓝 x) {a : Co E M}
    (c : (Co _ M).Cycle (res (p ⁻¹' U) M a)) :
    (v.V.stalk x).Cycle (v.ev x a) :=
  ((v.ev x).d_apply₀ a).trans ((v.test _ _).mpr
    ⟨U,h,((res _ _).d_apply₀ a).symm.trans c⟩)

lemma fiber_qi [OpenLC X] (hp : IsBundle p) (x) : (v.fiber x).QI := by
  refine ⟨(DG.Hom.H_injective_iff _).mpr ?_,(DG.Hom.H_surjective_iff _).mpr ?_⟩
  · intro z cz bz
    obtain ⟨a,rfl⟩ := v.onto x z
    obtain ⟨W,hw,ha⟩ := (v.test _ _).mp (((v.ev x).d_apply₀ a).symm.trans cz)
    obtain ⟨U,hx,hu,s⟩ := exists_good M hp hw
    replace bz : (Co _ M).Boundary (small p hx M (res (p ⁻¹' U) M a)) := by
      rw [sub_res,← v.fiber_ev]; exact bz
    have c : (Co _ M).Cycle (res (p ⁻¹' U) M a) := by
      rw [DG.Cycle,DG.Hom.d_apply₀,← sub_res (preimage_mono s),ha,map_zero]
    obtain ⟨b,hb⟩ := (small p hx M).H_injective_iff.mp (hu.2 x hx).1 _ c bz
    obtain ⟨b,rfl⟩ := res_surjective _ _ b
    exact ⟨v.ev x b,((v.ev x).d_apply₀ b).trans (by
      rw [← sub_eq_zero,← map_sub]
      exact (v.test x _).mpr ⟨U,hu.1.mem_nhds hx,
        by rw [map_sub,← DG.Hom.d_apply₀,hb,sub_self]⟩)⟩
  · intro z cz
    obtain ⟨U,hx,hu,_⟩ := exists_good M hp (x := x) univ_mem
    obtain ⟨b,cb,hb⟩ := (small p hx M).H_surjective_iff.mp (hu.2 x hx).2 z cz
    obtain ⟨a,rfl⟩ := res_surjective _ _ b
    rw [sub_res,← v.fiber_ev] at hb
    exact ⟨_,v.near_cycle (hu.1.mem_nhds hx) cb,hb⟩

lemma habitable [OpenLC X] (hp : IsBundle p)
    (hf : ∀ x, Finite (Betti (p ⁻¹' {x}) M)) : Habitable v.V := by
  refine .of (fun x => Finite.of_injective _ (v.fiber_qi hp x).1) (fun x => ?_)
  obtain ⟨U,hx,hu,_⟩ := exists_good M hp (x := x) univ_mem
  refine ⟨U,Betti (p ⁻¹' U) M,fun y hy =>
    ((small p hy M).H.inverse₀ (hu.2 y hy)).comp (v.fiber y).H,
    hx,hu.1,fun y _ => (DG.Hom.bijective_inverse ..).comp (v.fiber_qi hp y),?_⟩
  intro d
  obtain ⟨b,c,rfl⟩ := (Co _ M).exists_cl d
  obtain ⟨a,rfl⟩ := res_surjective _ _ b
  have hc y (hy : y ∈ U) := v.near_cycle (hu.1.mem_nhds hy) c
  classical
  refine ⟨fun y => if hy : y ∈ U then (v.V.stalk y).cl _ (hc y hy) else 0,?_⟩
  intro y hy
  refine ⟨⟨_,(v.pack a).good y,(hu.1.eventually_mem hy).mono fun z hz =>
    ⟨hc z hz,by dsimp only; rw [_root_.dite_eq_left hz]; rfl⟩⟩,?_⟩
  dsimp only
  rw [_root_.dite_eq_left hy,DG.Hom.comp_apply]
  apply (hu.2 y hy).1
  rw [DG.Hom.apply_inverse₀,DG.Hom.H_cl,DG.Hom.H_cl]
  apply DG.cl_congr
  rw [v.fiber_ev,sub_res]

lemma natural {r : F → Y} (w : Vertical r M) (q : CMap Y X) {g : F → E}
    (hg : Continuous g) (sq : p ∘ g = q ∘ r) :
    ∃ u : v.V.Map q w.V, ∀ a, u.Γ (v.pack a) = w.pack (pull hg M a) := by
  have rel (y) (a) (h : v.ev (q y) a = 0) : w.ev y (pull hg M a) = 0 := by
    obtain ⟨U,hy,ha⟩ := (v.test _ _).mp h
    have m : MapsTo g (r ⁻¹' (q ⁻¹' U)) (p ⁻¹' U) := by
      intro z hz
      change (p ∘ g) z ∈ U
      rw [sq]; exact hz
    exact (w.test _ _).mpr ⟨_,q.tendsto y hy,by rw [res_pull hg m,ha,map_zero]⟩
  let φ y := (v.ev (q y)).desc ((w.ev y).comp (pull hg M)) (v.onto _) (rel y)
  have e y a : φ y (v.pack a (q y)) = w.pack (pull hg M a) y :=
    (v.ev (q y)).desc_apply _ _ _ a
  refine ⟨⟨φ,?_⟩,fun a => DFunLike.ext _ _ (fun y => e y a)⟩
  intro y s hs
  obtain ⟨a,ha⟩ := v.onto _ (s (q y))
  apply (w.pack (pull hg M a)).good y |>.congr

  filter_upwards [(q.tendsto y).eventually (((v.pack a).good _).eq hs ha)] with z hz
  exact (e z a).symm.trans (congrArg (φ z) hz)

end Vertical
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin
