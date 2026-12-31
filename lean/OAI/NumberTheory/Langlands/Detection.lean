module

public import OAI.NumberTheory.Langlands.LatticeModifications.PolyCoeff
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesSwitch
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.QC.QSum
import OAI.NumberTheory.Langlands.AG.Grass.Kernel
import OAI.NumberTheory.Langlands.LatticeModifications.Fix.SplitResidue

/-! # Restriction to torus detects lattice operations -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
  {X Y Z : Space k}

def Watches (u : Y ⟶ X) : Prop :=
  ∀ ⦃S T : Space k⦄ ⦃f : T ⟶ S⦄, BRep f → ∀ (x : X ⟶ S) (α : Op f),
    α.Vanishes (u ≫ x) → α.Vanishes x

lemma Watches.comp {v : Z ⟶ Y} {u : Y ⟶ X}
    (hv : Watches v) (hu : Watches u) : Watches (v ≫ u) :=
  fun _ _ _ hf x α e => hu hf x α (hv hf _ _ (Category.assoc v u x ▸ e))

lemma BHomotopy.watches {u : Y ⟶ X} (hu : BHomotopy u) : Watches u := by
  intro S T f hf x α e W _ p s
  obtain ⟨_,_,_,r⟩ := obtain_pb p u
  apply (hu.bijective (hf.base s) r).1
  exact ((Op.vanishes_base s u).mpr e r).trans (map_zero (Op.baseₗ _)).symm

lemma Op.ProjLaw.watches {u : Y ⟶ X} {Q : Op u} {ξ : A Y} {n}
    (h : Q.ProjLaw ξ (n+1)) : Watches u := by
  intro S T f hf x α e W _ p s
  have z := (Op.vanishes_base s u).mpr e
  apply Op.ext
  intro D F _ b v q t w
  obtain ⟨_,_,a,r⟩ := obtain_pb u b
  have := h.proper.rep r
  have hw : ∃ x, push a x = w := by
    have hw := (h.basis r).pair (i := n) (j := 0) (by omega) w
    rw [ite_eq_left (by omega)] at hw
    exact ⟨_,hw⟩
  obtain ⟨y,rfl⟩ := hw
  have hv : (α.base s).Vanishes (a ≫ b) := by rw [← r.w]; exact z.comp _
  obtain ⟨_,_,_,t'⟩ := obtain_pb q a
  rw [zero_act,(α.base s).natural (t'.paste_horiz t) t (h.proper.base r) rfl rfl t'.w,
    hv.act, LinearMap.zero_apply,map_zero]
  rfl

open QC
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  [Orientation k] [ProjChowAPI k] [AffineHomotopyAPI k]
  {n : ℕ}

def Bursts (M : QC X) (n : ℕ) : Prop :=
  ∃ L : Fin n → Line X, Nonempty (M ≅ qsum (fun i => (L i).sheaf))


lemma burst_single [Good X] (M : QC X) (h : M.HasRank n) :
    ∃ (R : CommAlgCat.{0} k) (_ : PerfectRing R p) (_ : Good (Spec R)) (u : Spec R ⟶ X),
      Watches u ∧ Bursts ((pull u).obj M) n := by
  induction n generalizing X with
  | zero =>
    obtain ⟨R,_,u,hu⟩ := spec_basis p X
    refine ⟨R,‹_›,hu.rep.source,u,hu.watches,Fin.elim0,⟨(specEv R).preimageIso ?_⟩⟩
    have := (h (u.app (𝟙 R))).subsingleton
    let V : Fin 0 → Line (Spec R) := Fin.elim0
    exact (LinearEquiv.ofSubsingleton (R := R) (M.obj (u.app (𝟙 _)))
      (∀ i, ((V i).sheaf.obj (𝟙 R)))).toModuleIso
  | succ n ih =>
    have := (projLaw h).proper.rep.source
    have hk : (Grass.K M 1).HasRank n := Grass.hasRank_K _ h
    obtain ⟨R,_,_,u,hu,L,⟨eL⟩⟩ := ih _ hk
    let N : Line (Spec R) := ⟨_,(Grass.hasRank_Q M 1).pull u⟩
    let V : Fin (n+1) → Line (Spec R) := Fin.cons N L
    let x := u.app (𝟙 R)
    have := (Grass.hasRank_Q M 1 x).projective
    obtain ⟨s,hs⟩ := Module.projective_lifting_property ((Grass.q M 1).appL x) LinearMap.id (Grass.surjective_q_app x)
    obtain ⟨g,-⟩ := (Grass.exact_ι_q x).splitSurjectiveEquiv (Grass.injective_ι x) ⟨s,hs⟩
    refine ⟨R,‹_›,‹_›,_,hu.comp (projLaw h).watches,V,⟨(specEv R).preimageIso ?_⟩⟩
    have he : L = fun i => V i.succ := by ext i; simp [V]
    rw [he] at eL
    let ge := ((specEv R).mapIso eL).toLinearEquiv
    let gc := Fin.consLinearEquiv R (fun i => ((V i).sheaf.obj (𝟙 R)))
    exact (g.trans ((LinearEquiv.prodComm ..).trans
      (((LinearEquiv.refl ..).prodCongr ge).trans gc))).toModuleIso

lemma burst_many [Good X] {σ : Type} (M : σ → QC X)
    (h : ∀ i, (M i).HasRank n) (s : Finset σ) :
    ∃ (R : CommAlgCat.{0} k) (_ : PerfectRing R p) (_ : Good (Spec R)) (u : Spec R ⟶ X),
      Watches u ∧ ∀ i ∈ s, Bursts ((pull u).obj (M i)) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨R,_,u,hu⟩ := spec_basis p X
    exact ⟨R,‹_›,hu.rep.source,u,hu.watches,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨_,_,_,u,hu,hM⟩ := ih
    obtain ⟨R,_,_,v,hv,hj⟩ := burst_single p _ ((h j).pull u)
    refine ⟨R,‹_›,‹_›,_,hv.comp hu,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hj
    · obtain ⟨L,⟨e⟩⟩ := hM i hi
      exact ⟨fun j => (L j).pull v,⟨(pull v).mapIso e⟩⟩

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix
open AG Space QC isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E]

lemma split_burst {R : CommAlgCat.{0} k} [PerfectRing R p]
    (x : Spec R ⟶ latSpace p k n E)
    (h : ∀ e, Bursts ((pull x).obj (Q p k n e)) n) :
    ∃ (y : Spec R ⟶ torus p k n E) (a : Spec R ⟶ isoJet p k n E 1),
      a ≫ src .. = x ∧ a ≫ tgt .. = y ≫ input .. := by
  choose L g using h
  obtain ⟨y,hy⟩ := realizeQ p k 1 (E × Fin n) R (fun t => (L t.1 t.2).sheaf) (fun (e,i) => (L e i).isLine)
  refine ⟨y, viaResidue _ _ _ _ _ _ _ (fun e => (g e).some ≪≫
    (specEv R).preimageIso ?_)⟩
  let t := y.app (𝟙 R)
  let φ := LinearEquiv.ofBijective (LinearMap.pi
    (fun i => (weightProj p k 0 e i).appL t)) (weightProj_bijective 0 e t)
  exact ((LinearEquiv.piCongrRight (fun i =>
    ((specEv R).mapIso (hy (e,i)).some).toLinearEquiv)).trans φ.symm).toModuleIso

variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatCyclesAPI k] [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k]
  [AffineHomotopyAPI k] [ChowModelAPI k] [ProjChowAPI k]
  {Y : Space k} {f : Y ⟶ latSpace p k n E}

public lemma input_detect (hf : BRep f)
    {Z : Space k} {v : Z ⟶ Y} {q : Z ⟶ torus p k n E}
    (s : IsPullback v q f (input ..)) :
    Function.Injective (Op.baseₗ s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro α e
  apply Op.ext
  intro T _ _ x _ _ r z
  let := Fintype.ofFinite E
  have hr (i : E) : (Q p k n i).HasRank n :=
    (lat.hasRank_red ..).pull _
  obtain ⟨_,_,_,u,hu,h⟩ := burst_many p _ (fun i => (hr i).pull x) Finset.univ
  obtain ⟨y,a,es,et⟩ := split_burst (u ≫ x) (fun i => h i (Finset.mem_univ i))
  have hv : α.Vanishes x := hu hf x α (by
    rw [← es]
    exact transfer zero_lt_one a hf (by rw [et]; exact (Op.vanishes s e).comp _))
  rw [hv.act, Op.zero_act]

end OAI.NumberTheory.Langlands.LatticeModifications.Fix
