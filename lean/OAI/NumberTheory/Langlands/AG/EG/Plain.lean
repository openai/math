module

public import OAI.NumberTheory.Langlands.AG.EG.Comparison
public import OAI.NumberTheory.Langlands.AG.Cap

/-! # QC as mesh diagrams; translation of Tor and resolution
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Mesh
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {s : Set X.Pt}

namespace EG
abbrev D (X : Space k) := GD.discrete X

variable {A B : CommAlgCat.{0} k} {x : X A} {y : X B} {φ : A ⟶ B}
variable {M N : QC X}

lemma asPath (a : (D X).mesh.arr φ x y) : X.map φ x = y :=
  ((GD.backSteps X).arr a).down

def md (M : QC X) : MD (D X).mesh where
  obj := M.obj
  map a := M.mapL _ (asPath a)
  comp a b _ := M.map_map _ _ (asPath a) (asPath b) _

abbrev mnet (M : QC X) := (md M).net

def mdMap (f : M ⟶ N) : md M ⟶ md N where
  app := f.appL
  nat a _ := (f.naturality _ (asPath a) _).symm

def QCMap (f : md M ⟶ md N) : M ⟶ N where
  app x := f.app x
  app_add _ := map_add _
  app_smul _ := map_smul _
  naturality _ e v := (f.nat ((D X).step e) v).symm

lemma cart (M : QC X) : (md M).Cart :=
  fun _ _ _ _ _ a => M.isBC _ (asPath a)

lemma wet (M : QC X) : (md M).Wet :=
  fun _ _ _ _ _ a _ => cart M a

set_option backward.isDefEq.respectTransparency.types false in
lemma md_val (M : EQC (D X)) : md M.val = M.md := by
  change MD.mk _ _ _ = MD.mk _ _ _
  congr 1
  funext A B φ x y a
  apply LinearMap.ext
  intro v
  refine (M.md_map_step (asPath a) v).symm.trans ?_
  have h : (D X).step (asPath a) = a := Subsingleton.elim (α := (D X).steps.arr φ x y) _ _
  rw [h]
  rfl

variable {P : WPerf X}

/-- Add (vacuous) equivariance. -/
abbrev lifted (P : WPerf X) := P.pullF (GD.backSteps X)
abbrev liftedNet (P : WPerf X) := (lifted P).net

lemma lift_of (p : P.Supp s) :
    WK.discrete.symm (WK.of P p) = WK.of (lifted P) p :=
  WK.pullF_of _ WK.over_id _

abbrev torCD (P : WPerf X) (M : QC X) :=
  (liftedNet P).tensor ((mnet M).single 0)

lemma tor_bij {i T} (t : P.TorSystem M i T) :
    ∃ f : mnet T ⟶ (torCD P M).H i, MD.Bij f := by
  let f : mnet T ⟶ (torCD P M).H i := {
    app x := t.app x.val
    nat a v := (t.nat _ (asPath a) v).symm
  }
  exact ⟨f, fun _ x => t.bij _ x.property⟩

open BComplex

lemma of_resolves (r : P.Resolves M) :
    CD.Resolution (liftedNet P) ((mnet M).single 0) := by
  obtain ⟨f, q, n⟩ := r
  let g : liftedNet P ⟶ (mnet M).single 0 := {
    app x := f x.val
    nat a := n _ (asPath a)
  }
  exact ⟨(lifted P).perf_net, g, fun _ x => q _ x.property⟩

variable [MeshAPI k]

lemma extend {V : MD (D X).net} (n : (D X).CanNet) (w : V.Wet) :
    ∃ M, ∃ f : mnet M ⟶ V, MD.Bij f := by
  obtain ⟨M, h⟩ := MeshAPI.md_ext n (MeshAPI.cart_md n w)
  refine ⟨M.val, ?_⟩
  unfold mnet
  rwa [md_val]

abbrev mMap (f : M ⟶ N) : mnet M ⟶ mnet N :=
  (mdMap f).net

lemma full (n : (D X).CanNet) :
    Function.Surjective (mMap (M := M) (N := N)) := by
  intro f
  obtain ⟨g,rfl⟩ := (MeshAPI.md_hom n (cart M) (wet N)).2 f
  exact ⟨QCMap g,rfl⟩

lemma tor (n : (D X).CanNet) (P : WPerf X) (M : QC X) :
    ∃ T : ℤ → QC X, ∀ i, Nonempty (P.TorSystem M i (T i)) := by
  suffices ∀ i, ∃ N, Nonempty (P.TorSystem M i N) from Classical.skolem.mp this
  intro i
  let V := ((lifted P).cd.tensor ((md M).single 0)).H i
  have w : V.Wet := wetH (wetTensor (fun _ _ _ _ _ a _ => (lifted P).cart a)
    (wetSingle (wet M) _)) _
  have wn : V.net.Wet := fun _ _ _ _ _ a => w a
  obtain ⟨T,f,b⟩ := extend n wn
  obtain ⟨g,rfl⟩ := (MeshAPI.md_hom n (cart T) w).2 f
  exact ⟨T,⟨{
    app := g.app
    nat _ e v := (g.nat ((D X).step e) v).symm
    bij x hx := b ⟨x,hx⟩
  }⟩⟩

lemma resolves (c : Coh (D X)) (m : Ok (D X) s (mnet M)) (r : M.Res) :
    ∃ P : WPerf X, P.Supp s ∧ P.Resolves M := by
  obtain ⟨P,p,_,f,q⟩ := resolution c (CD.good_single (c.wide s) m 0)
    (fun _ x => r _ x.property)
  obtain ⟨g,h⟩ := (MeshAPI.cd_hom c.can P.perf_cd P.cart_cd (wetSingle (wet M) 0)).1 f
  refine ⟨P.pullF (D X).plainSteps, p, (fun _ x => g.app x), ?_,
    fun _ _ _ _ _ e => g.nat ((D X).step e)⟩
  intro A x hx i
  let y : (D X).net.pt A := ⟨x,hx⟩
  have e : (g.net.app y).H i = (f.app y).H i := LinearMap.ext (h y).H
  exact show Function.Bijective ((g.net.app y).H i) by rw [e]; exact q y i

end EG

end OAI.NumberTheory.Langlands.AG
