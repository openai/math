module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape.Acyclic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
# Cross product and diagonal

`EZ.split` (diagonal followed by projection) is a left inverse to cross product
and a right inverse up to natural homotopy. With a switch inserted, the
composite split-cross is graded switch. We formulate via evaluation on
arbitrary pairings.
-/

open scoped unitInterval
namespace Shape

variable {X Y Z : Type} {n : ℕ}
variable {S : Shape X} {T : Shape Y} {U : Shape Z}
variable {f : X → Y} {g : Y → Z}

namespace EZ

variable {M : Type} [AddCommGroup M]

def proj (p : S.ch →+ T.ch →+ M) : Bi (S.prod T) M :=
  biHom (fun a b => p (mapCh .fst a) (mapCh .snd b)) (by simp) (by simp)

def split (p : S.ch →+ T.ch →+ M) : (S.prod T).ch →+ M :=
  Δ.flip (proj p)

theorem split_apply (p : S.ch →+ T.ch →+ M) (x) :
    split p x = Δ x (proj p) := rfl

def lift {A : DG} (p : DG.Pair S.ch T.ch A) : (S.prod T).ch.Hom A :=
  diagLift (p.comp (mapCh .fst) (mapCh .snd))

theorem lift_apply {A : DG} (p : DG.Pair S.ch T.ch A) (x) :
    lift p x = split p.toAddMonoidHom x := rfl

private theorem left_fst (a : (S.path.prod T).ch) :
    mapCh .fst (P (mapCh .pathLeft a)) = P (mapCh .fst a) := by
  rw [mapCh_P, mapCh_mapCh]

private theorem left_snd (a : (S.path.prod T).ch) :
    mapCh .snd (P (mapCh .pathLeft a)) = 0 := by
  rw [mapCh_P, mapCh_mapCh]
  change P (mapCh (Map.constPath.comp .snd) a) = _
  rw [← mapCh_mapCh Map.constPath .snd, P_constPath]

private theorem snd_eval (t) (a : (S.path.prod T).ch) :
    mapCh .snd (mapCh (.eval t) (mapCh .pathLeft a)) = mapCh .snd a := by
  rw [mapCh_mapCh, mapCh_mapCh]

private theorem fst_pt (c : S.Cube 0) (a : T.ch) :
    mapCh .fst (mapCh c.pairRight a) = aug a • c.gen := by
  rw [mapCh_mapCh]
  exact mapCh_const c a

private theorem snd_pt (c : S.Cube 0) (a : T.ch) :
    mapCh .snd (mapCh c.pairRight a) = a := by
  rw [mapCh_mapCh]
  change mapCh .id a = _
  simp

theorem split_cross (p : S.ch →+ T.ch →+ M) (x) (y) :
    split p (crossCh x y) = p x y := by
  induction X,S,x using prism_ind with
  | zero => simp
  | neg _ _ _ ih => simp [ih]
  | add _ _ _ _ ih jh => simp [ih, jh]
  | gen X S c =>
    rw [point_crossCh, split_apply, Δ_mapCh]
    apply Δ_aug_left
    simp [Bi.pre, proj, fst_pt, snd_pt]
  | prism X S x ih =>
    rw [crossCh_P, split_apply, Δ_P, Δ_mapCh]
    change _ = (p.comp P) x y
    rw [← ih, split_apply]
    congr 1
    ext a b
    simp [Bi.pre, Serre.step, proj, left_fst, left_snd, snd_eval]

/-- Pairing of second and first projections, in that order. -/
def rev (p : T.ch →+ S.ch →+ M) : Bi (S.prod T) M :=
  biHom (fun a b => p (mapCh .snd a) (mapCh .fst b)) (by simp) (by simp)

theorem rev_cross (p : T.ch →+ S.ch →+ M) (x) {y : T.ch} {i} (hy : T.ch.Deg i y) :
    Δ (crossCh x y) (rev p) = p y (S.ch.par i x) := by
  induction X,S,x using prism_ind with
  | zero => simp
  | neg _ _ _ ih => simp [ih]
  | add _ _ _ _ ih jh => simp [ih, jh]
  | gen X S c =>
    rw [point_crossCh, Δ_mapCh, c.deg_gen.par]
    simp
    apply Δ_aug_right _ _ (p.flip c.gen)
    simp [rev, Bi.pre, snd_pt, fst_pt]
  | prism X S x ih =>
    rw [crossCh_P, Δ_P, Δ_mapCh, deg_P.par]
    let r : T.ch →+ S.path.ch →+ M :=
      biHom (fun a b => p (T.ch.odd a) (P b)) (by simp) (by simp)
    have e := ih r
    change _ = p (T.ch.odd y) (P _) at e
    rw [hy.odd, map_tw, tw_hom_apply] at e
    rw [mul_neg_one, tw_neg_apply, map_tw, ← e]
    congr 1
    ext a b
    simp [rev, Bi.pre, Serre.step, r, left_snd, left_fst, snd_eval]

def input : Acyclic.Input where
  f := mapCh .diag - diagLift crossCh
  natural hf x := by
    simp only [DG.Hom.sub_apply, map_sub, mapCh_mapCh, diagLift_apply]
    congr 1
    exact (Δ_natural hf (mapCh hf.square).toAddMonoidHom _ _
      (fun _ _ => (crossCh_map hf hf _ _).symm) x).symm
  kills c := by
    simp only [DG.Hom.sub_apply, sub_eq_zero, diagLift_apply, Δ_point,
      DG.Pair.coe_toAddMonoidHom, point_crossCh, mapCh_gen]
    congr 1
    apply Cube.ext
    intro x
    obtain rfl : x = 0 := Subsingleton.elim ..
    rfl

def K : S.ch →+ (S.prod S).ch := input.K

theorem deg_K : DG.OfDeg S.ch (S.prod S).ch (-1) K := input.K_degree

theorem K_natural (hf : S.Map T f) (x) :
    K (mapCh hf x) = mapCh hf.square (K x) := input.K_natural hf x

theorem d_K (x : S.ch) :
    (S.prod S).ch.d (K x) =
      mapCh .diag x - diagLift crossCh x - K (S.ch.d x) :=
  input.homotopy x

def htpy : (S.prod T).ch →+ (S.prod T).ch :=
  (mapCh (Map.fst.prodMap .snd)).toAddMonoidHom.comp K

theorem deg_htpy : DG.OfDeg (S.prod T).ch (S.prod T).ch (-1) htpy :=
  fun _ _ hx => (mapCh (Map.fst.prodMap .snd)).deg₀ (deg_K hx)

theorem d_htpy (x : (S.prod T).ch) :
    (S.prod T).ch.d (htpy x) = x - lift crossCh x - htpy ((S.prod T).ch.d x) := by
  simp only [htpy, AddMonoidHom.comp_apply, DG.Hom.coe_toAddMonoidHom, DG.Hom.d_apply₀,
    d_K, map_sub, mapCh_mapCh, diagLift_apply, lift_apply, split_apply]
  congr 2
  · exact congrArg (· x) (mapCh_id _)
  · exact map_Δ (mapCh (Map.fst.prodMap .snd)).toAddMonoidHom _ _
      (fun _ _ => (crossCh_map .fst .snd _ _).symm) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape.EZ
