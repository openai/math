module

public import OAI.NumberTheory.Langlands.AG.CArt.Push
public import OAI.NumberTheory.Langlands.AG.Mesh.CD.Tensor

/-!
# Naive projection to a cut
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace CArt

open Function Space Mesh BComplex

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {s t : EStamp G} {u : Set X.Pt}
variable {A B C : CommAlgCat.{0} k} {φ : A ⟶ B} {ψ : B ⟶ C}
variable {x : X A} {y : X B} {z : X C}

section

variable {L : Mesh k} {D E F : CD L}

def To (D E : CD L) := ∃ f : D ⟶ E, CD.QI f

lemma To.refl (D : CD L) : To D D := ⟨𝟙 D, fun _ _ => (isEqv_id _).qi⟩

lemma To.trans : To D E → To E F → To D F
  | ⟨f, h⟩, ⟨g, i⟩ => ⟨f ≫ g, fun _ x => (i x).comp (h x)⟩

lemma To.pull {K : Mesh k} (u : K.Map L) : To D E → To (D.pull u) (E.pull u)
  | ⟨f, i⟩ => ⟨f.pull u, fun _ x => i (u.app x)⟩

lemma To.of_eqv {f : D ⟶ E} (e : CD.Eqv f) : To E D := by
  choose i u v using e
  exact ⟨⟨fun x => i x, fun {A B φ x y} a =>
    ((u y).symm.pre ((D.map a).comp (i x))).trans
    ((((f.nat a).symm.pre (i x)).post (i y)).trans (((v x).post (E.map a)).post (i y)))⟩,
    fun _ x => (show (i x).IsEqv from ⟨f.app x, v x, u x⟩).qi⟩

lemma To.tensor (t : To D E) (p : F.Perf) : To (F.tensor D) (F.tensor E) := by
  obtain ⟨f, i⟩ := t
  exact To.trans (CD.tensor_comm ..)
    (To.trans ⟨f.tensor (𝟙 F), i.tensor p⟩ (CD.tensor_comm ..))

end

lemma reduce_bij (zero : I s x = ⊥) : Bijective ((reduce s).app x) :=
  ⟨(RingHom.injective_iff_ker_eq_bot (q s x).hom).mpr ((cut s x).ker.trans zero), reduce_sur s x⟩

def taste (s : EStamp G) (D : CD G.mesh) : D ⟶ (brine s).tensor D :=
  (show D ⟶ ((one G).single 0).tensor D from
    ⟨fun x => lun (D.obj x),
      fun {_ _ φ _ _} a => lun_nat (unitMap _) (map_one (ring φ)) (D.map a)⟩) ≫
    ((reduce s).single 0).tensor (𝟙 D)

lemma taste_eqv (zero : I s x = ⊥) (D : CD G.mesh) : ((taste s D).app x).IsEqv := by
  have e : (((reduce s).single 0).app x).IsEqv := isEqv_of_bijective (reduce_bij zero)
  exact (e.tensor (isEqv_id _)).comp isEqv_lun

lemma proj_bij (s : EStamp G) (x : X A) : Bijective (((brine s).map (proj s x)).m) := by
  let y := s.inc.app (pt s x)
  have eq (w : (salt s).obj x) : ((brine s).map (proj s x)).m w =
      (reduce s).app y w := by
    obtain ⟨v, rfl⟩ := (reduce_sur s x) w
    exact (reduce s).nat (proj s x) v
  exact (show ⇑(((brine s).map (proj s x)).m) = ⇑((reduce s).app y) from funext eq) ▸
    reduce_bij (x := y) (pt s x).property

variable {D : CD G.mesh} {E : CD s.cutGD.mesh}

lemma projection (d : D.Cart) (t : To (D.pull (iMap s)) E) :
    To ((brine s).tensor D) (resident E) := by
  have h : CD.Eqv ((taste s D).pull (iMap s)) :=
    fun _ w => taste_eqv (x := s.inc.app w) w.property D
  obtain ⟨f, i⟩ := (To.of_eqv h).trans t
  refine ⟨board f, fun _ x => (board_qi f x).mpr ((i _).comp ?_)⟩
  let a := (brine s).map (proj s x)
  let b := D.map (proj s x)
  change (a.tensor b).QI
  have v : (b.tensor a).QI := (d _).qi_tensor a (proj_bij s x)
  exact qi_right (isEqv_comm ..).qi (((isEqv_comm ..).qi.comp v).congr (comm_nat ..))

lemma projection_of [MeshAPI k] (h : G.CanNet) (sharp : s.Sharp)
    (R : WPerf X G.steps) (p : (R.pullF s.incGD.steps).Supp (s.trace u))
    (r : ((WPerf.koszE s).tensor R).Supp u) :
    WK.cPush s u (WK.of _ p) = WK.of _ r := by
  obtain ⟨f, i⟩ := projection R.cart_cd (s := s) (.refl _)
  let g := (collapse s).tensor (𝟙 R.cd)
  have t : NetQI g := fun _ x =>
    (collapse_qi s (sharp _ x.property)).tensor (R.perf _)
  rw [push_of h sharp p]
  exact wt_resolution h r (f := g ≫ f) (fun _ x => (i x.val).comp (t x))

end CArt
end OAI.NumberTheory.Langlands.AG
