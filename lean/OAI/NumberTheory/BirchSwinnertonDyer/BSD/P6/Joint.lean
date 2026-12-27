module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Layers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Region.Vacuum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.EpochBudget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMWeight.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P3.Vol BSD.Bound

namespace P6
open Motion


set_option maxHeartbeats 30000

/-- Duplicate by a finite shape. -/
@[instance_reducible] def RList.pair (x : RList) (m : Log.Shape) : RList where
  ι := x × m
  d a := x.d a.1
  count := (x.count.prod (.finite _ (fun _ => Set.univ))).subset
    (fun _ _ h => ⟨h, trivial⟩)

def RList.cutPair (x : RList) (m : Log.Shape) (n : ℕ) :
    x.cut n × m ≃ (x.pair m).cut n where
  toFun a := ⟨(a.1.val,a.2),a.1.prop⟩
  invFun a := (⟨a.val.1,a.prop⟩,a.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {I : Type} {x y z : I → RList} {m n o : I → Log.Shape}

abbrev pairList (x : I → RList) (m : I → Log.Shape) : I → RList :=
  fun i => (x i).pair (m i)

lemma PFormat.pair {u} (hx : PFormat u x) (hm : MSize u m) :
    PFormat u (pairList x m) := by
  have h : Poly (fun p : I × ℕ => |u p.1| + ell p.2) (fun p => u p.1) :=
    (Poly.refl _).of_le' (fun _ => le_add_of_nonneg_right (ell_nonneg _))
  exact (Moderate.mul hx (((mSize_iff.mp hm).comp _).mono h)).congr (fun p => by
    rw [← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr (RList.cutPair ..)])

def PCoord.unpair (a : PCoord (pairList y n) (pairList x m)) : PCoord y x :=
  ⟨a.i,a.row.1,a.col.1⟩

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
  {W : C} {r s t : Region W} {b : Bgt I}

namespace Motion.Region

abbrev arena (r : Region W) (u : I → ℝ) : Arch W I := (r.base u).arch

/-- Region base for arbitrary budget. -/
abbrev venueB (r : Region W) (b : Bgt I) : PBase W I where
  u := b.u
  rate := b.rate
  roof := b.roof
  one_le_rate := b.one_le_rate
  one_le_roof := b.one_le_roof
  moderate_rate := b.rate_bound.moderate
  poly_roof := b.roof_bound.poly
  S _ := r.S
  closed _ := r.closed

lemma widen (h : r ≤ s) (b : Bgt I) :
    (r.venueB b).CanReindex (s.venueB b) id :=
  ⟨.refl _,fun _ => h,⟨1,fun _ => (one_mul _).ge⟩,⟨1,fun _ => (one_mul _).ge⟩⟩

end Motion.Region

namespace PMatrix

def pair₀ (E : PMatrix (End W) y x) (G : MF (fun _ => End W) n m) :
    PMatrix (End W) (pairList y n) (pairList x m) :=
  .of fun i a c => E i a.1 c.1 * G i a.2 c.2

def pair (F : PMatrix (End (Formal.of W)) y x) (G : MF (fun _ => End W) n m) :
    PMatrix (End (Formal.of W)) (pairList y n) (pairList x m) :=
  .of fun i a c => F i a.1 c.1 * Formal.constRingHom W (G i a.2 c.2)

omit [Linear ℝ C] [CostCat C] in
lemma const_pair (E : PMatrix (End W) y x) (G : MF (fun _ => End W) n m) :
    (E.pair₀ G).const = E.const.pair G :=
  ext fun i a c => map_mul (Formal.constRingHom W) (E i a.1 c.1) (G i a.2 c.2)

variable {E : PMatrix (End W) y x} {F : PMatrix (End (Formal.of W)) y x}
  {G : MF (fun _ => End W) n m}

lemma pair_support (h : r.Joint s t) (hf : F.Supported (r.venueB b))
    (hg : (s.arena b.u).Good G) :
    (F.pair G).Supported (t.venueB b) :=
  fun i a c => (Formal.support t.S).mul_mem
    (Formal.support_mono h.left (hf i a.1 c.1))
    ((Formal.const_mem_support _).mpr (h.right (hg.mem i a.2 c.2)))

omit [Linear ℝ C] in
lemma pair_right_weight {u : I → ℝ} (hg : MWeight u (fun _ => 0) G) :
    Weight (PCoord.param u) (fun _ => 0)
      (fun a : PCoord (pairList y n) (pairList x m) => G a.i a.row.2 a.col.2) :=
  (hg.entryAt _ _ _).mono (PCoord.poly_i _)

omit [Linear ℝ C] in
lemma pair_weight {u : I → ℝ} (he : Weight (PCoord.param u) (fun _ => 0) E.entry)
    (hg : MWeight u (fun _ => 0) G) :
    Weight (PCoord.param u) (fun _ => 0) (E.pair₀ G).entry := by
  have h :=
    (he.reindex (PCoord.unpair (m := m) (n := n))).mul (pair_right_weight hg)
  simp only [add_zero] at h
  exact h

variable [CostLinear ℝ C]

lemma pair_decay {a d} (hf : F.Decay (r.venueB b) a d) (hg : (s.arena b.u).Good G) :
    (F.pair G).Decay (t.venueB b) a (d ∘ PCoord.unpair) := by
  obtain ⟨K,hK,ha,h⟩ := hf
  refine ⟨K,hK,ha,?_⟩
  have p := (h.pm.reindex (PCoord.unpair (m := m) (n := n))).mul
    (PMWeight.const (pair_right_weight hg.wt))
  simp only [add_zero] at p
  exact p

lemma pair_delay {a} (hf : F.Delay (r.venueB b) a) (hg : (s.arena b.u).Good G) :
    (F.pair G).Delay (t.venueB b) a :=
  pair_decay hf.decay hg

lemma pair_good (h : r.Joint s t) (hf : F.Good (r.venueB b)) (hg : (s.arena b.u).Good G) :
    (F.pair G).Good (t.venueB b) :=
  ⟨hf.source.pair hg.col,hf.target.pair hg.row,pair_support h hf.supported hg,
    hf.bounded.imp (fun _ ha => pair_delay ha hg)⟩

lemma pair_mul {F' : PMatrix (End (Formal.of W)) z y} {G' : MF (fun _ => End W) o n}
    (h : r.Joint s t)
    (hf' : F'.Good (r.venueB b)) (hf : F.Good (r.venueB b))
    (hg' : (s.arena b.u).Good G') (hg : (s.arena b.u).Good G) :
    (F'*F).pair (G'*G) = F'.pair G' * F.pair G := by
  apply ext; intro i a c
  refine (((hf'.canMul hf).hasSum i a.1 c.1).mul_right
    (Formal.constRingHom W ((G'*G) i a.2 c.2))).unique ?_
  refine (((pair_good h hf' hg').canMul (pair_good h hf hg)).hasSum i a c).prod_fiberwise
    (fun d => ?_)
  rw [MF.mul_apply, Matrix.mul_apply, map_sum, Finset.mul_sum]
  simp only [map_mul]
  refine (hasSum_fintype _).congr_fun (fun j => ?_)
  exact (Formal.support_commute h.comm (hf.supported i d c.1)
    ((Formal.const_mem_support _).mpr (hg'.mem i a.2 j))).symm.mul_mul_mul_comm _ _

end PMatrix

namespace Motion.Region.Joint

variable [CostLinear ℝ C] (h : r.Joint s t)

@[instance_reducible] def paired (h : r.Joint s t)
    (X : PCat (r.venueB b)) (Y : (s.arena b.u).Cat) :
    PCat (t.venueB b) where
  l := pairList X.l Y.n
  e := X.e.pair₀ Y.e
  format := X.format.pair Y.size
  depth i a c k := by
    change X.e i a.1 c.1 * _ = 0
    rw [X.depth i a.1 c.1 k, zero_mul]
  supported i a c := t.S.mul_mem (h.left (X.supported i a.1 c.1))
    (h.right (Y.good.mem i a.2 c.2))
  weight := PMatrix.pair_weight X.weight Y.good.wt
  idem := by
    apply PMatrix.const_injective
    beta_reduce
    rw [PMatrix.const_mul, PMatrix.const_pair,
      ← PMatrix.pair_mul h X.good_const X.good_const Y.good Y.good,
      X.idem_const, Y.idem_eq]

lemma paired_e (X : PCat (r.venueB b)) (Y : (s.arena b.u).Cat) :
    (h.paired X Y).e.const = X.e.const.pair Y.e :=
  PMatrix.const_pair _ _

variable {X X' : PCat (r.venueB b)} {Y Y' : (s.arena b.u).Cat}

def pairedMap (f : X ⟶ X') (g : Y ⟶ Y') : h.paired X Y ⟶ h.paired X' Y' :=
  PCat.Hom.of (f.mat.pair g.mat) (PMatrix.pair_good h f.good g.good)
    (by rw [paired_e, ← PMatrix.pair_mul h f.good X.good_const g.good Y.good,
      f.mat_e, g.right_eq])
    (by rw [paired_e, ← PMatrix.pair_mul h X'.good_const f.good Y'.good g.good,
      f.e_mat, g.left_eq])

/-- Tensor PCat stars with a static spectator in a disjoint region. -/
@[instance_reducible] def pairing (h : r.Joint s t) (b : Bgt I) :
    BiAdd (PCat (r.venueB b)) (s.arena b.u).Cat (PCat (t.venueB b)) where
  obj := h.paired
  map := h.pairedMap
  map_id X Y := PCat.Hom.ext (h.paired_e X Y).symm
  map_comp f f' g g' := PCat.Hom.ext (PMatrix.pair_mul h f'.good f.good g'.good g.good)
  map_add₁ f f' g := PCat.Hom.ext (PMatrix.ext fun _ _ _ => add_mul ..)
  map_add₂ f g g' := PCat.Hom.ext (PMatrix.ext fun i a c => by
    change f.mat i a.1 c.1 * Formal.constRingHom W (g.mat i a.2 c.2 + g'.mat i a.2 c.2) = _
    rw [map_add,mul_add]; rfl)

lemma pair_mat (f : X ⟶ X') (g : Y ⟶ Y') :
    ((h.pairing b).map f g).mat = f.mat.pair g.mat := rfl

lemma pair_del {a} {f : X ⟶ X'} (hf : Del a f) (g : Y ⟶ Y') :
    Del a ((h.pairing b).map f g) :=
  PMatrix.pair_delay (PCat.del_def.mp hf) g.good

end Motion.Region.Joint

namespace PCat

variable {p : PBase W I}

/-- A change of labels of coordinates in PCat. -/
structure ChangeLabel (X Y : PCat p) where
  e : ∀ i, X.l i ≃ Y.l i
  depth : ∀ i a, (Y.l i).d (e i a) = (X.l i).d a
  natural : ∀ i a c, Y.e i (e i a) (e i c) = X.e i a c

namespace ChangeLabel
variable {X Y X' Y' : PCat p} (g : ChangeLabel X Y)

def symm : ChangeLabel Y X where
  e i := (g.e i).symm
  depth i a := by rw [← g.depth, Equiv.apply_symm_apply]
  natural i a c := by rw [← g.natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

def mat : PMatrix (End W) Y.l X.l :=
  .of fun i a c => Y.e i a (g.e i c)

lemma mat_alt (i a c) : g.mat i a c = X.e i ((g.e i).symm a) c := by
  rw [← g.natural, Equiv.apply_symm_apply]; rfl

lemma e_mat : Y.e * g.mat = g.mat :=
  PMatrix.ext fun i a c => congrArg (fun w => w i a (g.e i c)) Y.idem

lemma mat_e : g.mat * X.e = g.mat := by
  apply PMatrix.ext; intro i a c
  simp only [PMatrix.mul_apply, mat_alt]
  exact congrArg (fun w => w i ((g.e i).symm a) c) X.idem

lemma weight : Weight (PCoord.param p.u) (fun _ => 0) g.mat.entry :=
  (Y.weight.reindex (fun a : PCoord Y.l X.l => ⟨a.i,a.row,g.e _ a.col⟩)).mono
    ((Poly.refl (PCoord.param p.u)).congr (fun _ => by simp [PCoord.param,PCoord.dx,PCoord.dy,g.depth]))

variable [CostLinear ℝ C]

def hom : X ⟶ Y :=
  ofStatic g.mat g.mat_e g.e_mat (fun _ _ _ => Y.supported ..)
    (PMatrix.decay_const_triangular g.weight (fun i a c h => Y.depth i a (g.e i c)
      (by rw [g.depth]; exact h.ne))).delay_of_dropF

lemma hom_comp (f : Y ⟶ Y') (i a c) :
    (g.hom ≫ f).mat i a c = f.mat i a (g.e i c) :=
  congrArg (fun w => w i a (g.e i c)) f.mat_e

lemma comp_hom (f : X' ⟶ X) (i a c) :
    (f ≫ g.hom).mat i (g.e i a) c = f.mat i a c := by
  change (g.mat.const * f.mat) i (g.e i a) c = _
  simp only [PMatrix.mul_apply,PMatrix.const_apply,mat_alt,Equiv.symm_apply_apply]
  exact congrArg (fun w => w i a c) f.e_mat

lemma hom_symm : g.hom ≫ g.symm.hom = 𝟙 _ := by
  apply Hom.ext; apply PMatrix.ext; intro i a c
  rw [hom_comp]
  change Formal.const (X.e i a ((g.e i).symm _)) = _
  rw [Equiv.symm_apply_apply]; rfl

def iso : X ≅ Y where
  hom := g.hom
  inv := g.symm.hom
  hom_inv_id := g.hom_symm
  inv_hom_id := g.symm.hom_symm

lemma square (k : ChangeLabel X' Y') (f : X ⟶ X') (f' : Y ⟶ Y')
    (h : ∀ i a c, f'.mat i (k.e i a) (g.e i c) = f.mat i a c) :
    f ≫ k.hom = g.hom ≫ f' := by
  apply Hom.ext; apply PMatrix.ext; intro i a c
  obtain ⟨a, rfl⟩ := (k.e i).surjective a
  rw [comp_hom,hom_comp,h]

end ChangeLabel
end PCat

namespace Motion.Region.Joint
variable [CostLinear ℝ C] (h : r.Joint s t)

def unitCmp (X : PCat (r.venueB b)) :
    PCat.ChangeLabel ((h.pairing b).obj X (Proj.one _))
      ((PCat.reindex (widen h.left b)).obj X) where
  e i := Equiv.prodPUnit _
  depth _ _ := rfl
  natural i a c := by
    change X.e i a.1 c.1 = _ * 1
    rw [mul_one]

/-- Tensoring with the unit is just widening support. -/
def unitor (b : Bgt I) :
    (h.pairing b).right (Proj.one _) ≅ PCat.reindex (widen h.left b) :=
  NatIso.ofComponents (fun X => (h.unitCmp X).iso) (by
    intro X Y f
    refine (h.unitCmp X).square (h.unitCmp Y) _ _ (fun i a c => ?_)
    change f.mat i a.1 c.1 = _ * 1
    rw [mul_one])

end Motion.Region.Joint

namespace Precision
open Log.Proj

variable [CostLinear ℝ C] {a : PBase W I}

def embedRelabel (p : Precision a) {X Y : a.arch.Cat} (r : Relabel X Y) :
    Relabel (p.embed.obj X) (p.embed.obj Y) where
  e := r.e
  natural _ _ _ := congrArg (Formal.constRingHom W) (r.natural ..)

lemma embedRelabel_hom (p : Precision a) {X Y : a.arch.Cat} (r : Relabel X Y) :
    (p.embedRelabel r).hom = p.embed.map r.hom := rfl

end Precision

namespace Motion.Region.Joint
open Log.Proj

variable [CostLinear ℝ C] (h : r.Joint s t)
variable {X X' : PCat (r.venueB b)} {Y Y' : (s.arena b.u).Cat}

abbrev tensor (h : r.Joint s t) (u : I → ℝ) :
    BiAdd (r.arena u).Cat (s.arena u).Cat (t.arena u).Cat :=
  (h.kBase u).biAdd

/-- Exact prefix comparison. -/
def zip (X : PCat (r.venueB b)) (Y : (s.arena b.u).Cat) (d : PLevel b.u) :
    Relabel ((h.tensor b.u).obj (X.cut d) Y)
      (((h.pairing b).obj X Y).cut d) where
  e i := RList.cutPair (X.l i) (Y.n i) (d i)
  natural _ _ _ := rfl

lemma zip_π (X : PCat (r.venueB b)) (Y : (s.arena b.u).Cat) (d e : PLevel b.u) :
    (h.tensor b.u).map (X.cutπ d e) (𝟙 Y) ≫ (h.zip X Y e).hom =
      (h.zip X Y d).hom ≫ ((h.pairing b).obj X Y).cutπ d e :=
  (h.zip X Y d).square (h.zip X Y e)
    ((h.tensor b.u).map (X.cutπ d e) (𝟙 Y)).rep
    (((h.pairing b).obj X Y).cutπ d e).rep (fun _ _ _ => rfl)

variable {R : Precision (r.venueB b)} {S : Precision (s.venueB b)} {T : Precision (t.venueB b)}
  (K : Kronecker R.base.ctrl S.base.ctrl T.base.ctrl)

/-- PM prefix comparison. -/
def pmZip (X : PCat (r.venueB b)) (Y : (s.arena b.u).Cat) (d : PLevel b.u) :
    Relabel (K.obj (R.obj X d) (S.embed.obj Y))
      (T.obj ((h.pairing b).obj X Y) d) :=
  (PMBase.softKron (h.kBase b.u) K (X.cut d) Y).trans
    (T.embedRelabel (h.zip X Y d))

lemma pmZip_hom (X : PCat (r.venueB b)) (Y : (s.arena b.u).Cat) (d : PLevel b.u) :
    (h.pmZip K X Y d).hom =
      ((PMBase.softCmp (h.kBase b.u) K).app (X.cut d) Y).hom ≫
        T.embed.map (h.zip X Y d).hom :=
  (Relabel.hom_comp (PMBase.softKron (h.kBase b.u) K _ _) _).symm

lemma pmZip_square (d e : PLevel b.u) (f : X ⟶ X') (g : Y ⟶ Y')
    (hf : R.Ok f) (hfg : T.Ok ((h.pairing b).map f g)) :
    K.map (R.cut d e f hf) (S.embed.map g) ≫ (h.pmZip K X' Y' e).hom =
      (h.pmZip K X Y d).hom ≫ T.cut d e ((h.pairing b).map f g) hfg :=
  (h.pmZip K X Y d).square (h.pmZip K X' Y' e)
    (K.mapRep (R.cutRep d e f hf) (S.base.fromExactRep g))
    (T.cutRep d e _ hfg) (fun _ _ _ => rfl)

end Motion.Region.Joint

end P6
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
