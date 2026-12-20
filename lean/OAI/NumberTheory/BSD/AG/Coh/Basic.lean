module

public import OAI.NumberTheory.BSD.AG.QC.Basic
import OAI.NumberTheory.BSD.AG.Coh.Raw

/-!
# Cohomology of sheaves

We use the raw-sections (Godement) resolution backend. All interaction
with the resolution is internal to this file; this also insulates larger
downstream proofs from definitional equality costs. Degree zero is
definitionally global sections, including the module and induced maps.

Supplied here: pullback functoriality (for maps of spaces equipped with
maps of sheaves), LES for coefficients, Mayer–Vietoris, locally zero
in positive degree, killing Čech 1-cocycles.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.AG.Sh

open Filter Topology Godement

variable {X Y Z : Space} {M : Sh X} {N : Sh Y} {P : Sh Z} {f : Hom Y X} {g : Hom Z Y}

private def spool (M : Sh X) : Spool (Point X) where
  fiber := M.stalk
  reg x := {
    carrier := {s | M.RegAt x s}
    zero_mem' := M.zero
    add_mem' := M.add
    neg_mem' := RegAt.neg
  }
  congr e h := M.congr h e
  spread := M.spread
  germ hs e := M.determines hs M.zero e
  realize := M.repr

-- Hidden implementation of positive degrees.
public def posData (M : Sh X) (n : ℕ) : Σ T : Type 1, AddCommGroup T :=
  ⟨_, M.spool.resolution.addH (n+1)⟩

/-- Sheaf cohomology in degree n. -/
@[expose, implicit_reducible] public def H (M : Sh X) : ℕ → Type 1
  | 0 => M.Γ
  | n+1 => (M.posData n).1

public instance (M : Sh X) : ∀ n, AddCommGroup (M.H n)
  | 0 => inferInstanceAs (AddCommGroup M.Γ)
  | n+1 => (M.posData n).2

namespace Map

private def sp (φ : Map f M N) : Spool.Hom f.point M.spool N.spool where
  cont := f.continuous_point
  fiber y := (φ.semi y).toAddMonoidHom
  good := φ.reg

public def mapPos (φ : Map f M N) (n : ℕ) : M.H (n+1) →+ N.H (n+1) :=
  φ.sp.chain.h (n := n+1)

@[expose, implicit_reducible] public def addH (φ : Map f M N) : ∀ n : ℕ, M.H n →+ N.H n
  | 0 => φ.Γ.toAddMonoidHom
  | n+1 => φ.mapPos n

private theorem agree (φ : Map f M N) (n : ℕ) : φ.addH n = φ.sp.chain.h := by
  cases n with
  | zero => exact AddMonoidHom.ext (fun x ↦ (φ.sp.h_zero x).symm)
  | succ _ => rfl

variable {n : ℕ}

public theorem id_addH (x : M.H n) : (Sh.id M).addH n x = x := by
  rw [agree]
  exact Spool.Hom.h_ident (M := M.spool) x

public theorem comp_addH (ψ : Map g N P) (φ : Map f M N) (x : M.H n) :
    (ψ.comp φ).addH n x = ψ.addH n (φ.addH n x) := by
  rw [agree, agree, agree]
  exact (ψ.sp.h_comp φ.sp x).symm

public theorem add_addH (φ ψ : Map f M N) (x : M.H n) :
    (φ + ψ).addH n x = φ.addH n x + ψ.addH n x := by
  rw [agree, agree, agree]
  exact (φ.sp.h_add ψ.sp x).symm

public theorem zero_addH (x : M.H n) : (0 : Map f M N).addH n x = 0 := by
  simpa using add_addH (0 : Map f M N) 0 x

end Map

@[expose, implicit_reducible] public def moduleImpl (M : Sh X) (n : ℕ) : Module (O X) (M.H n) where
  smul a x := (a • Sh.id M).addH n x
  one_smul x := by
    change ((1 : O X) • Sh.id M).addH n x = x
    rw [one_smul, Map.id_addH]
  mul_smul a b x := by
    change ((a*b) • Sh.id M).addH n x =
      (a • Sh.id M).addH n ((b • Sh.id M).addH n x)
    rw [mul_smul]
    exact Map.comp_addH (a • Sh.id M) (b • Sh.id M) x
  smul_zero a := (a • Sh.id M).addH n |>.map_zero
  smul_add a x y := (a • Sh.id M).addH n |>.map_add x y
  add_smul a b x := by
    change ((a+b) • Sh.id M).addH n x = _
    rw [add_smul]
    exact Map.add_addH _ _ _
  zero_smul x := by
    change ((0 : O X) • Sh.id M).addH n x = _
    rw [zero_smul, Map.zero_addH]

public instance (M : Sh X) : ∀ n, Module (O X) (M.H n)
  | 0 => inferInstanceAs (Module (O X) M.Γ)
  | n+1 => M.moduleImpl (n+1)

variable {A : Type} [CommRing A] {n : ℕ}

public theorem h_smul (a : O X) (x : M.H n) : a • x = (a • Sh.id M).addH n x := by
  cases n <;> rfl

public instance [Over A X] (M : Sh X) : ∀ n, Module A (M.H n)
  | 0 => inferInstanceAs (Module A M.Γ)
  | _+1 => Module.compHom _ (algebraMap A (O X))

public theorem h_algebraMap_smul [Over A X] (a : A) (x : M.H n) :
    algebraMap A (O X) a • x = a • x := by cases n <;> rfl

public instance [Over A X] (M : Sh X) (n : ℕ) : IsScalarTower A (O X) (M.H n) where
  smul_assoc a b x := by rw [Algebra.smul_def, mul_smul, h_algebraMap_smul]

namespace Map

/-- Induced map on cohomology, semilinear over functions. -/
@[expose, implicit_reducible] public def H (φ : Map f M N) (n : ℕ) :
    M.H n →ₛₗ[f.reg] N.H n where
  __ := φ.addH n
  map_smul' a x := by
    change φ.addH n (a • x) = f.reg a • (φ.addH n x)
    have he : φ.comp (a • Sh.id M) = (f.reg a • Sh.id N).comp φ :=
      Map.ext fun _ _ ↦ φ.map_smulO _ _ _
    rw [h_smul, h_smul, ← comp_addH, ← comp_addH, he]

public theorem H_zero (φ : Map f M N) : φ.H 0 = φ.Γ := rfl

private theorem H_base (φ : Map f M N) (x : M.H n) : φ.H n x = φ.sp.chain.h x :=
  DFunLike.congr_fun (φ.agree n) x

@[simp] public theorem id_H (x : M.H n) : (Sh.id M).H n x = x := id_addH x

@[simp] public theorem comp_H (ψ : Map g N P) (φ : Map f M N) (x : M.H n) :
    (ψ.comp φ).H n x = ψ.H n (φ.H n x) := comp_addH ψ φ x

@[simp] public theorem zero_H (n : ℕ) : (0 : Map f M N).H n = 0 :=
  LinearMap.ext fun x ↦ zero_addH x

@[simp] public theorem add_H (φ ψ : Map f M N) (n : ℕ) :
    (φ + ψ).H n = φ.H n + ψ.H n :=
  LinearMap.ext fun x ↦ add_addH φ ψ x

@[simp] public theorem neg_H (φ : Map f M N) (n : ℕ) :
    (-φ).H n = -φ.H n := by
  rw [eq_neg_iff_add_eq_zero, ← add_H, neg_add_cancel, zero_H]

@[simp] public theorem sub_H (φ ψ : Map f M N) (n : ℕ) :
    (φ - ψ).H n = φ.H n - ψ.H n := by rw [sub_eq_add_neg, add_H, neg_H, sub_eq_add_neg]

@[simp] public theorem smul_H (a : O Y) (φ : Map f M N) (n : ℕ) :
    (a • φ).H n = a • φ.H n :=
  LinearMap.ext fun x ↦ (comp_H (a • Sh.id N) φ x).trans (h_smul _ _).symm

public theorem smul_base_H [Over A Y] (a : A) (φ : Map f M N) (x : M.H n) :
    (a • φ).H n x = a • φ.H n x := by
  change (algebraMap A (O Y) a • φ).H n x = _
  rw [smul_H, LinearMap.smul_apply, h_algebraMap_smul]

@[expose] public def linearH (n : ℕ) :
    Map f M N →ₗ[O Y] (M.H n →ₛₗ[f.reg] N.H n) where
  toFun φ := φ.H n
  map_add' := by simp
  map_smul' := by simp

public theorem H_congr {f' : Hom Y X} (φ : Map f M N) (ψ : Map f' M N)
    (hf : f = f') (h : ∀ s, φ.act s = ψ.act s) (x : M.H n) :
    φ.H n x = ψ.H n x := by
  subst f'
  rw [Map.ext_act h]

variable {L : Sh X}

/-- Induced map on cohomology as a linear map. -/
@[expose, implicit_reducible] public def LH (φ : Arrow M L) (n : ℕ) :
    M.H n →ₗ[O X] L.H n := φ.H n

@[simp] public theorem LH_apply (φ : Arrow M L) (x : M.H n) :
    φ.LH n x = φ.H n x := rfl

@[expose, implicit_reducible] public def HOver [Over A X] [Over A Y] (φ : Map f M N)
    (hf : f.IsOver A) (n : ℕ) : M.H n →ₗ[A] N.H n where
  __ := φ.H n
  map_smul' a x := by
    change φ.H n (a • x) = a • φ.H n x
    rw [← h_algebraMap_smul, LinearMap.map_smulₛₗ, hf, h_algebraMap_smul]

@[simp] public theorem HOver_apply [Over A X] [Over A Y] (φ : Map f M N)
    (hf : f.IsOver A) (x : M.H n) :
    φ.HOver hf n x = φ.H n x := rfl

public theorem Bijective.H {φ : Arrow M L} (h : φ.Bijective) (n : ℕ) :
    Function.Bijective (φ.H n) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨h.inv.H n, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← comp_H, h.inv_comp, id_H]
  · rw [← comp_H, h.comp_inv, id_H]

@[expose] public def Bijective.HEquiv {φ : Arrow M L} (h : φ.Bijective) (n : ℕ) :
    M.H n ≃ₗ[O X] L.H n :=
  LinearEquiv.ofBijective (φ.LH n) (h.H n)

private theorem H_fun (φ : Map f M N) (n : ℕ) :
    ⇑(φ.H n) = φ.sp.chain.h := funext (φ.H_base)

end Map

section Square
variable {T : Space} {Q : Sh T} {h : Hom Z X} {i : Hom T Y} {j : Hom T Z}
  {a : Map f M N} {b : Map h M P} {c : Map i N Q} {d : Map j P Q}

/-- Commutativity of a square (including underlying maps of spaces).
Order: top, left, right, bottom, for the directions on sheaves. -/
public structure Square (a : Map f M N) (b : Map h M P)
    (c : Map i N Q) (d : Map j P Q) : Prop where
  base : f.comp i = h.comp j
  comm (s : M.Raw) : c.act (a.act s) = d.act (b.act s)

public theorem Square.H (sq : Square a b c d) (x : M.H n) :
    c.H n (a.H n x) = d.H n (b.H n x) := by
  rw [← Map.comp_H, ← Map.comp_H]
  exact Map.H_congr _ _ sq.base sq.comm x

private theorem Square.sp (sq : Square a b c d) (x : M.spool.resolution.C n) :
    c.sp.chain.c (a.sp.chain.c x) = d.sp.chain.c (b.sp.chain.c x) := by
  rw [c.sp.chain_comp, d.sp.chain_comp]
  exact Spool.Hom.chain_congr _ _ (congrArg Hom.point sq.base) sq.comm x

public theorem Map.square_smul (a : Map f M N) (u : O X) :
    Square a (u • Sh.id M) (f.reg u • Sh.id N) a :=
  ⟨rfl, fun _ ↦ funext fun _ ↦ (a.map_smulO _ _ _).symm⟩

end Square

/-- Positive degree classes vanish locally (under any map over a morphism
landing in a sufficiently small neighborhood). -/
public theorem locally_zero (a : M.H (n+1)) (x : Point X) :
    ∃ U ∈ 𝓝 x, ∀ {Y : Space} {N : Sh Y} {f : Hom Y X}
      (φ : Map f M N), (∀ y, f.point y ∈ U) → φ.H _ a = 0 := by
  obtain ⟨U,hU,h⟩ := M.spool.locally_zero a x
  exact ⟨U,hU,fun φ hφ ↦ (Map.H_base _ _).trans (h φ.sp hφ)⟩

/-- Čech 1-cocycles are coboundaries if H¹ vanishes. -/
public theorem cechCoboundary {ι : Type*} (h : Subsingleton (M.H 1))
    (U : ι → Set (Point X)) (op : ∀ i, IsOpen (U i)) (cov : ∀ x, ∃ i, x ∈ U i)
    (z : ι → ι → M.Raw)
    (hz : ∀ i j x, x ∈ U i → x ∈ U j → M.RegAt x (z i j))
    (e : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → z i k x = z i j x + z j k x) :
    ∃ r : ι → M.Raw, (∀ i x, x ∈ U i → M.RegAt x (r i)) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → z i j x = r j x - r i x := by
  choose k hk using cov
  let t (i : ι) : M.Raw := fun x ↦ z (k x) i x

  have ht i j x (hi : x ∈ U i) (hj : x ∈ U j) : z i j x = t j x - t i x :=
    eq_sub_iff_add_eq.mpr ((add_comm ..).trans (e _ _ _ _ (hk x) hi hj).symm)
  let u : M.spool.tail.Raw := fun x ↦ M.spool.d (t (k x)) x
  have hu i x (hi : x ∈ U i) : M.spool.d (t i) x = u x := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    apply (hz _ _ _ (hk x) hi).congr
    filter_upwards [(op _).mem_nhds (hk x), (op _).mem_nhds hi] with y hy hj
    exact ht _ _ _ hy hj
  have hcycle : u ∈ M.spool.tail.sections := fun x ↦ ⟨t (k x),
    mem_of_superset ((op _).mem_nhds (hk x)) (fun y hy ↦ hu _ _ hy)⟩
  have hr : M.spool.resolution.Rep (n := 1) u 0 := ⟨hcycle, h.elim _ _⟩
  obtain ⟨s,hs⟩ : ∃ s : M.Raw, M.spool.d s = u :=
    (M.spool.resolution.boundary (n := 0)).mp hr
  refine ⟨fun i ↦ t i - s, fun i x hi ↦ ?_, fun i j x hi hj ↦ ?_⟩
  · have : M.spool.d (t i) x = M.spool.d s x := by rw [hs]; exact hu _ _ hi
    exact QuotientAddGroup.eq_iff_sub_mem.mp this
  · simpa using ht _ _ _ hi hj

namespace SES

variable {L T : Sh X} {u : Arrow M L} {v : Arrow L T} (s : SES u v)

private theorem se (s : SES u v) : CX.SE u.sp.chain v.sp.chain :=
  u.sp.exact v.sp s.1 s.2.1 s.2.2

variable {L' T' : Sh Y} {u' : Arrow N L'} {v' : Arrow L' T'}

private def conn (s : SES u v) (n : ℕ) : T.H n →+ M.H (n+1) := s.se.connect

private theorem natural_conn (s' : SES u' v')
    {a : Map f M N} {b : Map f L L'} {c : Map f T T'}
    (h : Square u a b u') (h' : Square v b c v') (x : T.H n) :
    a.H _ (s.conn n x) = s'.conn n (c.H _ x) := by
  rw [a.H_base, c.H_base]
  exact s.se.natural s'.se a.sp.chain b.sp.chain c.sp.chain h.sp h'.sp x

/-- Connecting homomorphism in the coefficient long exact sequence. -/
public def δ (s : SES u v) (n : ℕ) : T.H n →ₗ[O X] M.H (n+1) where
  __ := s.conn n
  map_smul' r x := by
    change s.conn n (r • x) = r • s.conn n x
    rw [h_smul, h_smul]
    exact (s.natural_conn s (u.square_smul r) (v.square_smul r) x).symm

public theorem natural (s' : SES u' v')
    {a : Map f M N} {b : Map f L L'} {c : Map f T T'}
    (h : Square u a b u') (h' : Square v b c v') (x : T.H n) :
    a.H _ (s.δ n x) = s'.δ n (c.H _ x) :=
  s.natural_conn s' h h' x

public theorem natural' (s' : SES u' v')
    {a : Map f M N} {b : Map f L L'} {c : Map f T T'}
    (h : b.comp u = u'.comp a) (h' : c.comp v = v'.comp b) (x : T.H n) :
    a.H _ (s.δ n x) = s'.δ n (c.H _ x) :=
  s.natural (b := b) s'
    ⟨rfl, congrFun (congrArg Map.act h)⟩
    ⟨rfl, congrFun (congrArg Map.act h')⟩ x

public theorem exact₁ (n : ℕ) : Function.Exact (s.δ n) (u.H (n+1)) := by
  rw [Map.H_fun]
  exact s.se.exact_f

include s in
public theorem exact₂ (n : ℕ) : Function.Exact (u.H n) (v.H n) := by
  rw [Map.H_fun, Map.H_fun]
  exact s.se.exact_g

public theorem exact₃ (n : ℕ) : Function.Exact (v.H n) (s.δ n) := by
  rw [Map.H_fun]
  exact s.se.exact_conn

include s in
public theorem injective : Function.Injective (u.H 0) := s.1.Γ

end SES

section MV
variable {W : Space} {Q : Sh W} {h : Hom Z X} {i : Hom W Y} {j : Hom W Z}

/-- Mayer–Vietoris context: a commuting square identifying an open cover,
with all four maps inducing bijections on stalks. -/
public structure MV (a : Map f M N) (b : Map h M P)
    (c : Map i N Q) (d : Map j P Q) : Prop extends Square a b c d where
  op_f : IsOpenEmbedding f.point
  op_h : IsOpenEmbedding h.point
  op_i : IsOpenEmbedding i.point
  op_j : IsOpenEmbedding j.point
  cover : ∀ x, x ∈ Set.range f.point ∨ x ∈ Set.range h.point
  inter : ∀ y z, f.point y = h.point z → ∃ w, i.point w = y ∧ j.point w = z
  bij_a : a.Bijective
  bij_b : b.Bijective
  bij_c : c.Bijective
  bij_d : d.Bijective

namespace MV
variable {a : Map f M N} {b : Map h M P} {c : Map i N Q} {d : Map j P Q}
  (s : MV a b c d)

include s in
private theorem se : CX.SE
    (a.sp.chain.pair b.sp.chain) (c.sp.chain.diff d.sp.chain) :=
  Spool.cover_exact a.sp b.sp c.sp d.sp
    s.op_f.injective s.op_h.injective s.op_i.injective
    s.op_f.map_nhds_eq s.op_h.map_nhds_eq s.op_j.map_nhds_eq
    s.bij_a.app s.bij_b.app s.bij_c.2 s.bij_d.1
    s.cover (fun y z h ↦ let ⟨w,_,hw⟩ := s.inter y z h; ⟨w,hw⟩) s.toSquare.sp

/-- Connecting homomorphism in Mayer–Vietoris. -/
public def δ (s : MV a b c d) (n : ℕ) : Q.H n →+ M.H (n+1) := s.se.connect

private theorem pair (n : ℕ) :
    (fun x ↦ (a.H n x, b.H n x)) = (a.sp.chain.pair b.sp.chain).h := by
  funext x
  rw [Map.H_base, Map.H_base]
  exact (CX.Map.pair_h ..).symm

private theorem diff (n : ℕ) :
    (fun x : N.H n × P.H n ↦ c.H n x.1 - d.H n x.2) = (c.sp.chain.diff d.sp.chain).h := by
  funext x
  rw [Map.H_base, Map.H_base]
  exact (CX.Map.diff_h c.sp.chain d.sp.chain (n := n) x).symm

include s in
public theorem injective : Function.Injective (fun x ↦ (a.H 0 x, b.H 0 x)) := by
  rw [pair]; exact s.se.hinj

public theorem exact₁ (n : ℕ) :
    Function.Exact (s.δ n) (fun x ↦ (a.H _ x, b.H _ x)) := by
  rw [pair]; exact s.se.exact_f

include s in
public theorem exact₂ (n : ℕ) :
    Function.Exact (fun x ↦ (a.H n x, b.H n x)) (fun x ↦ c.H _ x.1 - d.H _ x.2) := by
  rw [diff, pair]; exact s.se.exact_g

public theorem exact₃ (n : ℕ) :
    Function.Exact (fun x : N.H n × P.H n ↦ c.H _ x.1 - d.H _ x.2) (s.δ n) := by
  rw [diff]; exact s.se.exact_conn

section
variable {X' Y' Z' W' : Space} {M' : Sh X'} {N' : Sh Y'} {P' : Sh Z'} {Q' : Sh W'}
  {f' : Hom Y' X'} {h' : Hom Z' X'} {i' : Hom W' Y'} {j' : Hom W' Z'}
  {a' : Map f' M' N'} {b' : Map h' M' P'} {c' : Map i' N' Q'} {d' : Map j' P' Q'}
  {r : Hom X' X} {u : Hom Y' Y} {v : Hom Z' Z} {w : Hom W' W}

public theorem natural (s' : MV a' b' c' d')
    {e : Map r M M'} {g : Map u N N'} {k : Map v P P'} {l : Map w Q Q'}
    (ha : Square a e g a') (hb : Square b e k b')
    (hc : Square c g l c') (hd : Square d k l d')
    (x : Q.H n) :
    e.H _ (s.δ n x) = s'.δ n (l.H _ x) := by
  rw [Map.H_base, Map.H_base]
  refine s.se.natural s'.se e.sp.chain (g.sp.chain.product k.sp.chain) l.sp.chain
    (fun _ ↦ Prod.ext (ha.sp _) (hb.sp _)) ?_ x
  intro m y
  change l.sp.chain.c (c.sp.chain.c y.1 - d.sp.chain.c y.2) = _
  rw [map_sub, hc.sp, hd.sp]
  rfl
end

public theorem δ_smul (r : O X) (x : Q.H n) :
    s.δ n ((f.comp i).reg r • x) = r • s.δ n x := by
  have hd : Square d (h.reg r • Sh.id P) ((f.comp i).reg r • Sh.id Q) d := by
    rw [s.base]
    exact d.square_smul (h.reg r)
  rw [h_smul, h_smul]
  exact (s.natural s (a.square_smul r) (b.square_smul r)
    (c.square_smul (f.reg r)) hd x).symm

end MV
end MV

/-- Acyclicity for sections (vanishing in all strictly positive degrees). -/
@[expose] public def Acyclic (M : Sh X) : Prop :=
  ∀ n : ℕ, Subsingleton (M.H (n+1))

end OAI.NumberTheory.BSD.AG.Sh
