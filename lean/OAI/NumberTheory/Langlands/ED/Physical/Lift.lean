module

public import OAI.NumberTheory.Langlands.ED.Physical.Relays

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

open Division

structure Ray (d : Type) [Fintype d] where
  step : Width d
  send : Width d → Width d
  arrow {W V} : Arrow W V → Arrow (send W) (send V)
  plus W : send W = W + step
  mark {W V} (x : Arrow W V) : symbol (arrow x) = symbol x

def calm (d : Type) [Fintype d] : Ray d where
  step := 0
  send W := W
  arrow x := x
  plus W := (add_zero W).symm
  mark _ := rfl

variable [Laws]

def blow (V : Width d) : Ray d where
  step := V
  send W := W + V
  arrow x := Division.tensor x (Division.id V)
  plus _ := rfl
  mark x := by rw [Laws.symbol_tensor,Laws.symbol_id,mul_one]

def drift (k : Ray d) (X : Cargo R d) : Cargo R d where
  D := k.send ⁻¹' X.D
  A := ⟨fun W => X.A (k.send W), fun x => X.A.map (k.arrow x)⟩

variable {X : Cargo R d} {Y : Cargo R e} (k : Ray d) (m : Ray e)

namespace Loaded

lemma ride_upper (x : Loaded s X) (V : Width d) :
    Upper (drift (blow V) X).D where
  nonempty := by
    obtain ⟨W,g⟩ := x.upper.nonempty
    exact ⟨W - V, show W - V + V ∈ X.D by rwa [sub_add_cancel]⟩
  up {W U} g p := x.upper.up (show W + V ∈ X.D from g)
    (show Width.Nonneg ((U + V) - _) by rwa [add_sub_add_right_eq_sub])
  down {W} g := by
    obtain ⟨U,z,r⟩ := x.upper.down (show W + V ∈ X.D from g)
    refine ⟨U - V,show U - V + V ∈ X.D by rwa [sub_add_cancel],?_⟩
    rwa [show W - (U - V) = W + V - U by abel]

omit [Laws] in
private lemma slide (W : Width d) (V : Width e) :
    W.sum V + k.step.sum m.step = (k.send W).sum (m.send V) := by
  rw [k.plus,m.plus,Width.sum_add]

omit [Laws] in
lemma route :
    ∀ U ∈ joint (drift k X).D (drift m Y).D, U + k.step.sum m.step ∈ joint X.D Y.D := by
  rintro U (⟨W,x,V,y,rfl⟩ | ⟨_,⟨W,x,V,y,rfl⟩,h⟩)
  · rw [slide]
    exact .inl ⟨_,x,_,y,rfl⟩
  · right
    refine ⟨_,⟨k.send W,x,m.send V,y,rfl⟩,?_⟩
    rwa [← slide,add_sub_add_right_eq_sub]

variable [PencilExtension.{0}]

lemma ride (x : Loaded s X) (V : Width d) :
    Loaded s (drift (blow V) X) :=
  ⟨x.valid,x.ride_upper V,
    PencilExtension.twist x.effective x.pencil (x.ride_upper V).domain (fun _ h => h)⟩

variable (x : Loaded s X) (y : Loaded s Y)
  (a : Loaded s (drift k X)) (b : Loaded s (drift m Y))
include x y a b

lemma trail :
    (pair s (drift k X) (drift m Y)).A.IsoOn
      ((pair s X Y).A.twist (k.step.sum m.step))
      (joint (drift k X).D (drift m Y).D) := by
  refine (a.isBox b).unique ⟨?_,?_⟩ a.effective a.upper.domain b.upper.domain
  · exact PencilExtension.twist x.effective (x.both y).pencil (a.both b).upper.domain (route k m)
  classical
  let i := (x.isBox y).splitting
  refine Splitting.build (fun W hw V hv =>
    i.isoAt (W := k.send W) (V := m.send V) (U := _ + _)
      hw hv (slide k m W V)) ?_
  intro W W' V V' hw hw' hv hv' f g
  exact i.fitsAt (W := k.send W) (V := m.send V) (W' := k.send W') (V' := m.send V')
    hw hw' hv hv' (slide k m W V) (slide k m W' V')
    (k.arrow f) (m.arrow g)
    (x := Division.tensor (Division.box f g) (Division.id _))
    (by rw [Laws.symbol_tensor,Laws.symbol_id,mul_one,Laws.symbol_box,
      Laws.symbol_box,k.mark,m.mark])


lemma rk_drift :
    (pair s (drift k X) (drift m Y)).rk =
    fun U => (pair s X Y).rk (U + (k.step.sum m.step).mat) := by
  refine (a.both b).isRank.poly.ext_upper ((x.both y).isRank.poly.translate _)
    (a.both b).upper ?_
  intro U h
  unfold Cargo.rk
  rw [← Width.mat_add,(a.both b).isRank.eval h,
    (x.both y).isRank.eval (route k m U h)]
  exact congrArg (fun t : ℝ => (t:ℂ)) (brank_iso ((trail k m x y a b).app h).some)

lemma deg_drift :
    (pair s (drift k X) (drift m Y)).deg =
    fun U => (pair s X Y).deg (U + (k.step.sum m.step).mat) := by
  refine (a.both b).isDegree.poly.ext_upper ((x.both y).isDegree.poly.translate _)
    (a.both b).upper ?_
  intro U h
  unfold Cargo.deg
  rw [← Width.mat_add,(a.both b).isDegree.eval h,
    (x.both y).isDegree.eval (route k m U h)]
  exact congrArg (fun t : ℝ => (t:ℂ)) (bdeg_iso ((trail k m x y a b).app h).some)

omit y a b

lemma ride_rk (V : Width d) :
    (drift (blow V) X).rk = fun U => X.rk (U + V.mat) := by
  refine (x.ride V).isRank.poly.ext_upper (x.isRank.poly.translate _) (x.ride V).upper ?_
  intro U h
  unfold Cargo.rk
  rw [← Width.mat_add,(x.ride V).isRank.eval h,x.isRank.eval (show U + V ∈ X.D from h)]
  rfl

end Loaded

end OAI.NumberTheory.Langlands.ED.Physical
