module
public import OAI.NumberTheory.EllipticRank.Oscillator.Dial

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Glaze
set_option synthInstance.maxSize 4096

namespace Params

@[internal] def Thin (z : Params) (M : z.intGrid) :=
  z.Scoped 0 (z.gloss M)

theorem Scoped.mul_int {z : Params} {u v} {M N}
    (a : z.Scoped u (z.gloss M)) (b : z.Scoped v (z.gloss N)) :
    z.Scoped (u+v) (z.gloss (M*N)) := by
  have f := z.finite
  standardize with f a b
  let := @Fintype.ofFinite _ f
  have e : pushZ (M*N) = pushZ M * pushZ N := by
    ext; simp [pushZ,Matrix.mul_apply]
  rw [e]
  exact a.mul b

theorem Thin.mul {z : Params} {M N} (m : z.Thin M) (n : z.Thin N) :
    z.Thin (M*N) := by
  simpa only [Thin,zero_add] using Scoped.mul_int m n

end Params

namespace Station.Scope

variable {z : Station} {p : z.Scope} {M N : z.intGrid}

theorem Affordable.mul_left (m : z.Thin M) (a : p.Affordable N) :
    p.Affordable (M*N) := by
  simpa only [Affordable,zero_add] using Params.Scoped.mul_int m a

theorem Affordable.mul_right (a : p.Affordable M) (n : z.Thin N) :
    p.Affordable (M*N) := by
  simpa only [Affordable,add_zero] using Params.Scoped.mul_int a n

variable (p) {o : Obs z.G}

theorem thin_affordable (m : z.Thin M) : p.Affordable M :=
  Params.Scoped.mono m (by trop)

theorem head_thin (m : z.Thin M) (x : p.tape.El o) :
    z.C.act (z.strut M) (p.val x) = p.val (p.head M x) := by
  have i := image_strut m p.width p.width (by trop)
  let y := ((z.v _).map _ _ i) x
  have e : p.val y = z.C.act (z.strut M) (p.val x) := Zone.val_map ..
  rw [(digits_of (p.thin_affordable m) (x := x) (y := y) (w := 0) 0
      (by rw [e]; simp [val,raise])).1,e]

theorem digit_left (m : z.Thin M) (a : p.Affordable N) (b) :
    p.head M * p.digit b N = p.digit b (M*N) := by
  ext x
  obtain ⟨r,e⟩ := digits_val a x
  have v := digits_of (a.mul_left m) (x := x)
    (y := p.head M (p.head N x)) (w := p.head M (p.neck N x)) (p.head M r)
    (by rw [z.strut_mul, act_comp,e,act_add,← p.raise_comm,act_add,← p.raise_comm]; simp_rw [p.head_thin m])
  rw [Hom.mul_apply]
  cases b
  · exact v.1.symm
  · exact v.2.symm

theorem digit_right (a : p.Affordable M) (n : z.Thin N) (b) :
    p.digit b M * p.head N = p.digit b (M*N) := by
  ext x
  obtain ⟨r,e⟩ := digits_val a (p.head N x)
  rw [← p.head_thin n,← act_comp, ← z.strut_mul] at e
  have v := digits_of (a.mul_right n) r e
  rw [Hom.mul_apply]
  cases b
  · exact v.1.symm
  · exact v.2.symm

theorem head_mul (m : z.Thin M) (n : z.Thin N) :
    p.head M * p.head N = p.head (M*N) :=
  p.digit_right (p.thin_affordable m) n false

@[simp] theorem head_zero : p.head 0 = 0 := p.digit_zero false

theorem val_inj {x y : p.tape.El o} : p.val x = p.val y ↔ x = y := Zone.val_inj _

@[simp] theorem head_one : p.head 1 = 1 := by
  have t : z.Thin 1 := by
    have f := z.finite
    standardize with f
    classical
    simpa [pushZ] using Guard.one
  ext x
  rw [Hom.one_apply, ← p.val_inj, ← p.head_thin t, z.strut_one, act_id]

theorem head_add (m : z.Thin M) (n : z.Thin N) (t : z.Thin (M+N)) :
    p.head (M+N) = p.head M + p.head N := by
  ext x
  have e (y w : p.tape.El ⊤) : p.val (y+w) = p.val y + p.val w := Zone.val_add ..
  rw [Hom.add_apply, ← p.val_inj, e, ← p.head_thin t, ← p.head_thin m, ← p.head_thin n]
  unfold strut
  rw [z.grid.strut_add, act_add_map]

end Station.Scope
end OAI.NumberTheory.RankCircuits.Square
