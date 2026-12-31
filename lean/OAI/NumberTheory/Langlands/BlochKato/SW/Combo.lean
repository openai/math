module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Post

/-!
# Three- and five-player tickets
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test
open Post

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} {L : Leak H W}
  {p : B.C.split} {w : W.Dot p}
variable [NeZero n] {f : Fork}

lemma backed_three {x y z : Post H W p} {px py pz rx ry rz}
    (px' : Pays L w f x px rx)
    (py' : Pays L w f y py ry)
    (pz' : Pays L w f z pz rz)
    (inj : [x.b.index, y.b.index, z.b.index].Nodup)
    {r} (e : Echo f x y r)
    (Q R : Box n) (ok : TapOK f x y R)
    (bonus : ℝ) {v} (cost : v ≤ px + py + pz + bonus)
    (test : ∀ {m : Type} [Fintype m] {A : Bool → Audio w m}
        {σx σy σz δ : Vox n m},
      Sung p (A x.hit) x.b x.key σx →
      Sung p (A y.hit) y.b y.key σy →
      Sung p (A z.hit) z.b z.key σz →
      Duo p (A false) x.b y.b x.key y.key δ →
      spend (f.z x.hit) rx σx + spend (f.z y.hit) ry σy + spend (f.z z.hit) rz σz + bonus ≤
        bounce f r (σx - σy) δ + tapped L w f x y Q R σx σy) :
    L.Backed w v := by
  refine Post.back ![x,y,z] ![px,py,pz] ![rx,ry,rz] ?_ ?_
    (a:=0) (b:=1) (c:=0) (d:=1) (by decide) e Q R ok bonus v ?_ ?_
  · intro i
    fin_cases i
    · exact px'
    · exact py'
    · exact pz'
  · apply List.nodup_ofFn.mp
    simp only [List.ofFn_succ,List.ofFn_zero]
    exact inj
  · rw [Fin.sum_univ_three]
    exact cost
  · intro m _ A σ δ sung duo
    rw [Fin.sum_univ_three]
    exact test (A:=A) (sung 0) (sung 1) (sung 2) duo

lemma backed_five {x y z a b : Post H W p} {px py pz rx ry rz}
    (px' : Pays L w f x px rx)
    (py' : Pays L w f y py ry)
    (pz' : Pays L w f z pz rz)
    (pa' : Pays L w f a 0 0)
    (pb' : Pays L w f b 0 0)
    (inj : [x.b.index, y.b.index, z.b.index, a.b.index, b.b.index].Nodup)
    {r} (e : Echo f a b r)
    (Q R : Box n) (ok : TapOK f x y R)
    (bonus : ℝ) {v} (cost : v ≤ px + py + pz + bonus)
    (test : ∀ {m : Type} [Fintype m] {A : Bool → Audio w m}
        {σx σy σz σa σb δ : Vox n m},
      Sung p (A x.hit) x.b x.key σx →
      Sung p (A y.hit) y.b y.key σy →
      Sung p (A z.hit) z.b z.key σz →
      Sung p (A a.hit) a.b a.key σa →
      Sung p (A b.hit) b.b b.key σb →
      Duo p (A false) a.b b.b a.key b.key δ →
      spend (f.z x.hit) rx σx + spend (f.z y.hit) ry σy + spend (f.z z.hit) rz σz + bonus ≤
        bounce f r (σa - σb) δ + tapped L w f x y Q R σx σy) :
    L.Backed w v := by
  refine Post.back ![x,y,z,a,b] ![px,py,pz,0,0] ![rx,ry,rz,0,0] ?_ ?_
    (a:=3) (b:=4) (c:=0) (d:=1) (by decide) e Q R ok bonus v ?_ ?_
  · intro i
    fin_cases i
    · exact px'
    · exact py'
    · exact pz'
    · exact pa'
    · exact pb'
  · apply List.nodup_ofFn.mp
    simp only [List.ofFn_succ,List.ofFn_zero]
    exact inj
  · rw [Fin.sum_univ_five]
    change v ≤ px + py + pz + 0 + 0 + bonus
    simpa using cost
  · intro m _ A σ δ sung duo
    rw [Fin.sum_univ_five]
    simp
    exact test (A:=A) (sung 0) (sung 1) (sung 2) (sung 3) (sung 4) duo

end OAI.NumberTheory.Langlands.BlochKato.SW
