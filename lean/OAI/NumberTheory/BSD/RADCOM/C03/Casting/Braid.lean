module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Ribbon

/-!
# Shape braid

Componentwise swap on pairs of grades. Hexagon checked one
column at a time by following lanes and labelling.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}
open Grading Wire

lemma Shape.revDiv (X Y : Shape c) (d) :
    Divides (fun p : Fib d => Y.cat X (rev p.2)) where
  inj p := Y.cat_inj X _
  eq {p q} _ _ e := (Fib.flip d).injective
    ((Y.divides X d).eq (p := Fib.flip d p) (q := Fib.flip d q) e)
  cover i := by
    obtain ⟨p,k,rfl⟩ := (Y.divides X d).cover i
    exact ⟨Fib.flip d p,k,rfl⟩

namespace Ribbon

def crossing (X Y : Shape c) (p : a*b=d) :
    Wire (c.g.R d) (X.Slot a × Y.Slot b) (Y.Slot b × X.Slot a) :=
  line (Equiv.prodComm ..) (fun _ => c.g.twist p)

def braid (X Y : Shape c) : Ribbon (X*Y) (Y*X) :=
  mk fun d => (exists_sections (X.divides Y d) (X.revDiv Y d)
    (fun p => crossing X Y p.2)).choose

lemma braid_sec (X Y : Shape c) (p : a*b=d) :
    Section (X.cat Y p) (Y.cat X (rev p)) (crossing X Y p) (braid X Y d) :=
  (exists_sections (X.divides Y d) (X.revDiv Y d)
    (fun p => crossing X Y p.2)).choose_spec ⟨(a,b),p⟩

lemma braid_sends (X Y : Shape c) (p : a*b=d) (i j) :
    Sends (braid X Y d) (X.cat Y p (i,j)) (Y.cat X (rev p) (j,i))
      (bead (c.g.twist p)) :=
  (braid_sec X Y p).sends (Sends.line _ _ (i,j))

lemma braid_braid (X Y : Shape c) : comp (braid Y X) (braid X Y) = unit (X*Y) := by
  apply ext
  intro d
  ext j k : 1
  obtain ⟨a,b,p,i,t,rfl⟩ := X.cat_cover Y k
  have := (braid_sends Y X (rev p) t i).mul (braid_sends X Y p i t)
  rw [← bead_seq,c.g.twist_twist,bead_id] at this
  exact this.same (Sends.one _) j

lemma braid_nat {X' Y' : Shape c} (u : Ribbon X X') (v : Ribbon Y Y') :
    comp (braid X' Y') (tensor u v) = comp (tensor v u) (braid X Y) := by
  apply ext
  intro d
  ext j k : 1
  obtain ⟨a,b,p,i,t,rfl⟩ := X.cat_cover Y k
  have lhs := (braid_sec X' Y' p).mul (sec u v p)
  have rhs := (sec v u (rev p)).mul (braid_sec X Y p)
  have e : crossing X' Y' p * Wire.tensor (c.g.zip p) (u a) (v b) =
      Wire.tensor (c.g.zip (rev p)) (v b) (u a) * crossing X Y p := by
    ext ⟨s,r⟩ h : 1
    rw [crossing,crossing,mul_line,
      show (s,r) = Equiv.prodComm _ _ (r,s) from rfl,
      line_mul _ (Equiv.prodComm ..).injective _ _ (r,s)]
    exact c.g.pair_twist p _ _
  rw [e] at lhs
  exact lhs.test rhs (i,t) j

lemma unit_sends (X : Shape c) (a) (i) :
    Sends (unit X a) i i (bead (c.S.F.id (c.g.R a))) := by
  rw [bead_id]; exact Sends.one i

lemma cast_sends (h : X = Y) (a) (i : X.Slot a) (j : Y.Slot a) (e : i.val = j.val) :
    Sends (cast h a) i j 1 := by
  subst Y
  cases Shape.Slot.ext e
  rw [cast_rfl]
  exact Sends.one i

lemma hex (X Y Z : Shape c) :
    braid (X*Y) Z =
      comp (cast (mul_assoc Z X Y))
        (comp (tensor (braid X Z) (unit Y))
          (comp (cast (mul_assoc X Z Y).symm)
            (comp (tensor (unit X) (braid Y Z))
              (cast (mul_assoc X Y Z))))) := by
  apply ext
  intro f
  ext h k : 1
  obtain ⟨d,e,q,v,k,rfl⟩ := (X*Y).cat_cover Z k
  obtain ⟨a,b,p,i,j,rfl⟩ := X.cat_cover Y v
  have r : b*e=b*e := rfl
  have s : a*(b*e)=f := by rw [← mul_assoc,p,q]
  have u : a*e=a*e := rfl
  have t : (a*e)*b=f := by rw [mul_assoc,mul_comm e b,s]
  have h₁ := cast_sends (mul_assoc X Y Z) f
    ((X*Y).cat Z q (X.cat Y p (i,j),k)) (X.cat (Y*Z) s (i,Y.cat Z r (j,k))) (by simp)
  have h₂ := tensor_sends s (unit_sends X a i) (braid_sends Y Z r j k)
  have h₃ := cast_sends (mul_assoc X Z Y).symm f
    (X.cat (Z*Y) s (i,Z.cat Y (rev r) (k,j))) ((X*Z).cat Y t (X.cat Z u (i,k),j)) (by simp)
  have h₄ := tensor_sends t (braid_sends X Z u i k) (unit_sends Y b j)
  have h₅ := cast_sends (mul_assoc Z X Y) f
    ((Z*X).cat Y t (Z.cat X (rev u) (k,i),j))
    (Z.cat (X*Y) (rev q) (k,X.cat Y p (i,j))) (by simp)
  have rhs := h₅.mul (h₄.mul (h₃.mul (h₂.mul h₁)))
  rw [pair_bead,pair_bead,mul_one,one_mul,one_mul,← bead_seq,
    ← c.g.hexagon p q r s u t] at rhs
  exact (braid_sends (X*Y) Z q _ k).same rhs h

end Ribbon
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
