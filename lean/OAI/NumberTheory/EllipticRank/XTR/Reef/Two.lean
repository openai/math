module
public import OAI.NumberTheory.EllipticRank.XTR.Stack

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq

def Two (V : C.Obj) := (Hom.id V + Hom.id V).Injective

namespace Two
variable {W : C.Obj}

theorem mono (h : Two V) {f : W ⟶ₕ V} (k : f.Injective) : Two W := by
  intro s x y e; apply k; apply h; simpa using congrArg (fun z => f z) e

theorem epi (h : Two V) {f : V ⟶ₕ W} (k : f.Surjective) : Two W := by
  unfold Two at h
  have sur : (Hom.id W + Hom.id W).Surjective := by
    intro s y; obtain ⟨x,rfl⟩ := k y
    obtain ⟨z,rfl⟩ := (h.bijective le_rfl).2 x
    exact ⟨f z,by simp⟩
  exact (sur.bijective le_rfl).1

theorem stack (h : Two V) (t : Stack V W) : Two W := by
  obtain ⟨I,a,b,s,⟨e⟩⟩ := t
  have p : Two (Πₕ _ : I, V) := by
    rw [Two,Hom.injective_iff_top]; intro x y g; ext i; apply h
    simpa (disch := licit) using congrArg (fun z => z.eval i) g
  exact ((p.mono s.hi.inc_injective).epi s.proj_surjective).epi e.surjective


theorem half (h : Two V) (a : V.Sub) {x : V.El ⊤} (e : x+x ∈ₕ a) : x ∈ₕ a := by
  have p : a.proj x = a.proj (0 : V.El ⊤) := by
    apply h.epi a.proj_surjective
    simpa using (show a.proj (x+x) = 0 from by rwa [Sub.proj_eq_zero])
  simpa using p

end Two

/-- Lattice inequality to use against binary incidences. -/
def Fano {L : Type*} [Lattice L] (X A B D : L) :=
  X ⊓ (A ⊔ B ⊔ D) ≤
    (X ⊔ A) ⊓ (B ⊔ D) ⊔
    (X ⊔ B) ⊓ (D ⊔ A) ⊔
    (X ⊔ D) ⊓ (A ⊔ B)

theorem Two.fano (h : Two V) (X A B D : V.Sub) : Fano X A B D := by
  apply Sub.le_iff.mpr; intro x hx
  obtain ⟨s,m⟩ := Sub.mem_inf.mp hx
  obtain ⟨z,n,d,r,k⟩ := Sub.mem_sup.mp m
  obtain ⟨a,p,b,q,l⟩ := Sub.mem_sup.mp n
  subst z; subst x
  refine h.half _ (Sub.mem_sup.mpr ⟨_,Sub.mem_sup.mpr ⟨b+d,?_,d+a,?_,rfl⟩,a+b,?_,by abel⟩)
  · exact Sub.mem_inf.mpr
      ⟨Sub.mem_sup.mpr ⟨_,s,_,A.neg_mem p,by abel⟩,Sub.mem_sup.mpr ⟨_,q,_,r,rfl⟩⟩
  · exact Sub.mem_inf.mpr
      ⟨Sub.mem_sup.mpr ⟨_,s,_,B.neg_mem q,by abel⟩,Sub.mem_sup.mpr ⟨_,r,_,p,rfl⟩⟩
  · exact Sub.mem_inf.mpr
      ⟨Sub.mem_sup.mpr ⟨_,s,_,D.neg_mem r,by abel⟩,n⟩

theorem Two.dual (h : Two V) (X A B D : V.Sub) :
    Fano (L := V.Subᵒᵈ) X A B D := by
  change (X ⊓ A ⊔ B ⊓ D) ⊓ (X ⊓ B ⊔ D ⊓ A) ⊓ (X ⊓ D ⊔ A ⊓ B)
    ≤ X ⊔ A ⊓ B ⊓ D
  apply Sub.le_iff.mpr; intro x hx
  simp only [Sub.mem_inf,Sub.mem_sup] at hx
  obtain ⟨⟨⟨a,⟨ax,aa⟩,v,⟨vb,vd⟩,p⟩,⟨b,⟨bx,bb⟩,w,⟨wd,wa⟩,q⟩⟩,
    d,⟨dx,dd⟩,z,⟨za,zb⟩,r⟩ := hx
  refine h.half _ (Sub.mem_sup.mpr ⟨_,X.add_mem (X.add_mem ax bx) dx,
    x+x-(a+b+d),Sub.mem_inf.mpr ⟨Sub.mem_inf.mpr ⟨?_,?_⟩,?_⟩,by abel⟩)
  · rw [show x+x-(a+b+d) = (x-b)+(x-d)-a by abel,
      show x-b=w by rw [← q]; abel, show x-d=z by rw [←r]; abel]
    exact A.sub_mem (A.add_mem wa za) aa
  · convert B.sub_mem (B.add_mem vb zb) bb using 1
    linear_combination (norm := abel) -p-r
  · convert D.sub_mem (D.add_mem vd wd) dd using 1
    linear_combination (norm := abel) -p-q
