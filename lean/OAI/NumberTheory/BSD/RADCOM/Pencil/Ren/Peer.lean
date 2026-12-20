module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Peer
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Laws
import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Product

/-! Rename along bijection of axes. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM

structure AxisBij (f : ℕ → ℕ) (s t : Finset ℕ) : Prop where
  clr : ∀ i ∈ s, color (f i) = color i
  bij : Set.BijOn f s t

variable {f g : ℕ → ℕ} {s t u v : Finset ℕ}

namespace AxisBij

lemma refl (s) : AxisBij id s s := ⟨fun _ _ => rfl,Set.bijOn_id _⟩

lemma maps (h : AxisBij f s t) : Set.MapsTo f s t := h.bij.mapsTo

lemma mem (h : AxisBij f s t) {i} (hi : i ∈ s) : f i ∈ t := h.maps hi

lemma comp (k : AxisBij g t u) (h : AxisBij f s t) : AxisBij (g ∘ f) s u :=
  ⟨fun _ hi => (k.clr _ (h.mem hi)).trans (h.clr _ hi), k.bij.comp h.bij⟩

lemma image (h : AxisBij f s t) : s.image f = t := by
  apply Finset.coe_injective
  rw [Finset.coe_image]
  exact h.bij.image_eq

lemma congr (h : AxisBij f s t) (e : Set.EqOn f g s) : AxisBij g s t :=
  ⟨fun _ hi => (congrArg color (e hi).symm).trans (h.clr _ hi), h.bij.congr e⟩

lemma diag (h : AxisBij f s t) : (HMat.diagId s).ren f = HMat.diagId t := by
  rw [HMat.ren_diagId h.bij.injOn, h.image]

lemma symm {σ : Equiv.Perm ℕ} (h : AxisBij σ s t) : AxisBij σ.symm t s := by
  have b := h.bij.symm (g:=σ.symm) ⟨fun _ _ => σ.apply_symm_apply _,
    fun _ _ => σ.symm_apply_apply _⟩
  exact ⟨fun _ hi => (h.clr _ (b.mapsTo hi)).symm.trans (by simp),b⟩

lemma disjoint (h : AxisBij f s u) (k : AxisBij f t v) (d : Disjoint u v) :
    Disjoint s t :=
  Finset.disjoint_left.mpr fun _ hi hj => Finset.disjoint_left.mp d (h.mem hi) (k.mem hj)

lemma union (h : AxisBij f s u) (k : AxisBij f t v) (d : Disjoint u v) :
    AxisBij f (s ∪ t) (u ∪ v) := by
  refine ⟨fun i hi => (Finset.mem_union.mp hi).elim (h.clr i) (k.clr i), ?_⟩
  rw [Finset.coe_union, Finset.coe_union]
  apply h.bij.union k.bij
  rintro i (hi|hi) j (hj|hj) e
  · exact h.bij.injOn hi hj e
  · exact (Finset.disjoint_left.mp d (h.mem hi) (e.symm ▸ k.mem hj)).elim
  · exact (Finset.disjoint_left.mp d (h.mem hj) (e ▸ k.mem hi)).elim
  · exact k.bij.injOn hi hj e

end AxisBij

namespace Pen

variable {T : Tower} {C : Sheet} [C.Linear KB] {F G : Pen T C}

lemma Peer.of_eqOn_inter (p : F.Fine) (q : G.Fine) (h : F.supp = G.supp)
    (e : F.EqOn G (F.dom ∩ G.dom)) : F.Peer G :=
  ⟨p,q,h,_,e.isoOn⟩

section
variable [T.BasicLaws]

lemma Fine.rename (p : F.Fine) (h : AxisBij f s F.supp) :
    (F.ren s f).Fine := by
  apply p.ren h.clr h.maps
  obtain ⟨q,hq⟩ := (p.domain.eventually_diag p.nonempty).exists
  exact ⟨q • HMat.diagId s, (HMat.Width.diagId s).rat_smul q, by
    rw [HMat.ren_rat_smul,h.diag]; exact hq⟩

lemma Peer.rename (p : F.Peer G) (h : AxisBij f s F.supp) :
    (F.ren s f).Peer (G.ren s f) :=
  p.ren h.clr h.maps (p.left.rename h).nonempty (p.right.rename (p.supp ▸ h)).nonempty

lemma Fine.peer_ren_congr (p : F.Fine) (h : AxisBij f s F.supp) (e : Set.EqOn f g s) :
    (F.ren s f).Peer (F.ren s g) :=
  .of_eqOn_inter (p.rename h) (p.rename (h.congr e)) rfl (F.ren_congr e ⟨fun hu => hu.1.1⟩)

lemma Fine.peer_ren_id (p : F.Fine) (se : F.supp = s) :
    (F.ren s _root_.id).Peer F := by
  subst s
  exact .of_eqOn_inter (p.rename (.refl _)) p rfl (F.ren_id _ _)

lemma Fine.peer_ren_ren (p : F.Fine) (h : AxisBij f s t) (k : AxisBij g t F.supp) :
    ((F.ren t g).ren s f).Peer (F.ren s (g ∘ f)) :=
  .of_eqOn_inter ((p.rename k).rename h) (p.rename (k.comp h)) rfl
    (F.ren_ren h.clr h.maps k.clr ⟨fun hu => hu.1.1⟩)

end

variable [T.Laws] [Laws]

lemma Fine.peer_ren_fixed (p : F.Fine) (se : F.supp = s)
    (e : Set.EqOn f _root_.id s) :
    (F.ren s f).Peer F := by
  subst s
  exact (p.peer_ren_congr (.refl _) e.symm).symm.trans (p.peer_ren_id rfl)

lemma Fine.peer_ren_comp (p : F.Fine) (h : AxisBij f s t) (k : AxisBij g t F.supp)
    {j} (e : Set.EqOn (g ∘ f) j s) :
    ((F.ren t g).ren s f).Peer (F.ren s j) :=
  (p.peer_ren_ren h k).trans (p.peer_ren_congr (k.comp h) e)

variable [C.Reg] [C.Tensor] [C.Compatible KB] [C.Biexact]

lemma Fine.peer_ren_prod (p : F.Fine) (q : G.Fine) (d : Disjoint F.supp G.supp)
    (h : AxisBij f s F.supp) (k : AxisBij f t G.supp) :
    ((F.prod G).ren (s ∪ t) f).Peer ((F.ren s f).prod (G.ren t f)) := by
  have w := (p.peer.prod q.peer d).left
  have j := (Ready.of_biexact d p.lex q.lex p.linear q.linear).product.toJoint
  apply Peer.joint_prod (p.rename h) (q.rename k)
  · exact j.ren (h.disjoint k d) (h.union k d).clr
  · exact w.rename (by rw [prod_supp]; exact h.union k d)

/-- Convenience wrapper incorporating a change of factors. -/
lemma Fine.peer_ren_prod_of (p : F.Fine) (q : G.Fine) (d : Disjoint F.supp G.supp)
    (h : AxisBij f s F.supp) (k : AxisBij f t G.supp) {F' G'}
    (pf : (F.ren s f).Peer F') (qf : (G.ren t f).Peer G') :
    ((F.prod G).ren (s ∪ t) f).Peer (F'.prod G') :=
  (p.peer_ren_prod q d h k).trans (pf.prod qf (h.disjoint k d))

end Pen
end OAI.NumberTheory.BSD.RADCOM
