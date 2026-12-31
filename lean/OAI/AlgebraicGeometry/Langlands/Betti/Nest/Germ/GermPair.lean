module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Germ.GermLocal
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AW

/-! # Pairings -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest.Germ

open EtaleTheory Filter Topology Function

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}

structure Pair (G H K : Germ X) where
  mul : G.A →+ H.A →+ K.A
  left (x a b) : a ∈ G.ker x → mul a b ∈ K.ker x
  right (x a b) : b ∈ H.ker x → mul a b ∈ K.ker x

namespace Pair

variable {G H K : Germ X} (p : G.Pair H K) (s : Set X)

def raw (n) : G.Func n →+ H.Func n →+ K.row s n :=
  bi (fun u v => K.π _ _ (fun t => p.mul (u t) (v t)))
    (by intros; rw [← map_add]; congr 1; funext; simp)
    (by intros; rw [← map_add]; congr 1; funext; simp)

def half (n) : G.row s n →+ H.Func n →+ K.row s n :=
  G.lift s (p.raw s n) (by
    intro u h
    ext v
    exact (K.zero s (fun t => p.mul (u t) (v t))).mpr fun _ hx =>
      (h _ hx).mono fun _ _ => p.left _ _ _)

def prod (n) : G.row s n →+ H.row s n →+ K.row s n :=
  AddMonoidHom.mk' (fun u => H.lift s (p.half s n u) (by
    obtain ⟨u,rfl⟩ := G.surj s u
    exact fun v h => (K.zero s (fun t => p.mul (u t) (v t))).mpr fun _ hx =>
      (h _ hx).mono fun _ _ => p.right _ _ _)) (by
    intro u u'
    ext v
    obtain ⟨v,rfl⟩ := H.surj s v
    simp only [AddMonoidHom.add_apply,lift_π,map_add])

lemma prod_π (u v) :
    p.prod s n (G.π _ _ u) (H.π _ _ v) = K.π _ _ (fun t => p.mul (u t) (v t)) := rfl

@[instance_reducible]
def co : CoAb.Pair (G.co s) (H.co s) (K.co s) where
  mul := p.prod s
  natural _ u v := by
    obtain ⟨_,rfl⟩ := G.surj s u
    obtain ⟨_,rfl⟩ := H.surj s v
    rfl

@[instance_reducible]
def cx : Cx.Pair (G.cx s) (H.cx s) (K.cx s) :=
  (p.co s).cx

lemma cup_π {k} (e : m+n=k) (u v) :
    (p.cx s).cup e (G.π s (m+1) u) (H.π s (n+1) v) =
    K.π s (k+1) (fun t => p.mul (u (t ∘ Δ.front (by omega))) (v (t ∘ Δ.back (by omega)))) := rfl

lemma comm {G' H' K' : Germ Y} (q : G'.Pair H' K') {t : Set Y}
    {f : Y → X} (h : Set.MapsTo f t s)
    (g : G.Arrow G' f) (i : H.Arrow H' f) (j : K.Arrow K' f)
    (c : ∀ a b, j.a (p.mul a b) = q.mul (g.a a) (i.a b)) :
    (p.cx s).Comm (q.cx t) (g.chain h) (i.chain h) (j.chain h) := by
  intro _ _ _ e u v
  obtain ⟨_,rfl⟩ := G.surj s u
  obtain ⟨_,rfl⟩ := H.surj s v
  simp only [Arrow.chain,cup_π]
  rw [Arrow.map_π,Arrow.map_π,Arrow.map_π,cup_π]
  simp only [c]
  rfl

end Pair

variable (G : Germ X) (s : Set X)

lemma alt_cst (a) :
    (G.co s).alt 0 (G.cst s 0 a) = G.cst s 1 a := by rw [CoAb.alt_zero,face_cst]

lemma d_cst (a) : (G.cx s).d 0 (G.cst s 1 a) = 0 := by
  rw [← alt_cst]; exact (G.co s).alt_alt 0 _

def unit : G.A →+ (G.cx s).H 0 :=
  AddMonoidHom.mk' (fun a => (G.cx s).cls (G.cst s 1 a) (G.d_cst ..)) (by
    intro _ _
    rw [← Cx.cls_add]
    exact (G.cx s).cls_congr (map_add ..))

lemma unit_apply (a) : G.unit s a = (G.cx s).cls (G.cst s 1 a) (G.d_cst ..) := rfl

lemma unit_zero (a) : G.unit s a = 0 ↔ ∀ x ∈ s, a ∈ G.ker x := by
  rw [unit_apply, ← cst_nil_zero]
  constructor
  · intro h
    have z := (G.cx s).eq_zero_of_cls h
    rw [cst_nil_zero]
    intro x hx
    rw [← show G.cst {x} 0 a = 0 ↔ a ∈ G.ker x by simp [cst_nil_zero]]
    rw [← peek_cst G hx,z,map_zero]
  · intro h
    rw [← (G.cx s).cls_zero]
    exact (G.cx s).cls_congr (by rw [← alt_cst,h,map_zero])

lemma Arrow.chain_unit {G : Germ X} {s} {H : Germ Y} {t} {f : Y → X}
    (g : G.Arrow H f) (h : Set.MapsTo f t s) (a) :
    (g.chain h).H 0 (G.unit s a) = H.unit t (g.a a) := rfl

lemma local_zero {x} (hx : s ∈ 𝓝 x) (u : (G.cx s).H 0) :
    ∃ a, ∃ t, IsOpen t ∧ x ∈ t ∧ ∃ h : t ⊆ s, (G.res h).H 0 u = G.unit t a := by
  induction u using Cx.induction with
  | cls u hu =>
    obtain ⟨v,t,o,xt,h,e⟩ := G.shrink_exact (n := 0) hx u hu
    obtain ⟨a,rfl⟩ := G.cst_nil s v
    rw [alt_cst] at e
    refine ⟨a,t,o,xt,h,?_⟩
    rw [Cx.Hom.H_cls,unit_apply]
    exact (G.cx t).cls_congr e.symm

lemma local_pos {x} (hx : s ∈ 𝓝 x) (u : (G.cx s).H (n+1)) :
    ∃ t, IsOpen t ∧ x ∈ t ∧ ∃ h : t ⊆ s, (G.res h).H (n+1) u = 0 := by
  induction u using Cx.induction with
  | cls u hu =>
    obtain ⟨v,t,o,xt,h,e⟩ := G.shrink_exact (n := n+1) hx u hu
    rw [restr_alt] at e
    refine ⟨t,o,xt,h,?_⟩
    rw [Cx.Hom.H_cls,← (G.cx t).cls_d (G.restr h _ v)]
    exact (G.cx t).cls_congr e.symm

end OAI.AlgebraicGeometry.Langlands.Betti.Nest.Germ
