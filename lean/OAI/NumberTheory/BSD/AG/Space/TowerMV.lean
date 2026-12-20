module
public import OAI.NumberTheory.BSD.AG.Space.TowerDiagram
public import OAI.NumberTheory.BSD.AG.Coh.Basic
public import OAI.NumberTheory.BSD.AG.QC.Free
import OAI.NumberTheory.BSD.AG.Space.Induction

/-!
# Continuity of cohomology

Cohomology of a vector bundle commutes with the tower limit. We induct
on opens of the base, relying on Mayer–Vietoris, and on the affine
case (via local frames in degree zero; vanishing in higher degrees is
a hypothesis of the lemma here).

We do this independently of the encoding of the vector bundle: it
suffices to select a locally free sheaf and a pull at each test space
over the base.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.Tower

structure Coeff (B : Space) where
  M : Sh B
  get {X : Space} (b : Hom X B) : Sh X
  ι {X : Space} (b : Hom X B) : Sh.Map b M (get b)
  isPull {X : Space} (b : Hom X B) : (ι b).IsPull

namespace Coeff
variable {B X Y Z W : Space}
variable (C : Coeff B)

section
variable {x : Hom X B} {y : Hom Y B} {z : Hom Z B} {w : Hom W B}

def map (f : Hom Y X) (h : x.comp f = y) : Sh.Map f (C.get x) (C.get y) :=
  (C.isPull x).desc f ((C.ι y).cast h.symm)

theorem map_act (f : Hom Y X) (h : x.comp f = y) (s) :
    (C.map f h).act ((C.ι x).act s) = (C.ι y).act s := by
  change ((C.map f h).comp (C.ι x)).act s = _
  rw [map,Sh.Map.IsPull.desc_comp,Sh.Map.cast_act]

theorem isPull_map (f : Hom Y X) (h : x.comp f = y) :
    (C.map f h).IsPull :=
  ((C.isPull x).comp_iff _).mp ((C.isPull y).congr h.symm (fun t => (C.map_act _ _ t).symm))

theorem bijective_map (f : Hom Y X) (h : x.comp f = y) (hf : f.IsOpenImmersion) :
    (C.map f h).Bijective :=
  (Sh.Map.isPull_iff_bijective hf.bijective_germ).mp (C.isPull_map _ _)

theorem map_square {f : Hom Y X} {g : Hom Z X} {p : Hom W Y} {q : Hom W Z}
    (e : f.comp p = g.comp q)
    {a : x.comp f = y} {b : x.comp g = z} {c : y.comp p = w} {d : z.comp q = w} :
    Sh.Square (C.map f a) (C.map g b) (C.map p c) (C.map q d) := by
  refine ⟨e,(C.isPull x).cancel_act
    (u := (C.map p c).comp (C.map f a)) (v := (C.map q d).comp (C.map g b)) e ?_⟩
  intro t
  simp only [Sh.Map.comp_act,map_act]

end

variable (s : Scene B)

abbrev sh (i : IndexPlus) := C.get (s.b i)

def link (i k) (h : Leads i k) :
    Sh.Map (s.link i k h) (C.sh s (some i)) (C.sh s k) :=
  C.map _ (s.comm i k h)

theorem isPull_link (i k h) : (C.link s i k h).IsPull :=
  C.isPull_map _ _

@[implicit_reducible] def groups (n : ℕ) : Groups where
  M i := (C.sh s i).H n
  map i k h := ((C.link s i k h).H n).toAddMonoidHom
  comp i j k h h' x := by
    let a := C.link s i (some j) h
    let b := C.link s j k h'
    let c := C.link s i k (leads_trans h h')
    change b.H n (a.H n x) = c.H n x
    rw [← Sh.Map.comp_H]
    refine Sh.Map.H_congr _ _ (s.link_comp ..)
      ((C.isPull (s.b (some i))).cancel_act (s.link_comp ..) ?_) x
    intro t
    simp only [Sh.Map.comp_act,a,b,c,link,map_act]

def Continues := ∀ n, (C.groups s n).Colim

section Cover
variable (U V : Open B)

def res (i) :
    Sh.Map (s.op U i).incl (C.sh s i) (C.sh (s.restrict U) i) :=
  C.map _ rfl

def further {U V : Open B} (e : U ≤ V) (i) :
    Sh.Map (s.widen e i) (C.sh (s.restrict V) i) (C.sh (s.restrict U) i) :=
  C.map _ rfl

theorem sq_res (i k h) :
    Sh.Square (C.res s U (some i)) (C.link s i k h)
      (C.link (s.restrict U) i k h) (C.res s U k) :=
  C.map_square (s.incl_link U i k h)

theorem sq_further {U V : Open B} (e : U ≤ V) (i k h) :
    Sh.Square (C.further s e (some i)) (C.link (s.restrict V) i k h)
      (C.link (s.restrict U) i k h) (C.further s e k) :=
  C.map_square (s.widen_link e i k h)

@[implicit_reducible] def side (n : ℕ) : Groups :=
  (C.groups (s.restrict U) n).prod (C.groups (s.restrict V) n)

def pair (n : ℕ) : Groups.Arrow (C.groups s n) (C.side s U V n) where
  f i := ((C.res s U i).H n).toAddMonoidHom.prod ((C.res s V i).H n).toAddMonoidHom
  comm i k h x := Prod.ext ((C.sq_res s U i k h).H x).symm ((C.sq_res s V i k h).H x).symm

def diff (n : ℕ) : Groups.Arrow (C.side s U V n)
    (C.groups (s.restrict (U ⊓ V)) n) where
  f i :=
    ((C.further s (inf_le_left (a:=U) (b:=V)) i).H n).toAddMonoidHom.comp
        (AddMonoidHom.fst ..) -
      ((C.further s (inf_le_right (a:=U) (b:=V)) i).H n).toAddMonoidHom.comp
        (AddMonoidHom.snd ..)
  comm i k h x :=
    (congrArg₂ (· - ·)
      ((C.sq_further s (inf_le_left (a:=U) (b:=V)) i k h).H x.1).symm
      ((C.sq_further s (inf_le_right (a:=U) (b:=V)) i k h).H x.2).symm).trans
      (map_sub _ _ _).symm

variable {s U V}

theorem mv (hs : s.On (U ⊔ V)) (i) :
    Sh.MV (C.res s U i) (C.res s V i)
      (C.further s (inf_le_left (a:=U) (b:=V)) i)
      (C.further s inf_le_right i) where
  toSquare := by apply C.map_square; rfl
  op_f := (Open.isOpenImmersion_incl _).isOpenEmbedding
  op_h := (Open.isOpenImmersion_incl _).isOpenEmbedding
  op_i := (Open.isOpenImmersion_map _).isOpenEmbedding
  op_j := (Open.isOpenImmersion_map _).isOpenEmbedding
  bij_a := C.bijective_map _ _ (Open.isOpenImmersion_incl _)
  bij_b := C.bijective_map _ _ (Open.isOpenImmersion_incl _)
  bij_c := C.bijective_map _ _ (Open.isOpenImmersion_map _)
  bij_d := C.bijective_map _ _ (Open.isOpenImmersion_map _)
  cover x := by
    rcases hs.mem i x with h|h
    · exact .inl ⟨⟨x.R,x.x,h⟩,rfl⟩
    · exact .inr ⟨⟨x.R,x.x,h⟩,rfl⟩
  inter := by
    rintro ⟨R,x,hx⟩ ⟨S,y,hy⟩ e
    change (⟨R,x⟩ : Point (s.X i)) = ⟨S,y⟩ at e
    cases e
    exact ⟨⟨R,x,hx,hy⟩,rfl,rfl⟩

def connect (hs : s.On (U ⊔ V)) (n : ℕ) :
    Groups.Arrow (C.groups (s.restrict (U ⊓ V)) n) (C.groups s (n+1)) where
  f i := (C.mv hs i).δ n
  comm i k h x :=
    ((C.mv hs (some i)).natural (C.mv hs k)
      (C.sq_res s U i k h)
      (C.sq_res s V i k h)
      (C.sq_further s inf_le_left i k h)
      (C.sq_further s inf_le_right i k h) x).symm

def Good (U : Open B) : Prop := ∀ s : Scene B, s.On U → C.Continues s

theorem good_sup (a : C.Good U) (b : C.Good V) (c : C.Good (U ⊓ V)) :
    C.Good (U ⊔ V) := by
  intro s hs
  have side (n) : (C.side s U V n).Colim :=
    (a _ (hs.restrict le_sup_left) n).prod (b _ (hs.restrict le_sup_right) n)
  have mid := c _ (hs.restrict (le_trans inf_le_left le_sup_left))
  rintro (_|n)
  · exact Groups.colim_kernel (C.pair s U V 0) (C.diff s U V 0)
      (fun i => (C.mv hs i).injective)
      (fun i => (C.mv hs i).exact₂ 0)
      (side _) (mid _)
  · exact Groups.colim_five (C.diff s U V n) (C.connect hs n)
      (C.pair s U V (n+1)) (C.diff s U V (n+1))
      (fun i => (C.mv hs i).exact₃ n)
      (fun i => (C.mv hs i).exact₁ n)
      (fun i => (C.mv hs i).exact₂ (n+1))
      (side _) (mid _) (side _) (mid _)

end Cover

section Frame
variable {I : Type} [Fintype I] [∀ i, Affine (s.X i)]

theorem zero_colim
    (fr : ∀ i : ℕ+, ∃ e : I → (C.sh s (some i)).Γ, Sh.Frame e) :
    (C.groups s 0).Colim where
  repr x := by
    change (C.sh s none).Γ at x
    obtain ⟨e,h⟩ := fr 1
    obtain ⟨b,hb⟩ :=
      ((h.isPull_iff _).mp (C.isPull_link s 1 none trivial)).isFrame
    choose j r hr using fun k => s.tower.reg_descend_affine (b.repr x k)
    let n := ∏ k, j k
    let t (k) : O (s.X (some n)) :=
      (s.tower.lower (j k) n (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))).reg (r k)
    have ht (k) : (s.link n none trivial).reg (t k) = b.repr x k :=
      (congrArg (fun g => g.reg (r k)) (s.tower.lower_comp_proj _)).trans (hr k)
    let y := fun k => (C.link s 1 (some n) (one_dvd n)).Γ (e k)
    let f := (C.link s n none trivial).Γ
    have hy (k) : f (y k) = b k :=
      ((C.groups s 0).tot_push (one_dvd n) (e k)).trans (hb k).symm
    let z : (C.sh s (some n)).Γ := ∑ k, t k • y k
    refine ⟨n,z,?_⟩
    change f (∑ k, t k • y k) = x
    simp_rw [map_sum, f.map_smulₛₗ, ht, hy]
    exact b.sum_repr x
  kill {i} x hx := by
    change (C.sh s (some i)).Γ at x
    let f := (C.link s i none trivial).Γ
    obtain ⟨e,h⟩ := fr i
    obtain ⟨b,hb⟩ := h.isFrame
    obtain ⟨c,hc⟩ :=
      ((h.isPull_iff _).mp (C.isPull_link s i none trivial)).isFrame
    have hh (k) : f (b k) = c k := (congrArg f (hb k)).trans (hc k).symm
    have hzero : f (∑ k, b.repr x k • b k) = 0 := by
      rw [b.sum_repr]
      exact hx
    simp_rw [map_sum,f.map_smulₛₗ,hh] at hzero
    have z := Fintype.linearIndependent_iff.mp c.linearIndependent _ hzero
    choose j d zj using fun k =>
      s.tower.reg_eq_affine (i := i) (s := b.repr x k) (t := 0) (by rw [map_zero]; exact z k)
    let n := (∏ k, j k) * i
    have di : i ∣ n := dvd_mul_left _ _
    have zk (k) : (s.link i (some n) di).reg (b.repr x k) = 0 := by
      have dj : j k ∣ n :=
        dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)) (dvd_mul_right _ _)
      change (s.tower.lower i n di).reg _ = _
      rw [← s.tower.lower_comp_lower (d k) dj,Hom.reg_comp,RingHom.comp_apply,zj,
        map_zero,map_zero]
    refine ⟨n,di,?_⟩
    let g := (C.link s i (some n) di).Γ
    change g x = 0
    rw [← b.sum_repr x]
    simp_rw [map_sum,g.map_smulₛₗ,zk,zero_smul,Finset.sum_const_zero]

end Frame

def AffineVanishing : Prop :=
  ∀ {X : Space} [Affine X] (b : Hom X B), (C.get b).Acyclic

section

variable {I : Type} [Finite I]

theorem good_affine (acy : C.AffineVanishing) {U : Open B}
    [Affine U.space]
    (fr : ∀ {X : Space} (b : Hom X B), (∀ p, b.point p ∈ U) →
      ∃ e : I → (C.get b).Γ, Sh.Frame e) :
    C.Good U := by
  intro t ht
  have _ := ht.affine
  rintro (_|n)
  · let := Fintype.ofFinite I
    exact C.zero_colim t (fun i => fr (t.b _) (ht.mem _))
  · have : ∀ i, Subsingleton ((C.groups t (n+1)).M i) :=
      fun i => acy (t.b i) n
    exact (C.groups t _).colim_of_zero

theorem good_top [QCS B] (acy : C.AffineVanishing) (lf : C.M.LocallyFree I) :
    C.Good ⊤ := by
  refine QCS.induction_around C.Good ?_ ?_ (fun _ _ _ => C.good_sup)
  · have := Open.affine_bot B
    exact C.good_affine (I := Unit) acy
      (fun _ h => ⟨fun _ => 0,fun x => False.elim (h x)⟩)
  · intro p
    obtain ⟨U,hp,fr⟩ := lf.locally_frame p
    exact ⟨U,hp,fun _ le _ =>
      C.good_affine acy (fun b h => fr b (fun q => le (h q)) _ (C.isPull b))⟩

variable {X' : ℕ+ → Space} {T : Tower X' Y} [QCS B]

theorem continues (acy : C.AffineVanishing) (lf : C.M.LocallyFree I)
    (b : T.Base B) (aff : ∀ i, (b.atLevel i).IsAff) :
    C.Continues b.scene :=
  C.good_top acy lf b.scene (b.scene.on_top aff)

theorem desc (acy : C.AffineVanishing) (lf : C.M.LocallyFree I)
    (b : T.Base B) (aff : ∀ i, (b.atLevel i).IsAff) (n : ℕ)
    (x : (C.get b.atTop).H n) :
    ∃ i y, (C.map (T.proj i) (b.proj i)).H n y = x :=
  (C.continues acy lf b aff n).repr x

theorem acyclic (acy : C.AffineVanishing) (lf : C.M.LocallyFree I)
    (b : T.Base B) (aff : ∀ i, (b.atLevel i).IsAff)
    (h : ∀ i, (C.get (b.atLevel i)).Acyclic) :
    (C.get b.atTop).Acyclic := by
  intro n
  have z (x) : x = (0 : (C.get b.atTop).H (n+1)) := by
    obtain ⟨i,y,rfl⟩ := C.desc acy lf b aff _ x
    rw [(h i n).elim y 0,map_zero]
  exact ⟨fun x y => (z x).trans (z y).symm⟩

end
end Coeff
end OAI.NumberTheory.BSD.AG.Tower
