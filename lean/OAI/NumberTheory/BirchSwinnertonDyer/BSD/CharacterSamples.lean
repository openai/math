module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Railing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Sum

/-!
Segre formula on split bundles by interpolation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

open Dia VRep

universe u v u' v'
variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]
variable {X Y Z : C ⥤ QP ℚ}


structure Leaf (X : C ⥤ QP ℚ) where
  bundle : VRep X
  rank : bundle.Rank 1

namespace Leaf

@[instance_reducible]
def pull (L : Leaf X) (u : Y ⟶ X) : Leaf Y :=
  ⟨_,L.rank.pull u⟩

@[instance_reducible]
def tensor (L K : Leaf X) : Leaf X :=
  ⟨_,L.rank.tensor K.rank⟩

abbrev c (L : Leaf X) := L.rank.c

theorem c_tensor (L K : Leaf X) (D : Dia C) :
    (L.tensor K).c D = L.c D + K.c D :=
  L.rank.c_tensor K.rank D

abbrev total {I : Type} [Finite I] (L : I → Leaf X) : VRep X :=
  sumBundle (fun i => (L i).bundle)

theorem total_rank {I : Type} [Fintype I] (L : I → Leaf X)
    {r} (h : Fintype.card I = r) : (total L).Rank r := by
  simpa [h] using sum_rank (fun i => (L i).bundle) (fun i => (L i).rank)

end Leaf

structure Grove (C : Type u) [Category.{v} C] (I : Type) where
  X : C ⥤ QP ℚ
  L : I → Leaf X

namespace Grove

variable {I : Type} (D : Dia C)

/-- Natural operators for I-indexed lines, required compatible with pullbacks. -/
def Ops (I : Type) : Subring (∀ a : Grove C I, M (D.map a.X) (D.map a.X)) where
  carrier := {f | ∀ (a b : Grove C I) (u : a.X ⟶ b.X)
    (_ : ∀ i, (a.L i).bundle ≅ (b.L i).bundle.pull u), (D.mStep u).Sync (f a) (f b)}

  zero_mem' _ _ _ _ := M.Moves.zero
  one_mem' _ _ _ _ := M.Moves.one _
  add_mem' p q a b u e := (p a b u e).add (q a b u e)
  mul_mem' p q a b u e := (p a b u e).mul (q a b u e)
  neg_mem' p a b u e := (p a b u e).neg

def read (a : Grove C I) : Ops D I →+* M (D.map a.X) (D.map a.X) :=
  (Pi.evalRingHom _ a).comp (Ops D I).subtype

def x (i : I) : Ops D I :=
  ⟨fun a => (a.L i).c D,fun a _ u e => (a.L i).rank.c_step _ u (e i) D⟩

theorem ext {f g : Ops D I} (h : ∀ a, read D a f = read D a g) : f = g :=
  Subtype.ext (funext h)

theorem x_commute (i j : I) : Commute (x D i) (x D j) :=
  ext D fun a => (a.L i).rank.c_commute D (a.L j).rank


variable (a : Grove C I) (F : VRep a.X)

private theorem back_leaf (L : Leaf a.X)
    (s : a.X ⟶ F.P) (b : s ≫ F.π = 𝟙 _) :
    Nonempty (L.bundle ≅ (L.bundle.pull F.π).pull s) :=
  ⟨(show L.bundle ≅ L.bundle.pull (s ≫ F.π) by rw [b]; exact .refl _) ≪≫
    (compPull _ _ _).symm⟩

private theorem back_twist (L : Leaf a.X)
    (s : a.X ⟶ F.P) (b : s ≫ F.π = 𝟙 _)
    (e : one _ ≅ F.hyper.pull s) :
    Nonempty (L.bundle ≅ ((L.bundle.pull F.π).tensor F.hyper).pull s) :=
  ⟨(rightUnit _).symm ≪≫ tensorIso (back_leaf a F L s b).some e ≪≫ tensorPull _ _ s⟩

open scoped Classical in
private def shift (i : I) (k : I) : Leaf F.P :=
  if k=i then ((a.L k).pull F.π).tensor ⟨F.hyper,F.hyper_rank⟩
  else (a.L k).pull F.π

private theorem back (i : I)
    (s : a.X ⟶ F.P) (b : s ≫ F.π = 𝟙 _) (e : one _ ≅ F.hyper.pull s)
    (f : Ops D I) :
    (D.mStep s).Sync (read D a f) (read D ⟨_,shift a F i⟩ f) := by
  apply f.property a ⟨_,shift a F i⟩
  intro k
  apply Nonempty.some
  change Nonempty (_ ≅ (shift _ _ _ _).bundle.pull _)
  rw [shift]; split
  · exact back_twist a F _ s b e
  · exact back_leaf a F _ s b


private theorem cancel {i j : I} (ne : i ≠ j) (f : Ops D I)
    (z : (x D i - x D j) * f = 0) :
    read D a f = 0 := by
  obtain ⟨n,hn⟩ := (((a.L j).rank.pure_c D).sub ((a.L i).rank.pure_c D)).nilpotent₂
  let F := free a.X (Fin (n+1))
  have g : F.Rank (n+1) := rank_freeFin _ _
  obtain ⟨s,d,⟨e⟩⟩ := F.classifies.section_exists (one_rank _)
    (pick_surj _ (0:Fin (n+1)))
  have seat := g.balcony_seat (one_rank _) s d e D
  rw [Rank.c_one] at seat
  have p := g.balcony_c (a.L j).rank D
  have q := g.balcony_c (a.L i).rank D
  let b := Grove.mk F.P (shift a F i)
  refine (g.balcony D).cancel (free_h ..) seat
    ⟨(p.base.flip.sub q.base.flip).flip,(p.twist.flip.sub q.twist.flip).flip⟩ hn (back D a F i s d e f) ?_
  have diff : read D b (x D i - x D j) =
      F.h D - (((a.L j).pull F.π).c D - ((a.L i).pull F.π).c D) := by
    change (shift a F i i).c D - (shift a F i j).c D = _
    rw [shift,shift,_root_.ite_eq_left rfl,_root_.ite_eq_right ne.symm,Leaf.c_tensor]
    exact show _ + F.h D - _ = _ by abel
  have k := congrArg (read D b) z
  rw [map_mul,diff,map_zero] at k
  exact k


theorem regular (i j : I) (ne : i ≠ j) : IsLeftRegular (x D i - x D j) := by
  intro f g e
  exact sub_eq_zero.mp (ext D fun a => cancel D a ne (f-g) (by rw [mul_sub]; exact sub_eq_zero.mpr e))

variable [Fintype I] {r : ℕ}

def coef (h : Fintype.card I = r) (j : Fin r) : Ops D I :=
  ⟨fun a => (Leaf.total_rank a.L h).coef D j,
    fun a b u e => (Leaf.total_rank a.L h).coef_step
      (Leaf.total_rank b.L h) u (sumIso e) D j⟩

theorem sample (h : Fintype.card I = r) (i : I) :
    (1-x D i) * Diff.val (coef D h) (x D i) = 1 := by
  apply ext D; intro a
  rw [map_mul,Diff.val,map_sum]
  simp_rw [map_mul,map_pow]
  change (1-(a.L i).c D) *
    Diff.val ((Leaf.total_rank a.L h).coef D) ((a.L i).rank.c D) = 1
  rw [(Leaf.total_rank a.L h).coef_val _ (surj_sumπ _ i)]
  exact M.mul_helix ((a.L i).rank.pure_c D).nilpotent₂


theorem leading {L : List I} (h : Fintype.card I = r+1)
    (l : L.length = r+1) (nd : L.Nodup) :
    ((L.map fun i => 1 - (a.L i).c D).reverse.prod) *
      (Leaf.total_rank a.L h).coef D (Fin.last r) = 1 := by
  have e := congrArg (read D a) (Diff.leading (x D) (x_commute D) (regular D)
    l nd (coef D h) (fun i _ => sample D h i))
  rw [map_mul,map_list_prod,List.map_reverse,List.map_map] at e
  exact e

end Grove

namespace Leaf

variable {I : Type} [Fintype I]
    (L : I → Leaf X) {r : ℕ} (h : Fintype.card I = r) (D : Dia C)

theorem total_segre {l : List I} (len : l.length = r) (nd : l.Nodup) :
    (total_rank L h).segre D = M.spindle (fun i => (L i).c D) l := by
  cases r with
  | zero =>
    rw [List.length_eq_zero_iff.mp len]
    simp [Rank.segre,Balcony.segre,M.spindle]
  | succ r =>
    let x : I → _ := fun i => (L i).c D
    have u := M.unwind (x:=x) (fun i => (L i).rank.pure_c D) l
    have v : ((l.map (fun i => 1 - x i)).reverse.prod) *
        (total_rank L h).segre D = 1 := by
      rw [Rank.segre,Balcony.segre_eq _ (Nat.succ_pos _)]
      exact Grove.leading D ⟨_,L⟩ h len nd
    exact left_inv_eq_right_inv u v |>.symm


abbrev exp (L : Leaf X) (D : Dia C) := IsNilpotent.exp (L.c D)

theorem total_chi : (total_rank L h).chi D = ∑ i, (L i).exp D := by
  let l := (Finset.univ (α:=I)).toList
  have len : l.length = r := by simpa [l] using h
  have nd : l.Nodup := Finset.nodup_toList _
  change ((total_rank L h).segre D).wake r = _
  rw [total_segre L h D len nd,← len]
  exact M.spindle_wake_full (fun i => (L i).rank.pure_c D)
    (fun i j => (L i).rank.c_commute D (L j).rank)
    _ nd (by simp [l])


theorem exp_tensor (L K : Leaf X) :
    (L.tensor K).exp D = L.exp D * K.exp D := by
  rw [exp,c_tensor]
  exact IsNilpotent.exp_add_of_commute (L.rank.c_commute D K.rank)
    (L.rank.pure_c D).nilpotent₂ (K.rank.pure_c D).nilpotent₂

end Leaf

structure Split (G : VRep X) (r : ℕ) where
  I : Type
  [fin : Fintype I]
  l : I → Leaf X
  len : Fintype.card I = r
  iso : G ≅ Leaf.total l

namespace Split

attribute [instance] fin

variable {G H : VRep X} {r s : ℕ}

def pull (p : Split G r) (u : Y ⟶ X) : Split (G.pull u) r :=
  ⟨p.I,fun i => (p.l i).pull u,p.len,pullIso p.iso u⟩

def ofIso (e : G ≅ H) (p : Split H r) : Split G r :=
  ⟨p.I,p.l,p.len,e ≪≫ p.iso⟩

def line (g : G.Rank 1) : Split G 1 :=
  ⟨Unit,fun _ => ⟨G,g⟩,by simp,sumUnique (fun _ : Unit => G)⟩

@[instance_reducible]
def prod (p : Split G r) (q : Split H s) : Split (G.prod H) (r+s) where
  I := p.I ⊕ q.I
  l := Sum.elim p.l q.l
  len := by simp [p.len,q.len]
  iso := prodIso p.iso q.iso ≪≫ prodSum _ _ ≪≫
    sumIso (fun | .inl _ => .refl _ | .inr _ => .refl _)


@[instance_reducible]
def tensor (p : Split G r) (q : Split H s) : Split (G.tensor H) (r*s) where
  I := p.I × q.I
  l i := (p.l i.1).tensor (q.l i.2)
  len := by simp [p.len,q.len]
  iso := tensorIso p.iso q.iso ≪≫ tensorSum _ _

variable (p : Split G r) (q : Split H s)
    (g : G.Rank r) (h : H.Rank s) (D : Dia C)
include p

theorem chi : g.chi D = ∑ i, (p.l i).exp D :=
  (g.chi_iso (Leaf.total_rank p.l p.len) p.iso D).trans (Leaf.total_chi _ p.len D)

theorem segre {w : List p.I} (hw : w.length = r) (nd : w.Nodup) :
    g.segre D = M.spindle (fun i => (p.l i).c D) w :=
  (g.segre_iso (Leaf.total_rank p.l p.len) p.iso D).trans
    (Leaf.total_segre _ p.len D hw nd)

include q

theorem chi_prod :
    (g.prod h).chi D = g.chi D + h.chi D := by
  rw [(p.prod q).chi,p.chi,q.chi]
  exact Fintype.sum_sum_type _

theorem chi_tensor :
    (g.tensor h).chi D = g.chi D * h.chi D := by
  rw [(p.tensor q).chi,p.chi,q.chi,Finset.sum_mul_sum]
  erw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Leaf.exp_tensor D (p.l i) (q.l j)


theorem segre_prod :
    (g.prod h).segre D = g.segre D * h.segre D := by
  let u := (Finset.univ (α:=p.I)).toList
  let v := (Finset.univ (α:=q.I)).toList
  let w := u.map Sum.inl ++ v.map Sum.inr
  have hu : u.length = r := by simp [u,p.len]
  have hv : v.length = s := by simp [v,q.len]
  have hw : w.length = r+s := by simp [w,hu,hv]
  have nu : u.Nodup := Finset.nodup_toList _
  have nv : v.Nodup := Finset.nodup_toList _
  have nw : w.Nodup :=
    (nu.map Sum.inl_injective).append (nv.map Sum.inr_injective) (by
      intro i h k; cases i <;> simp at h k)
  rw [(p.prod q).segre _ _ hw nw,p.segre _ _ hu nu,q.segre _ _ hv nv]
  unfold M.spindle
  rw [show w=u.map Sum.inl ++ v.map Sum.inr from rfl,
    List.map_append,List.prod_append,List.map_map,List.map_map]
  rfl


end Split
end BSD.P6.PathMark.Character

namespace BSD.Plate.Dia.Land.OverM

variable {A : M.Obj} {S : QP ℚ} {a : A.Land S}

theorem sum {I : Type*} {s : Finset I} {x : I → M A A} (h : ∀ i ∈ s, a.OverM a (x i)) :
    a.OverM a (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s ne ih =>
      rw [Finset.sum_insert ne]
      exact (h i (by simp)).add (ih (fun j js => h j (by simp [js])))

theorem exp {x : M A A} (h : a.OverM a x) (nx : IsNilpotent x) :
    a.OverM a (IsNilpotent.exp x) := by
  rw [IsNilpotent.exp_eq_sum nx.choose_spec]
  exact sum fun i _ => (h.pow i).smul _

end BSD.Plate.Dia.Land.OverM

namespace BSD.P6.PathMark.Character.Split

universe u v
variable {C : Type u} [Category.{v} C] {X : C ⥤ QP ℚ} {G : VRep X}

theorem chi_over {r} (p : Split G r) (g : G.Rank r) (D : Dia C)
    {S : QP ℚ} (t : X ⟶ (Functor.const C).obj S) :
    (D.land t).OverM (D.land t) (g.chi D) := by
  rw [p.chi]
  exact .sum fun i _ => ((p.l i).rank.c_over D t).exp ((p.l i).rank.pure_c D).nilpotent₂


theorem chi_line (g : G.Rank 1) (D : Dia C) :
    g.chi D = IsNilpotent.exp (g.c D) := by
  rw [(line g).chi]
  change (∑ _ : Unit, IsNilpotent.exp (g.c D)) = _
  simp

theorem chi_unit (X : C ⥤ QP ℚ) (D : Dia C) :
    (VRep.one_rank X).chi D = 1 := by
  rw [chi_line,VRep.Rank.c_one,IsNilpotent.exp_zero]

theorem chi_wt_one (g : G.Rank 1) (D : Dia C) :
    (g.chi D).wt 1 = g.c D := by
  rw [chi_line,← (g.pure_c D).helix_fact,M.wt_scaleW,(g.pure_c D).wt_helix]
  simp [M.fact]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Split
