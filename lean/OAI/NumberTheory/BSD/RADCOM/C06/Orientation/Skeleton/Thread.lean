module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Skeleton
import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Subst
import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Bracket
import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic

/-! Cyclic bracket operators. Well-definedness of skeleton trace. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Ori
open Eul Loop Moves Shapes

variable {κ : Type*} [Deck κ] {s : Finset ℕ}

namespace Pick

lemma cols (p : Pick) (e : Face) : (p.row e).Cols e.supp := by
  unfold row
  have hu := QMat.cols_unitRow (p.axis_mem e)
  split
  · exact hu.mul _
  · exact hu

lemma ray (p : Pick) (e : Face) : (p.row e).Ray (p.col e.shape) := by
  have hu : (QMat.unitRow (p.axis e)).Ray (p.col e.shape) := by
    rw [← p.axis_color]; exact .unitRow _
  unfold row
  split
  next h =>
    apply QMat.Graded.mul _ hu
    apply QMat.Graded.scalar
    rw [← p.axis_color,h.2]
    exact qi_mem_qRatI
  next => exact hu

lemma axis_map {e f : Face} {σ} (h : e.Maps f σ) (p : Pick) :
    σ (p.axis e) = p.axis f := by
  cases p <;> first | exact h.a | exact h.b

lemma row_map {e f : Face} {σ} (h : e.Maps f σ) (hs : e.shape = f.shape) (p : Pick) :
    (p.row e).renR σ = p.row f := by
  simp only [row, axis_color, hs, turn]
  split <;> simp only [QMat.renR_mul,QMat.renR_unitRow,p.axis_map h]

end Pick

variable {l m : List (Mark κ)}

@[simp] lemma rev_ne_nil : rev l ≠ [] ↔ l ≠ [] := by simp [rev]

@[simp] lemma tiles_cons (x : Mark κ) (l) : tiles (x::l) = x.edge :: tiles l := rfl

@[simp] lemma tiles_append (l m : List (Mark κ)) : tiles (l ++ m) = tiles l ++ tiles m :=
  List.map_append

@[simp] lemma tiles_rev (l : List (Mark κ)) : tiles (rev l) = (tiles l).reverse := by
  simp [tiles, rev, Function.comp_def]

@[simp] lemma blue_cons (x : Mark κ) (l) : blue (x::l) = x.blue :: blue l := rfl

@[simp] lemma blue_append (l m : List (Mark κ)) : blue (l ++ m) = blue l ++ blue m :=
  List.map_append

@[simp] lemma blue_rev (l : List (Mark κ)) : blue (rev l) = rev (blue l) := by
  simp [blue, rev, Function.comp_def, ← List.map_reverse]

lemma walk_blue {a b} : Walk b (blue l) a ↔ Walk b l a := by
  induction l generalizing b with
  | nil => rfl
  | cons _ _ ih => rw [blue_cons,walk_cons,walk_cons,Move.tgt_blue,Move.src_blue,ih]

@[simp] lemma upper_rev (l : List (Mark κ)) : upper (rev l) = lower l := rfl
@[simp] lemma lower_rev (l : List (Mark κ)) : lower (rev l) = upper l := by rw [lower,rev_rev]

lemma upper_append (h : l ≠ []) : upper (l ++ m) = upper l := by
  cases l
  · exact (h rfl).elim
  · rfl

lemma lower_append (h : m ≠ []) : lower (l ++ m) = lower m := by
  rw [lower, rev_append, upper_append (rev_ne_nil.mpr h)]
  rfl

lemma upper_ray {a b} (h : Walk b l a) : (upper l).TintRay b := by
  cases l with
  | nil => exact QMat.Graded.zero
  | cons x _ =>
    rw [(walk_cons.mp h).1]
    have t := (x.pout.ray x.edge.face).tint
    rw [x.edge.shape_face] at t
    exact t

lemma lower_ray {a b} (h : Walk b l a) : (lower l).TintRay a :=
  upper_ray h.rev

lemma upper_cols (l : List (Mark κ)) : (upper l).Cols (foot (tiles l)) := by
  cases l with
  | nil => exact QMat.cols_zero _
  | cons x _ =>
    rw [tiles_cons,foot_cons]
    exact (x.pout.cols x.edge.face).mono Finset.subset_union_left

lemma lower_cols (l : List (Mark κ)) : (lower l).Cols (foot (tiles l)) := by
  have t := upper_cols (rev l)
  rw [tiles_rev, foot_perm (List.reverse_perm _)] at t
  exact t

lemma thread_on (l : List (Mark κ)) : (thread l).On (foot (tiles l)) := by
  induction l with
  | nil => exact .one
  | cons x l ih =>
    rw [thread,tiles_cons,foot_cons]
    split
    · exact .one
    · exact .mul
        (bra_on ((x.pin.cols _).mono Finset.subset_union_left)
          ((upper_cols _).mono Finset.subset_union_right))
        (ih.mono Finset.subset_union_right)

lemma necklace_on (l : List (Mark κ)) : (necklace l).On (foot (tiles l)) :=
  .mul (bra_on (lower_cols _) (upper_cols _)) (thread_on _)

lemma thread_cons (x) (h : l ≠ []) : thread (x::l) = bra x.inRow (upper l) * thread l := by
  simp [thread,h]

lemma thread_append (h : l ≠ []) (g : m ≠ []) :
    thread (l ++ m) = bra (lower l) (upper m) * (thread l * thread m) := by
  induction l with
  | nil => exact (h rfl).elim
  | cons x l ih =>
    have ne : l ++ m ≠ [] := by simp [g]
    rw [List.cons_append,thread_cons x ne]
    by_cases t : l = []
    · subst l
      change _ = _ * (1 * _)
      rw [one_mul]
      rfl
    · have low : lower (x::l) = lower l := lower_append (l:=[x]) t
      rw [low, ih t, thread_cons x t, upper_append t]
      ac_rfl

lemma thread_rev (l : List (Mark κ)) : thread (rev l) = thread l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : l = []
    · subst l; rfl
    rw [rev_cons,thread_append (rev_ne_nil.mpr h) (by simp), thread_cons _ h,
      lower_rev, ih, bra_comm]
    change _ * (_ * 1) = _
    rw [mul_one]
    rfl

lemma necklace_append (h : l ≠ []) (g : m ≠ []) :
    necklace (l ++ m) = (bra (lower m) (upper l) * bra (lower l) (upper m)) *
      (thread l * thread m) := by
  rw [necklace, thread_append h g, upper_append h, lower_append g, ← mul_assoc]

lemma necklace_cyc (l m : List (Mark κ)) :
    necklace (l ++ m) = necklace (m ++ l) := by
  by_cases h : l = []
  · simp [h]
  by_cases g : m = []
  · simp [g]
  rw [necklace_append h g, necklace_append g h]
  ac_rfl

lemma necklace_rev (l : List (Mark κ)) : necklace (rev l) = necklace l := by
  rw [necklace, necklace, thread_rev, upper_rev, lower_rev, bra_comm]

lemma readout_eq (P : Page κ) (h : l ≠ []) :
    readout P l = -((necklace l • P (tiles l)) 0) := by simp [readout,h]

variable {P : Page κ}

lemma Skeleton.read_cyc (h : Skeleton P) (q : Pattern (tiles (l ++ m))) :
    readout P (l ++ m) = readout P (m ++ l) := by
  rw [readout,readout,necklace_cyc,
    h.perm q ((List.perm_append_comm ..).map _)]
  simp [and_comm]

lemma Skeleton.read_rev (h : Skeleton P) (q : Pattern (tiles l)) :
    readout P (rev l) = readout P l := by
  rw [readout, readout, necklace_rev, tiles_rev, ← h.perm q (List.reverse_perm _).symm]
  simp [rev]

/-! ### Renaming -/

open Equiv (Perm)

variable {κ' : Type*} [Deck κ'] {σ : Perm ℕ}

/-- Row compatibility for two marked steps. -/
def Move.Maps (σ : Perm ℕ) (x : Mark κ) (x' : Mark κ') : Prop :=
  x.inRow.renR σ = x'.inRow ∧ x.outRow.renR σ = x'.outRow

lemma Move.Maps.of_face {x : Tile κ} {x' : Tile κ'}
    (hm : x.face.Maps x'.face σ) (hs : shape x.kind = shape x'.kind) (i o) :
    Maps σ (mk x i o) (mk x' i o) := by
  have he := x.shape_face.trans (hs.trans x'.shape_face.symm)
  exact ⟨i.row_map hm he, o.row_map hm he⟩

lemma Move.Maps.self {x : Mark κ} (hm : x.edge.face.Maps x.edge.face σ) :
    Maps σ x x :=
  of_face hm rfl x.pin x.pout

private noncomputable def cl (σ : Perm ℕ) : HMat ℕ →L[ℝ] HMat ℕ :=
  (HMat.renEquiv σ).toLinearIsometry.toContinuousLinearMap

private lemma push_ux (σ : Perm ℕ) (x : QRow ℕ) :
    DiffOp.push (cl σ) (ux x) = ux (x.renR σ) := by
  rw [ux, ux, DiffOp.push_d, QMat.sq_renR]
  rfl

private lemma push_bra (σ : Perm ℕ) (x y : QRow ℕ) :
    DiffOp.push (cl σ) (bra x y) = bra (x.renR σ) (y.renR σ) := by
  rw [bra, bra, map_sub, map_sub, push_ux, push_ux, push_ux, QMat.renR_sub]

variable {l' : List (Mark κ')}

private lemma rename_parts (h : List.Forall₂ (Move.Maps σ) l l') :
    (upper l).renR σ = upper l' ∧ (lower l).renR σ = lower l' ∧
      DiffOp.push (cl σ) (thread l) = thread l' := by
  induction h with
  | nil => simp [thread, lower, upper]
  | @cons x y l l' hxy hp ih =>
    refine ⟨hxy.2, ?_⟩
    by_cases n : l = []
    · subst l; cases hp; exact ⟨hxy.1,map_one _⟩
    have n' : l' ≠ [] := by rintro rfl; cases hp; exact n rfl
    have low : lower (x::l) = lower l := lower_append (l:=[x]) n
    have low' : lower (y::l') = lower l' := lower_append (l:=[y]) n'
    rw [low, low',thread_cons _ n, thread_cons _ n', map_mul, push_bra,
      hxy.1, ih.1, ih.2.2]
    exact ⟨ih.2.1,rfl⟩

lemma rename_read {P' : Page κ'}
    (h : List.Forall₂ (Move.Maps σ) l l')
    (hp : ∀ W, P' (tiles l') (W.ren σ) = P (tiles l) W) :
    readout P' l' = readout P l := by
  by_cases n : l = []
  · subst l; cases h; rfl
  have n' : l' ≠ [] := by rintro rfl; cases h; exact n rfl
  rw [readout_eq _ n, readout_eq _ n']
  obtain ⟨a,b,c⟩ := rename_parts h
  have e : DiffOp.push (cl σ) (necklace l) = necklace l' := by
    rw [necklace, necklace,map_mul, push_bra,a,b,c]
  have pc : ∀ W, P' (tiles l') (0 + cl σ W) = P (tiles l) W := by
    intro W; rw [zero_add]; exact hp _
  have z := Poly.push_smul_eval (cl σ) 0 pc (necklace l) 0
  rw [map_zero, zero_add,e] at z
  rw [z]

/-! ### Independence of marking -/

private lemma map_self (h : ∀ x ∈ tiles l, x.face.Maps x.face σ) :
    List.Forall₂ (Move.Maps σ) l l := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    rw [tiles_cons] at h
    exact .cons (.self (h _ (.head _))) (ih fun y hy => h y (.tail _ hy))

private lemma Skeleton.rehead (hp : Skeleton P) {x y : Mark κ} (e : x.blue = y.blue)
    (p : Pattern (tiles (x::l)))
    (d : Disjoint y.edge.supp (foot (tiles (x::l)))) :
    Pattern (tiles (y::l)) ∧ readout P (y::l) = readout P (x::l) := by
  rw [tiles_cons,foot_cons,Finset.disjoint_union_right] at d
  rw [tiles_cons] at p ⊢
  have q := pattern_cons.mpr ⟨d.2,(pattern_cons.mp p).2⟩
  have k : x.edge.kind = y.edge.kind := congrArg Move.edge e
  obtain ⟨σ,a,b,c⟩ := hp.change p q d.1.symm k
  refine ⟨q, rename_read (.cons ?_ (map_self b)) c⟩
  have yy : y = ⟨y.edge, x.pin, x.pout⟩ := by
    rw [show x.pin = y.pin from congrArg (@Move.pin κ) e,
        show x.pout = y.pout from congrArg (@Move.pout κ) e]
  rw [yy]
  exact Move.Maps.of_face a (congrArg shape k) x.pin x.pout

lemma Move.fresh (m : Move κ) (s : Finset ℕ) :
    ∃ x : Mark κ, x.blue = m ∧ Disjoint x.edge.supp s := by
  obtain ⟨k,i,o⟩ := m
  obtain ⟨e,rfl,d⟩ := Tile.fresh k s
  exact ⟨⟨e,i,o⟩,rfl,d⟩

lemma Pattern.rot (h : Pattern (tiles (l ++ m))) : Pattern (tiles (m ++ l)) :=
  h.perm ((List.perm_append_comm ..).map _)

private lemma Skeleton.last (hp : Skeleton P) {x y : Mark κ} (e : x.blue = y.blue)
    (p : Pattern (tiles (x::(l++m))))
    (d : Disjoint y.edge.supp (foot (tiles (x::(l++m))))) :
    Pattern (tiles (l ++ (m ++ [y]))) ∧
      readout P (x::(l++m)) = readout P (l ++ (m ++ [y])) := by
  obtain ⟨q,r⟩ := hp.rehead e p d
  have z : Pattern (tiles ([y] ++ (l++m))) := q
  rw [← r, ← List.append_assoc]
  exact ⟨z.rot,hp.read_cyc z⟩

private lemma Skeleton.read_same_aux (hp : Skeleton P) {c : List (Mark κ)}
    (e : blue l = blue m) (h : Pattern (tiles (l++c))) (g : Pattern (tiles (m++c))) :
    readout P (l++c) = readout P (m++c) := by
  induction l generalizing m c with
  | nil =>
    cases m
    · rfl
    · cases e
  | cons x l ih =>
    cases m with
    | nil => cases e
    | cons y m =>
      rw [blue_cons,blue_cons,List.cons.injEq] at e
      obtain ⟨z,u,d⟩ := x.blue.fresh (foot (tiles ((x::l)++c)) ∪ foot (tiles ((y::m)++c)))
      rw [Finset.disjoint_union_right] at d
      simp only [List.cons_append] at h g ⊢
      obtain ⟨h₁,e₁⟩ := hp.last u.symm h d.1
      obtain ⟨h₂,e₂⟩ := hp.last (u.trans e.1).symm g d.2
      rw [e₁,e₂]
      exact ih e.2 h₁ h₂

lemma Skeleton.read_same (hp : Skeleton P)
    (e : blue l = blue m) (h : Pattern (tiles l)) (g : Pattern (tiles m)) :
    readout P l = readout P m := by
  simpa using hp.read_same_aux (c := []) e (by simpa) (by simpa)

lemma exists_fresh (u : List (Move κ)) (s : Finset ℕ) :
    ∃ l, blue l = u ∧ Pattern (tiles l) ∧ Disjoint (foot (tiles l)) s := by
  induction u with
  | nil =>
    exact ⟨[],rfl,pattern_nil,by simp [tiles]⟩
  | cons x u ih =>
    obtain ⟨l,rfl,p,d⟩ := ih
    obtain ⟨y,rfl,e⟩ := x.fresh (foot (tiles l) ∪ s)
    rw [Finset.disjoint_union_right] at e
    refine ⟨y::l,rfl,?_,?_⟩
    · exact pattern_cons.mpr ⟨e.1,p⟩
    · exact Finset.disjoint_union_left.mpr ⟨e.2,d⟩

lemma draw_spec (u : List (Move κ)) : blue (draw u) = u ∧ Pattern (tiles (draw u)) :=
  Classical.epsilon_spec (show ∃ l, blue l = u ∧ Pattern (tiles l) from by
    obtain ⟨l,e,p,_⟩ := exists_fresh u ∅; exact ⟨l,e,p⟩)

lemma mark_pair (u v : List (Move κ)) :
    ∃ l m, blue l = u ∧ blue m = v ∧ Pattern (tiles (l++m)) := by
  obtain ⟨m,e,p,d⟩ := exists_fresh v (foot (tiles (draw u)))
  refine ⟨draw u,m,(draw_spec u).1,e,?_⟩
  rw [tiles_append,pattern_append]
  exact ⟨(draw_spec u).2,p,d.symm⟩

lemma Skeleton.trace_eq (hp : Skeleton P) (h : Pattern (tiles l)) :
    trace P (blue l) = readout P l :=
  hp.read_same (draw_spec _).1 (draw_spec _).2 h

/-! ### Skein -/

private lemma skein_op {a} (hl : Walk a l a) (hm : Walk a m a) (nl : l ≠ []) (nm : m ≠ [])
    {p : Poly (HMat ℕ)} {s} (hp : p.Shell s) :
    (necklace (l++m) + necklace (l++rev m) + necklace l * necklace m) • p = 0 := by
  rw [necklace_append nl nm, necklace_append nl (rev_ne_nil.mpr nm),
      lower_rev, upper_rev, thread_rev, necklace, necklace, mul_mul_mul_comm
        (bra (lower l) (upper l)), ← add_mul, ← add_mul, mul_smul]
  rw [bra_comm (lower m) (upper l), bra_comm (lower l) (upper m),
      bra_comm (upper m) (upper l), bra_comm (lower l) (lower m),
      bra_comm (lower l) (upper l)]
  exact (hp.op _).plucker (upper_ray hl) (lower_ray hm) (upper_ray hm) (lower_ray hl)

lemma Skeleton.split_eval (hp : Skeleton P) {x y} (q : Pattern (x++y)) {a b : DiffOp (HMat ℕ)}
    (ha : a.On (foot x)) (hb : b.On (foot y)) :
    ((a*b) • P (x++y)) 0 = (a • P x) 0 * (b • P y) 0 := by
  simpa only [add_zero] using Poly.split_on (fun _ _ => hp.split q) ha hb
    (HMat.on_zero _) (HMat.on_zero _)

private lemma perm_rev_right (l m : List (Mark κ)) :
    (tiles (l ++ m)).Perm (tiles (l ++ rev m)) := by
  rw [tiles_append,tiles_append,tiles_rev]
  exact (List.reverse_perm _).symm.append_left _

lemma Skeleton.read_skein (hp : Skeleton P) {a} (hl : Walk a l a) (hm : Walk a m a)
    (q : Pattern (tiles (l++m))) :
    readout P (l++m) + readout P (l++rev m) = readout P l * readout P m := by
  by_cases nl : l = []
  · subst l
    simp only [List.nil_append] at *
    rw [hp.read_rev q]
    exact (two_mul _).symm
  by_cases nm : m = []
  · subst m
    simp only [List.append_nil,rev_nil]
    exact (mul_two _).symm
  rw [readout_eq P (l := l++m) (by simp [nl]),
      readout_eq P (l := l++rev m) (by simp [nl]),
      readout_eq _ nl, readout_eq _ nm, neg_mul_neg,
      ← hp.perm q (perm_rev_right ..)]
  have h := skein_op hl hm nl nm (hp.shell q)
  rw [tiles_append] at q
  rw [add_smul,add_smul,tiles_append] at h
  rw [tiles_append,← hp.split_eval q (necklace_on _) (necklace_on _)]
  rw [← neg_add,← Poly.add_apply]
  apply neg_eq_of_add_eq_zero_right
  rw [← Poly.add_apply,h,Poly.zero_apply]

theorem Skeleton.traced (hp : Skeleton P) : Traced P where
  read := hp.trace_eq
  nil := hp.trace_eq (l := []) pattern_nil
  cyc {a b u v} _ _ := by
    obtain ⟨l,m,rfl,rfl,q⟩ := mark_pair u v
    rw [← blue_append, ← blue_append, hp.trace_eq q, hp.trace_eq q.rot]
    exact hp.read_cyc q
  skein {a u v} hu hv := by
    obtain ⟨l,m,rfl,rfl,q⟩ := mark_pair u v
    obtain ⟨pl,pm,-⟩ := pattern_append.mp (tiles_append l m ▸ q)
    rw [← blue_rev, ← blue_append, ← blue_append,
      hp.trace_eq q, hp.trace_eq (q.perm (perm_rev_right ..)), hp.trace_eq pl, hp.trace_eq pm]
    exact hp.read_skein (walk_blue.mp hu) (walk_blue.mp hv) q

end OAI.NumberTheory.BSD.RADCOM.Ori
