module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.FullValid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pivot

/-! ## Stencil -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

namespace Script
variable (x y : h.Script u)

lemma valid_reaxis (hz : C.Covers G z) (f : ↥s → ↥z) :
    (hz.wx u).Valid (fun i => (x.moving i).reaxis f) :=
  C.model.valid (Budget.light_basic _) (hz.wx u).allows (x.valid.ctrl.reaxis _)

structure Stencil where
  mat : ∀ i, Matrix (y.w i).ι (x.w i).ι ℤ
  uniform : ∀ i, WW.Uniform (x.w i) (y.w i) (mat i)
  bound : ∀ i k l, |mat i k l| ≤ 1

namespace Stencil

variable {x y} (f : x.Stencil y)

abbrev m (p : I × Cab k) : Matrix (y.moving p).ι (x.moving p).ι ℤ :=
  f.mat p.1

abbrev op (p : I × Cab k) : WOp (x.moving p) (y.moving p) :=
  (WAtom.coeff _ _ (f.m p)).op

lemma uniform_m (p) : WW.Uniform (x.moving p) (y.moving p) (f.m p) :=
  (f.uniform p.1).map (fun t => (t.1,t.2 + p.2.val.logLen))

lemma works : (h.wx u).station.WorksCoeff x.moving y.moving f.m :=
  Station.Basic.uniform x.valid y.valid _ f.uniform_m ⟨1,fun _ => f.bound _⟩

lemma portable : Portable (h := h) (u := u) [] .glob f.op where
  cuts := rfl
  fixed := by
    intro i d e p g
    rfl
  works := f.works
  enlarge hz st :=
    Station.Basic.uniform (S := (hz.wx u).station)
      (x := fun p => (x.moving p).reaxis (Set.inclusion st))
      (y := fun p => (y.moving p).reaxis (Set.inclusion st))
      (x.valid_reaxis hz (Set.inclusion st)) (y.valid_reaxis hz _)
      (fun p => f.m p) (fun p => (f.uniform_m p).reaxis _) ⟨1, fun _ => f.bound _⟩

abbrev draw := (h.wx u).station.ofMatrix _ _ f.m

variable {j : Type} [Fintype j] (F : j → x.Stencil y) (D : j → y.Stencil x)
  (total : ∀ i, ∑ b, (F b).mat i * (D b).mat i = 1)

open Station.WorksCoeff
include total

private lemma draw_resolves : ∑ b, (D b).draw ≫ (F b).draw = 𝟙 _ := by
  let m b i := (F b).m i * (D b).m i
  have add := ofMatrix_linear (S := (h.wx u).station) y.valid y.valid Finset.univ
    (fun _ => 1) m (fun b _ => mul (F b).works (D b).works)
  simp only [one_smul] at add
  have one : ∑ b, m b = 1 := by
    funext p
    rw [Finset.sum_apply]
    exact total _
  rw [one,ofMatrix_one y.valid] at add
  exact (Finset.sum_congr rfl (fun b _ =>
    (ofMatrix_mul (F b).works (D b).works).symm)).trans add.symm

omit total in
private lemma resolve_aux
    {A P : Type*} [Category* A] [Preadditive A] [Category* P] [Preadditive P]
    (R : A ⥤ Obj P) [R.Additive]
    {x y : A} {v w} (r : RepBy (R.obj x) v) (s : RepBy (R.obj y) w)
    {f : j → (y ⟶ x)} {g : j → (x ⟶ y)}
    (e : ∑ b, f b ≫ g b = 𝟙 _) :
    ∑ b, s.send r (R.map (f b)) ≫ r.send s (R.map (g b)) = 𝟙 _ := by
  simpa [RepBy.send_comp s r s] using congrArg (fun k => s.send s (R.map k)) e

lemma resolve (M : Memo h) {d} (a : h.Token u x.moving [] d) (b : h.Token u y.moving [] d)
    (t : M.Done a) :
    M.Done b := by
  have e : ∑ i, b.arrow a (D i).op ≫ a.arrow b (F i).op = 𝟙 _ :=
    resolve_aux (sectionsFunctor .. ⋙ (evaluation ..).obj (h.tm u d)) a.rep b.rep
      (draw_resolves F D total)
  unfold Memo.Done
  rw [← e]
  exact (M.seen b).sum_mem (fun i _ => M.forward (.arrow a b (F i).portable) t _)

omit total

def flip : y.Stencil x where
  mat i := (f.mat i).transpose
  uniform i := (f.uniform i).transpose
  bound i k l := f.bound i l k

end Stencil
end Script

end BSD.P4.Context.Covers
end

/-! ## Short -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

namespace Script

variable {x y : h.Script u} {d : NT u s}

def latticeWeave (w : ∀ i, WW.Weave (x.w i) (y.w i)) : x.Stencil y where
  mat i := (w i).mat
  uniform i := (w i).uniform
  bound i := (w i).abs_mat_le

lemma Roomy.weave (r : x.Roomy d) (w : ∀ i, WW.Weave (x.w i) (y.w i)) :
    y.Roomy d :=
  ⟨r.null,fun j i => (WW.margin_perm _ (x := j) (w i).perm).symm.le.trans (r.pays j i)⟩

lemma do_weave (M : Memo h) (r : x.Roomy d) (w : ∀ i, WW.Weave (x.w i) (y.w i)) :
    M.Done (r.weave w).token → M.Done r.token :=
  Stencil.resolve (fun _ : Unit => latticeWeave (fun i => (w i).symm))
    (fun _ => latticeWeave w) (by simp [latticeWeave]) M _ _

lemma scalar_room (r : x.Roomy d) :
    (unit h u).Roomy d :=
  ⟨r.null,fun j => by
    rw [fee_unit]
    exact fun i => (WW.margin_nonneg _ _ C.model.cost_nonneg).trans (r.pays j i)⟩

open scoped Classical

private def col (short : ∀ i, (x.w i).length = 0) {n : ℕ}
    (e : ∀ i, (x.w i).ι ↪ Fin n) (j : Fin n) :
    (unit h u).Stencil x where
  mat i := .of (fun k _ => if e i k = j then 1 else 0)
  uniform i := .scalar rfl (short i) _
  bound i k l := by simp; split <;> simp

lemma short {M : Memo h} (seed : M.Seed) (r : x.Roomy d)
    (short : ∀ i, (x.w i).length = 0) :
    M.Done r.token := by
  obtain ⟨n,b⟩ := (x.ctrl.shapes.image (fun s : Shape => Fintype.card s)).bddAbove
  let e i : (x.w i).ι ↪ Fin n := ((Fintype.equivFin _).toEmbedding).trans
    (Fin.castLEEmb (b ⟨_,⟨i,rfl⟩,rfl⟩))
  refine Stencil.resolve (col short e) (fun j => (col short e j).flip) ?_ M
    (scalar_room r).token _ (scalar seed _)
  intro i
  have : Unique ((unit h u).w i).ι := inferInstanceAs (Unique Shape.one)
  ext a b
  simp [Matrix.sum_apply,Matrix.mul_apply,col,Stencil.flip,Matrix.one_apply]

end Script

end BSD.P4.Context.Covers
end

/-! ## Pin -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

namespace Script

open QSlot
open scoped SharedCat.Cut

variable {x : h.Script u} {d : NT u s}

abbrev archPole (p : Cut (Ctrl u ℝ)) :=
  (atlas (Ctrl u Pole)).cut false p

abbrev arch (i : ↥s) (p : Cut (Ctrl u ℝ)) : Pins u s :=
  [unaryCut i (archPole p)]

abbrev lengthen (p : Cut (Ctrl u ℝ)) (h : C.Covers G s) : Cut (Ctrl (h.wx u).b.u ℝ) :=
  ⟨(Scale.cab u k).sc p.val,map_nonneg _ p.property⟩

variable (M : Memo h) (i : ↥s) (p : Cut (Ctrl u ℝ))

lemma cuts_arch :
    (arch i p).map (h.tm u).cut = (Gate.arch i (lengthen p h)).cuts (h.wx u).dial := by
  rw [arch,List.map_cons,map_pin]
  have e : (Scale.cab u k).sc (archPole p).val = (archPole (lengthen p h)).val :=
    (Scale.cab u k).sc_ray false p.val
  rw [show (⟨_,_⟩ : Cut _) = archPole (lengthen p h) from Subtype.ext e]
  rfl

namespace Roomy

variable (r : x.Roomy d)
include r

lemma pin : x.Fits (arch i p) d :=
  let g : Gates Twist.rectangleHom [i] (arch i p) :=
    .cons ⟨_,rfl⟩ .nil
  ⟨⟨_,g,by simp⟩,r.conc_grid g (by simp)⟩

lemma detect (b : x.fee i + d.width i ≤ p.val) :
    M.Done (r.pin i p).token → M.Done r.token :=
  M.back (.proj _ _) <|
    (r.pin i p).proj_mono _
    (x.frame.detect x.pm.toIsSheaf List.Forall₂.nil (by simp)
      (null_fits r.null) (by simp) (archPole p) (by simpa [archPole]))

lemma done_of_all (all : ∀ e (q : x.Roomy e), M.Done q.token) :
    M.Done (r.pin i p).token := by
  let v := (atlas (Ctrl u Pole)).cut true p
  let q : Cut (NT u s) := unaryCut i v
  have s : x.Roomy (d + q.val) :=
    ⟨r.null.add (by simp [q]), r.pays.trans (Twist.width_mono
      (le_add_of_nonneg_right q.property))⟩
  rw [((r.pin i p).bridge (s.pin i p) q (add_sub_cancel_right ..) ?_).done M]
  · have le : x.fee i + mass (archPole p).val ≤ (d+q.val).width i := by
      simpa [archPole,q,v,Twist.width_unary] using r.pays i
    exact M.done_of_epi (.proj _ _) ((s.pin i p).proj_epi _
      (((s.pin i p).regular.head.ses_sections (s.cut i _ le).token.conc).epi)) (all _ s)
  · exact x.frame.sliced.cr i (p := v) (q := archPole p)
      (fun _ _ => Or.symm ((atlas (Ctrl u Pole)).apart_ray p.property p.property _ _))

end Roomy
end Script

end BSD.P4.Context.Covers
end

/-! ## Pivot -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

lemma Portable.back (M : Memo h) {w z' ps d} (a : h.Token u w ps d) (b : h.Token u z' ps d)
    {key} {f : ∀ i, WOp (w i) (z' i)} (pf : Portable (h := h) (u := u) ps key f)
    {g : ∀ i, WOp (z' i) (w i)} (hg : (h.wx u).station.Works key 0 g)
    (inv : ∀ i p l, (key.key i).Labels l → (g i).mat p l * (f i).mat p l = 1) :
    M.Done b → M.Done a := by
  obtain rfl := pf.cuts
  let F := (h.wx u).station.eval0 (key.cuts (h.wx u).dial) f
  let D := (h.wx u).station.eval0 (key.cuts (h.wx u).dial) g
  have id : F ≫ D = 𝟙 _ := pf.works.eval0_inv hg inv
  have i : (Γmap F).app (h.tm u d) ≫ (Γmap D).app _ = 𝟙 _ := by
    rw [← NatTrans.comp_app,← Γmap_comp,id,Γmap_id]
    rfl
  exact M.back (.arrow a b pf) ((a.rep.rel_send b.rep _).mono.mp
    (mono_of_mono_fac i))

namespace Script

structure Pivot (h : C.Covers G s) (u : I → ℝ) where
  i : ↥s
  a : Letter
  c : I → ℝ
  lin : Lin u c

namespace Pivot

variable (p : Pivot h u) (x : h.Script u)

def atom : h.Script u := ⟨_, .ins p.a (fun _ => p.i) p.lin⟩

def long : h.Script u := ⟨_,p.atom.ctrl.mul x.ctrl⟩

def short : h.Script u := ⟨_,(WrdCtrl.const u (WW.base p.a.ι)).mul x.ctrl⟩

abbrev log (i : I × Cab k) := p.c i.1 + i.2.val.logLen

variable (t : Cut (Ctrl u ℝ))

abbrev key : Gate (h.wx u).b ↥s := .arch p.i (lengthen t h)

abbrev out (j : I × Cab k) : WOp ((p.long x).moving j) ((p.short x).moving j) :=
  (WAtom.bettiOut (p.atom.moving j) p.i ((lengthen t h).atIndex j)).op.right (x.moving j)

abbrev ins (j : I × Cab k) : WOp ((p.short x).moving j) ((p.long x).moving j) :=
  (WAtom.bettiIn (p.atom.moving j) p.i ((lengthen t h).atIndex j)).op.right (x.moving j)

lemma fixed : FixedMat (p.out x t) := by
  intro i a b r g
  rfl

abbrev Cheap := Poly (h.wx u).b.u (fun j => (lengthen t h).val j / Real.exp (p.log j))

lemma works (cheap : p.Cheap t) :
    (h.wx u).station.Works (p.key t) 0 (p.ins x t) :=
  (Station.Ports.bettiIn (S := (h.wx u).station) p.a p.i p.log _ p.atom.valid (fun _ => cheap)).right x.valid

lemma portable (cheap : p.Cheap t) :
    Portable ((arch p.i t).map (h.tm u).cut) (p.key t) (p.out x t) where
  cuts := cuts_arch ..
  works :=
    (Station.Ports.bettiOut (S := (h.wx u).station) p.a p.i p.log _ p.atom.valid (fun _ => cheap)).right x.valid
  fixed := p.fixed x t
  enlarge hz st := by
    let e := Set.inclusion st
    have a := (Station.Ports.bettiOut (S := (hz.wx u).station) p.a (e p.i) p.log _
      (p.atom.valid_reaxis hz e) (fun _ => cheap)).right (x.valid_reaxis hz e)
    exact a

open scoped Kronecker

private lemma inv_right {w z : Wrd ↥s} (f : WOp w z) (g : WOp z w) (u : Wrd ↥s)
    {r l} (inv : g.mat r l * f.mat r l = 1) :
    (g.right u).mat r l * (f.right u).mat r l = 1 := by
  rw [WOp.mat_right,WOp.mat_right,← Matrix.mul_kronecker_mul,inv,mul_one]
  exact Matrix.one_kronecker_one

lemma fee_le : (p.short x).fee ≤ (p.long x).fee :=
  fun i j => add_le_add (WW.margin_nonneg (p.atom.w j) i C.model.cost_nonneg) le_rfl

variable {d : NT u s}

lemma detect (cheap : p.Cheap t) (M : Memo h) (r : (p.long x).Roomy d)
    (le : (p.long x).fee p.i + d.width p.i ≤ t.val)
    (all : ∀ e (a : (p.short x).Roomy e), M.Done a.token) :
    M.Done r.token := by
  have q : (p.short x).Roomy d := ⟨r.null,(p.fee_le x).trans r.pays⟩
  exact r.detect M _ _ le ((p.portable x t cheap).back M (r.pin _ _).token
    (q.pin _ _).token (p.works x t cheap) (fun j r g _ =>
      inv_right (WAtom.bettiOut (p.atom.moving j) p.i _).op
        (WAtom.bettiIn (p.atom.moving j) p.i _).op _ (WAtom.bettiIn_out ..))
    (q.done_of_all M _ _ all))

lemma detect_small (M : Memo h) (r : (p.long x).Roomy d)
    (narrow : ∀ j, (p.long x).excess d p.i j ≤ Real.exp (p.c j))
    (ceil : ∀ j, ((p.long x).w j).Ceiling p.i (p.c j))
    (all : ∀ e (a : (p.short x).Roomy e), M.Done a.token) :
    M.Done r.token := by
  obtain ⟨K,k,m⟩ := (p.long x).ctrl.margin_le C.model.cost
  let t : Cut (Ctrl u ℝ) :=
    ⟨⟨_,(ExpLin.const _ (2*K+1)).mul p.lin.exp⟩,fun _ => mul_nonneg (by positivity) (Real.exp_pos _).le⟩
  refine p.detect x t ?_ M r (fun j => ?_) all
  · refine (Poly.const _ (2*K+1)).congr (fun j => ?_)
    rw [eq_div_iff (Real.exp_pos _).ne',log,Real.exp_add]
    change _ = Real.exp j.2.val.logLen * ((2*K+1) * Real.exp (p.c j.1))
    ring
  · have fee : (p.long x).fee p.i j ≤ K * Real.exp (p.c j) :=
      le_of_abs_le (m _ _ _ (ceil j))
    change (p.long x).fee p.i j + _ ≤ (2*K+1) * Real.exp (p.c j)
    specialize narrow j
    change d.width p.i j - (p.long x).fee p.i j ≤ _ at narrow
    linarith

end Pivot
end Script

end BSD.P4.Context.Covers
end

/-! ## Rigidity -/

noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

namespace Memo
open Script

variable (M : Memo h)

private def Goal (n : ℕ) : Prop :=
  ∀ {I : Type} {u : I → ℝ} {x : h.Script u} {d} (r : x.Roomy d),
    (∀ j, (x.w j).length ≤ n) → M.Done r.token

variable {M} {n : ℕ} {x : h.Script u} {d} (r : x.Roomy d)

private lemma narrow_solve (ih : M.Goal n) (len : ∀ j, (x.w j).length ≤ n+1)
    (i : ↥s) (a : Letter) (c : I → ℝ) (hp : ∀ j, (x.w j).Pivot i (c j) a)
    (nar : ∀ j, x.excess d i j ≤ Real.exp (c j)) : M.Done r.token := by
  let p : Pivot h u := ⟨i,a,c,x.ctrl.lin_pivot (fun j => ⟨_, hp j⟩)⟩
  obtain ⟨z,hz,⟨w⟩⟩ := x.ctrl.peel (fun j => (hp j).mem)
  let y : h.Script u := ⟨z,hz⟩
  replace w : ∀ j, WW.Weave (x.w j) ((p.long y).w j) := w
  apply do_weave M r w
  refine p.detect_small y M (r.weave w) ?_ ?_ ?_
  · intro j
    change d.width i j - ((p.long y).w j).margin C.model.cost i ≤ _
    rw [← WW.margin_perm _ (w j).perm]
    exact nar j
  · exact fun j => (WW.ceiling_perm (w j).perm).mp (hp j).ceiling
  · intro _ b
    refine ih b (fun j => ?_)
    specialize len j
    rw [(w j).length_eq] at len
    simp only [Pivot.long,Pivot.short,Pivot.atom,WW.length_mul,WW.length_ins,WW.length_base] at len ⊢
    change 1 + (z j).length ≤ _ at len
    change 0 + (z j).length ≤ _
    omega

private lemma solve (ih : M.Goal n) (len : ∀ j, (x.w j).length ≤ n+1)
    (i : ↥s) (a : Letter) (hp : ∀ j, ∃ c, (x.w j).Pivot i c a) : M.Done r.token := by
  choose c hp using hp
  refine r.narrow i M (fun j => Real.exp (c j)) (fun _ => Real.exp_pos _) ?_ ?_
  · simp only [← Real.exp_neg]
    exact (x.ctrl.lin_pivot (fun j => ⟨_, hp j⟩)).neg.exp
  · intro _ f _ s _ nar
    exact narrow_solve s ih (fun _ => len _) i a (c ∘ f) (fun _ => hp _) nar

private lemma induction (seed : M.Seed) (n : ℕ) : M.Goal n := by
  induction n with
  | zero =>
    intro _ _ _ _ r l
    exact short seed r (fun j => Nat.eq_zero_of_le_zero (l j))
  | succ n ih =>
    intro I u x d r len
    obtain ⟨a,letters⟩ := x.ctrl.letters
    let P j : Option (↥s × ↥a) → Prop
      | none => (x.w j).length = 0
      | some (i,b) => ∃ c, (x.w j).Pivot i c b.1
    have pick (j) : ∃ k, P j k := by
      by_cases t : (x.w j).length = 0
      · exact ⟨none,t⟩
      rw [← WW.axes_empty_iff_short] at t
      obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr t
      obtain ⟨b,c,h⟩ := WW.exists_pivot hi
      exact ⟨some (i,⟨b,letters _ _ _ h.mem⟩), c, h⟩
    choose q hq using pick
    apply M.partition _ q
    intro K f k hk
    have ok j : P (f j) k := hk j ▸ hq _
    rcases k with _ | ⟨i,b⟩
    · exact short seed (r.pull f) ok
    · exact solve (r.pull f) ih (fun _ => len _) i b ok

public theorem rigidity (seed : M.Seed) {w n} : M.Hit u w [] n := by
  intro t
  obtain ⟨x,rfl⟩ := exists_script t.valid t.still
  obtain ⟨n,len⟩ := x.ctrl.length_le
  exact via_room M t (fun _ r => induction seed n r len)

end Memo

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
