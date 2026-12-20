module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Syn.Limit
import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Subst

/-!
# Composition in the palette

Contract a pair by differentiating in the square joining their middle
marks. The singleton and longer pages obey weight 2 in each tile. Hence
the singleton has the right diagonal; the label is identified from the
triple loop with two auxiliary tiles (copies of the original ones). The
operation is implemented by a limit, sending the joined square to infinity.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Ori.Syn

open Sheet Eul Loop Loop.Moves Shapes Filter Topology
open scoped Quaternion RealInnerProductSpace

section
variable {κ : Type*} [Deck κ] {P : Page κ} {x y u w z : Tile κ}

private abbrev a (x : Tile κ) := Pick.a.row x.face
private abbrev b (x : Tile κ) := Pick.b.row x.face
private abbrev v (x y : Tile κ) := a x - b y

private lemma ca (x : Tile κ) : (a x).Cols x.supp := Pick.a.cols _
private lemma cb (x : Tile κ) : (b x).Cols x.supp := Pick.b.cols _

private lemma hit (h : Skeleton P) (dxy : Disjoint x.supp y.supp) (i j k : Pick) :
    ((ux (i.row x.face) * ux (j.row x.face - k.row y.face)) • P [x,y]) 0 = 1 := by
  have p : Pattern [x,y] := by simp [dxy]
  have w := h.weight_head p
  rw [ux_sub,mul_add,mul_add,add_smul,add_smul,Poly.add_apply,Poly.add_apply]
  have ci := i.cols x.face
  have cj := j.cols x.face
  have ck := k.cols y.face
  rw [w.op_at_zero (.mul (.ux_in ci) (.ux_in cj)) (by decide),
      w.op_at_zero (.mul (.ux_in ci) (.bra_left cj ck dxy.symm)) (by decide),zero_add,add_zero]
  have t := h.split_eval (x:=[x]) (y:=[y]) p
    (ux_on (by simpa using ci)) (ux_on (by simpa using ck))
  rw [h.ux_pick,h.ux_pick,one_mul] at t
  exact t

private lemma contract_diag (h : Skeleton P) (dxy : Disjoint x.supp y.supp)
    {e : Face} (ea : e.a = y.face.a) (eb : e.b = x.face.b) (r s : ℝ) :
    (ux (v x y) • P [x,y]) (e.diag r s) = r+s := by
  have p : Pattern [x,y] := by simp [dxy]
  have left : ((ux (a y) * ux (v x y)) • P [x,y]) 0 = 1 := by
    rw [h.perm p (List.Perm.swap y x []), ← ux_neg (v x y),v,neg_sub]
    exact hit h dxy.symm .a .b .a
  have right : ((ux (b x) * ux (v x y)) • P [x,y]) 0 = 1 := hit h dxy .b .a .b
  have g : (ux (v x y) • P [x,y]).Homog 1 := (h.homog p).d _
  have eq (W) : (ux (v x y) • P [x,y]) W = (d W • ux (v x y) • P [x,y]) 0 := by
    rw [← (g.d W).const W,g.d_self]; simp
  have diag : e.diag r s = r • (a y).sq + s • (b x).sq := by
    simp [Face.diag,ea,eb,a,b,QMat.sq_unitRow]
  rw [eq,diag,map_add,map_smul,map_smul,← ux,← ux,add_smul,smul_assoc,smul_assoc,
      ← mul_smul,← mul_smul,Poly.add_apply,Poly.smul_apply,Poly.smul_apply,left,right]
  simp

private lemma peel (h : Skeleton P) (p : Pattern [x,y,u,w])
    {A : DiffOp (HMat ℕ)} (hw : A.Weight x.supp 1) :
    (A • ux (v x y) • P [x,y,u,w]) 0 =
      ((A * bra (a x) (b y)) • P [x,y,u,w]) 0 := by
  have dxy : Disjoint x.supp y.supp := by simp at p; exact p.1.1
  have wt := h.weight_head p
  rw [← mul_smul, v, ux_sub, mul_add, mul_add, add_smul, add_smul,
      Poly.add_apply, Poly.add_apply,
      wt.op_at_zero (hw.mul (.ux_in (ca x))) (by decide),
      wt.op_at_zero (hw.mul ((ux_on (cb y)).weight dxy.symm)) (by decide),zero_add,zero_add]

private lemma trace_contract (h : Skeleton P)
    (p : Pattern [x,y,u,w]) (p' : Pattern [z,u,w])
    (za : z.face.a = y.face.a) (zb : z.face.b = x.face.b)
    (eq : ∀ W, W.On (foot [z,u,w]) →
      P [z,u,w] W = (ux (v x y) • P [x,y,u,w]) W) :
    trace P [fwd z.kind,rv (fwd u.kind),rv (fwd w.kind)] =
      trace P [fwd x.kind,fwd y.kind,rv (fwd u.kind),rv (fwd w.kind)] := by
  have A : a z = a y := by simp [a,za]
  have B : b z = b x := by simp [b,zb]
  have support :
      (bra (b w) (b z) * (bra (a z) (a u) * bra (b u) (a w))).On (foot [z,u,w]) :=
    let zz : z.supp ⊆ foot [z,u,w] := supp_subset (by simp)
    let uu : u.supp ⊆ foot [z,u,w] := supp_subset (by simp)
    let ww : w.supp ⊆ foot [z,u,w] := supp_subset (by simp)
    (bra_on ((cb w).mono ww) ((cb z).mono zz)).mul
      ((bra_on ((ca z).mono zz) ((ca u).mono uu)).mul
        (bra_on ((cb u).mono uu) ((ca w).mono ww)))
  have wt :
      (bra (b w) (b x) * (bra (a y) (a u) * bra (b u) (a w))).Weight x.supp 1 :=
    let dd := (pattern_cons.mp p).1.symm
    let yy : y.supp ⊆ foot [y,u,w] := supp_subset (by simp)
    let uu : u.supp ⊆ foot [y,u,w] := supp_subset (by simp)
    let ww : w.supp ⊆ foot [y,u,w] := supp_subset (by simp)
    DiffOp.Weight.mul (.bra_right ((cb w).mono ww) (cb x) dd)
      (((bra_on ((ca y).mono yy) ((ca u).mono uu)).mul
        (bra_on ((cb u).mono uu) ((ca w).mono ww))).weight dd)
  refine (h.trace_three (fwd z) (rv (fwd u)) (rv (fwd w)) p').trans
    (Eq.trans ?_ (h.trace_four (fwd x) (fwd y) (rv (fwd u)) (rv (fwd w)) p).symm)
  apply congrArg Neg.neg
  refine (Poly.op_eq_on eq support (HMat.on_zero _)).trans ?_
  rw [A,B,peel h p wt,mul_assoc,mul_comm (_ * _) (bra (a x) (b y))]
  rfl

private lemma identify_contract {cp : Compass κ} (h : LivePage P cp)
    {c d : Color} {x y z : Move κ}
    (w : Walk d [x,y] c) (wz : Walk d [z] c)
    (hn : ‖cp.val P x * cp.val P y‖ = 1)
    (he : trace P [z,rv y,rv x] = trace P [x,y,rv y,rv x]) :
    cp.val P z = cp.val P x * cp.val P y := by
  have i := h.alive.eval_inner w wz
  have j := h.alive.eval_inner w w
  rw [h.trace_cyc] at i j
  unfold Compass.val at hn
  simp [he,-norm_mul,hn] at i j
  apply h.saturated hn.le
  rw [real_inner_comm]
  exact i.trans j.symm

end

section
private abbrev shift (x : QRow ℕ) (s : Finset ℕ) (n : ℕ) :=
  eps n • HMat.diagId s + (eps n)⁻¹ • x.sq

variable {x : QRow ℕ} {c : Color} {s t : Finset ℕ}

private lemma shift_pd (hx : x.Ray c) (hs : x.Cols s) (n : ℕ) :
    (shift x s n).PD s :=
  have hw : x.sq.Width s := ⟨hx.sq,hs.sq⟩
  ((HMat.PD.diagId s).rat_smul (eps_pos n)).add_nonneg (hw.rat_smul _)
    (smul_nonneg (inv_nonneg.mpr (eps_pos n).le) x.sq_nonneg)

private lemma shift_limit (hx : x.Ray c)
    {p : Poly (HMat ℕ)} (hp : p.Shell t) (W : HMat ℕ) (s : Finset ℕ) :
    Tendsto (fun n => (eps n : ℝ) * p (W + shift x s n)) atTop (𝓝 ((ux x • p) W)) := by
  have hw : Tendsto (fun n => W + eps n • HMat.diagId s) atTop (𝓝 W) := by
    simpa using (eps_smul_zero (HMat.diagId s)).const_add W
  have hw' (f : Poly (HMat ℕ)) :
      Tendsto (fun n => f (W + eps n • HMat.diagId s)) atTop (𝓝 (f W)) :=
    (f.continuous.tendsto _).comp hw
  have lim := (eps_zero.mul (hw' p)).add (hw' (ux x • p))
  rw [zero_mul,zero_add] at lim
  refine lim.congr fun n => ?_
  have pos : 0 < (eps n : ℝ) := by exact_mod_cast eps_pos n
  rw [shift, ← add_assoc, hp.eval_add_rat_smul_sq hx.tint,
      Rat.cast_inv,mul_add,mul_inv_cancel_left₀ pos.ne']

private lemma diag_union (h : Disjoint s t) :
    QMat.diagId s + QMat.diagId t = QMat.diagId (s ∪ t) :=
  congrArg HMat.mat (HMat.diagId_union h).symm
end

variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Length]
local notation "K" => Kind T C
local notation "TK" => Tile K
variable [T.Laws] [Pen.Laws] [UPTheory] [PDClosure] [C.Ab] [C.Tensor]
  [C.Rectangle] [C.Compatible KB] [C.Biexact] [C.ProductLength] [C.FullScale] [C.Sat]

private lemma compose_pair {cp : Compass K} (h : LivePage page cp)
    {c d f : Color} {x y u w : TK}
    (p : Pattern [x,y,u,w])
    (sx : shape x.kind = ⟨d,f⟩) (sy : shape y.kind = ⟨c,d⟩)
    (eu : u.kind = y.kind) (ew : w.kind = x.kind)
    (hn : ‖label cp x.kind * label cp y.kind‖ = 1) :
    Has cp c f (label cp x.kind * label cp y.kind) := by
  obtain ⟨pxy,puw,dj⟩ := pattern_append.mp (show Pattern ([x,y] ++ [u,w]) from p)
  have dxy : Disjoint x.supp y.supp := by simpa using pxy
  let e : Face := ⟨y.face.a,x.face.b,
    fun eq => Finset.disjoint_left.mp dxy x.face.b_mem (eq ▸ y.face.a_mem)⟩
  have se : e.supp ⊆ foot [x,y] := by
    intro i hi
    rcases (e.mem_supp i).mp hi with rfl | rfl
    · exact supp_subset (show y ∈ [x,y] by simp) y.face.a_mem
    · exact supp_subset (show x ∈ [x,y] by simp) x.face.b_mem
  have de := dj.mono_left se
  have ray : (v x y).Ray d := by
    have hx := Pick.a.ray x.face
    have hy := Pick.b.ray y.face
    rw [x.shape_face,sx] at hx
    rw [y.shape_face,sy] at hy
    exact hx.sub hy
  have cols : (v x y).Cols (foot [x,y]) :=
    ((ca x).mono (supp_subset (by simp))).sub ((cb y).mono (supp_subset (by simp)))
  obtain ⟨z,hz,eq⟩ := realize e [x,y] [u,w] p rfl rfl de
    (fun _ => QMat.diagId e.supp) (shift (v x y) (foot [x,y])) (fun n => eps n)
    (fun W => (ux (v x y) • page [x,y]) W) (fun W => (ux (v x y) • page [x,y,u,w]) W)
    (fun n => ⟨.diagId _, QMat.rows_diagId _, (QMat.cols_diagId _).mono se,
      shift_pd ray cols n, by exact_mod_cast (eps_pos n).le⟩)
    (fun _ hw => by rw [hw.pull_diagId]; exact shift_limit ray (h.shell pxy) _ _)
    (fun _ hw => by rw [diag_union de,hw.pull_diagId]; exact shift_limit ray (h.shell p) _ _)
    (contract_diag (e:=e) h.toSkeleton dxy rfl rfl)
  have zs : z.supp = e.supp := congrArg Face.supp hz
  have sz : shape z.kind = ⟨c,f⟩ := by
    rw [← z.shape_face,hz]
    have a' := congrArg Shape.src (y.shape_face.trans sy)
    have b' := congrArg Shape.tgt (x.shape_face.trans sx)
    exact Shape.ext a' b'
  have tr := trace_contract (z:=z) h.toSkeleton p
    (pattern_cons.mpr ⟨by rwa [zs],puw⟩) (by rw [hz]) (by rw [hz])
    (by rw [foot_cons,zs]; exact eq)
  rw [eu,ew] at tr
  exact ⟨z.kind, sz, identify_contract (c:=c) (d:=f) h (by simp [fwd,sx,sy])
    (by simp [fwd,sz]) hn tr⟩

lemma has_mul {cp : Compass K} (h : LivePage page cp)
    {c d f : Color} {q r : ℍ} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (l : Has cp d f q) (m : Has cp c d r) :
    Has cp c f (q*r) := by
  obtain ⟨k,sx,rfl⟩ := l
  obtain ⟨j,sy,rfl⟩ := m
  obtain ⟨w,hw,_⟩ := Tile.fresh k ∅
  obtain ⟨u,hu,du⟩ := Tile.fresh j (foot [w])
  obtain ⟨y,hy,dy⟩ := Tile.fresh j (foot [u,w])
  obtain ⟨x,hx,dx⟩ := Tile.fresh k (foot [y,u,w])
  have p : Pattern [x,y,u,w] := by
    rw [pattern_cons,pattern_cons,pattern_cons]
    exact ⟨dx,dy,du,by simp⟩
  subst hx hy
  exact compose_pair h p sx sy hu hw (by rw [norm_mul,hq,hr,one_mul])

end OAI.NumberTheory.BSD.RADCOM.Ori.Syn
