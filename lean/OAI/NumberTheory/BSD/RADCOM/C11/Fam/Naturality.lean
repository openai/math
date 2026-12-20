module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Split
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.GoodBasic
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Robust
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic

/-!
# Naturality under intertwining and presentations

Compare good evaluations by presenting as a subquotient. A framed
object is realized by two operator matrices if it is the range of the
second (quotient) on the domain of the first (inclusion).

If a map of base objects intertwines corresponding entries of two
presentations, integrality follows at once: drop a tight mono and a
tight epi. In particular if matrices coincide and bases agree,
we get isometric results.

Applied to the same spot: integral operators commuting with the actors
act integrally on good evaluations. Also applies to change of spot:
a pullback of presentations is still a presentation, with the required
generic evaluation matrices.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open AG Sheet CategoryTheory

variable {C : Sheet} {S : Shell C} {W V : C.Ob} {c : Chart S ℝ}
variable {f : C.Arr}

theorem diag_singleton (h : f :ₒ W ⟶ V) :
    (Stack.single W).diag (.single V) (fun _ => f) = f := by
  have e := (Stack.single W).diag_inc (.single V) (fun _ => h) ()
  simpa [h.src, h.tgt] using e

section
variable {ι m n : Type} [Fintype ι] [Fintype m] [Fintype n]

/-- Presented as subquotient starting from base F. -/
structure Exhibits (c : Chart S ℝ) (F : S.F)
    (J : Matrix n m W.End) (D : Matrix ι m W.End)
    (s : C.Stack ι) (G : S.F) : Prop where
  eta : S.η F = W
  parts : ∀ i, s.part i = W
  pres : ∃ (r : C.Stack m) (t : C.Stack n) (A B : S.F),
    (∀ i, r.part i = W) ∧ (∀ i, t.part i = W) ∧
    c.Stable t (fun _ => F) B ∧
    c.Tight A B (r.opMat t J) ∧ (r.opMat t J).Mono ∧
    c.Tight A G (r.opMat s D) ∧ (r.opMat s D).Epi

namespace Exhibits

variable {F F' G G' : S.F} {s s' : C.Stack ι}
variable {J : Matrix n m W.End} {D : Matrix ι m W.End}
variable {J' : Matrix n m V.End} {D' : Matrix ι m V.End}

theorem integral_diag (e : Exhibits c F J D s G) (hc : c.Law)
    (e' : Exhibits c F' J' D' s' G') (hf : c.Integral F F' f)
    (hj : ∀ a b, f ⊚ (J a b).arr = (J' a b).arr ⊚ f)
    (hd : ∀ a b, f ⊚ (D a b).arr = (D' a b).arr ⊚ f) :
    c.Integral G G' (s.diag s' fun _ => f) := by
  obtain ⟨r,t,A,B,hr,ht,b,j,_,d,p⟩ := e.pres
  obtain ⟨r',t',A',B',hr',ht',b',j',m,d',_⟩ := e'.pres
  have o : f :ₒ W ⟶ V := by rw [← e.eta, ← e'.eta]; exact hf.on
  have orr : ∀ i, f :ₒ r.part i ⟶ r'.part i := by simp only [hr, hr']; exact fun _ => o
  have oss : ∀ i, f :ₒ s.part i ⟶ s'.part i := by
    simp only [e.parts,e'.parts]
    exact fun _ => o
  have ott : ∀ i, f :ₒ t.part i ⟶ t'.part i := by simp only [ht, ht']; exact fun _ => o
  have hi : c.Integral A A' (r.diag r' fun _ => f) := by
    apply (j'.integral_post hc m j'.on.src).mp
    rw [← r.opMat_natural t r' t' J J' (fun _ => f) (fun _ => f) orr ott hj]
    exact (b.integral_diag hc b' (fun _ => hf)).comp hc j.toIntegral
  apply (d.integral_pre hc p d.on.tgt).mp
  rw [r.opMat_natural s r' s' D D' (fun _ => f) (fun _ => f) orr oss hd]
  exact d'.toIntegral.comp hc hi

private theorem rev {x : W.End} {y : V.End} (o : f :ₒ W ⟶ V) (i : f.Iso)
    (h : f ⊚ x.arr = y.arr ⊚ f) : f.inv ⊚ y.arr = x.arr ⊚ f.inv := by
  apply i.mono.cancel (by simp) (by simp [o.src])
  rw [← Arr.comp_assoc, ← Arr.comp_assoc f x.arr, h, Arr.comp_assoc y.arr, i.comp_inv]
  simp [o.tgt]

private theorem iso_diag (e : Exhibits c F J D s G)
    (e' : Exhibits c F' J' D' s' G') (hf : c.Isom F F' f) :
    (s.diag s' fun _ => f).Iso := by
  refine (s.iso_diag_iff s' ?_).mpr (fun _ => hf.iso)
  intro i
  rw [e.parts,e'.parts, ← e.eta, ← e'.eta]
  exact hf.on

theorem isom_diag (e : Exhibits c F J D s G) (hc : c.Law)
    (e' : Exhibits c F' J' D' s' G') (hf : c.Isom F F' f)
    (hj : ∀ a b, f ⊚ (J a b).arr = (J' a b).arr ⊚ f)
    (hd : ∀ a b, f ⊚ (D a b).arr = (D' a b).arr ⊚ f) :
    c.Isom G G' (s.diag s' fun _ => f) := by
  apply (e.integral_diag hc e' hf.toIntegral hj hd).isom hc (e.iso_diag e' hf)
  have o : f :ₒ W ⟶ V := by rw [← e.eta, ← e'.eta]; exact hf.on
  exact (e'.integral_diag hc e (hf.inv hc).toIntegral (fun a b => rev o hf.iso (hj a b))
    (fun a b => rev o hf.iso (hd a b))).d_le hc (e'.iso_diag e (hf.inv hc))

theorem unique (e : Exhibits c F J D s G) (hc : c.Law) (ok : S.Ok F)
    (e' : Exhibits c F J D s G') : c.Isom G G' s.total.id := by
  rw [← s.diag_id, show (fun i => (s.part i).id) = (fun _ => (S.η F).id) by simp [e.parts,e.eta]]
  exact e.isom_diag hc e' (hc.isom_id ok) (by simp [e.eta]) (by simp [e.eta])

end Exhibits
end

namespace Op

variable {k : Type} [Field k] {X Y : Space k} [C.Linear k] [C.Ab]
variable {P : Op W X} {Q : Op V Y} {q q' : S.Shapes} {F G : S.F} {π : Y ⟶ X}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {U : Bundle X ι} {e : Matrix ι ι P.aff.Fn} {D : Presentation X ι}
variable {L : Line X} {u : P.aff.Fn}
variable {s t : C.Stack ι}

namespace Good

theorem exhibits_of (h : P.Good c q F)
    {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Bundle X m} {B : Bundle X n} {a : Matrix m m P.aff.Fn} {b : Matrix n n P.aff.Fn}
    {j : Matrix n m X.Fn} {p : Matrix ι m X.Fn}
    (hs : ∀ i, s.part i = W)
    (ha : P.Frame A a) (hb : P.Frame B b) (he : P.Frame U e)
    (hj : j ∈ A.hom B) (hp : p ∈ A.hom U) (mo : Mat.SplitMono j) (ep : Mat.SplitEpi p)
    {H : S.F} (eta : S.η H = W)
    (st : c.Stable (W.colsStack n) (fun _ => H) (P.obj q F (W.colsStack n) B b)) :
    Exhibits c H (P.mat a b j) (P.mat a e p) s (P.obj q F s U e) :=
  ⟨eta, hs, W.colsStack m, W.colsStack n, P.obj q F (W.colsStack m) A a,
   _, fun _ => rfl, fun _ => rfl, st,
   h.tight_mono (fun _ => rfl) (fun _ => rfl) ha hb hj mo,
   P.arr_mono (fun _ => rfl) (fun _ => rfl) ha hb hj mo,
   h.tight_epi (fun _ => rfl) hs ha he hp ep, P.arr_epi (fun _ => rfl) hs ha he hp ep⟩

theorem exhibits (h : P.Good c q F) (hs : ∀ i, s.part i = W)
    (hD : D.Presents U) {a} (ha : P.Frame D.U a) (he : P.Frame U e) :
    Exhibits c F (P.mat a 1 D.j) (P.mat a e D.p) s (P.obj q F s U e) :=
  h.exhibits_of hs ha P.frame_one he hD.model.mem hD.mem hD.model.mono hD.epi h.eta
    (h.stable_free (fun _ => rfl))

theorem exhibits_pull (h : Q.Good c q F) (hs : ∀ i, s.part i = V)
    {p : Spot X} (m : p.Map Q.toSpot π)
    (hD : D.Presents U) {a e'} (ha : p.Frame D.U a) (he : p.Frame U e') :
    Exhibits c F (((p.readMat a 1 D.j).map m.φ).map Q.act)
      (((p.readMat a e' D.p).map m.φ).map Q.act)
      s (Q.obj q F s (U.pull π) (e'.map m.comap)) := by
  rw [← m.readMat ha p.frame_one hD.model.mem, ← m.readMat ha he hD.mem,
    Matrix.map_one m.comap (map_zero _) (map_one _)]
  have hj := Bundle.comap_mem π hD.model.mem
  rw [Bundle.pull_free] at hj
  exact h.exhibits_of hs (m.frame ha) Q.frame_one (m.frame he)
    hj (Bundle.comap_mem π hD.mem)
    (Mat.SplitMono.map hD.model.mono π.comap) (Mat.SplitEpi.map hD.epi π.comap) h.eta
    (h.stable_free (fun _ => rfl))

variable {a : P.A →ₐ[k] V.End}

theorem integral_diag (h : P.Good c q F) (h' : (P.withAct a).Good c q' G)
    (nat : Intertwines P.act a f) (hf : c.Integral F G f)
    (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = V) (he : P.Frame U e) :
    c.Integral (P.obj q F s U e) ((P.withAct a).obj q' G t U e)
      (s.diag t fun _ => f) := by
  obtain ⟨D, hD⟩ := h.presentable U
  exact (h.exhibits hs hD (P.frame_spec _) he).integral_diag h.law
    (h'.exhibits ht hD (P.frame_spec _) he) hf
    (fun i j => nat.comm (P.readMat _ _ D.j i j)) (fun i j => nat.comm (P.readMat _ _ D.p i j))

theorem integral_line (h : P.Good c q F) (h' : (P.withAct a).Good c q' G)
    (nat : Intertwines P.act a f) (hf : c.Integral F G f)
    (hu : P.LFrame L u) :
    c.Integral (P.objL q F L u) ((P.withAct a).objL q' G L u) f := by
  rw [← diag_singleton nat.on]
  exact h.integral_diag h' nat hf (fun _ => rfl) (fun _ => rfl) hu.bundle

theorem integral_diag_of_centralizes (h : P.Good c q F) {p : W.End}
    (hp : P.Centralizes p) (hf : c.Integral F F p.arr)
    (hs : ∀ i, s.part i = W) (he : P.Frame U e) :
    c.Integral (P.obj q F s U e) (P.obj q F s U e)
      (s.diag s fun _ => p.arr) :=
  h.integral_diag (a := P.act) h ⟨p.on, fun a => congrArg Ob.Hom.arr (hp a).eq⟩ hf hs hs he

theorem integral_line_of_centralizes (h : P.Good c q F) {p : W.End}
    (hp : P.Centralizes p) (hf : c.Integral F F p.arr)
    (hu : P.LFrame L u) :
    c.Integral (P.objL q F L u) (P.objL q F L u) p.arr := by
  rw [← diag_singleton p.on]
  exact h.integral_diag_of_centralizes hp hf (fun _ => rfl) hu.bundle

end Good

theorem Along.isom_diag (j : P.Along Q π f) (h : P.Good c q F) (h' : Q.Good c q' G)
    (hf : c.Isom F G f)
    (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = V) (he : P.Frame U e) :
    c.Isom (P.obj q F s U e) (Q.obj q' G t (U.pull π) (e.map j.comap))
      (s.diag t fun _ => f) := by
  obtain ⟨D, hD⟩ := h.presentable U
  exact (h.exhibits hs hD (P.frame_spec _) he).isom_diag h.law
    (h'.exhibits_pull ht j.toMap hD (P.frame_spec _) he) hf
    (fun i k => j.natural (P.readMat _ _ D.j i k))
    (fun i k => j.natural (P.readMat _ _ D.p i k))

theorem Along.isom_line (j : P.Along Q π f) (h : P.Good c q F) (h' : Q.Good c q' G)
    (hf : c.Isom F G f) (hu : P.LFrame L u) :
    c.Isom (P.objL q F L u) (Q.objL q' G (L.pull π) (j.comap u)) f := by
  have hi := j.isom_diag h h' hf (s := .single W) (t := .single V) (U := L.bundle)
    (fun _ => rfl) (fun _ => rfl) hu.bundle
  rw [diag_singleton j.on] at hi
  exact hi

end Op
end OAI.NumberTheory.BSD.RADCOM.C11
