module

public import OAI.NumberTheory.Langlands.AG.GD.Effective
public import OAI.NumberTheory.Langlands.AG.Offset

/-! # Linear kernels of groupoid maps -/

public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD
open Space QC

variable {k : Type} [CommRing k] {X : Space k} {G H : GD X}
  {A B : CommAlgCat.{0} k}

@[expose] def Map.Ker (q : Map G H (𝟙 _)) (a : G.arr A) (x : X A) : Prop :=
  q.arr.app a = H.id.app x

variable {q : Map G H (𝟙 _)} {x y : X A} {a b c : G.arr A}

lemma Map.src_eq (h : q.arr.app a = q.arr.app b) : G.src.app a = G.src.app b := by
  simpa using congrArg H.src.app h

lemma Map.tgt_eq (h : q.arr.app a = q.arr.app b) : G.tgt.app a = G.tgt.app b := by
  simpa using congrArg H.tgt.app h

lemma Map.Ker.edge (h : q.Ker a x) : G.Edge a x x :=
  ⟨by simpa using congrArg H.src.app h, by simpa using congrArg H.tgt.app h⟩

lemma Map.Ker.comp (ha : q.Ker a x) (hb : q.Ker b x) :
    q.Ker (G.comp a b (ha.edge.link hb.edge)) x := by
  rw [Map.Ker,q.comp]
  simp only [show q.arr.app a = _ from ha, show q.arr.app b = _ from hb,id_comp]

lemma Map.Ker.map (ha : q.Ker a x) (φ : A ⟶ B) :
    q.Ker (G.arr.map φ a) (X.map φ x) := by rw [Ker,q.arr.naturality,ha,H.id.naturality]

lemma left_cancel (G : GD X) {a b c : G.arr A} {h h'}
    (e : G.comp a b h = G.comp a c h') : b = c := by
  have z := G.comp_congr (a := G.inv.app a) (h := by simp) (h' := by simp) rfl e
  simpa [assoc_rev] using z

/-- The kernel element followed after b yielding a. -/
@[expose] def Map.loop (h : q.arr.app a = q.arr.app b) :=
  G.comp (G.inv.app b) a (by simp [Map.src_eq h])

lemma Map.loop_src (h : q.arr.app a = q.arr.app b) :
    G.src.app (loop h) = G.tgt.app b := by simp [loop]

lemma Map.comp_loop (h : q.arr.app a = q.arr.app b) :
    G.comp b (loop h) (loop_src h).symm = a := by simp [loop,assoc_rev]

lemma Map.loop_ker (h : q.arr.app a = q.arr.app b) (e : G.tgt.app b = y) :
    q.Ker (loop h) y := by
  apply left_cancel H (a := q.arr.app b) (h := by simp [Map.loop_src]) (h' := by simp [e])
  rw [comp_id,← q.comp b _ (loop_src h).symm, Map.comp_loop, h]


structure LinearKernel (p : ℕ) (q : Map G H (𝟙 _)) (N : QC X) where
  read {A : CommAlgCat.{0} k} [PerfectRing A p] {x : X A} {a} :
    q.Ker a x → N.obj x
  inj {A : CommAlgCat.{0} k} [PerfectRing A p] {x : X A} {a b}
    (ha : q.Ker a x) (hb : q.Ker b x) :
    read ha = read hb → a = b
  surj {A : CommAlgCat.{0} k} [PerfectRing A p] {x : X A} (v : N.obj x) :
    ∃ a, ∃ ha : q.Ker a x, read ha = v
  comp {A : CommAlgCat.{0} k} [PerfectRing A p] {x : X A} {a b}
    (ha : q.Ker a x) (hb : q.Ker b x) :
    read (ha.comp hb) = read ha + read hb
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    {x : X A} {a} (φ : A ⟶ B) (ha : q.Ker a x) :
    N.map φ rfl (read ha) = read (ha.map φ)

variable {p : ℕ} {N : QC X}

namespace LinearKernel
variable (L : LinearKernel p q N) [PerfectRing A p]

@[expose] def diff (h : q.arr.app a = q.arr.app b) (e : G.tgt.app b = y) :
    N.obj y := L.read (Map.loop_ker h e)

lemma diff_eq (h : q.arr.app a = q.arr.app b) (e : G.tgt.app b = y) (i)
    (hc : q.Ker c y) (g : G.comp b c i = a) : L.diff h e = L.read hc := by
  obtain rfl := left_cancel G ((Map.comp_loop h).trans g.symm)
  rfl

lemma diff_add (h : q.arr.app a = q.arr.app b) (i : q.arr.app b = q.arr.app c)
    (eb : G.tgt.app b = y) (ec : G.tgt.app c = y) :
    L.diff h eb + L.diff i ec = L.diff (h.trans i) ec := by
  rw [add_comm,diff,diff,← L.comp]
  symm
  apply L.diff_eq _ _ (by simp [Map.loop_src])
  simp only [assoc_rev, Map.comp_loop]

lemma diff_inj (h : q.arr.app a = q.arr.app c) (i : q.arr.app b = q.arr.app c)
    (e : G.tgt.app c = y) (w : L.diff h e = L.diff i e) : a = b :=
  (Map.comp_loop h).symm.trans ((G.comp_congr rfl (L.inj _ _ w)).trans (Map.comp_loop i))

lemma diff_surj (e : G.tgt.app b = y) (v : N.obj y) :
    ∃ a, ∃ h : q.arr.app a = q.arr.app b, L.diff h e = v := by
  obtain ⟨c,hc,rfl⟩ := L.surj v
  have h : q.arr.app (G.comp b c (e.trans hc.edge.src.symm)) = q.arr.app b := by
    simp only [q.comp, show q.arr.app c = _ from hc, comp_id]
  exact ⟨_,h,L.diff_eq _ _ _ hc rfl⟩


lemma diff_move (h : q.arr.app a = q.arr.app b) (e : G.tgt.app b = y) (t : y = x) :
    N.move t (L.diff h e) = L.diff h (e.trans t) := by cases t; rfl

lemma diff_left (h : q.arr.app a = q.arr.app b) (e : G.tgt.app b = y)
    (i j) (h' : q.arr.app (G.comp c a i) = q.arr.app (G.comp c b j))
    (e' : G.tgt.app (G.comp c b j) = y) : L.diff h' e' = L.diff h e := by
  unfold diff
  exact L.diff_eq h' e' (by simp [Map.loop_src]) (Map.loop_ker h e)
    (by simp only [assoc,Map.comp_loop])

lemma diff_map [PerfectRing B p] {y' : X B} {a' b'}
    (h : q.arr.app a = q.arr.app b) (e : G.tgt.app b = y)
    (h' : q.arr.app a' = q.arr.app b') (e' : G.tgt.app b' = y')
    (φ : A ⟶ B) (ey : X.map φ y = y') (ea : G.arr.map φ a = a') (eb : G.arr.map φ b = b') :
    N.map φ ey (L.diff h e) = L.diff h' e' := by
  subst a'; subst b'; subst y'
  rw [diff,L.map]
  symm
  apply L.diff_eq _ _ (by simp [Map.loop_src])
  rw [← G.map_comp _ _ _ (Map.loop_src h).symm, Map.comp_loop]

end LinearKernel

variable {U S : Space k} {d : U ⟶ S} {f : U ⟶ X} {z : S ⟶ X}
  {M : Map (pair d) G f}

structure Mock (M : Map (pair d) G f) (q : Map G H (𝟙 _)) (z : S ⟶ X) where
  t : U ⟶ G.arr
  edge {A : CommAlgCat.{0} k} (u : U A) : G.Edge (t.app u) (f.app u) (z.app (d.app u))
  comp {A : CommAlgCat.{0} k} (u v : U A) (e) :
    q.arr.app (t.app u) = q.arr.app (G.comp (M.cross u v e) (t.app v)
      ((M.cross_edge ..).link (edge v)))

namespace Mock
variable (m : Mock M q z) (L : LinearKernel p q N)

lemma target (u v : U A) (e) :
    G.tgt.app (G.comp (M.cross u v e) (m.t.app v)
      ((M.cross_edge ..).link (m.edge v))) = z.app (d.app v) := by
  rw [G.tgt_comp,(m.edge v).tgt]

lemma move_target (u v : U A) (e : d.app u = d.app v) :
    G.tgt.app (m.t.app u) = z.app (d.app v) := by rw [(m.edge u).tgt,e]

def diff [PerfectRing A p] (u v : U A) (e : d.app u = d.app v) : N.obj (z.app (d.app v)) :=
  L.diff (m.comp u v e) (m.target ..)


private lemma left_eq [PerfectRing A p] {a' b' : G.arr A}
    (h : q.arr.app a = q.arr.app b) (e : G.tgt.app b = y)
    (h' : q.arr.app a' = q.arr.app b') (e' : G.tgt.app b' = y)
    (i j) (ea : G.comp c a i = a') (eb : G.comp c b j = b') :
    L.diff h' e' = L.diff h e := by subst a'; subst b'; exact L.diff_left ..

lemma diff_add [PerfectRing A p] (u v w : U A) (e e') :
    N.move (congrArg z.app e') (m.diff L u v e) + m.diff L v w e' =
    m.diff L u w (e.trans e') := by
  have i := (m.comp u v e).symm.trans (m.comp u w (e.trans e'))
  have h : L.diff i (m.target ..) = m.diff L v w e' :=
    left_eq L (m.comp v w e') (m.target ..) _ _ _
      ((M.cross_edge u v e).link ((M.cross_edge ..).comp (m.edge _))) rfl
      (by simp only [assoc_rev, Map.cross_comp])
  rw [← h, diff, L.diff_move,L.diff_add]
  rfl

private def offset : Offset p d ((pull z).obj N) where
  δ := m.diff L
  add u v w e e' := by rw [pull_move]; exact m.diff_add ..
  map φ u v e := L.diff_map _ _ _ _ _ _ (m.t.naturality ..).symm
    (by simp only [map_comp, Map.map_cross, Space.Hom.naturality])


variable [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  [PerfectLocal p U] [PerfectLocal p S]
  [ZariskiSep X] [Zariski G.arr]

private lemma repair (r : (m.offset L).Correction) : Nonempty (Hub M z) := by
  choose a h e using fun (A : CommAlgCat.{0} k) [PerfectRing A p] (u : U A) =>
    L.diff_surj (m.edge u).tgt (r.atU u)
  have edge {A : CommAlgCat.{0} k} [PerfectRing A p] (u : U A) :
      G.Edge (a _ u) (f.app u) (z.app (d.app u)) :=
    ⟨(Map.src_eq (h _ u)).trans (m.edge u).src,
      (Map.tgt_eq (h _ u)).trans (m.edge u).tgt⟩
  refine Hub.ofPerfect M p (fun u => a _ u) edge ?_ ?_
  · intro A B _ _ φ u
    let v := U.map φ u
    have i : q.arr.app (G.arr.map φ (a _ u)) = q.arr.app (m.t.app v) := by
      rw [m.t.naturality,q.arr.naturality,q.arr.naturality,h]
    apply L.diff_inj (h _ v) i (m.edge v).tgt
    rw [e,← L.diff_map (h _ u) (m.edge u).tgt i _ φ
        ((d ≫ z).naturality ..).symm rfl (m.t.naturality ..).symm,e]
    exact (r.natural φ u).symm
  · intro A _ u v j
    have i : q.arr.app (G.comp (M.cross u v j) (a _ v)
          ((M.cross_edge ..).link (edge v))) =
        q.arr.app (G.comp (M.cross u v j) (m.t.app v)
          ((M.cross_edge ..).link (m.edge v))) := by simp only [q.comp,h]
    apply L.diff_inj i ((h _ u).trans (m.comp u v j)) (m.target u v j)
    rw [L.diff_left (h _ v) (m.edge v).tgt,← L.diff_add (h _ u) (m.comp u v j)
        ((m.edge u).tgt.trans (congrArg z.app j)),
      ← L.diff_move (h _ u) (m.edge u).tgt (congrArg z.app j),e,e]
    have eq := r.changeOrigin u v j
    erw [pull_move] at eq
    exact eq.symm

end Mock


variable [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma LinearKernel.effective [PerfectLocal p G.arr] [PerfectLocal p H.arr]
    [ZariskiSep X] [Zariski G.arr]
    (L : LinearKernel p q N) (hq : ZarSurj q.arr) (eff : Effective p H) :
    Effective p G := by
  intro A _ U _ d hd f M
  obtain ⟨z,⟨leg⟩⟩ := eff hd (M.trans q)
  let V := pb q.arr leg.arr
  let w : V ⟶ U := pb.snd ..
  let t : V ⟶ G.arr := pb.fst ..
  have ht {A} (u : V A) : q.arr.app (t.app u) = leg.arr.app (w.app u) := u.property
  have hs : ZarSurj (w ≫ d) := (Cone.cover hq leg.arr).comp hd
  let M' := (pairMap (u := w) (Category.comp_id (w ≫ d)).symm).trans M
  let m : Mock M' q z := {
    t := t
    edge := fun u => by
      have e := leg.edge (w.app u)
      rw [← ht] at e
      exact ⟨(q.src _).symm.trans e.src,(q.tgt _).symm.trans e.tgt⟩
    comp := fun u v e => by
      simp only [q.comp,ht]
      exact (leg.comp (w.app u) (w.app v) e).symm }
  obtain ⟨r⟩ := (m.offset L).correct hs
  obtain ⟨z'⟩ := m.repair L r
  exact ⟨z,hub_refine M w hs z'⟩

end OAI.NumberTheory.Langlands.AG.GD
