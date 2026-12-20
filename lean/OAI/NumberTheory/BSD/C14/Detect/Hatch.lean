module

public import OAI.NumberTheory.BSD.C14.Detect.Margin
public import OAI.NumberTheory.BSD.C14.Detect.Logic
public import OAI.NumberTheory.BSD.C14.DCut
import OAI.NumberTheory.BSD.C04.Panel.Stable
import OAI.NumberTheory.BSD.C15.Mixed.ShapeAPI
import OAI.NumberTheory.BSD.AG.FMat.Spectral

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C14.Detect.Plane
open ShaFiniteness Stage Obj FMat Mixed HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

/-- The row of a shortening (only four kinds used). -/
inductive Edge
  | Y
  | V
  | line (k : ℤ)
  | T

/-- A shortening of positive depth. -/
structure Stroke where
  edge : Edge
  p : Dyad
  d : ℚ
  pos : 0 < d

variable (P : Plane)

def row (a : Stroke) : MarkRow :=
  match a.edge with
  | .Y => P.y.row
  | .V => P.v.row
  | .line k => P.graph k
  | .T => P.tor

def cost (a : Stroke) : Width := a.d • outer (P.row a)

def dec (S : Shape) (a : Stroke) : Shape := S.dec (P.cost a)

variable {C : Stage}

/-- The shortening rules. `j` is the rational-depth packet.
No goodness needed for the commuting kernel identities. -/
structure Hatch (O : Shape → C.Obj) where
  j (S : Shape) (a : Stroke) : (O S).DCut
  f (S : Shape) (a : Stroke) : O (P.dec S a) ⟶ₒ O S
  ker {S} (h : P.OnPlane S) (a) : (f S a).dker = j S a
  comm {S} (h : P.OnPlane S) (a b) :
    (f S a).dcomap (j (P.dec S a) b) = (f S b).dcomap (j (P.dec S b) a)
  add {S} (h : P.OnPlane S) (a b c) (hb : b.edge = a.edge) (hc : c.edge = a.edge)
      (gb : b.p = a.p) (gc : c.p = a.p) (sum : a.d + b.d = c.d) :
    (f S a).dcomap (j (P.dec S a) b) = j S c
  triangle {S} (h : P.OnPlane S) (a b c) (m n : ℤ)
      (sum : a.d + b.d ≤ c.d)
      (row : m • P.row a + n • P.row b = P.row c)
      (site : m • a.p + n • b.p = c.p)
      (pair : P.cost a + P.cost b ≤ S.marker) :
    j S a ⊓ j S b ≤ j S c

def graphAt (t p : Dyad) (k : ℤ) : Stroke :=
  ⟨.line k, k • t + p, P.s.a, P.s.a_pos⟩

private def torDepth (t : Dyad) (d : ℚ) (hd : 0 < d) : Stroke :=
  ⟨.T, -(P.s.M • t), d, hd⟩

def knot (t : Dyad) : Stroke :=
  ⟨.T, -(P.s.M • t), P.s.r, P.s.r_pos⟩

def foot (u : Dyad) : Stroke :=
  ⟨.Y, u, P.s.h, P.s.h_pos⟩

def head (u : Dyad) : Stroke :=
  ⟨.V, u, 2*P.s.h, mul_pos (by decide) P.s.h_pos⟩

namespace Hatch
variable {P} {O : Shape → C.Obj} (H : P.Hatch O) {S : Shape}

private lemma pass (h : P.OnPlane S) (a b : Stroke) :
    H.j S b ≤ (H.f S a).dcomap (H.j (P.dec S a) b) := by
  rw [H.comm h, ← H.ker h b]
  apply Hom.dker_le_dcomap

def G (t p : Dyad) (S : Shape) (k : ℤ) : (O S).DCut :=
  H.j S (P.graphAt t p k)

variable (t p : Dyad) {k l : ℤ} {K : Finset ℤ}

private lemma drop (h : P.OnPlane S) (a : Stroke) :
    H.G t p S k ⊓ (K.sup (H.G t p S) ⊔ H.j S a) ≤
      (H.f S a).dcomap (H.G t p (P.dec S a) k ⊓ K.sup (H.G t p (P.dec S a))) := by
  rw [Hom.dcomap_inf]
  refine inf_le_inf (H.pass h a _) (sup_le (Finset.sup_le fun i hi => ?_) ?_)
  · exact (H.pass h a (P.graphAt t p i)).trans
      ((H.f S a).dcomap_mono (Finset.le_sup (f := H.G t p _) hi))
  · rw [← H.ker h a]; apply Hom.dker_le_dcomap

private lemma pair (h : P.Margin S K ((2*P.s.a)*P.s.M^2))
    (sub : K ⊆ P.s.tests)
    (hk : k ∈ K) (hl : l ∈ K) (hne : k ≠ l) (hd : 0 < 2*P.s.a) :
    H.G t p S k ⊓ H.G t p S l ≤ H.j S (P.torDepth t _ hd) := by
  obtain ⟨e,eq⟩ := P.s.sub_dvd_M (sub hk) (sub hl) hne
  have hb := mul_nonneg hd.le (sq_nonneg (P.s.M : ℚ))
  refine H.triangle h.toOnPlane _ _ _ (-e) e (le_of_eq (two_mul _).symm) ?_ ?_
    (h.pays2 hb hk hl hne)
  · change -e • (P.v.row - k • P.y.row) + e • (P.v.row - l • P.y.row) = P.s.M • _
    rw [← natCast_zsmul, eq, mul_comm, mul_smul, sub_smul, neg_smul, smul_sub, smul_sub,
      smul_sub]
    abel
  · change -e • (k • t + p) + e • (l • t + p) = -(P.s.M • t)
    rw [← natCast_zsmul, eq, mul_comm, mul_smul, sub_smul, neg_smul, smul_add, smul_add,
      smul_sub]
    abel

/-- Overlap dies at depth `2a` times number of graphs involved.
For the induction: shorten a graph `l` other than `k` (`drop`), after
which shortening the tor row at depth `e` kills. Thus just doing
the latter sends our overlap into graph `l` at the new shape. It's also
in graph `k`. Thus another `2a` kills. -/
private lemma killed (K : Finset ℤ) (hk : k ∉ K)
    (sub : insert k K ⊆ P.s.tests)
    {d : ℚ} (size : ((insert k K).card : ℚ) * (2*P.s.a) = d)
    (h : P.Margin S (insert k K) (d*P.s.M^2)) (pos : 0 < d) :
    H.G t p S k ⊓ K.sup (H.G t p S) ≤ H.j S (P.torDepth t _ pos) := by
  induction K using Finset.induction generalizing S d with
  | empty => simp
  | insert l K hl ih =>
      let e := ((insert k K).card : ℚ) * (2*P.s.a)
      have pa : 0 < 2*P.s.a := mul_pos (by decide) P.s.a_pos
      have pe : 0 < e := mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr <|
        Finset.insert_nonempty _ _)) pa
      let a := P.torDepth t _ pe
      let b := P.graphAt t p l
      rw [Finset.mem_insert, not_or] at hk
      have hl' : l ∉ insert k K := by simp [Ne.symm hk.1, hl]
      rw [Finset.insert_comm k l] at sub size h
      rw [Finset.card_insert_of_notMem hl', Nat.cast_add, Nat.cast_one, add_mul, one_mul] at size
      have me := h.toOnPlane
      rw [← H.add me a (P.torDepth t _ pa) (P.torDepth t _ pos) rfl rfl rfl rfl size]
      have both := H.pair (S := P.dec S a) t p
        (h.tor (a := e) (by rw [← add_mul, add_comm _ e, size])) sub
        (Finset.mem_insert_of_mem (Finset.mem_insert_self k K)) (Finset.mem_insert_self l _) hk.1 pa
      refine le_trans ?_ ((H.f S a).dcomap_mono both)
      rw [Hom.dcomap_inf]
      refine le_inf (inf_le_left.trans (H.pass me a _)) ?_
      change _ ≤ (H.f S a).dcomap (H.j _ b)
      rw [H.comm me, Finset.sup_insert, sup_comm (H.G t p S l)]
      apply (H.drop t p me b).trans
      have hle : e ≤ d := (le_add_of_nonneg_right pa.le).trans_eq size
      exact (H.f S b).dcomap_mono (ih hk.2 ((Finset.subset_insert ..).trans sub) rfl
        ((h.graph_insert hl').mono (mul_le_mul_of_nonneg_right hle (sq_nonneg _))) pe)

/-- All overlaps lie in the exceptional packet. -/
theorem overlap (h : P.Margin S P.s.tests P.B) (hk : k ∈ P.s.tests) :
    H.G t p S k ⊓ (P.s.tests.erase k).sup (H.G t p S) ≤ H.j S (P.knot t) :=
  H.killed t p _ (Finset.notMem_erase _ _) (by rw [Finset.insert_erase hk])
    (by rw [Finset.insert_erase hk]; rfl) (by rwa [Finset.insert_erase hk]) P.s.r_pos

private lemma throw (u : Dyad) (h : P.Margin S P.s.tests P.s.h)
    (hk : k ∈ P.s.tests) :
    H.G t p S k ⊓ H.j S (P.foot u) ≤ H.j S (P.head (k • (t+u)+p)) := by
  refine H.triangle h.toOnPlane _ _ _ 1 k ?_ ?_ ?_ (h.pays1 hk)
  · simpa only [head,two_mul] using! add_le_add_left P.s.a_lt_h.le P.s.h
  · rw [one_smul]; exact sub_add_cancel _ _
  · rw [one_smul]
    exact (add_right_comm (k • t) p _).trans (congrArg (· + p) (smul_add k t u).symm)

/-- Route the foot-packet at `u` through graph `k`, even modulo the
other graphs. Drop that packet to invoke `overlap`, deduce image by knot
shortening (tor row at depth `r`) lies in the new foot packet. Thus also
in the corresponding head-packet. -/
private lemma transport (u : Dyad) (h : P.Margin S P.s.tests (P.B + P.s.h))
    (hk : k ∈ P.s.tests) :
    H.G t p S k ⊓ ((P.s.tests.erase k).sup (H.G t p S) ⊔ H.j S (P.foot u)) ≤
      (H.f S (P.knot t)).dcomap (H.j _ (P.head (k • (t+u)+p))) := by
  have h' : P.Margin (P.dec S (P.knot t)) P.s.tests P.s.h :=
    h.tor (add_comm _ _).le
  apply le_trans _ ((H.f S (P.knot t)).dcomap_mono (H.throw t p u h' hk))
  rw [Hom.dcomap_inf]
  refine le_inf (inf_le_left.trans (H.pass h.toOnPlane _ _)) ?_
  rw [H.comm h.toOnPlane]
  apply (H.drop t p h.toOnPlane _).trans
  exact (H.f S (P.foot u)).dcomap_mono (H.overlap t p (h.site le_rfl) hk)

private lemma across [C.Full] (h : P.OnPlane S) (a b c : Stroke)
    (surj : H.j S b ⊔ H.j S c = ⊤)
    (sep : H.j (P.dec S a) b ⊓ H.j (P.dec S a) c = ⊥) :
    (H.f S a).dcomap (H.j _ b) ≤ H.j S b ⊔ H.j S a := by
  have decomp := sup_inf_assoc_of_le (H.j S c) (H.pass h a b)
  rw [surj, top_inf_eq] at decomp
  rw [decomp]
  apply sup_le_sup_left
  refine (inf_le_inf (H.pass h a c) le_rfl).trans ?_
  rw [inf_comm, ← Hom.dcomap_inf, sep, Hom.dcomap_bot, H.ker h]

/-! ### Split shape -/

end Hatch

structure Loft (Y V S : Shape) (w : ℚ) : Prop where
  nn : 0 ≤ w
  join : Y.Join V S
  fst : Y.Unary P.y (P.s.wide w)
  snd : V.Unary P.v P.s.f

variable {P} {Y V S : Shape} {w : ℚ}

namespace Loft

variable (L : P.Loft Y V S w)
include L

lemma onPlane : P.OnPlane S :=
  ⟨L.join.valid, by rw [L.join.z, L.fst.axis, L.snd.axis]⟩

lemma margin : P.Margin S P.s.tests (P.B + P.s.h) :=
  L.onPlane.margin L.nn (by rw [L.join.marker, L.fst.marker, L.snd.marker])

lemma knot (t : Dyad) :
    (P.dec Y (P.knot t)).Join V (P.dec S (P.knot t)) := by
  change (Y.dec (P.tcost P.s.r)).Join V (S.dec (P.tcost P.s.r))
  rw [tcost_eq]
  exact L.join.dec_left ((L.fst.sq _).mono Y.sub_z)

end Loft

namespace Hatch

variable {O : Shape → C.Obj} (H : P.Hatch O)

private lemma box (L : P.Loft Y V S w) (t p : Dyad) (k : ℤ)
    (u : Dyad) (e : ℚ) (he : 0 < e) (hey : e < P.s.wide w) (hea : e < P.s.a) :
    H.j S ⟨.Y, u, e, he⟩ ⊓ H.j S ⟨.V, k • (t+u)+p, _, sub_pos.mpr hea⟩ ≤ H.G t p S k := by
  have d : P.s.a - e < P.s.f :=
    (sub_lt_self _ he).trans (P.s.a_lt_h.trans
      ((lt_add_of_pos_right _ P.s.h_pos).trans (by simpa [two_mul] using P.s.two_h_lt)))
  refine H.triangle L.onPlane _ _ _ (-k) 1 (add_sub_cancel ..).le ?_ ?_ ?_
  · rw [one_smul, neg_smul, add_comm, ← sub_eq_add_neg]; rfl
  · change -k • u + 1 • (k • (t+u)+p) = k • t + p
    rw [one_smul, smul_add, neg_smul]; abel
  · rw [L.join.marker, L.fst.marker, L.snd.marker]
    exact add_le_add (smul_le_smul_of_nonneg_right hey.le (outer_nonneg _))
      (smul_le_smul_of_nonneg_right d.le (outer_nonneg _))

variable [C.Full]

/-- Column rules: the panel packets are stroke packets in the plane. -/
def Columns (v : Panel (O V).DCut Dyad)
    (r : Rect (O Y).DCut (O V).DCut (O S).DCut) : Prop :=
  ∀ (u : Dyad) (d : ℚ) (hd : 0 < d),
    H.j S ⟨.V, u, d, hd⟩ = r.right (v.pkt u d)

/-- Inverse image of a head packet under knot shortening: just the join
of the head and knot packets. Lattice proof (`across`): a complementary
head packet stays complementary after the shortening. -/
private lemma fall (L : P.Loft Y V S w) (t : Dyad)
    (v : Panel (O V).DCut Dyad) (hv : v.width = P.s.f)
    {r : Rect (O Y).DCut (O V).DCut (O S).DCut} (cols : H.Columns v r)
    {r' : Rect (O (P.dec Y (P.knot t))).DCut (O V).DCut (O (P.dec S (P.knot t))).DCut}
    (cols' : H.Columns v r') (u : Dyad) :
    (H.f S (P.knot t)).dcomap (H.j _ (P.head u)) ≤
      r.right (v.pkt u (↑(2*P.s.h))) ⊔ H.j S (P.knot t) := by
  obtain ⟨x,hx⟩ := exists_ne u
  have comp := v.isCompl_pkt hx.symm (↑(2*P.s.h))
  rw [hv, ← Rat.cast_sub] at comp
  let c : Stroke := ⟨.V, x, _, sub_pos.mpr P.s.two_h_lt⟩
  unfold head
  rw [← cols u (2*P.s.h) (P.head u).pos]
  apply H.across L.onPlane _ _ c
  · unfold c
    rw [cols _ _ _, cols _ _ _, ← map_sup, comp.sup_eq_top, map_top]
  · unfold c
    rw [cols' _ _ _, cols' _ _ _, ← map_inf, comp.inf_eq_bot, map_bot]

/-- Interpolation along the graph panels. -/
theorem test (L : P.Loft Y V S w)
    (r : Rect (O Y).DCut (O V).DCut (O S).DCut)
    (y : Panel (O Y).DCut Dyad) (hy : y.width = P.s.wide w)
    (v : Panel (O V).DCut Dyad) (hv : v.width = P.s.f)
    (rows : ∀ (u : Dyad) (d : ℚ) (hd : 0 < d),
      H.j S ⟨.Y,u,d,hd⟩ = r.left (y.pkt u d))
    (cols : H.Columns v r)
    (t p : Dyad) (U : (O Y).DCut) (knot : H.j S (P.knot t) = r.left U)
    {r' : Rect (O (P.dec Y (P.knot t))).DCut (O V).DCut (O (P.dec S (P.knot t))).DCut}
    (cols' : H.Columns v r') :
    GraphTest P.s r (fun u => y.pkt u P.s.h) (fun u => v.pkt u (↑(2*P.s.h))) t p U := by
  refine ⟨H.G t p S, cover P.s r y v t p hy hv _ ?_, ?_, ?_⟩
  · intro k hk u e he hey hea
    rw [r.box_eq_inf, ← rows u e he, ← cols _ _ (sub_pos.mpr hea)]
    exact (H.box L t p k u e he hey hea).trans (Finset.le_sup hk)
  · intro k hk
    exact (H.overlap t p (L.margin.mono (le_add_of_nonneg_right P.s.h_pos.le)) hk).trans_eq knot
  · intro k hk u
    rw [← rows _ _ P.s.h_pos, Rect.cross, ← knot, sup_comm (H.j S (P.knot t))]
    exact (H.transport t p u L.margin hk).trans (H.fall L t v hv cols cols' _)

end Hatch
end OAI.NumberTheory.BSD.C14.Detect.Plane
