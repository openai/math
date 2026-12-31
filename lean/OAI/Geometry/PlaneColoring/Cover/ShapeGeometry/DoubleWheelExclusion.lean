module

public import OAI.Geometry.PlaneColoring.Cover.AdjacentWheelLabels
public import OAI.Geometry.PlaneColoring.Cover.DoubleJunctions
public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.CircularCap
public import OAI.Geometry.PlaneColoring.PolarArc

/-!
Excluding a pair of double wheels. Compare their five labels at a junction and derive an
incompatible equilateral configuration.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry

open Set Filter _root_.Topology

/-!
## Frames for five-label wheels

A reindexing in knot order, allowing arbitrary orientation and offset.
-/

section

variable {H : Cover}

structure Dial (W : Wheel H) where
  five : W.period = 5
  idx : ℤ → ℤ
  shift : (∀ i j, idx (i+j) = idx i+j) ∨ (∀ i j, idx (i+j) = idx i-j)

namespace Dial

variable {W : Wheel H} (f : Dial W) {i j : ℤ}

def forward (five : W.period = 5) (s : ℤ) : Dial W :=
  ⟨five, fun i => s+i,.inl (fun i j => (add_assoc s i j).symm)⟩

def reverse (s : ℤ) : Dial W where
  five := f.five
  idx i := f.idx (s-i)
  shift := by
    rcases f.shift with h|h
    · right
      intro i j
      rw [show s-(i+j)=s-i+(-j) by omega,h]; rfl
    · left
      intro i j
      rw [show s-(i+j)=s-i+(-j) by omega,h]; omega

lemma surjective : Function.Surjective f.idx := by
  intro y
  rcases f.shift with h|h
  · exact ⟨0+(y-f.idx 0),by rw [h]; omega⟩
  · exact ⟨0+(f.idx 0-y),by rw [h]; omega⟩

lemma mod_iff : f.idx i % 5 = f.idx j % 5 ↔ i % 5 = j % 5 := by
  rw [show j = i+(j-i) by omega]
  rcases f.shift with h|h <;> rw [h] <;> omega

abbrev k (i : ℤ) := W.vert (f.idx i)
abbrev L (i : ℤ) := W.label (f.idx i)

lemma label_eq : f.L i = f.L j ↔ i % 5 = j % 5 := by
  unfold L
  rw [W.label_eq,f.five]; exact f.mod_iff

lemma knot_eq (n : W.n = 5) : f.k i = f.k j ↔ i % 5 = j % 5 := by
  unfold k
  rw [W.vert_eq,n]; exact f.mod_iff

lemma adj (i) : (f.k i).Adj (f.k (i+1)) := by
  unfold k
  rcases f.shift with h|h
  · rw [h]; exact W.adj _
  · rw [h]; exact W.sh_prev _

lemma prev (i) : (f.k i).Adj (f.k (i-1)) := by simpa using (f.adj (i-1)).symm

lemma P (i) : (f.k i).P = {W.center,f.L i} := W.sh_P _

lemma R (i) : (f.k i).R = {f.L (i-1),f.L (i+1)} := by
  unfold k L
  rw [W.sh_R,show i-1=i+(-1) by omega]
  rcases f.shift with h|h
  · rw [h,h]; rfl
  · rw [h,h,sub_neg_eq_add]; exact Finset.pair_comm ..

lemma R_zero : (f.k 0).R = {f.L 1,f.L 4} := by
  rw [f.R,show f.L (0-1)=f.L 4 from f.label_eq.mpr (by decide),zero_add]
  exact Finset.pair_comm ..

variable [H.Knots]

lemma ne (i) : W.center ≠ f.L i := W.sh_ne _

lemma label_M : f.L j ∈ (f.k i).M ↔
    j % 5 = i % 5 ∨ j % 5 = (i-1) % 5 ∨ j % 5 = (i+1) % 5 := by
  have e : f.L j ∈ (f.k i).M ↔ f.L j ∈ (f.k i).P ∨ f.L j ∈ (f.k i).R :=
    (f.k i).crown.mem_iff_pairs
  rw [e,f.P,f.R, pair_mem, pair_mem, or_iff_right (f.ne j).symm,
    f.label_eq,f.label_eq,f.label_eq]

lemma outside (n : ¬(j % 5 = i % 5 ∨ j % 5 = (i-1) % 5 ∨ j % 5 = (i+1) % 5)) :
    f.L j ∈ (f.k i).J :=
  mem_outside.mpr (f.label_M.not.mpr n)

lemma J_zero : (f.k 0).J = {f.L 2, f.L 3} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro c hc
    rcases pair_mem.mp hc with rfl|rfl <;> exact f.outside (by decide)
  · have d : f.L 2 ≠ f.L 3 := f.label_eq.not.mpr (by decide)
    have := (f.k 0).crown.outside_card
    simpa [Knot.J,d] using this.le

omit [H.Knots] in
lemma adj4 (n : W.n = 5) : (f.k 4).Adj (f.k 0) := by
  rw [(f.knot_eq n (i:=0) (j:=5)).mpr (by decide)]
  exact f.adj 4

/-- The order of tips at vertex zero. -/
structure Start (b : Bool) : Prop where
  one : (f.k 1).x = (f.k 0).tip b
  four : (f.k 4).x = (f.k 0).tip (!b)

lemma orient (n : W.n = 5 ∧ W.period = 5) {u : Knot H} (hu : u ∈ W.verts)
    (b : Bool) : ∃ f : Dial W, f.k 0 = u ∧ f.Start b := by
  obtain ⟨f,rfl,h⟩ : ∃ f : Dial W, f.k 0 = u ∧ (f.k 1).x = (f.k 0).tip b := by
    obtain ⟨i,rfl⟩ := W.verts_eq ▸ hu
    let g : Dial W := forward n.2 i
    have e : g.k 0 = W.vert i := congrArg _ (add_zero i)
    have nb : Two (g.k 0) (g.k 1) (g.k (-1)) :=
      ⟨g.adj 0,g.prev 0,(g.knot_eq n.1).not.mpr (by decide)⟩
    rcases nb.tips b with t|t
    · exact ⟨g,e,t.symm⟩
    · exact ⟨g.reverse 0,e,t.symm⟩
  have nb : Two (f.k 0) (f.k 1) (f.k 4) :=
    ⟨f.adj 0,(f.adj4 n.1).symm,(f.knot_eq n.1).not.mpr (by decide)⟩
  refine ⟨f,rfl,h,?_⟩
  rcases nb.tips (!b) with t|t
  · exact (((f.k 0).arc.tip_injective _).ne (by cases b <;> decide) (t.trans h)).elim
  · exact t.symm

end Dial

end

/-!
## Colors at a hypothetical double wheel

In knot order, both dials start at the junction. Notation for understanding:

* W: vertices o,p,u,s,t; center A; labels B,C,D,E,F
* V: vertices o,T,w,U,P; center B; labels A,C,E,D,F

with T and P antipodal (at o) to t and p respectively. Labels C,F match
by the backside rule. If E,D swapped in V, the signatures at u and U would
be crossed.
-/

section

variable {H : Cover} [H.Knots] [H.Good] [H.HasParity]
variable {W V : Wheel H}

private lemma meet {p q : Palette} {x y : Color} (e : x=y) (hx : x ∈ p) (hy : y ∈ q) :
    (p ∩ q).Nonempty :=
  ⟨_,Finset.mem_inter.mpr ⟨hx,e.symm ▸ hy⟩⟩

namespace Junction

variable {f : Dial W} {g : Dial V}
  (h : Junction (.wheel W) (.wheel V) (f.k 0) (g.k 0))
include h

lemma zero : f.L 0 = V.center := (h.read (f.P 0)).symm

lemma one (p : f.Start true) (q : g.Start false) : f.L 1 = g.L 1 := by
  obtain ⟨a,b,c,d,t⟩ := (f.k 0).table true
  have pos : (f.k 0).pos true := ((f.k 0).ntie_tip true).pos_of_double h.double
  have front : (f.k 1).P = {b,c} := by
    rw [Knot.P,p.one]; exact t.pos pos
  have back : (g.k 1).P = {d,c} := by
    rw [Knot.P,q.one]
    exact (t.backside _ h.symm.point h.symm.knot_ne).2
  have eb : W.center = b := shared_unique (f.adj 0) (W.sh_center _) (W.sh_center _)
    (t.narrow.symm ▸ pair_left ..) (front.symm ▸ pair_left ..)
  subst b
  have ed : V.center = d := h.read t.narrow
  subst d
  exact (pair_unique ((f.P 1).symm.trans front)).trans
    (pair_unique ((g.P 1).symm.trans back)).symm

private lemma near : dist (f.k 2).x (g.k 3).x < 2 := by
  have i : dist (f.k 2).x (f.k 0).x < 1 :=
    (f.k 1).arc.dist_lt (f.adj 1).mem (f.adj 0).symm.mem
  have j : dist (f.k 0).x (g.k 3).x < 1 := by
    rw [h.point]
    exact (g.k 4).arc.dist_lt (g.adj4 h.symm.five.1).mem (g.adj 3).symm.mem
  exact (dist_triangle ..).trans_lt (lt_of_lt_of_eq (add_lt_add i j) (by norm_num))

lemma two (p : f.Start true) (q : g.Start false) : g.L 2 = f.L 3 := by
  have j : ({f.L 2,f.L 3}:Palette) = {g.L 2,g.L 3} := by
    rw [← f.J_zero,← g.J_zero]
    unfold Knot.J
    rw [h.point]
  refine (pair_mem.mp (j.symm ▸ pair_left _ _ : g.L 2 ∈ ({f.L 2,f.L 3}:Palette))).resolve_left
    (fun h2 => ?_)
  rw [h2] at j
  have h3 := pair_unique j
  have h1 := h.one p q
  have h4 : f.L 4 = g.L 4 := by
    apply pair_unique (a:=f.L 1)
    rw [← f.R_zero,h1,← g.R_zero]
    unfold Knot.R; rw [h.point]
  -- crossed signatures (AD,CE,BF) vs (BE,DF,AC)
  apply h.near.not_ge
  apply (f.k 2).crown.crossed (g.k 3).crown
  · exact meet h2.symm (W.sh_label _) (V.sh_adj_wide (g.adj 2).symm)
  · exact meet h.symm.zero.symm (W.sh_center _) (g.outside (by decide))
  · exact meet h3 (W.sh_adj_wide (f.adj 2)) (V.sh_label _)
  · exact meet h1 (W.sh_adj_wide (f.adj 1).symm) (g.outside (by decide))
  · exact meet h.zero (f.outside (by decide)) (V.sh_center _)
  · exact meet h4 (f.outside (by decide)) (V.sh_adj_wide (g.adj 3))

lemma survivor (p : f.Start true) (q : g.Start false)
    {x : Color} (n : x ∉ (f.k 4).P) (m : x ∉ (g.k 2).P) :
    x ∈ ({f.L 1,f.L 2}:Palette) := by
  rw [f.P,pair_mem,not_or] at n
  rw [g.P,h.two p q,← h.zero,pair_mem,not_or] at m
  rw [pair_mem]
  by_cases o : x ∈ (f.k 0).J
  · rw [f.J_zero,pair_mem] at o
    exact .inr (o.resolve_right m.2)
  have : x ∈ (f.k 0).P ∨ x ∈ (f.k 0).R :=
    (f.k 0).crown.mem_iff_pairs.mp (of_not_not (mem_outside.not.mp o))
  rw [f.P,f.R_zero,pair_mem,pair_mem] at this
  exact .inl ((this.resolve_left (not_or.mpr ⟨n.1,m.1⟩)).resolve_right n.2)

end Junction

end

/-!
## Equilateral test at a hypothetical double wheel

In angular coordinates around `o`:
`t < p < q < T < P`, with `T = t+3`, `P = p+3`, `q = p+1`, `p-t<1`.
We have the two caps (disks around `s` and `U` respectively), containing
the short arcs `tp` and `TP`, with endpoint `t` and `P` respectively.
For shallow centers (distance `< 1` from `o`), both caps contain `q` in
their interiors. Perturb `q` for two strict straddles while staying on
the circle around `p`.
-/

section

open scoped RealInnerProductSpace

variable {o y t p T P s U : ℂ}

private lemma Pole.close {r a : ℝ} (h : Pole o y r) (d : dist o y < 1) (ha : |r-a| ≤ 1) :
    dist (o + ray a) y < 1 := by
  have chord : dist (ray r) (ray a) ≤ 1 :=
    not_lt.mp ((one_lt_dist_ray (ha.trans (by norm_num))).not.mpr ha.not_gt)
  have sq := (sq_le_sq₀ dist_nonneg zero_le_one).mpr chord
  rw [dist_ray_sq] at sq
  have i : dist o y < 2*⟪ray r, ray a⟫ := by linarith only [sq,d]
  rw [← sq_lt_sq₀ dist_nonneg zero_le_one,h.sq]
  linarith only [mul_lt_mul_of_pos_left i (dist_pos.mpr h.ne)]

private lemma cap_gap {a b c : ℝ} (d : dist o y < 1)
    (ab : a < b) (bc : b < c) (ac : c-a ≤ 2)
    (ha : 1 ≤ dist (o + ray a) y) (hb : dist (o + ray b) y < 1)
    (hc : 1 ≤ dist (o + ray c) y) : False := by
  have ne : o ≠ y := by rintro rfl; exact hb.ne (dist_add_ray' ..)
  obtain ⟨r,h,hr⟩ := exists_pole ne b
  obtain ⟨l,u⟩ := h.excursion hr ab bc (hb.le.trans ha) (hb.le.trans hc)
  by_cases ar : |r-a| ≤ 1
  · exact ha.not_gt (h.close d ar)
  · rw [abs_of_pos (sub_pos.mpr l), not_le] at ar
    exact hc.not_gt (h.close d (by rw [abs_of_neg (sub_neg.mpr u)]; linarith only [ac,ar]))

structure Shallow (o t p s : ℂ) : Prop where
  shallow : dist o s < 1
  tight : dist t s = 1
  slack : dist p s < 1

lemma double_point {a b : ℝ} (ang : a < b) (len : b-a < 1)
    (ea : t = o + ray a) (eb : p = o + ray b)
    (ea' : T = o + ray (a+3)) (eb' : P = o + ray (b+3))
    (h : Shallow o t p s) (g : Shallow o P T U) :
    ∃ q, dist p q = 1 ∧
      dist q s < 1 ∧ 1 < dist q o ∧ dist q U < 1 ∧ 1 < dist q T := by
  obtain ⟨c,ec⟩ := exists_add_ray_eq (show dist p (o+ray (b+1)) = 1 by
    rw [eb,dist_add_left,dist_ray_add_one])
  have ps : dist (p + ray c) s < 1 := by
    subst t p
    rw [ec]
    exact not_le.mp (cap_gap h.shallow ang (by linarith only) (by linarith only [len])
      h.tight.ge h.slack)
  have pu : dist (p + ray c) U < 1 := by
    subst P T
    rw [ec]
    exact not_le.mp fun n => cap_gap g.shallow (by linarith only [len]) (by linarith only [ang])
      (by linarith only) n g.slack g.tight.ge
  have pt : 1 < dist (p + ray c) T := by
    rw [ec,ea',dist_add_left,one_lt_dist_ray]
    · exact lt_of_lt_of_le (by linarith only [len]) (neg_le_abs _)
    · exact abs_le.mpr ⟨by linarith only [ang], by linarith only [len]⟩
  have po : dist p o = 1 := eb.symm ▸ dist_add_ray' ..
  have gap := (ray_straddle
    (dist_pos.mp (po.symm ▸ zero_lt_one))
    (po.trans_lt (by norm_num))
    (t:=c) (by rw [ec,dist_add_ray'])).2
  have d (z : ℂ) : Continuous (fun x => dist (p + ray x) z) :=
    (continuous_const.add continuous_ray).dist continuous_const
  obtain ⟨x,ox,sx,ux,tx⟩ := (gap.and_eventually
    (((d s).continuousAt.eventually (gt_mem_nhds ps)).and (
     ((d U).continuousAt.eventually (gt_mem_nhds pu)).and
     ((d T).continuousAt.eventually (lt_mem_nhds pt))))).exists
  exact ⟨_,dist_add_ray p x,sx,ox,ux,tx⟩

end

/-!
## No double vertex on a wheel

Suppose two wheels meet at o, with the following knot orders and labels.

| Wheel | Knots in order | Center color | Labels in order |
|---|---|---|---|
| W | o, p, u, s, t | A | B, C, D, E, F |
| V | o, T, w, U, P | B | A, C, E, D, F |

`double_point` gives a point q at distance one from p that straddles two
arcs. The arc from o to s, centered at t, excludes A and F at q. The arc
from T to U, centered at w, excludes B and E. This leaves the palette at q
contained in {C, D}, which contradicts liveness of the pair {C, D} at p.
-/

section

variable {H : Cover}
variable {W V : Wheel H}

lemma Dial.shallow (f : Dial W) (n : W.n = 5) :
    Shallow (f.k 0).x (f.k 4).x (f.k 1).x (f.k 3).x :=
  ⟨(f.k 4).arc.dist_lt (f.adj4 n).mem (f.adj 3).symm.mem,
    (f.adj 3).symm.dist_eq,
    (f.k 2).arc.dist_lt (f.adj 1).symm.mem (f.adj 2).mem⟩

variable [H.Knots] [H.Good] [H.HasParity]

namespace Junction

private lemma contradiction {f : Dial W} {g : Dial V}
    (h : Junction (.wheel W) (.wheel V) (f.k 0) (g.k 0))
    (pf : f.Start true) (pg : g.Start false) : False := by
  let arc := (f.k 0).arc
  have len : arc.stop - arc.start < 1 := by
    unfold ShortArc.stop
    linarith only [arc.short]
  have tip (b) : (g.k 0).tip b = (f.k 0).x + ray (arc.ends b + 3) := by
    rw [Knot.tip,(g.k 0).arc_eq_antipode h.symm.point h.symm.knot_ne,← h.point,
      ShortArc.antipode_tip,ray_add_three]
    change _ + (_ - (_ + ray (arc.ends b))) = _
    abel
  obtain ⟨z,unit,ns,fo,nu,ft⟩ := double_point arc.lt len pf.four pf.one
    (pg.one.trans (tip false)) (pg.four.trans (tip true))
    (f.shallow h.five.1) (h.point.symm ▸ g.shallow h.symm.five.1)
  have live : H.Live (f.k 1).x {f.L 1, f.L 2} :=
    ((f.k 1).crown.edge_iff_mixed.mpr (.inl ⟨W.sh_label _,W.sh_adj_wide (f.adj 1)⟩)).live
  apply live.2 z unit
  intro a ha
  apply h.survivor pf pg
  · exact fun n => fo.not_ge ((f.k 4).sh_near n ha (f.adj 3).symm.mem ns (f.adj4 h.five.1).mem)
  · exact fun m => ft.not_ge ((g.k 2).sh_near m ha (g.adj 2).mem nu (g.adj 1).symm.mem)

lemma wheel_wheel {k l} (h : Junction (.wheel W) (.wheel V) k l) : False := by
  obtain ⟨f,rfl,p⟩ := Dial.orient h.five h.left true
  obtain ⟨g,rfl,q⟩ := Dial.orient h.symm.five h.right false
  exact h.contradiction p q

end Junction

variable [Tiled H]

omit [H.Knots] [H.Good] [H.HasParity] in
lemma junction_double {S : Shape H} {k} (hk : k ∈ S.verts) (d : H.Double k.x) :
    ∃ T l, Junction S T k l := by
  obtain ⟨l,e,ne⟩ := k.exists_other d
  obtain ⟨T,hl⟩ := Tiled.vertex l
  refine ⟨T,l,?_,hk,hl,e.symm⟩
  rintro rfl
  exact ne (S.inj_verts hl hk e)

lemma wheel_single (W : Wheel H) {k} (hk : k ∈ W.verts) : ¬H.Double k.x := by
  intro d
  obtain ⟨T,_,h⟩ := junction_double (S:=.wheel W) hk d
  cases T with
  | wheel => exact h.wheel_wheel
  | pod => exact h.symm.pod_wheel

lemma double_root {S : Shape H} {k} (hk : k ∈ S.verts) (d : H.Double k.x) :
    ∃ P, S = .pod P ∧ k = P.root := by
  cases S with
  | wheel W => exact (wheel_single W hk d).elim
  | pod P => exact ⟨P,rfl,P.sh_double_vertex hk d⟩

lemma root_exists {x} (d : H.Double x) : ∃ P : Pod H, P.root.x = x := by
  obtain ⟨k,e⟩ : ∃ k : Knot H, k.x = x := d.imp (fun _ ⟨_,e,_⟩ => e)
  subst x
  obtain ⟨S,hk⟩ := Tiled.vertex k
  obtain ⟨P,_,rfl⟩ := double_root hk d
  exact ⟨P,rfl⟩

omit [H.Knots] [H.Good] [H.HasParity] [Tiled H] in
lemma pair_junction {P Q : Pod H} (e : P.root.x = Q.root.x) (ne : P ≠ Q) :
    Junction (.pod P) (.pod Q) P.root Q.root :=
  ⟨Shape.pod_inj.not.mpr ne,P.root_mem,Q.root_mem,e⟩

lemma double_mate (P : Pod H) (d : H.Double P.root.x) :
    ∃! Q : Pod H, Q.root.x = P.root.x ∧ Q ≠ P := by
  obtain ⟨_,_,h⟩ := junction_double (S:=.pod P) P.root_mem d
  obtain ⟨Q,rfl,rfl⟩ := double_root h.right h.symm.double
  refine ⟨Q,⟨h.symm.point,Shape.pod_inj.not.mp h.symm.ne⟩,fun R ⟨e,ne⟩ => ?_⟩
  by_contra n
  exact (pair_junction (e.trans h.point) n).center_ne
    (((pair_junction e ne).symm.read P.root_narrow).trans (h.read P.root_narrow).symm)

end

end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry
