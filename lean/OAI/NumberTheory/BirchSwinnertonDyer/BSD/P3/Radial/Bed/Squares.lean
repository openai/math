module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Price


@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
open scoped Classical
open Function

namespace Bed
variable {ι : Type} {V : Type*} [AddCommGroup V]
variable {R : Bed ι V} {e d : Edge ι} {I J K : Band} {x y : V}

section
variable [Fintype ι]

/-- Equal lengths: failure implies a nonzero kernel. -/
private lemma kernel (p : R.Price)
    (dis : I.hi ≤ J.lo) (w : I.width + J.width = K.width) (n : ¬R.Two e K I J) :
    ∃ x, R.On (I.cut (ax e.i) ⊔ J.cut (ax e.i)) x ∧ R.W e K x = 0 ∧ x ≠ 0 := by
  by_contra! inj
  apply n; intro x
  obtain ⟨s, h, k⟩ := R.side e x
  let A := slice p h
  have eq : p.len (A.double I J) = p.len (A.lane K) := by
    rw [A.len_double dis, A.len_lane, w]
  have onto := (p.injects (A.double_team ..) (A.lane_team _) (p.wr e K)
    (fun _ h => A.wr_lane _ h.1) (fun _ h => inj _ h.2)).2.mp eq
  obtain ⟨y, hy, eq⟩ := onto (A.wr_lane K k)
  refine ⟨y, ⟨hy.2, same_one.mpr eq⟩, ?_⟩
  rintro z ⟨hz, j⟩
  apply sub_eq_zero.mp (inj _ (hz.sub hy.2) _)
  rw [map_sub, eq, same_one.mp j, sub_self]

/-- Shave just the first band. A positive-length kernel cannot inject
to the shaving. -/
private lemma shave (p : R.Price)
    (dis : I.hi ≤ J.lo) (w : I.width + J.width = K.width) (n : ¬R.Two e K I J) :
    ∃ M : Band, M.hi < J.lo ∧ M.width + J.width < K.width ∧
      ∃ x, R.On (M.cut (ax e.i) ⊔ J.cut (ax e.i)) x ∧ R.W e K x = 0 ∧ x ≠ 0 := by
  obtain ⟨x, h, k, xn⟩ := kernel p dis w n
  obtain ⟨s, hs, xs⟩ := R.side e x
  let A := slice p hs
  let T := A.double I J ∩ {x | R.W e K x = 0}
  have t : p.Team T := (A.double_team ..).inter (.ker (p.wr ..))
  have tp := p.pos t ⟨⟨xs, h⟩, k⟩ xn
  have rp := A.rate_pos xs xn
  obtain ⟨δ, d, d'⟩ := exists_between (lt_min I.pos (div_pos tp rp))
  rw [lt_min_iff, lt_div_iff₀' rp] at d'
  let C : Band := ⟨I.hi-δ, δ, d⟩
  let M : Band := ⟨I.lo, I.width - δ, sub_pos.mpr d'.1⟩
  have low : M.hi < I.hi := by dsimp [Band.hi, M]; linarith
  refine ⟨M, low.trans_le dis, by dsimp [M]; linarith, ?_⟩
  by_contra! bad
  have cmp : p.len (A.lane C) < p.len T := by rw [A.len_lane]; exact d'.2
  refine cmp.not_ge (p.injects t (A.lane_team _) (p.clip (ax e.i) C)
    (fun _ a => ⟨A.leaf a.1.1 _, R.clip_in ..⟩) ?_).1
  intro y a clip
  refine bad _ ((a.1.2.inf (on_compl.mpr clip)).mono ?_) a.2
  rw [Zone.le_def]
  simp only [Zone.mem_inf, Zone.mem_sup, Zone.mem_compl, Band.mem_cut, Band.mem, C, M, Band.hi]
  grind

end

/-- A crossed agreement with positive gap and budget left over. -/
private structure Cross (R : Bed ι V) (e : Edge ι) (r : ℝ) (I J H : Band) (x y : V) :
    Prop where
  gap : I.hi < J.lo
  sp : I.width + H.width < r
  same : R.Same e r x y
  xn : x ≠ 0
  xi : R.In (ax e.i) I x
  yj : R.In (ax e.i) J y
  yh : R.In (ax e.j) H y

/-- Decompose the kernel element, narrow pair total and put a band
on the other exponent. -/
private lemma cross [Fintype ι] (dis : I.hi < J.lo) (w : I.width + J.width < K.width)
    (z : V) (h : R.On (I.cut (ax e.i) ⊔ J.cut (ax e.i)) z) (k : R.W e K z = 0) (zn : z ≠ 0) :
    ∃ H x y, Cross R e K.width I J H x y := by
  let s := I.cut (ax e.i)
  let x := R.P s z
  let y := -R.P sᶜ z
  have dec : x-y=z := by unfold y; rw [sub_neg_eq_add]; exact R.split _ _
  have xi : R.In (ax e.i) I x := R.clip_in ..
  have yj : R.In (ax e.i) J y :=
    ((h.cut sᶜ).inf (R.cut ..)).neg.mono fun _ a => (Zone.mem_sup.mp a.1).resolve_left a.2
  have eq : R.Same e K.width x y := by rw [same_iff_sub, dec, same_one, k, map_zero]
  have xn : x ≠ 0 := by
    intro c
    have f := eq.eq (by linarith [I.pos]) (by rw [c]; exact .zero) yj
    exact zn (dec.symm.trans (sub_eq_zero.mpr f))
  obtain ⟨δ, d, d'⟩ := exists_between (sub_pos.mpr w)
  obtain ⟨G, wG, nz⟩ := R.exists_narrow e.pair d xn
  let H : Band := ⟨G.lo-J.hi, G.width+J.width, add_pos G.pos J.pos⟩
  refine ⟨H, _, _, dis, by dsimp [H]; linarith, eq.clip e.pair_balanced G, nz,
    xi.clip .., yj.clip .., ?_⟩
  refine ((yj.clip ..).inf (R.clip_in ..)).mono ?_
  rw [Zone.le_def]
  simp only [Zone.mem_inf, Band.mem_cut, Band.mem, H, Band.hi, Edge.pair_apply, ax_apply]
  intro z h
  constructor <;> linarith only [h]

namespace Cross

variable {r : ℝ} {H : Band}

private lemma clip (c : Cross R e r I J H x y) {k} (a : e.Away k) {G}
    (nz : R.clip (ax k) G x ≠ 0) :
    Cross R e r I J H (R.clip (ax k) G x) (R.clip (ax k) G y) :=
  ⟨c.gap, c.sp, c.same.clip a.bal G, nz, c.xi.clip .., c.yj.clip .., c.yh.clip ..⟩

/-- From narrow crossed agreement on e, pivot to d and slice. -/
private lemma pivot [Fintype ι] (c : Cross R e r I J H x y) (a : e.Apart d)
    {δ ε : ℝ} (bud : I.width+H.width+δ ≤ r) (hd : ε ≤ δ) (hh : ε ≤ H.width)
    {A B : Band} (ax' : R.In (ax d.i) A x) (bx : R.In (ax d.j) B x)
    (ay : R.In (ax d.i) A y) (by' : R.In (ax d.j) B y)
    (wa : A.width = ε) (wb : B.width = ε) :
    ∃ s, J.lo-I.hi-2*ε ≤ s ∧ s ≤ J.hi-I.lo+ε ∧ R.Squares d δ s (2*ε) := by
  let f := a.firstLink
  let g := a.lastLink
  let u := R.W g H x
  let v := R.W f I y
  have uv : R.Same d δ u v := by
    have k := c.same.both a I H δ bud
    rwa [On.fix (e := f) c.xi, On.fix (e := g) (c.yh.spec a.cross.1 I)] at k
  have un : u ≠ 0 := R.wrt_ne g H bx (wb.trans_le hh) c.xn
  have pe : 0 < ε := wa ▸ A.pos

  -- Pair-total control through the pivot. v's range at d.i lies in A+J−I.
  let T : Band := ⟨J.lo+A.lo, J.width+A.width, add_pos J.pos A.pos⟩
  have vt : R.In f.pair T v := by
    apply On.pair _ I
    refine (c.yj.inf ay).mono ?_
    rw [Zone.le_def]
    simp only [Zone.mem_inf, Band.mem_cut, Band.mem, ax_apply]
    intro z h
    change _ ≤ z e.i + z d.i ∧ z e.i + z d.i < _
    dsimp [T]; constructor <;> linarith only [h]
  have vi : R.In (ax e.i) I v := R.out f I y

  -- Slice the d pair total.
  obtain ⟨D, wd, nz⟩ := R.exists_narrow d.pair pe un
  let u' := R.clip d.pair D u
  let v' := R.clip d.pair D v
  have eq : R.Same d δ u' v' := uv.clip d.pair_balanced D
  have ui : R.In (ax d.i) A u' := (ax'.spec a.cross.symm.2 H).clip ..
  have vj : R.In (ax d.j) B v' := (by'.spec a.cross.2 I).clip ..
  have vn : v' ≠ 0 := fun k => nz ((k ▸ eq : R.Same d δ u' 0).eq (wa.trans_le hd) ui .zero)
  let s := D.lo-A.lo-B.lo-ε
  have sp : J.lo-I.hi-2*ε ≤ s ∧ s ≤ J.hi-I.lo+ε := by
    obtain ⟨z, m⟩ := ((vj.inf (R.clip_in ..)).inf
      ((vt.inf vi).clip d.pair D)).exists_mem vn
    have fp : f.pair z = z e.i + z d.i := rfl
    simp only [Zone.mem_inf, Band.mem_cut, Band.mem, ax_apply, fp, d.pair_apply, T] at m
    unfold Band.hi s
    constructor <;> linarith only [m, wa, wb, wd]
  let L : Band := ⟨A.lo, 2*ε, mul_pos zero_lt_two pe⟩
  let M := L.move (B.lo+s)
  refine ⟨s, sp.1, sp.2, L, M, rfl, rfl, u', v', nz, eq, ui.wider ?_, (ui.inf (R.clip_in ..)).mono ?_,
    (vj.inf (R.clip_in ..)).mono ?_, vj.wider ?_⟩
  · simp only [L, Band.mem]
    intro z h; constructor <;> linarith only [h, pe, wa]
  · rw [Zone.le_def]
    simp only [Zone.mem_inf, Band.mem_cut, Band.mem, ax_apply, d.pair_apply, M, L, Band.move, s]
    intro z h; constructor <;> linarith only [h, wa, wd]
  · rw [Zone.le_def]
    simp only [Zone.mem_inf, Band.mem_cut, Band.mem, ax_apply, d.pair_apply,
      Band.shift_lo, Band.shift_width, L, s]
    intro z h; constructor <;> linarith only [h, wb, wd]
  · simp only [Band.mem, Band.shift_lo, Band.shift_width, M, L, Band.move]
    intro z h; constructor <;> linarith only [h, pe, wb]

/-- Tiny squares, displacements in a compact positive interval. -/
private lemma tiny [Fintype ι] (c : Cross R e r I J H x y) (a : e.Apart d)
    {δ m : ℝ} (bud : I.width+H.width+δ ≤ r) (hd : 0 < δ) (hm : 0 < m) :
    ∃ s h, h < m ∧ (J.lo-I.hi)/2 ≤ s ∧ s ≤ J.hi-I.lo+1 ∧ R.Squares d δ s h := by
  obtain ⟨ε, p, t⟩ := exists_between (lt_min hd (lt_min H.pos (lt_min (half_pos hm)
    (lt_min zero_lt_one (half_pos (half_pos (sub_pos.mpr c.gap)))))))
  simp only [lt_min_iff] at t
  obtain ⟨A, w, n⟩ := R.exists_narrow (ax d.i) p c.xn
  obtain ⟨B, w', n'⟩ := R.exists_narrow (ax d.j) p n
  obtain ⟨s, l, u, sq⟩ := ((c.clip a.1 n).clip a.2 n').pivot a bud t.1.le t.2.1.le
    ((R.clip_in ..).clip ..) (R.clip_in ..)
    ((R.clip_in ..).clip ..) (R.clip_in ..) w w'
  exact ⟨s, 2*ε, by linarith, by linarith, by linarith, sq⟩

end Cross

/-- A limsup of displacements. -/
private lemma cluster (q : ℝ → ℝ → Prop) {l u : ℝ}
    (tiny : ∀ m, 0 < m → ∃ s h, h < m ∧ l ≤ s ∧ s ≤ u ∧ q s h) :
    ∃ s, l ≤ s ∧ ∀ m, 0 < m → ∃ z h, h < m ∧ s-m < z ∧ z < s+m ∧ q z h := by
  let P := {t | ∀ m, 0 < m → ∃ z h, h < m ∧ t ≤ z ∧ z ≤ u ∧ q z h}
  have ne : l ∈ P := tiny
  have b : BddAbove P := by
    refine ⟨u, ?_⟩
    intro t ht
    obtain ⟨_, _, _, l, r, _⟩ := ht 1 zero_lt_one
    exact l.trans r
  refine ⟨sSup P, le_csSup b ne, ?_⟩
  intro m hm
  obtain ⟨t, ht, v⟩ := exists_lt_of_lt_csSup ⟨_, ne⟩ (sub_lt_self _ hm)
  by_contra! fail
  have : sSup P + m ∈ P := by
    intro n hn
    obtain ⟨z, h, h', t', u', k⟩ := ht _ (lt_min hm hn)
    obtain ⟨a, d⟩ := lt_min_iff.mp h'
    exact ⟨_, _, d, le_of_not_gt (fun r => fail z h a (v.trans_le t') r k), u', k⟩
  exact (lt_add_of_pos_right _ hm).not_ge (le_csSup b this)

private lemma Squares.adjust {s z h k δ : ℝ} (old : R.Squares d δ z k) (p : 0 < h)
    (l : s-h/4 < z) (u : z < s+h/4) (t : k < h/4) : R.Squares d δ s h := by
  obtain ⟨A, B, a, b, x, y, xn, eq, i, j, r, v⟩ := old
  refine ⟨⟨A.lo-h/4, h, p⟩, ⟨B.lo-h/4, h, p⟩, rfl, rfl, x, y, xn, eq, i.wider ?_, j.wider ?_,
    r.wider ?_, v.wider ?_⟩
  · simp only [Band.mem]; intro x i; constructor <;> linarith
  · simp only [Band.mem]; intro x i; constructor <;> linarith
  · simp only [Band.mem, Band.shift_lo, Band.shift_width]
    intro x i; constructor <;> linarith
  · simp only [Band.mem, Band.shift_lo, Band.shift_width]
    intro x i; constructor <;> linarith

/-- Separated representatives on any two further axes. -/
theorem separated [Fintype ι] (p : R.Price)
    (dis : I.hi ≤ J.lo) (w : I.width + J.width = K.width)
    (n : ¬R.Two e K I J) (a : e.Apart d) :
    ∃ δ s, 0 < δ ∧ 0 < s ∧ ∀ h, 0 < h → R.Squares d δ s h := by
  obtain ⟨M, gap, m, _, z, k, xn⟩ := shave p dis w n
  obtain ⟨H, _, _, c⟩ := cross gap m _ z k xn
  let δ := K.width - (M.width + H.width)
  have hd : 0 < δ := sub_pos.mpr c.sp

  obtain ⟨s, l, t⟩ := cluster (R.Squares d δ) (fun _ => c.tiny a (by unfold δ; linarith) hd)
  refine ⟨δ, s, hd, (half_pos (sub_pos.mpr gap)).trans_le l, ?_⟩
  intro h hp
  obtain ⟨_, _, k, a, b, q⟩ := t (h/4) (by linarith)
  exact q.adjust hp a b k

end Bed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
