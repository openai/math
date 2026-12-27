module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Sparse


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops


open Classical _root_.CategoryTheory CategoryTheory SharedCat
open Medium.Patch

section

variable {d : Type} {D : Finset d} {i : d} {N : ℕ}

lemma Board.sep_cells {A L : Type*} [Ring A] [Lattice L] [OrderBot L] (g : Board D A L)
    (hi : i ∈ D) {r t : ℤ} (h : r ≠ t)
    {B C : Box d} (hr : B i = Ops.cell N r) (ht : C i = Ops.cell N t) :
    g.W B ⊓ g.W C = ⊥ := by
  rcases h.lt_or_gt with h|h
  · exact g.W_separate hi (by rw [hr,ht]; exact cell_sep h)
  · rw [inf_comm]; exact g.W_separate hi (by rw [hr,ht]; exact cell_sep h)

/-- The floor cell leaves room for small positive padding. -/
lemma pad_le_tile [Finite d] (hN : 0 < N) (x : d → ℝ) (r : ℝ) (hr : 0 < r) :
    ∃ e : ℝ, 0 < e ∧ e ≤ r ∧ Box.cube e + pointBox x ≤ tile N (idx N x) := by
  let f i := (cell N (index N (x i))).snd - x i
  let := Fintype.ofFinite d
  obtain ⟨e,he,hle⟩ := (insert r (Finset.univ.image f)).exists_min_image id (by simp)
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,id_eq] at he hle
  have hp : 0 < e := by
    rcases he with rfl|⟨i,rfl⟩
    · exact hr
    · exact sub_pos.mpr (lt_cell_snd hN _)
  refine ⟨e,hp,hle _ (.inl rfl),fun i => ?_⟩
  simpa [NonemptyInterval.le_def, hp.le,idx] using
    And.intro (mem_cell hN (x i)).1 (le_sub_iff_add_le.mp (hle _ (.inr ⟨i,rfl⟩)))


lemma Board.sum_color {A : Type*} [Ring A] {C : Type} [SmallCategory C]
    [Abelian C] [LengthInf C] {m : Medium C}
    (g : Board D A m.Patch)
    {ι κ : Type*} [DecidableEq κ]
    (c : ι → κ) (box : κ → Box d)
    (hd : ∀ i j, c i ≠ c j → g.W (box (c i)) ⊓ g.W (box (c j)) = ⊥)
    {l r : Finset ι} {x : ι → m.M}
    (hx : ∀ i, i ∈ l ∨ i ∈ r → x i ∈ g.W (box (c i)))
    (h : ∑ i ∈ l, x i = ∑ i ∈ r, x i) (k : κ) :
    ∑ i ∈ l with c i = k, x i = ∑ i ∈ r with c i = k, x i := by
  by_cases hk : ∃ i, c i = k
  swap
  · push Not at hk
    simp [hk]
  let U := l ∪ r
  let E := g.W (box k)
  let F := (U.filter (c · ≠ k)).sup (fun i => g.W (box (c i)))
  have hd' : E ⊓ F = ⊥ := by
    obtain ⟨i,rfl⟩ := hk
    exact g.W_disjoint_sup _ (fun j hj => hd i j (Finset.mem_filter.mp hj).2.symm)
  have hx' (s : Finset ι) (hs : s ⊆ U) :
      ∑ i ∈ s with c i = k, x i ∈ E ∧ ∑ i ∈ s with ¬ c i = k, x i ∈ F := by
    constructor
    · refine E.sum_mem (fun i hi => ?_)
      obtain ⟨his,rfl⟩ := Finset.mem_filter.mp hi
      exact hx i (Finset.mem_union.mp (hs his))
    · refine F.sum_mem (fun i hi => ?_)
      obtain ⟨hi,hne⟩ := Finset.mem_filter.mp hi
      exact le_iff_mem.mp (Finset.le_sup (Finset.mem_filter.mpr ⟨hs hi,hne⟩))
        (hx i (Finset.mem_union.mp (hs hi)))
  obtain ⟨le',lf⟩ := hx' _ Finset.subset_union_left
  obtain ⟨re,rf⟩ := hx' _ Finset.subset_union_right
  rw [← sub_eq_zero,← mem_bot,← hd',mem_inf]
  refine ⟨E.space.sub_mem le' re,?_⟩
  convert show _ ∈ F from F.space.sub_mem rf lf using 1
  rw [sub_eq_sub_iff_add_eq_add, Finset.sum_filter_add_sum_filter_not, h, add_comm,
    Finset.sum_filter_add_sum_filter_not]

variable [Fintype d]

def cuts (N : ℕ) (B : Box d) : Finset (Addr d) :=
  Fintype.piFinset fun i => rangeCuts N (B i)

lemma cuts_point (x : d → ℝ) : cuts N (pointBox x) = {idx N x} := by
  ext a
  simp [cuts,rangeCuts,rangeCells,funext_iff,idx]

lemma cuts_sub (B : Box d) : cuts N B ⊆ rangeTiles N B :=
  fun _ h => mem_rangeTiles.mpr fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h i)).1

lemma Board.split_cuts {A L : Type*} [Ring A] [Lattice L] [OrderBot L]
    (g : Board D A L) (hN : 0 < N) (B) :
    g.W B ≤ Finset.univ.sup (fun a : ↥(cuts N B) => g.W (B.clip (tile N a))) := by
  refine g.W_cover _ _ fun x hx => ?_
  choose a ha hx' using fun i => cut_exists hN (pointBox_le.mp hx i)
  exact ⟨⟨a,Fintype.mem_piFinset.mpr ha⟩,Finset.mem_univ _,fun i => mem_clipInto (hx i) (hx' i)⟩

end

variable {I K : Type} [Fintype I] [Fintype K] {z : Ribbon}
variable {C : Type} [SmallCategory C] [Abelian C] [LengthInf C]
variable {m : Medium C} (s : Master z I K m)

namespace Master.Request
variable {s} (q : s.Request) {N : ℕ}

abbrev Cell (N) (k : q.Packet) := ↥(cuts N (q.box k))
abbrev Va (N) := Σ k, q.Cell N k

def head : q.Packet := .inl .head

def corner (N) : q.Cell N q.head :=
  ⟨idx N q.x, (cuts_point q.x).symm ▸ Finset.mem_singleton_self _⟩

def start (N) : q.Va N := ⟨_,q.corner N⟩

lemma eq_corner (a : q.Cell N q.head) : a = q.corner N :=
  Subtype.ext (Finset.mem_singleton.mp ((cuts_point q.x) ▸ a.property))

lemma head_sum {M : Type*} [AddCommMonoid M] (f : q.Cell N q.head → M) :
    ∑ a, f a = f (q.corner N) :=
  Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun a _ ha => (ha (q.eq_corner a)).elim

def piece (v : q.Va N) := (q.box v.1).clip (tile N v.2)

lemma range (v : q.Va N) : v.2.val ∈ rangeTiles N (q.box v.1) :=
  cuts_sub _ v.2.property

lemma addrOn (v : q.Va N) : AddrOn q.D v.2.val :=
  addrOn_range (q.on_box _) (q.range v)

lemma piece_le (hN : 0 < N) (v : q.Va N) : q.piece v ≤ q.box v.1 :=
  clip_tile_le hN (q.range v)

def tag (v : q.Va N) : Ctx z I K :=
  match v.1 with
  | .inl _ => .box (q.piece v)
  | .inr i => .box (q.piece v) + Ctx.only (q.gate i).j (q.gate i).p.center

lemma on_tag (hN : 0 < N) (v : q.Va N) : (q.tag v).On q.D := by
  have h := Ctx.on_box ((q.on_box _).of_le (q.piece_le hN v)) (z:=z)
  unfold tag
  split
  · exact h
  · exact h.add (Ctx.on_only (Gate.hj _) _)

lemma tag_start (hN : 0 < N) : q.tag (q.start N) = Ctx.box (pointBox q.x) :=
  congrArg Ctx.box (Box.clip_self (le_tile_idx hN q.x))

def bunch (N) (S : Finset q.Packet) : Finset (q.Va N) := S.sigma fun _ => Finset.univ

def line (N) (f : Addr (Coord I K) → Addr (Coord I K)) (S : Finset q.Packet) (a) :=
  (q.bunch N S).filter (fun v => f v.2 = a)

def pins (S : Finset q.Pin) : Finset q.Packet := S.map .inl

inductive rules (N) : Finset (q.Va N) → Finset (q.Va N) → Prop
  | link (i S) (h : q.t.c.Link i S) (a) :
      rules N (q.line N id {.inl i} a) (q.line N id (q.pins S) a)
  | leaf (i a) : rules N
      (q.line N (row (q.gate i).j) {.inl (q.leafPin i)} a)
      (q.line N (row (q.gate i).j) {.inr i} a)

/-- Actual cut during possibility test. `H` is the small positive head box.
For a pin just the clipped assigned box (for the head, H in the floor cell).
For a leaf input, rail clipped in this cell and pushed. -/
def place (H F : Box (Coord I K)) : q.Va N → m.Patch :=
  let d := s.scene q.D F
  fun
    | ⟨.inl i,a⟩ => d.W ((q.t.bind q.e H i).clip (tile N a))
    | ⟨.inr i,a⟩ => d.push (d.tick (q.gate i).j (q.gate i).p) (d.W (q.piece ⟨.inr i,a⟩))

variable {H F : Box (Coord I K)} {x : q.Pin → m.M}

lemma place_start (fit : H ≤ tile N (idx N q.x)) :
    q.place H F (q.start N) = (s.scene q.D F).W H :=
  congrArg (s.scene q.D F).W (Box.clip_self fit)

lemma place_rest {v : q.Va N} (hne : v ≠ q.start N) :
    q.place H F v = (s.scene q.D F).read (q.tag v) := by
  rcases v with ⟨i|i,a⟩
  · cases i with
    | head =>
      obtain rfl := q.eq_corner a
      exact (hne rfl).elim
    | error | node =>
      exact (Dial.read_box _ _).symm
  · dsimp only [place]
    rw [← Dial.read_box,Dial.push_tick_read _ (q.gate i).hj]
    rfl

lemma padded (hN : 0 < N) (fit : H ≤ tile N (idx N q.x))
    {δ} (hδ : 0 ≤ δ) (hle : H ≤ pointBox q.x + Box.ball δ) (v : q.Va N) :
    q.place H (.cube δ) v ≤ s.space (q.tag v + .box (.ball δ)) := by
  have h := q.on_tag hN v
  by_cases e : v = q.start N
  · subst v
    rw [q.place_start fit, ← Dial.read_box]
    apply s.spectator h hδ
    rw [q.tag_start hN,← Ctx.box_add,Ctx.box_le_box]
    exact hle
  · rw [q.place_rest e]
    exact s.spectator_self h hδ

def readPin : q.Packet → q.Pin := Sum.elim id q.leafPin

lemma split_pin (hN : 0 < N) (fit : H ≤ tile N (idx N q.x))
    (hx : ∀ i, x i ∈ (s.scene q.D F).W (q.t.bind q.e H i))
    (hl : ∀ i, x (q.leafPin i) ∈ (s.scene q.D F).step (q.gate i) q.e) :
    ∃ y : q.Va N → m.M, (∀ v, y v ∈ q.place H F v) ∧
      ∀ k, ∑ a, y ⟨k,a⟩ = x (q.readPin k) := by
  let d := s.scene q.D F
  have h (k) :
      x (q.readPin k) ∈ Finset.univ.sup (fun a : q.Cell N k => q.place H F ⟨k,a⟩) := by
    rcases k with i | i
    · refine le_iff_mem.mp ?_ (hx i)
      cases i with
      | head =>
        refine le_trans (q.place_start fit).ge ?_
        exact Finset.le_sup (f:=fun a => q.place H F ⟨q.head,a⟩) (Finset.mem_univ _)
      | error | node =>
        exact d.split_cuts hN _
    · refine le_iff_mem.mp ?_ (hl i)
      rw [Dial.step_push]
      refine (d.push_mono _ (d.split_cuts hN _)).trans_eq ?_
      rw [Gauge.push_sup₀]
      rfl
  choose y hy hsig using fun k => (mem_finset_sup ..).mp (h k)
  exact ⟨fun v => y v.1 v.2, fun _ => hy _ _ (Finset.mem_univ _), hsig⟩

def band (N) (j : Coord I K) (a) :=
  (tile N a).put j (patch q.D (q.n+q.e) j)

lemma pin_tile (i) (a : q.Cell N (.inl i)) :
    q.place H F ⟨.inl i,a⟩ ≤ (s.scene q.D F).W (tile N a) :=
  Board.W_mono _ Box.clip_le

lemma pin_band (hN : 0 < N) (i) (a : q.Cell N (.inl (q.leafPin i))) :
    let j := (q.gate i).j
    q.place H F ⟨.inl (q.leafPin i),a⟩ ≤ (s.scene q.D F).W (q.band N j (row j a)) := by
  intro j
  apply Board.W_mono
  intro k
  rcases eq_or_ne k j with rfl|ne
  · rw [band,Box.put_same]
    exact q.piece_le hN ⟨_,a⟩ j
  · rw [band,Box.put_other ne,tile_apply,row_other ne]
    exact Box.clip_le k

lemma leaf_band (hN : 0 < N) (i) (a : q.Cell N (.inr i)) :
    let j := (q.gate i).j
    q.place H F ⟨.inr i,a⟩ ≤ (s.scene q.D F).W (q.band N j (row j a)) := by
  intro j
  let v : q.Va N := ⟨_,a⟩
  refine le_trans ((s.scene q.D F).bound_tick (q.gate i).hj _ (q.piece v)) (Board.W_mono _ ?_)
  intro k
  rcases eq_or_ne k j with rfl|ne
  · rw [band,Box.put_same]
    exact ((add_le_add (q.piece_le hN v) le_rfl).trans
      ((q.gate i).rail_le (by positivity) q.he.le)) j
  · rw [band,Box.put_other ne,tile_apply,row_other ne,Pi.add_apply,Box.only_other ne,add_zero]
    exact Box.clip_le k

lemma satisfies (hN : 0 < N) (hx : q.t.c.Linked x)
    {y : q.Va N → m.M} (hy : ∀ v, y v ∈ q.place H F v)
    (hs : ∀ k, ∑ a, y ⟨k,a⟩ = x (q.readPin k)) : Satisfies (q.rules N) y := by
  let d := s.scene q.D F
  have total (S) : ∑ v ∈ q.bunch N S, y v = ∑ k ∈ S, x (q.readPin k) := by
    simp only [bunch,Finset.sum_sigma,hs]
  intro L R h
  cases h with
  | link i S hi a =>
    unfold line
    refine d.sum_color (fun v : q.Va N => v.2.val) (tile N) ?_ ?_ ?_ a
    · intro u v h
      obtain ⟨j,hj,hn⟩ := (q.addrOn u).exists_ne (q.addrOn v) h
      exact d.sep_cells hj hn rfl rfl
    · rintro ⟨k|k,b⟩ h
      · exact le_iff_mem.mp (q.pin_tile k b) (hy _)
      · simp [bunch,pins] at h
    · rw [total,total,pins,Finset.sum_map,Finset.sum_singleton]
      exact hx _ _ hi
  | leaf i a =>
    let j := (q.gate i).j
    unfold line
    refine d.sum_color (fun v : q.Va N => row j v.2) (q.band N j) ?_ ?_ ?_ a
    · intro u v h
      obtain ⟨k,hk,hn⟩ := ((q.addrOn u).row _).exists_ne ((q.addrOn v).row _) h
      have ne : k ≠ j := by rintro rfl; simp at hn
      exact d.sep_cells hk hn (Box.put_other ne) (Box.put_other ne)
    · rintro ⟨k,b⟩ h
      refine le_iff_mem.mp ?_ (hy _)
      simp [bunch] at h
      rcases h with rfl|rfl
      · exact q.pin_band hN i b
      · exact q.leaf_band hN i b
    · rw [total,total,Finset.sum_singleton,Finset.sum_singleton]
      rfl

lemma possible (hN : 0 < N) : Possible (s.pad q.tag) (q.rules N) (q.start N) := by
  refine possible_of_all fun δ hδ => ?_
  obtain ⟨T,hT,r,hr,hin⟩ := q.here.fits
  obtain ⟨u,hu,hule,hcell⟩ := pad_le_tile hN q.x _ (lt_min hr hδ)
  let H := patch q.D u + pointBox q.x
  have ht : H ≤ T := by
    unfold H
    rw [add_comm]
    exact (add_le_add le_rfl (patch_mono (le_min_iff.mp hule).1)).trans hin
  have hp : patch q.D u ≤ Box.cube u := by
    intro i; by_cases hi : i ∈ q.D
    · simp [hi]
    · rw [patch_off hi]
      exact ⟨le_rfl,le_max_right ..⟩
  have fit : H ≤ tile N (idx N q.x) := (add_le_add hp le_rfl).trans hcell
  have hle : H ≤ pointBox q.x + Box.ball δ := by
    rw [add_comm]
    exact add_le_add (hp.trans ((Box.cube_le_ball hu.le).trans (Box.ball_mono hu.le
      (le_min_iff.mp hule).2))) le_rfl

  have ne : s.spaceAt q.t q.e q.E H (.cube 1) ≠ ⊥ := by
    let d := s.stage q.D
    have pos : 0 < d.size (d.W H) := by
      rw [d.size_W,s.density_stage,one_mul,Box.volOn_add_pointBox,patch_vol hu.le]
      positivity
    have he : s.spaceAt q.t q.e q.E H (.cube 1) = d.W H := inf_eq_left.mpr
      ((d.W_mono (ht.trans ((s.targets q.toTake).target_sub hT))).trans q.cover)
    rw [he]
    exact fun h => pos.ne' (h ▸ d.size_bot)

  obtain ⟨x,hx,hl,he,hn⟩ := s.feasible (by positivity) q.he.le ne hδ
  obtain ⟨y,hy,hs⟩ := q.split_pin hN fit hx hl
  refine ⟨y,fun v => le_iff_mem.mp (q.padded hN fit hδ.le hle v) (hy v),
    q.satisfies hN he hy hs, ne_of_eq_of_ne ?_ hn⟩
  have := hs q.head
  rw [q.head_sum] at this
  exact this

structure Resolution (N) where
  x : q.Va N → s.A
  fits : ∀ v, s.Fits (x v) (q.tag v)
  sat : Satisfies (q.rules N) x
  anchor : IsUnit (x (q.start N))

theorem resolve (hN : 0 < N) : Nonempty (q.Resolution N) := by
  obtain ⟨x,hx,hs,h⟩ := s.witness.solve (q.possible hN)
  refine ⟨x,hx,hs,h.unit (hx _) ?_⟩
  rw [q.tag_start hN]
  exact Ctx.flat_pointBox _

end Master.Request

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
