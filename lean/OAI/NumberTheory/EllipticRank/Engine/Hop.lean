module
public import OAI.NumberTheory.EllipticRank.Engine.Live

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}
variable {i j : Owner s} {D E : Board s}
variable {x y : Expr a} {r : Sensor a} {d : ℝˢ}

variable (d)

theorem clk_cancel (z : Store s) : clk d (clk (-d) z) = z := by
  rw [← Socket.comp_apply,clk_clk,add_neg_cancel,clk_zero,Socket.id_apply]

theorem clk_in (z : Store s) (h : z ∈ D.area) : clk d z ∈ (D.tick d).area := by
  rw [mem_board,clk_owner,Board.mem_tick]
  exact ⟨_,mem_board.mp h,rfl⟩

theorem Board.Closed.tick (c : D.Closed) : (D.tick d).Closed := by
  intro _ m
  obtain ⟨i,v,rfl⟩ := (Board.mem_tick ..).mp m
  rw [Owner.parents_tick]
  exact tick_mono _ (c _ v)

theorem Guard.tick_mono (l : g ≤ h) : g.tick d ≤ h.tick d :=
  sup_eq_right.mp (by rw [← sup_tick,sup_eq_right.mpr l])

private theorem jobs_le (D : Board s) : (D.tick d).jobs ≤ D.jobs.tick d := by
  intro c m
  obtain ⟨i,v,w⟩ := Board.mem_jobs.mp m
  obtain ⟨j,n,rfl⟩ := (Board.mem_tick ..).mp v
  rw [Owner.job_tick] at w
  exact Guard.tick_mono d (Board.le_jobs n) w

theorem Board.jobs_tick (D : Board s) : (D.tick d).jobs = D.jobs.tick d := by
  refine le_antisymm (jobs_le ..) ?_
  simpa [Board.tick_tick,Guard.tick_tick] using Guard.tick_mono d (jobs_le (-d) (D.tick d))

theorem Owner.local_tick (j : Owner s) : (j.tick d).localJob = j.localJob.tick d := by
  have e : cut (j.tick d).area * post (clk d) d = post (clk d) d * cut j.area := by
    refine Op.ext _ _ fun _ z => ?_
    ext k t i
    obtain ⟨i,rfl⟩ : ∃ i', clk d i' = i := ⟨_,clk_cancel d i⟩
    classical
    simp [Expr.row_cut,(Owner.tick_inj d).eq_iff]
  unfold localJob
  rw [job_tick]
  unfold Guard.tick Guard.move
  rw [Guard.load_shift,← Op.mul_load,e,Op.mul_load]

variable {d}

theorem Budget.Ok.tick (hg : B.Ok g) (md : G.Mod d) : B.Ok (g.tick d) :=
  hg.move _ md

theorem Budget.Good.hop (hx : B.Good x) (md : G.Mod d) : B.Good (hop d ⋆ₑ x) :=
  hx.post _ md

namespace Market

theorem tick (M : Market B) (hg : B.Ok g) (md : G.Mod d) : M.cost (g.tick d) = M.cost g :=
  M.move hg _ md

theorem Valid.tick (p : M.Valid o D) (md : G.Mod d) : M.Valid o (D.tick d) := by
  refine ⟨light_of_card p.light (Board.tick_card ..),p.closed.tick d,?_⟩
  intro _ m
  obtain ⟨j,v,rfl⟩ := (Board.mem_tick ..).mp m
  change Owner s at j
  have c := p.cert v
  have ok := (p.down c.closed (p.closed _ v)).ok
  constructor
  · rw [Owner.parents_tick]; exact c.closed.tick d
  · rw [Owner.parents_tick]
    intro _ h
    obtain ⟨i,m,rfl⟩ := (Board.mem_tick ..).mp h
    simpa using c.lower i m
  · rw [Owner.job_tick]; exact c.ok.tick md
  · rw [Owner.job_tick,
      show (j.tick d).cluster = j.cluster.tick d by simp [Owner.cluster,Owner.parents_tick]]
    exact (c.place.posted (clk d) d (clk_in d)).shift d
  · rw [Owner.parents_tick,Owner.job_tick,Owner.local_tick,Board.jobs_tick]
    have s : B.Ok j.localJob := c.ok.cut _
    unfold delta
    rw [← Guard.sup_tick,M.tick (ok.sup c.ok) md,M.tick ok md,M.tick s md]
    exact c.fee

theorem Silent.tick (p : M.Silent o g) (md : G.Mod d) : M.Silent o (g.tick d) := by
  obtain ⟨_,v,h⟩ := p
  exact ⟨_,v.tick md,by rw [Board.jobs_tick]; exact h.move (clk d) md⟩

theorem silent_tick (md : G.Mod d) : M.Silent o (g.tick d) ↔ M.Silent o g :=
  ⟨fun p => by simpa [Guard.tick_tick] using p.tick md.neg,fun p => p.tick md⟩

theorem Live.hop (p : M.Live o x) (md : G.Mod d) : M.Live o (hop d ⋆ₑ x) :=
  let ⟨_,v,h⟩ := p.cover
  ⟨p.good.hop md,_,v.tick md,h.posted _ _ (clk_in d)⟩

theorem Ready.tick {i} (w : M.Ready o i) (md : G.Mod d) : M.Ready o ((clk d).comp i) := by
  obtain ⟨_,v,h⟩ := w
  refine ⟨_,v.tick md,?_⟩
  intro _ m
  obtain ⟨_,rfl⟩ := Socket.mem_range _ |>.mp m
  rw [Socket.comp_apply]; exact clk_in _ _ (h (i.mem _))
