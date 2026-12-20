module
public import OAI.NumberTheory.EllipticRank.Rebase.Etch
public import OAI.NumberTheory.EllipticRank.Rebase.Basin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

@[implicit_reducible] def printing : Printing b.sheets where
  permit := z.permit
  Y := b.hot
  legal_Y := b.legal_hot
  Y₂ := b.hot₂
  legal_Y₂ := b.legal_hot₂
  Lens := b.lens
  legal_Lens := b.legal_lens
  tray := b.basin
  legal_tray := b.legal_basin
  pour := b.spill
  legal_pour := b.legal_spill
  cost := b.flood
  legal_cost := b.legal_flood
  vx := b.etch_vx
  legal_vx := b.legal_etch_vx
  vy := b.etch_vy
  legal_vy := b.legal_etch_vy
  vy₂ := b.etch_vy₂
  legal_vy₂ := b.legal_etch_vy₂
  ev := b.etch_ev
  legal_ev := b.legal_etch_ev
  br := b.etch_br
  legal_br := b.legal_etch_br
  res := b.etch_res
  legal_res := b.legal_etch_res
  rad := b.etch_rad
  legal_rad := b.legal_etch_rad
  ey := b.etch_ey
  legal_ey := b.legal_etch_ey
  resY := b.etch_resY
  legal_resY := b.legal_etch_resY
  radY := b.etch_radY
  legal_radY := b.legal_etch_radY
  fly := b.etch_fly
  legal_fly := b.legal_etch_fly
  ey₂ := b.etch_ey₂
  legal_ey₂ := b.legal_etch_ey₂
  ver₂ := b.etch_ver₂
  legal_ver₂ := b.legal_etch_ver₂
  res₂ := b.etch_res₂
  legal_res₂ := b.legal_etch_res₂
  cut := b.etch_cut
  legal_cut := b.legal_etch_cut
  arc := b.etch_arc
  legal_arc := b.legal_etch_arc
  lo := b.etch_lo
  legal_lo := b.legal_etch_lo
  hi := b.etch_hi
  legal_hi := b.legal_etch_hi
  focus := b.etch_focus
  legal_focus := b.legal_etch_focus
  beam := b.etch_beam
  legal_beam := b.legal_etch_beam

/-- Rebased system. -/
abbrev paper : Plates false := ⟨b.sheets,b.printing⟩

theorem sends_vx {x y A} (hj : b.paper.Pass x y A) :
    Sends (b.rx x) (b.rx y) (z.vx x y A) (b.paper.vx x y A) := by
  change Sends (b.rx x) (b.rx y) (z.vx x y A) (b.etch_vx x y A)
  unfold etch_vx
  exact etch_spec (b.hatch hj)

theorem sends_vy {p x y A} (hp : z.Has p) (hj : b.paper.Pass x y A) :
    Sends (b.rf x p) (b.rf y p) (z.vy p x y A) (b.paper.vy p x y A) := by
  change Sends (b.rf x p) (b.rf y p) (z.vy p x y A) (b.etch_vy p x y A)
  unfold etch_vy
  exact etch_spec ⟨hp, b.hatch hj⟩

theorem sends_vy₂ {p x y A} (hp : z.Has p) (hj : b.paper.Pass x y A) :
    Sends (b.rf₂ x p) (b.rf₂ y p) (z.vy₂ p x y A) (b.paper.vy₂ p x y A) := by
  change Sends (b.rf₂ x p) (b.rf₂ y p) (z.vy₂ p x y A) (b.etch_vy₂ p x y A)
  unfold etch_vy₂
  exact etch_spec ⟨hp, b.hatch hj⟩

theorem sends_ev {s x} (hs : z.Live s) (hx : b.paper.Width x) :
    Sends (b.rx x) (b.rx s.mu) (z.ev s x) (b.paper.ev s x) := by
  change Sends (b.rx x) (b.rx s.mu) (z.ev s x) (b.etch_ev s x)
  unfold etch_ev
  exact etch_spec ⟨hs, b.slim hx⟩

theorem sends_br {s A} (hs : z.Live s) (hd : b.paper.CheapB A) :
    Sends (b.rx s.mu) (b.rx s.mu) (z.br s A) (b.paper.br s A) := by
  change Sends (b.rx s.mu) (b.rx s.mu) (z.br s A) (b.etch_br s A)
  unfold etch_br
  exact etch_spec ⟨hs, b.listB hd⟩

theorem sends_res {s t} (hs : z.Live s) (ht : t ≤ s) :
    Sends (b.rx s.mu) (b.rx t.mu) (z.res s t) (b.paper.res s t) := by
  change Sends (b.rx s.mu) (b.rx t.mu) (z.res s t) (b.etch_res s t)
  unfold etch_res
  exact etch_spec ⟨hs, ht⟩

theorem sends_rad {s} (hs : z.Live s) (r) :
    Sends (b.rx s.mu) (b.rx s.mu) (z.rad s r) (b.paper.rad s r) := by
  change Sends (b.rx s.mu) (b.rx s.mu) (z.rad s r) (b.etch_rad s r)
  unfold etch_rad
  exact etch_spec hs

theorem sends_ey {s p x} (hs : z.Live s) (hp : z.Has p) (hx : b.paper.Width x) :
    Sends (b.rf x p) (b.ry s p .canon) (z.ey s p x) (b.paper.ey s p x) := by
  change Sends (b.rf x p) (b.ry s p .canon) (z.ey s p x) (b.etch_ey s p x)
  unfold etch_ey
  exact etch_spec ⟨hs, hp, b.slim hx⟩

theorem sends_resY {s t p m} (hs : z.Live s) (hp : z.Has p) (ht : t ≤ s) (hm : b.paper.Valid m) :
    Sends (b.ry s p m) (b.ry t p m) (z.resY s t p m) (b.paper.resY s t p m) := by
  change Sends (b.ry s p m) (b.ry t p m) (z.resY s t p m) (b.etch_resY s t p m)
  unfold etch_resY
  exact etch_spec ⟨hs, hp, ht, b.board hm⟩

theorem sends_radY {s p m} (hs : z.Live s) (hp : z.Has p) (hm : b.paper.Valid m) (r) :
    Sends (b.ry s p m) (b.ry s p m) (z.radY s p m r) (b.paper.radY s p m r) := by
  change Sends (b.ry s p m) (b.ry s p m) (z.radY s p m r) (b.etch_radY s p m r)
  unfold etch_radY
  exact etch_spec ⟨hs, hp, b.board hm⟩

theorem sends_fly {s p m n A} (hs : z.Live s) (hp : z.Has p) (hm : b.paper.Valid m)
    (hn : b.paper.Valid n) (hf : z.Flies s p m n A) :
    Sends (b.ry s p m) (b.ry s p n) (z.fly s p m n A) (b.paper.fly s p m n A) := by
  change Sends (b.ry s p m) (b.ry s p n) (z.fly s p m n A) (b.etch_fly s p m n A)
  unfold etch_fly
  exact etch_spec ⟨hs, hp, b.board hm, b.board hn, hf⟩

theorem sends_ey₂ {s p x} (hs : z.Live s) (hp : z.Has p) (hx : b.paper.Width x) :
    Sends (b.rf₂ x p) (b.ry₂ s p) (z.ey₂ s p x) (b.paper.ey₂ s p x) := by
  change Sends (b.rf₂ x p) (b.ry₂ s p) (z.ey₂ s p x) (b.etch_ey₂ s p x)
  unfold etch_ey₂
  exact etch_spec ⟨hs, hp, b.slim hx⟩

theorem sends_ver₂ {s p A} (hs : z.Live s) (hp : z.Has p) (ho : z.OK A) :
    Sends (b.ry₂ s p) (b.ry₂ s p) (z.ver₂ s p A) (b.paper.ver₂ s p A) := by
  change Sends (b.ry₂ s p) (b.ry₂ s p) (z.ver₂ s p A) (b.etch_ver₂ s p A)
  unfold etch_ver₂
  exact etch_spec ⟨hs, hp, ho⟩

theorem sends_res₂ {s t p} (hs : z.Live s) (hp : z.Has p) (ht : t ≤ s) :
    Sends (b.ry₂ s p) (b.ry₂ t p) (z.res₂ s t p) (b.paper.res₂ s t p) := by
  change Sends (b.ry₂ s p) (b.ry₂ t p) (z.res₂ s t p) (b.etch_res₂ s t p)
  unfold etch_res₂
  exact etch_spec ⟨hs, hp, ht⟩

theorem sends_cut {p x y} (hp : z.Has p) (hx : b.paper.Width x) (hy : b.paper.Width y)
    (hk : y ≤ₐ[b.paper.sharp.v] x) :
    Sends (b.rf x p) (b.rf y p) (z.cut p x y) (b.paper.cut p x y) := by
  change Sends (b.rf x p) (b.rf y p) (z.cut p x y) (b.etch_cut p x y)
  unfold etch_cut
  exact etch_spec ⟨hp, b.slim hx, b.slim hy, b.near hk⟩

theorem sends_arc {p x a} (hp : z.Has p) (hx : b.paper.Width x) (ha : 0 < (a : ℝˢ)) (r) :
    Sends (b.rf x p) (b.rf x p) (z.arc p x a r) (b.paper.arc p x a r) := by
  change Sends (b.rf x p) (b.rf x p) (z.arc p x a r) (b.etch_arc p x a r)
  unfold etch_arc
  exact etch_spec ⟨hp, b.slim hx, ha⟩

theorem sends_lo {s t p} (hw : z.Wraps s t p) :
    Sends (b.ry s p .canon) (b.rl s t p) (z.lo s t p) (b.paper.lo s t p) := by
  change Sends (b.ry s p .canon) (b.rl s t p) (z.lo s t p) (b.etch_lo s t p)
  unfold etch_lo
  exact etch_spec hw

theorem sends_hi {s t p} (hw : z.Wraps s t p) :
    Sends (b.ry t p .canon) (b.rl s t p) (z.hi s t p) (b.paper.hi s t p) := by
  change Sends (b.ry t p .canon) (b.rl s t p) (z.hi s t p) (b.etch_hi s t p)
  unfold etch_hi
  exact etch_spec hw

theorem sends_focus {s t r u p} (hsight : z.Sight s t r u p) :
    Sends (b.rl s t p) (b.rl r u p) (z.focus s t r u p) (b.paper.focus s t r u p) := by
  change Sends (b.rl s t p) (b.rl r u p) (z.focus s t r u p) (b.etch_focus s t r u p)
  unfold etch_focus
  exact etch_spec hsight

theorem sends_beam {s t p A B} (hbeam : z.Shines s t p A B) :
    Sends (b.rl s t p) (b.rl s t p) (z.beam s t p A B) (b.paper.beam s t p A B) := by
  change Sends (b.rl s t p) (b.rl s t p) (z.beam s t p A B) (b.etch_beam s t p A B)
  unfold etch_beam
  exact etch_spec hbeam

theorem port {s p q m} (hs : z.Live s) (hp : z.Has p)
    (hq : b.paper.Seat q) (hm : b.paper.Valid m) :
    Ported (b.ry₂ s p) (b.ry s p m) (z.pour s p q m) (b.paper.pour s p q m) := by
  have i := b.pour_port hs hp q m
  rw [b.allot_eq hq hm] at i
  exact i

end Span

end OAI.NumberTheory.RankCircuits.Square
