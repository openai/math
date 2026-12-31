module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Fuel
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

open Filter

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
variable {E : Type} [AddCommGroup E] [Module R E]
variable (t : Bar P S B) (g : t.Wind)
variable (X : Twist P S → Submodule R E) (M : Twist P S → Submodule R V)

local notation "D" => Twist P S

/-- Generated from null lower twists. -/
def Generated (d : D) : Prop :=
  ∀ N : Submodule R V, (∀ e, t.Null e → e ≤ d → M e ≤ N) → M d ≤ N

variable {t M g X}

namespace Start

variable (h : Start g X M)

include h

lemma meets (r : Pair) {p q} (pq : t.Arms p q) :
    Meet M (stitch r p) (stitch r q) :=
  h.meet _ _ (h.toSeed.sat_stitch_meet r pq)

/-- Tiny arm choice synchronized with any finite list of division demands (via eventually). -/
lemma tiny (r : Pair) (s : S) (a : g.Pin) {Rdy : B → Prop}
    (hi : ∀ᶠ ε in g.tiny, Rdy ε) :
    ∃ ε p u, Rdy ε ∧ ε ≤ g.cap ∧ 0 ≤ p ∧ p ∈ t.null ∧ t.bed.mass (turn p) ≤ ε ∧
      t.Piece s p u ∧ Meet M (mark r.i a.1) (stitch r u) := by
  obtain ⟨ε,⟨cap,b,b0,bs,bε⟩,hε⟩ := ((g.right s).and_eventually hi).exists
  obtain ⟨p,q,u,v,pq,hu,-,mass⟩ := h.ok.exchange b0 bs
  have ha := g.positive a.2
  refine ⟨ε,p,u,hε,cap,pq.lp,pq.np,?_,hu,?_⟩
  · have up := h.ok.bed.charges_mono (show p ≤ p+q from le_add_of_nonneg_right pq.lq)
    exact up.2.trans (mass.2.trans bε)
  · have m := h.toSeed.sat_meet (mark_nonneg.mpr ha) (stitch_nonneg.mpr pq.lp)
      (t.null_mark _ _) ((t.null_stitch ..).mpr pq.np) (h.cross r ha pq.lp pq.np)
    exact (h.meet _ _ m).shrink h.rise le_rfl (stitch_le_stitch.mpr hu.le)

omit [IsOrderedAddMonoid B] in
/-- Divide modulo a pin, paying only a subarm. -/
lemma thin {d c p u : D} {x} (hx : x ∈ two M (d+c) c p) (up : u ≤ p) :
    ∃ y ∈ M d, ∃ z ∈ M (d+c-u), y+z=x := by
  obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp hx
  exact ⟨y,by simpa using hy,z,h.rise (sub_le_sub_left up _) hz,e⟩

lemma split_pin {o d : D} {r : Pair} {p q u v}
    (ready : ∀ e, t.Older d r e → Dies g M (e+o))
    (pq : t.Arms p q) (hu : t.Piece (d.2 r) p u) (hv : t.Piece (d.2 r) q v)
    {x} (hx : x ∈ M (d+o)) :
    ∃ a : g.Pin, ∃ y ∈ M (d - stitch r u + o + mark r.i a.1),
      ∃ z ∈ M (d - stitch r v + o + mark r.i a.1), y+z=x := by
  let sp := stitch (P := P) r p
  let sq := stitch (P := P) r q
  let su := stitch (P := P) r u
  let sv := stitch (P := P) r v
  have old : t.Older d r (d - su + sp) := by
    rw [show d-su+sp=d-(su-sp) by abel, show su-sp=stitch r (u-p) by rw [map_sub]]
    apply older_sub
    rw [sub_right_comm]
    exact t.null.sub_mem hu.packet pq.np
  have up : su ≤ sp := stitch_le_stitch.mpr hu.le
  have k := ready _ old r p q pq r.i (by simp) x (h.rise (balance up (by abel)) hx)
  have := g.pins
  obtain ⟨a,ha⟩ := k.exists
  let c := mark (S := S) r.i a.1
  change x ∈ two M (d-su+sp+o+c) sp sq at ha
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp ha
  rw [show d-su+sp+o+c-sp=d-su+o+c by abel] at hy
  refine ⟨a,y,hy,z,?_,rfl⟩
  have vu : sv ≤ sq := stitch_le_stitch.mpr hv.le
  have yc : 0 ≤ c := mark_nonneg.mpr (g.positive a.2)
  have u0 : 0 ≤ su := stitch_nonneg.mpr hu.nonneg
  suffices z ∈ M (d+o+c-sq) from
    h.rise (show _ ≤ d-sv+o+c from balance vu (by abel)) this
  have m : Meet M sp sq := h.meets r pq
  refine m _ ⟨h.rise (balance u0 (by abel)) hz,?_⟩
  rw [sub_add_cancel]
  have xx := h.rise (le_add_of_nonneg_right yc) hx
  exact (M _).add_mem_iff_right (h.rise (balance u0 (by abel)) hy) |>.mp xx

lemma chips {o d : D} {r : Pair}
    (ready : ∀ e, t.Older d r e → Dies g M (e+o) ∧ Divides g M (e+o))
    {N : Submodule R V}
    (old : ∀ e, t.Older d r e → e ≤ d → M (e+o) ≤ N) :
    M (d+o) ≤ N := by
  intro x hx
  obtain ⟨p,q,u,v,pq,hu,hv⟩ := h.ok.arms (d.2 r)
  obtain ⟨a,y,hy,z,hz,rfl⟩ := h.split_pin (fun e he => (ready e he).1) pq hu hv hx
  let c := mark (S := S) r.i a.1
  let du := d - stitch r u
  let dv := d - stitch r v
  have ou : t.Older d r du := older_sub hu.packet
  have ov : t.Older d r dv := older_sub hv.packet
  have ev (e) (oe : t.Older d r e) : Divides g M (e+o+c) := by
    rw [add_right_comm]
    exact (ready (e+c) (oe.congr (by simp [c]))).2
  obtain ⟨ε,p',w,⟨divU,divV⟩,cap,n0,np',m,hw,mw⟩ :=
    h.tiny r (d.2 r) a ((ev du ou r a y hy).and (ev dv ov r a z hz))
  let sw := stitch (P := P) r w
  have wp : sw ≤ stitch r p' := stitch_le_stitch.mpr hw.le
  obtain ⟨y₀,h0,y₁,h1,rfl⟩ := h.thin (divU cap p' n0 np' m) wp
  obtain ⟨z₀,k0,z₁,k1,rfl⟩ := h.thin (divV cap p' n0 np' m) wp
  rw [add_add_add_comm] at hx ⊢
  have ud : du ≤ d := sub_le_self _ (stitch_nonneg.mpr hu.nonneg)
  have vd : dv ≤ d := sub_le_self _ (stitch_nonneg.mpr hv.nonneg)
  have wd : d-sw ≤ d := sub_le_self _ (stitch_nonneg.mpr hw.nonneg)
  refine N.add_mem (N.add_mem (old _ ou ud h0) (old _ ov vd k0))
    (old _ (older_sub hw.packet) wd ?_)
  change Meet M c sw at mw
  refine mw _ ⟨(M _).add_mem ?_ ?_,?_⟩
  · exact h.rise (balance ud (by abel)) h1
  · exact h.rise (balance vd (by abel)) k1
  · rw [show d-sw+o+sw=d+o by abel]
    exact ((M _).add_mem_iff_right ((M _).add_mem
      (h.rise (add_le_add_left ud o) h0)
      (h.rise (add_le_add_left vd o) k0))).mp hx

end Start

section
variable {ι : Type} (l : Filter ι) (N : ι → Submodule R V)

def evSubmodule : Submodule R V where
  carrier := {x | ∀ᶠ i in l, x ∈ N i}
  zero_mem' := Eventually.of_forall fun _ => (N _).zero_mem
  add_mem' := fun {_ _} hx hy => (Eventually.and hx hy).mono fun i hh => (N i).add_mem hh.1 hh.2
  smul_mem' := fun a _ hx => (Eventually.mono hx) fun i => (N i).smul_mem a

end

namespace Start

variable (h : Start g X M)
include h

lemma dies_of {d} (gen : t.Generated M d) : Dies g M d := by
  intro r p q pq i hi x hx
  let N (a : g.Pin) := two M (d + mark i a.1) (stitch r p) (stitch r q)
  change x ∈ evSubmodule atTop N
  refine gen _ ?_ hx
  intro e ne ed y hy
  exact (h.dies_null ne r p q pq i hi y hy).mono fun a =>
    fun ha => two_mono h.rise (add_le_add_left ed (mark i a.1)) _ _ ha

lemma divides_of {d} (gen : t.Generated M d) : Divides g M d := by
  intro r a x hx
  let N (ε : B) := ⨅ (_ : ε ≤ g.cap), ⨅ p ∈ {p | 0 ≤ p ∧ p ∈ t.null ∧ t.bed.mass (turn p) ≤ ε},
    two M d (mark r.i a.1) (stitch r p)
  suffices x ∈ evSubmodule g.tiny N by
    change ∀ᶠ ε in g.tiny, x ∈ N ε at this
    simpa [N, Submodule.mem_iInf] using this
  refine gen _ ?_ hx
  intro e ne ed y hy
  change ∀ᶠ ε in g.tiny, y ∈ N ε
  refine (h.div_null ne r a y hy).mono fun ε he => ?_
  simp [N, Submodule.mem_iInf]
  exact fun cap p hp np mp => two_mono h.rise ed _ _ (he cap p hp np mp)

theorem generated : ∀ d, t.Generated M d := by
  apply t.less_packets
  · exact fun d nd _ h => h d nd le_rfl
  intro d r ih N n
  rw [← add_zero d]
  apply h.chips (r := r)
  · intro e he
    rw [add_zero]
    exact ⟨h.dies_of (ih e he), h.divides_of (ih e he)⟩
  · intro e he ed
    rw [add_zero]
    exact ih e he N fun f nf fe => n f nf (fe.trans ed)

theorem dies (d : D) : Dies g M d := h.dies_of (h.generated d)

theorem divides (d : D) : Divides g M d := h.divides_of (h.generated d)

/-- Generated even by lower twists of any prescribed packet. -/
theorem generate_of_packet (d o : D) (N : Submodule R V)
    (hn : ∀ e, t.Null (e-o) → e ≤ d → M e ≤ N) : M d ≤ N := by
  suffices H : ∀ b, b+o ≤ d → M (b+o) ≤ N by simpa using H (d-o)
  apply t.less_packets
  · intro b nb bd
    exact hn _ (by simpa) bd
  intro b r ih bd
  exact h.chips (r := r) (fun _ _ => ⟨h.dies _, h.divides _⟩)
    (fun e he eb => ih e he ((add_le_add_left eb o).trans bd))

theorem cover_mark (i : ℕ) {a b : P} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ⊓ b = 0)
    (d : D) : M d ≤ two M d (mark i a) (mark i b) :=
  h.generated d _ fun e ne ed =>
    (h.toLift.cover_null h.toSource i ha hb hab e ne).trans (two_mono h.rise ed _ _)

/-- Release a guard from its arbitrary null enlargements. -/
theorem release (c : D) (N : D → Submodule R V) (mono : Monotone N)
    (hc : ∀ c', c ≤ c' → t.Null c' → ∀ d, t.Null d → M d ≤ N (d+c'))
    (d : D) : M d ≤ N (d+c) := by
  refine h.generate_of_packet d (d+c) _ fun e ne ed => ?_
  let c' := d+c-e
  have nc : t.Null c' := by
    simpa [c'] using t.null_zero.sub ne
  have cc : c ≤ c' := balance ed (by unfold c'; abel)
  exact h.generated e _ fun f nf fe =>
    (hc c' cc nc f nf).trans (mono (balance fe (by unfold c'; abel)))

end Start
end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
