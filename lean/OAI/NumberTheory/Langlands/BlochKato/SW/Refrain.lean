module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Sockets
public import OAI.NumberTheory.Langlands.BlochKato.SW.Slate.Encore

/-!
# Paying from ordinary pulls

Player rows use the two cables of their seat. Assuming their
Gram and first coefficient are as prescribed, prove the pay
identities with ordinary response pulls.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

/-- Two cable row coefficients. -/
structure Duet (n : ℕ) where
  l : Box n
  r : Box n

namespace Duet

variable {T : Type} {n : ℕ} (D E : Duet n)

def row (s : T) : Matrix (Sq n) (ReelIx n T) ℂ :=
  D.l * socket n (s,false) + D.r * socket n (s,true)

variable [Fintype T]

lemma pair (s t : T) : D.row s * (E.row t)ᴴ =
    if s = t then D.l * E.lᴴ + D.r * E.rᴴ else 0 := by
  rw [← cut_one_mid]
  simp only [row, cut_add_left, cut_add_right, cut_left, cut_right, socket_cut]
  by_cases h : s = t <;> simp [h]

end Duet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B}

namespace Badge
variable (b : Badge H)

abbrev g := b.seat.glow B b.y
abbrev σ := b.seat.σ
def α := b.g * b.σ / b.m

lemma g_pos : 0 < b.g := b.seat.glow_pos ..

lemma σ_pos (h : H.Sound) : 0 < b.σ := (h.seat b.index).pos

lemma m_pos (h : H.Sound) : 0 < (b.m : ℝ) := by exact_mod_cast h.gear.m b.seat.patch

lemma α_pos (h : H.Sound) : 0 < b.α := div_pos (mul_pos b.g_pos (b.σ_pos h)) (b.m_pos h)

lemma α_sq (h : H.Sound) : b.weight * b.α ^ 2 = 1 := by
  have := b.g_pos
  have := b.σ_pos h
  have := b.m_pos h
  change (b.m / (b.σ * b.g)) ^ 2 * (b.g * b.σ / b.m)^2 = 1
  field_simp

def row (D : Duet n) := D.row b.index

structure Proper (A : Box n) (u : ℝ) (D : Duet n) : Prop where
  left : D.l = b.α • A
  gram : D.l * D.lᴴ + D.r * D.rᴴ = u⁻¹ • 1

end Badge

variable [Fintype T] {p : Nat.Primes} {w : W.Dot p} {S : Shadow H W}

def Shadow.back (S : Shadow H W) (w : W.Dot p) (f : Fork) (j : Bool) :=
  f.mul (f.z j) • w.eval (W.gather S.R (f.ray j))

namespace Shadow.Valid

open Probability.Langlands

variable (v : S.Valid)
include v

lemma back (w : W.Dot p) (f : Fork) (j : Bool) :
    Tendsto (fun z => f.mul (f.z j) • W.gather S.R (f.ray j) z.1 z.2)
      w.f (𝓝 (S.back w f j)) := by
  exact tendsto_const_nhds.smul ((v.tight.calm_gather _).tendsto w)

variable (s : H.Sound) {b c : Badge H}
include s

lemma apart_point {i} {z : W.Ray p i} (D E : Duet n) (a) (k :
      (Touch W b.seat b.beam i z ∧ a ≠ b.beam) ∨
      (Touch W c.seat c.beam i z ∧ a ≠ c.beam)) :
    cut (b.row D) (W.atBeam S.R a i z).val (c.row E) = 0 := by
  have e (j l) : segment (W.atBeam S.R a i z).val (b.index,j) (c.index,l) = 0 :=
    (v.shape ..).zero _ _ (k.imp
      (fun h hx => h.2 ((s.seat _).touch_unique hx h.1))
      (fun h hx => h.2 ((s.seat _).touch_unique hx h.1)))
  simp only [Badge.row,Duet.row,cut_add_left,cut_add_right,cut_left,cut_right,
    socket_cut,e, Matrix.zero_mul, Matrix.mul_zero, add_zero]

lemma focus {i} {z : W.Ray p i} (hz : Touch W b.seat b.beam i z) (D E : Duet n) (x) :
    cut (b.row D) (W.gather S.R x i z).val (c.row E) =
      W.contact b.beam i z x • cut (b.row D) (W.atBeam S.R b.beam i z).val (c.row E) := by
  rw [v.tight.gather,Herm.val_sum,cut_sum_mid,Finset.sum_eq_single_of_mem _
      ((s.seat _).touch_mem hz)]
  · simp
  · intro a _ ha
    rw [Herm.val_smul,cut_smul_mid,v.apart_point s D E a (.inl ⟨hz,ha⟩),smul_zero]

omit s in
lemma cut_back (w : W.Dot p) (f : Fork) (j) (X Y : Matrix (Sq n) (ReelIx n T) ℂ) :
    Tendsto (fun z => cut X (f.mul (f.z j) • (W.gather S.R (f.ray j) z.1 z.2).val) Y)
      w.f (𝓝 (cut X (S.back w f j).val Y)) := by
  have cont : Continuous (fun r : Return n T => cut X r.val Y) := by fun_prop
  have t := (cont.tendsto (S.back w f j)).comp (v.back w f j)
  simpa only [Function.comp_def,Herm.val_smul] using t

lemma separate (hb : b.Present w) (hc : c.Present w) (ne : b.beam ≠ c.beam)
    (D E : Duet n) (f : Fork) (j) :
    cut (b.row D) (S.back w f j).val (c.row E) = 0 := by
  refine tendsto_nhds_unique (v.cut_back ..) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hb.life,hc.life] with _ bz cz
  rw [cut_smul_mid,v.focus s bz,v.apart_point s D E _ (.inr ⟨cz,ne⟩), smul_zero, smul_zero]

omit s in
lemma cut_diag (b : Badge H) (D : Duet n) (a i z) :
    cut (b.row D) (S.R a i z).val (b.row D) =
      H.temps a z b.index • (D.l * D.lᴴ + D.r * D.rᴴ) -
      b.seat.cost H.gear (a.y z) • cut D.l (S.leak.d b.index a i z) D.l := by
  simp only [Badge.row, Duet.row,cut_add_left,cut_add_right, ← cut_cut, socket_cut,
    (v.shape ..).diag, (v.shape ..).cross _ false true (by decide),
    (v.shape ..).cross _ true false (by decide)]
  simp [Badge.seat, smul_add]; abel

lemma diag {D A u} (hb : b.Present w) (d : b.Proper A u D) (ha : IsProj A)
    (f : Fork) (j) :
    cut (b.row D) (S.back w f j).val (b.row D) =
      b.factor f (f.z j) • ((b.τ / u) • 1 - A * b.d S.leak w * A) := by
  have e := (b.seat.continuous_cost H.gear).continuousAt.tendsto.comp hb.pitch
  have r : Continuous (fun x => cut D.l x D.l) := by fun_prop
  have t := (hb.wrap f (f.z j)).smul (((hb.depth s).smul
    (tendsto_const_nhds (x:=D.l * D.lᴴ + D.r * D.rᴴ))).sub
    (e.smul ((r.tendsto _).comp (b.d_lim v.nice w))))
  refine Eq.trans (tendsto_nhds_unique (v.cut_back ..) (t.congr' ?_)) ?_
  · filter_upwards [hb.life] with _ bz
    rw [cut_smul_mid,v.focus s bz,smul_smul]
    unfold Wave.atBeam
    rw [v.cut_diag]
    rfl
  · rw [d.gram,d.left,cut_smul_left,cut_smul_right,cut,ha.adj,
      smul_smul b.α, ← pow_two, Seat.cost, smul_smul (_*_),
      smul_smul (_*_)]
    rw [mul_assoc,mul_assoc (b.seat.h b.y) _ (b.α^2), b.α_sq s, mul_one,
      Badge.factor,Seat.factor, div_eq_mul_inv]
    simp only [smul_sub,smul_smul,mul_assoc]

end Shadow.Valid

omit [Fintype T] in
lemma Tandem.ne {f : Fork} {a c : Badge H}
    (r : Tandem p f a c) (ha : a.Present w) (hc : c.Present w) :
    a.beam ≠ c.beam := by
  intro e
  have d := ha.atPatch
  rw [e,hc.atPatch,r.axis,r.rel] at d
  cases d

omit [Fintype T] in
lemma Tandem.factor {f : Fork} {a c : Badge H}
    (r : Tandem p f a c) (b) (h : b = a ∨ b = c) :
    f.s⁻¹ * b.factor f (f.z false) = f.y⁻¹ * b.factor f (f.z true) := by
  have t : f.Linear (b.seat.patch.contact b.y) := by
    rcases h with e | e
    · rw [e,r.rel]; exact f.rel_linear r.room
    · rw [e,r.axis]; exact f.axis_linear ..
  obtain ⟨u,e⟩ := t
  simp only [Badge.factor,Seat.factor,show f.z false = f.s from rfl,
    show f.z true = f.y from rfl,
    e _ f.spos f.ylarger.le,e _ f.ypos le_rfl,
    ← mul_assoc,inv_mul_cancel₀ f.spos.ne', inv_mul_cancel₀ f.ypos.ne']

namespace Ticket
variable {P : Type} {k : Ticket H W p P} {D : P → Duet n}

def Proper (k : Ticket H W p P) (D : P → Duet n) :=
  ∀ i, (k.b i).Proper (k.key i).proj (k.u i) (D i)

def row (k : Ticket H W p P) (D : P → Duet n) (i) :=
  (k.b i).row (D i)

variable [NeZero n]

lemma Proper.rows {L : Leak H W} (h : k.Proper D) (r : k.Valid L w) :
    (k.slate L w).Rows (k.row D) :=
  ⟨fun i => ((D i).pair ..).trans ((ite_eq_left rfl).trans (h i).gram),
    fun {_ _} ne => (Duet.pair ..).trans (ite_eq_right (r.injective.ne ne))⟩

lemma Proper.paid (h : k.Proper D) (r : k.Valid S.leak w)
    (s : H.Sound) (v : S.Valid) :
    (k.slate S.leak w).Paid (k.row D) (S.back w k.f) := by
  have e i := v.diag s (r.present i) (h i) (r.slate.isProj i) k.f
  refine ⟨fun i => e i _,v.separate s (r.present _) (r.present _) r.probe.symm .., ?_⟩
  have ne := r.relay.ne (r.present k.a) (r.present k.c)
  simp only [Slate.tandem, row, slate, cut_sub_left, cut_sub_right,
    v.separate s (r.present _) (r.present _) ne,
    v.separate s (r.present _) (r.present _) ne.symm,
    e, sub_zero, zero_sub, sub_neg_eq_add, smul_add, smul_smul,
    r.relay.factor _ (.inl rfl), r.relay.factor _ (.inr rfl)]

end Ticket

end OAI.NumberTheory.Langlands.BlochKato.SW
