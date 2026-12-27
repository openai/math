module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Program

/-!
# Costs to realize a program

Uniform in depth and precision, across all changes of budget.
The intermediate depths are obtained simply by adding the
appropriate fees and rounding up.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P4 Dawn P6 BSD.Bound Log

namespace P6.Epoch.Roster

open Recon

variable {I J : Type} {b : Bgt I} {c : Bgt J} {r : J → I}

structure Price (a L : ℝ) (h : b.Change c r) (p : Spend c) (d d' : Rise c.u) : Prop where
  high (j) : L * b.rate (r j) ≤ d' j
  wide (j) : Real.exp (-a) * (d' j + L * b.rate (r j) * (p.N j + 1)) ≤ d j

variable {a : ℝ}

lemma Price.split {L M : ℝ} {h : b.Change c r} {p : Spend c}
    {d d' : Rise c.u} (hL : 0 < L) (hM : 1 ≤ M)
    (pay : Price a (L+M+1) h p d d') :
    ∃ k, Price a L h p d k ∧ Paid M h p k d' := by
  have rb := (b.rate_bound.comp r).mono h.param
  let t : J → ℝ := fun j => d' j + M * b.rate (r j) * (p.N j + 1)
  let k : Rise c.u := .ceil t
    (d'.bound.add (((ExpLin.const _ M).mul rb).mul (p.bound.add (ExpLin.const _ 1))))

  have high (j) {u} (l : u ≤ L+M+1) : u * b.rate (r j) ≤ d' j :=
    (mul_le_mul_of_nonneg_right l (b.rate_pos _).le).trans (pay.high j)
  have z : Paid M h p k d' :=
    ⟨fun j => high j (by linarith), fun j => Nat.le_ceil (t j)⟩
  refine ⟨k,⟨fun j => (high j (by linarith)).trans (Nat.cast_le.mpr (z.le hM j)), ?_⟩,z⟩
  intro j
  have tj : 0 ≤ t j := by
    have := p.nonneg j
    have := b.rate_pos (r j)
    dsimp only [t]
    positivity
  have spare : 1 ≤ b.rate (r j) * (p.N j + 1) :=
    one_le_mul_of_one_le_of_one_le (b.one_le_rate _) (le_add_of_nonneg_left (p.nonneg j))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (pay.wide j)
  have hk : (k j : ℝ) < t j + 1 := Nat.ceil_lt_add_one tj
  dsimp only [t] at hk
  linarith only [spare,hk]

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
  {k : I → Docking} {X Y : e.Roster hs b k}

lemma Leads.pull (g : X.Leads Y a) (h : b.Change c r) :
    (X.pull h).Leads (Y.pull h) a :=
  ⟨fun _ => g.le _, g.same, fun m _ => g.move m _⟩

/-- For raw one needn't pay for precision. -/
lemma Leads.lowPays (g : X.Leads Y a) :
    ∃ C, 0 < C ∧ ∀ {J : Type} {c : Bgt J} {r : J → I} {h : b.Change c r}
      {d d' : Rise c.u},
      (∀ j, Real.exp (-a) * (d' j + C * b.rate (r j)) ≤ d j) →
        (X.pull h).LowPays (Y.pull h) d d' := by
  obtain ⟨C,pos,f⟩ := g.funding
  refine ⟨C,pos,?_⟩
  intro J c r h d d' hd
  have rb := (b.rate_bound.comp r).mono h.param
  obtain ⟨t',ht'⟩ := Rise.exists_bound
    (((ExpLin.const _ C).mul rb).mul ((ExpLin.const _ 1).add d.bound))
  exact f h hd (t' := t') (t := d) ht' ∅

lemma Lift.descent (l : Y.Lift) :
    ∃ C, 1 ≤ C ∧ ∀ {J : Type} {c : Bgt J} {r : J → I} {h : b.Change c r}
      {p : Spend c} {d d' : Rise c.u},
      Paid C h p d d' →
      (l.pull h).tgt.head ≤ d ∧ ∃ f, (l.pull h).Descent p d d' f := by
  obtain ⟨C,one,cost⟩ := l.cost
  refine ⟨C,one,?_⟩
  intro J c r h p d d' H
  obtain ⟨_,hd,pay⟩ := cost H
  obtain ⟨o,inv⟩ := (l.pull h).inverse (room_nonneg.mpr (H.le one)) pay
  exact ⟨hd.trans (H.le one), _, H.le one, _, o, basin_room rfl (H.le one) le_rfl, inv, rfl⟩

variable [Nonempty I]

private lemma Leads.sun_cost (g : X.Leads Y a) :
    ∃ C, 1 ≤ C ∧ ∀ {J : Type} {c : Bgt J} {r : J → I} {h : b.Change c r}
      {p : Spend c} {d d' : Rise c.u},
      Paid C h p d d' → (p.bi = false → 0 ≤ a) →
      (Y.pull h).head ≤ d ∧ ∃ j, (Y.pull h).Sun p X.root d d' j := by
  by_cases z : X.root = Y.root
  · obtain ⟨C,_,hd⟩ := Y.head_bound
    refine ⟨max 1 C, le_max_left .., ?_⟩
    intro J c r h p d d' pay _
    have le := pay.le (le_max_left ..)
    exact ⟨le_trans (fun j => Nat.cast_le.mp ((hd (r j)).trans
      ((mul_le_mul_of_nonneg_right (le_max_right ..) (b.rate_pos _).le).trans (pay.high j)))) le,
      _,.root (X := Y.pull h) z le⟩
  have hx : X.root ∈ Y.leaves := by
    let i := Classical.arbitrary I
    rw [leaves, Finset.mem_erase, ← Y.active i]
    exact ⟨z, (g.le i).1 (by rw [X.active i]; exact X.root_mem)⟩
  have afford : Y.Affordable hx (Y.solar X.root) (decide (a < 0)) := by
    rw [solar, ← expFrom_zero]
    exact affordable_from hx _ (fun hh i t pos =>
       (by simpa using hh : (0:ℝ) ≤ a).trans (g.move z i t pos))
  obtain ⟨C,one,useTicket⟩ := afford.provide
  refine ⟨C,one,?_⟩
  intro J c r h p d d' pay pos

  have H := useTicket pay (fun neg => Bool.eq_true_of_not_eq_false fun hp =>
    (pos hp).not_gt (of_decide_eq_true neg))
  exact ⟨H.high.trans H.le, _, .leaf (X := Y.pull h) hx H.tuned le_rfl⟩

lemma Move.day (M : X.Move Y) (g : X.Leads Y M.a) :
    ∃ C, 1 ≤ C ∧ ∀ {J : Type} {c : Bgt J} {r : J → I} {h : b.Change c r}
      {p : Spend c} {d d' : Rise c.u},
      Price M.a C h p d d' → (p.bi = false → 0 ≤ M.a) →
      ∃ f, Day p (M.pull h) d d' f := by
  obtain ⟨L,l,f⟩ := g.lowPays
  obtain ⟨R,o,useSun⟩ := g.sun_cost
  refine ⟨L+R+1,by linarith,?_⟩
  intro J c r h p d d' price pos
  obtain ⟨d₀,front,back⟩ := price.split l o
  obtain ⟨high,j,sun⟩ := useSun back pos
  refine ⟨_,d₀,high,f (fun i => le_trans ?_ (front.wide i)),j,sun,rfl⟩
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact add_le_add_right
    (le_mul_of_one_le_right (mul_nonneg l.le (b.rate_pos _).le)
      (le_add_of_nonneg_left (p.nonneg i))) _

/-- **Price suffices for existence of a program**, in particular at
any depths above the headers that meet the price. -/
theorem Lift.program (l : Y.Lift) (M : X.Move l.tgt) (g : X.Leads l.tgt M.a) :
    ∃ C, 1 ≤ C ∧ ∀ {J : Type} {c : Bgt J} {r : J → I} {h : b.Change c r}
      {p : Spend c} {d d' : Rise c.u},
      Price M.a C h p d d' → (p.bi = false → 0 ≤ M.a) →
      ∃ f, Program p (l.pull h) (M.pull h) d d' f := by
  obtain ⟨L,pos,useDay⟩ := M.day g
  obtain ⟨R,one,desc⟩ := l.descent
  refine ⟨L+R+1,by linarith,?_⟩
  intro J c r h p d d' price ok
  obtain ⟨mid,front,back⟩ := price.split (by positivity) one
  obtain ⟨_,day⟩ := useDay front ok
  obtain ⟨high,_,descent⟩ := desc back
  exact ⟨_,mid,high,_,_,day,descent,rfl⟩

omit [Nonempty I] in
lemma Price.exists (a C : ℝ) (h : b.Change c r) (p : Spend c) (u v : Rise c.u) :
    ∃ d d', u ≤ d ∧ v ≤ d' ∧ Price a C h p d d' := by
  have cb := (ExpLin.const _ C).mul ((b.rate_bound.comp r).mono h.param)
  obtain ⟨y,hy⟩ := Rise.exists_bound cb
  obtain ⟨x,hx⟩ := Rise.exists_bound ((ExpLin.const _ (Real.exp (-a))).mul
    ((v ⊔ y).bound.add (cb.mul (p.bound.add (ExpLin.const _ 1)))))
  exact ⟨u ⊔ x,v ⊔ y,le_sup_left,le_sup_left,
    fun j => (hy j).trans (Nat.cast_le.mpr (le_max_right ..)),
    fun j => (hx j).trans (Nat.cast_le.mpr (le_max_right ..))⟩

/-- Matches every program on degree one. -/
def Realizes (l : Y.Lift) (M : X.Move l.tgt) (F : X.y ⟶ Y.y) : Prop :=
  ∀ {J : Type} [Nonempty J] {c : Bgt J} {r : J → I} {h : b.Change c r}
    {p : Spend c} {d d' : Rise c.u}
    (hd : (X.pull h).head ≤ d) (hd' : (Y.pull h).head ≤ d')
    {f}, Program p (l.pull h) (M.pull h) d d' f →
    (p.bi = false → 0 ≤ M.a) →
    Carries p hd hd' f ((along e s h).map F)

/-- The finite-pole programs characterize the stellar propagator uniquely. -/
theorem realizes_iff (l : Y.Lift) (M : X.Move l.tgt)
    (g : X.Leads l.tgt M.a) (F : X.y ⟶ Y.y) :
    Realizes l M F ↔ F = X.flux Y M.flight := by
  have yes : Realizes l M (X.flux Y M.flight) := by
    intro J _ c r h p d d' hd hd' f program ok
    exact program.carries (g.pull h) ok hd hd'
  refine ⟨fun hF => PCat.point_ext fun i => ?_, fun h => h.symm ▸ yes⟩
  obtain ⟨C,_,H⟩ := l.program M g
  have h := Trial.const b i
  obtain ⟨_,_,hd,hd',price⟩ := Price.exists M.a C h Trial.p
    (Trial.low ⊔ (X.pull h).head) (Trial.low ⊔ (Y.pull h).head)
  have ok : Trial.p.bi = false → 0 ≤ M.a := by intro f; cases f
  obtain ⟨_,program⟩ := H price ok
  obtain ⟨u,x⟩ := sup_le_iff.mp hd
  obtain ⟨v,y⟩ := sup_le_iff.mp hd'
  exact Trial.detect u v ((hF x y program ok).rel.unique (yes x y program ok).rel)

omit [Nonempty I] in
lemma Leads.chooseLift (g : X.Leads Y a) (f : Flight b X.q X.A Y.A) :
    ∃ (l : Y.Lift) (M : X.Move l.tgt), M.a = a ∧ X.Leads l.tgt M.a := by
  obtain ⟨q,bound,le,can⟩ := f.high_ge Y.good.cut
  let l : Y.Lift := ⟨q,bound,le⟩
  have g' : X.Leads l.tgt a := ⟨g.le,g.same,g.move⟩
  exact ⟨l,g'.moveAt can,rfl,g'⟩

omit [Nonempty I] in
/-- Always applicable to a `hop` on fixed stars, via
`Flight.fixed` and `Leads.chooseLift`. -/
lemma fixed_lead (e : Epoch) (hs : e.Zone s) (hk : b.Orb k)
    {A B : Short s} (le : A ≤ B) (q r : ℝ) :
    ∃ a, (fixed e hs hk q A).Leads (fixed e hs hk r B) a := by
  by_cases z : A.val.root = B.val.root
  · exact ⟨0,fun _ => le, fun _ => le_rfl, fun h => (h z).elim⟩
  obtain ⟨a,_,_,bar⟩ := B.property.2 A.val.root ⟨le.1 A.val.root_mem,z⟩
  exact ⟨a,fun _ => le,fun h => (z h).elim, fun _ _ _ p => (bar _ _ p).1⟩

end P6.Epoch.Roster
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
