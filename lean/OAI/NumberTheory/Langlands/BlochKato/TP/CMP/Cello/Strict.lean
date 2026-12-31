module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Tray
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Row

/-!
# Full and measured strict transport
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


variable {D : Deck} {I J : Finset ℕ} {A B C : Pack D} {t : Times}
  {E : Point} {X : Sys E.R Area} {c : Run X D}

abbrev Stage.spot {toll : ℝ} (S : Stage D toll) (I) (A) (T : Tag D) :=
  (S.seat A).bed A I T

abbrev Run.mode (c : Run X D) (S : Stage D c.toll) (I) (A) (T : Tag D) :=
  c.still (S.seat A) A I T

/-- Drop permits reading from state C on I into state A
on any larger face, at t. -/
structure Flight {toll : ℝ} (S : Stage D toll) (I : Finset ℕ)
    (t : Times) (C A : Pack D) : Prop where
  score : C.Score I t ((S.seat C).d.low + D.η)
  drop : D.δ / 2 ≤ C.refTime t - A.refTime t

namespace Flight

variable {S : Stage D c.toll} {T : Tag D} {q : Query A J} {x : ambient X I}
  (h : Flight S I t C A) (ij : I ⊆ J) (fj : J ⊆ D.base)
include h ij fj

lemma relay (hq : (S.seat A).d.X q) (hit : q.Hit t) :
    Relay C I (S.seat C).d (S.seat A).d q t :=
  ⟨ij,fj,.of_drop h.score hq hit ij h.drop (S.link A C).cap,hq,
    (S.link A C).budget,h.drop⟩

lemma fly (hx : x ∈ hush X I t (S.spot I C .all)) :
    rp X ij x ∈ hush X J t (S.spot J A T) := by
  refine c.hush_sheet Seat.grid_finite (fun _ q hq hit => ?_)
  have g := h.relay ij fj (Seat.grid_x hq) hit
  exact g.local_transport c (fun _ bill => Pack.sheet_dot (g.safe.pin bill)) hx

lemma cut (lt : B < C)
    (score : B.Score I t ((S.seat C).d.trig + D.η))
    (hx : x ∈ hush X I t (S.spot I C (.cut B))) :
    rp X ij x ∈ hush X J t (S.spot J A T) := by
  refine c.hush_sheet Seat.grid_finite (fun _ q hq hit => ?_)
  have g := h.relay ij fj (Seat.grid_x hq) hit
  refine g.local_transport c ?_ hx
  exact fun _ bill => Pack.sheet_dot ⟨g.safe.pin bill,g.safe.pin_trigger lt score _⟩

end Flight

namespace Relay

variable {q : Query A J} {e d : Dial D} {z z' : ℝ} {u : Windows}

/-- The common depths pay for root change to a tiny target. -/
lemma lock (h : Relay C I e d q t)
    (tiny : Target q t D.pupil u) (hit : q.Hit t)
    (good : c.a.Good J A.r u)
    (base : d.Baseline)
    (hz : D.threshold c.toll ≤ z)
    (hz' : D.threshold c.toll ≤ z')
    (le : z' ≤ z + 1) :
    Lock c C.r J A.r u (C.send c.toll z) (A.listen c.toll z') := by
  intro v eq
  obtain rfl := WithTop.coe_eq_coe.mp eq
  refine ⟨good,_,rfl,A.listen_ge c.nonneg hz',fun same => ?_,fun ne => ?_⟩
  · have k := Pack.guard c.nonneg hz le (A:=A) (C:=C) (t:=t)
      (by linarith [h.drop,D.δ_pos])
    rw [same, sub_self,Real.exp_zero,one_mul] at k
    linarith [c.nonneg]
  · let lag := t C.r - t A.r - D.pupil
    have bound : |lag| ≤ scale := by
      have al := h.receiver.allows hit (h.ij h.src)
      have p := al.pos
      have k := al.2.trans (base.cap _)
      rw [A.lag_eq] at k p
      unfold lag scale
      rw [abs_le]
      constructor <;> linarith [D.pupil_small,D.pupil_pos,A.offset_lb,A.offset_ub,
        D.scales,Free.T_ge]
    refine ⟨lag,bound.trans c.room,fun x px => ?_, ?_⟩
    · unfold lag
      linarith [abs_le.mp (tiny.tiny _ (Finset.mem_erase.mpr ⟨ne,h.ij h.src⟩) x px)]
    · let t' := Function.update t C.r (t C.r - D.pupil - c.a.M⁻¹)
      have e : c.a.M⁻¹-lag = t' A.r - t' C.r := by
        unfold t' lag; rw [Function.update_self, Function.update_of_ne ne.symm]; ring
      rw [e]
      refine Pack.guard c.nonneg hz le ?_
      have k := h.drop
      unfold Pack.refTime at k ⊢
      unfold lag at e
      linarith [D.pupil_small,D.scales,c.inv]

end Relay

variable {S : Stage D c.toll} {T : Tag D} {x : ambient X I} {y : ambient X J}

lemma Flight.ride (h : Flight S I t C A) (ij : I ⊆ J) (fj : J ⊆ D.base)
    {q : Query A J} (hq : (S.seat A).d.X q) (hit : q.Hit t)
    {z : ℝ} (hz : (S.seat A).z = ↑z)
    {u : Windows} (tiny : Target q t D.pupil u)
    (good : c.a.Good J A.r u)
    (hx : x ∈ c.mode S I C .all) :
    rp X ij x ∈ c.ky (hq.pack A.root) u ↑(A.listen c.toll z) := by
  have fin : (S.seat A).z ≠ ⊤ := by simp [hz]
  have nf : (S.seat C).z ≠ ⊤ := fun eq => fin (Stage.full_of eq A)
  obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp nf
  have dv := WithTop.coe_le_coe.mp ((S.seat C).deep.trans_eq hv.symm)
  have dz := WithTop.coe_le_coe.mp ((S.seat A).deep.trans_eq hz)
  have le : z ≤ v + 1 := by
    rw [← WithTop.coe_le_coe,WithTop.coe_add,hv,← hz,WithTop.coe_one]
    exact (S.link A C).z
  have base := (S.seat C).base nf
  have r := h.relay ij fj hq hit
  have deep := WithTop.coe_le_coe.mpr (C.send_ge c.nonneg dv)
  refine r.strict tiny (Pack.hot ?_)
    (Pack.ready r.small r.safe (fun _ => base) deep)
    (r.lock tiny hit good ((S.seat A).base fin) dv dz le) ?_
  · rw [base.level,Deck.pupil]
    linarith [D.mesh_pos D.limit]
  intro k _ bill
  have pin := r.safe.pin bill
  apply c.clear.thin (c.wind_tight _) (Pack.loom_row k)
  refine c.clear.anti_ky (c.wind_tight _) ?_ (c.mem_night.mp hx r.src _ pin)
  rw [← hv]
  exact WithTop.coe_le_coe.mpr
    (C.send_le c.nonneg ((pin.neutral base).charge r.small))

lemma Here.mask {r : ℕ} {hr : r ∈ I} {u : Windows} {b : CMP.Box}
    (hb : b ∈ (fan hr u).mask) : Here I b.t (fan hr u).area := by
  intro e he le
  let p : Shade := ⟨e/2,half_pos he⟩
  have g : fan hr (p.crop r b.t u) ∈ nullZone I :=
    Fan.area_le.mp ((le_inf (p.tiny.ward p.pos.le (by simp [p]))
      (Fan.area_mono p.thinner.fan_le)).trans le)
  refine (Set.eq_empty_iff_forall_notMem.mp g.2) b ?_
  intro i hi
  change _ < p.crop r b.t u i (b.t i - b.t r)
  rw [Shade.crop,p.tint_eq (by rw [sub_self,abs_zero]; exact (half_pos p.pos).le)]
  exact hb i hi

/-- Descent criterion: to obtain measured vanishing, it's enough
that locally (lag radius σ) the representative agrees with one
from a state permitting transport and vanishing in measurement
there. -/
lemma Run.transport (ij : I ⊆ J) (fj : J ⊆ D.base)
    (h : ∀ t, Here J t (S.spot J A T) →
      ∃ C, Flight S I t C A ∧ ∃ x ∈ c.mode S I C .all,
        ∀ u, Here J u (S.spot J A T) → Near J t D.σ u →
          y - rp X ij x ∈ hush X J u (S.spot J A T)) :
    y ∈ c.mode S J A T := by
  by_cases full : (S.seat A).z = ⊤
  · rw [Run.mode,c.still_top full]
    refine c.vanish_here (fun t k => ?_)
    obtain ⟨C,f,x,hx,g⟩ := h t k
    rw [Run.mode,c.still_top (Stage.full_of full C)] at hx
    simpa using (hush ..).add_mem (g t k (.refl _ _ D.σ_pos.le))
      (f.fly ij fj (local_hush hx))
  obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp full
  refine c.mem_night.mpr fun hr q hq => ?_
  rw [← hz]
  have rec' := Seat.grid_x hq
  refine c.pupil fj (rec'.neutral ((S.seat A).base full))
    (WithTop.coe_le_coe.mp ((S.seat A).deep.trans_eq hz.symm))
    (fun u good b hb tiny => ?_)
  have here := (Here.mask hb).up (Fan.area_mono tiny.le.fan_le)
  have sub : (fan hr q.wind).area ≤ S.spot J A T := Pack.sheet_dot hq
  obtain ⟨C,f,x,hx,g⟩ := h b.t (here.up sub)
  have m := f.ride ij fj rec' here.hit hz.symm tiny good hx
  have l : y - rp X ij x ∈ c.ky hr u ⊤ := by
    rw [Scope.ky_top_zero]
    exact zeroOn_down (le_inf
      (tiny.tiny.ward tiny.nonneg Deck.pupil_double)
      ((Fan.area_mono tiny.le.fan_le).trans sub)) (c.vanish_near g)
  simpa using (c.ky ..).add_mem (Scope.of_top l) m

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
