module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Period
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.CoverLaws
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi

/-!
# Passing tape
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
open Sheet Filter Topology

variable {ι : Type*} {U : Ultrafilter ι}
  {W : ι → Coh} [∀ i, (W i).Here] {V : Coh} [V.Here]
  {P : GoodSet} {X : ∀ i, (W i).C.RF} {R : V.C.RF} {c : ℝ}

open OAI.NumberTheory.HeckeWeil.AR

variable (h : TestRF U P X R c)
include h

theorem adm_T (w : ℝ) : Adm U W (fun i => (X i).T w) :=
  Adm.of_neutral (h.neutral w) ⟨_, (h.rank_T w).eventually (ge_mem_nhds (lt_add_one _))⟩

variable [Small.{1} ι] [UPTheory] {L : Limit U W V}

theorem exists_tape (L : Limit U W V) :
    ∃ T, Nonempty (L.Cover (fun i => (X i).tape) T) := by
  obtain ⟨T,a,_⟩ := L.exists_cover (fun i => (X i).tape) h.adm_T
    (fun e => h.laws.mono fun _ l => l.tape_laws.valid e)
    (fun w => L.g.upLink (h.adm_T w).fits) (fun _ => rfl)
  exact ⟨T, ⟨a⟩⟩

variable {T : V.C.Radial} (a : L.Cover (fun i => (X i).tape) T)

include a

theorem tape_neutral (w : ℝ) : V.Neutral (T.obj w) :=
  (a.pt w).neutral (h.neutral w)

theorem tape_rank (w : ℝ) :
    V.r (T.obj w) = c * R.ρ * max w 0 :=
  tendsto_nhds_unique (a.pt w).g.rk (h.rank_T w)

theorem tape_mult : T.mult = c * R.ρ := by
  rw [Table.mult,h.tape_rank a,max_eq_left zero_le_one,mul_one]

theorem tape : T.IsTape P where
  toRadialLaws := a.radialLaws (h.laws.mono fun _ l => l.tape_laws)
  neutral := h.tape_neutral a
  rank w := by rw [h.tape_rank a,h.tape_mult a]
  two {p q} hp hq ne {u v} hu hv := by
    have e := (a.rad p u (u+v)).copair (a.rad q v (u+v))
    have t := e.on
    change _ :ₒ T.obj u ⊞ T.obj v ⟶ T.obj (u+v) at t
    have n := (h.tape_neutral a u).plus (h.tape_neutral a v)
    refine n.bundle.iso t ?_ (by rw [n.eq,(h.tape_neutral a (u+v)).eq])
    refine Arr.Epi.iso_of_le ?_ ?_
    · have z := tendsto_nhds_unique ((a.pt (u+v)).g.rk.sub e.eta.len)
        ((h.two hp hq ne hu hv).congr' (e.eta.host.mono fun _ ht => by
          dsimp only; rw [ht.tgt]; rfl))
      exact Arr.epi_of_le (by rw [e.eta.tgt]; exact (sub_eq_zero.mp z).le)
    · rw [(V.η.arr_on t).src,(V.η.arr_on t).tgt]
      change V.r _ ≤ V.r _
      rw [r_plus,h.tape_rank a,h.tape_rank a,h.tape_rank a,
        max_eq_left hu,max_eq_left hv,max_eq_left (add_nonneg hu hv),mul_add]

end OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
