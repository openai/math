module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Roll
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Settle
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Extend

/-! # Realizing a tent digit demand by the coil program -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk
open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology MeasureTheory Momentum Spectrum Virtual
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes} {α X Y : Type}
variable [Finite α] [Nonempty α]
variable {u : Store S p (α → Cp p)}
variable {r : S.Site} {T : Scene}

variable {F : Frame S} {x : F.M}

open Coil

variable {f : α → Ainf p} {k : ℕ}

section
variable [CellAPI] {h : F.M → ℝ}

/-- Semantics of any continuous licit profile, assuming the holding. -/
lemma View.has_cont (v : View F x r) (s : Sat u) (hf : u.Held (F.site x) f)
    (cont : Continuous h) (licit : Licit h) :
    u.Has (digit F x f k h) ↔
      ∀ U, Away U → ∀ d : ℝ, 0 < d → (∀ z ∈ U, d ≤ h z) →
        W.Deep k d (v.wproj s U f) := by
  constructor
  · intro g U hu d _ dom
    refine ((v.has_cell s hu).mp (g.weaken ?_)).2
    rw [← digit_on F x f k U hu]
    exact digit_mono_gap F x f k (hu.licit _) licit
      (.of_forall (fun z => by
        by_cases hz : z ∈ U
        · rw [Set.indicator_of_mem hz]; exact (dom z hz).trans (le_posPart _)
        · rw [Set.indicator_of_notMem hz]; exact posPart_nonneg _))
  · intro g
    refine Purse.closed fun ε hε => ?_
    obtain ⟨l,pl,le⟩ := digit_exhaust F x f k licit
      (fun b => u.Has (cell F x f k b.U b.a)) (by
        filter_upwards [ae_ne_zero] with z hz d hd hd'
        obtain ⟨U,hu,mem,sub⟩ := exists_away_nhds hz (cont.continuousAt.eventually
          (le_mem_nhds hd'))
        exact ⟨⟨_,hu.cell,hu.not_zero,d⟩,
          (v.has_cell s hu).mpr ⟨hf,g U hu d hd (fun _ hx => sub hx)⟩,mem,le_rfl⟩)
      hε

    have hs : u.Has (simple F x f k l) := by
      clear le
      induction l with
      | nil => rw [simple_nil]; exact hf
      | cons b l ih =>
        rw [simple_cons]; rw [List.forall_mem_cons] at pl
        exact pl.1.add (ih pl.2)
    apply (add_le_add_right (issue_mono _ le) _).trans
    rw [map_add, issue_cash, ← add_assoc]
    exact add_le_add_left hs _

end


namespace Apex
variable (t : Apex F)

def rawLine (z : F.M) := min (-t.a+⟪t.w,z⟫) (t.b-⟪t.w,z⟫)
def profile (z : F.M) := (t.rawLine z)⁺

lemma cont : Continuous t.profile := by unfold profile rawLine; fun_prop

lemma zero (w : t.w = 0) : t.profile = 0 := by
  obtain ⟨_,a,b⟩ := t.valid.resolve_right (fun h => h.1 w)
  ext; simp [profile,rawLine,a,b,w]

lemma upper (z) : t.rawLine z ≤ (t.b-t.a)/2 := by
  unfold rawLine
  rcases min_choice (-t.a+⟪t.w,z⟫) (t.b-⟪t.w,z⟫) with h|h <;>
    linarith [min_le_left (-t.a+⟪t.w,z⟫) (t.b-⟪t.w,z⟫),
      min_le_right (-t.a+⟪t.w,z⟫) (t.b-⟪t.w,z⟫)]


lemma licit : Licit t.profile := by
  rcases t.valid with h|⟨_,a,b⟩
  · rw [t.zero h.1]; simp [Licit]
  have away : Away (half (-t.w) (-t.a)) :=
    ⟨isCell_half _ (neg_ne_zero.mpr a.ne'), by rw [mem_half,inner_zero_right]; linarith⟩
  refine (away.int ((t.b-t.a)/2)).mono' ((t.cont.max continuous_const).aestronglyMeasurable)
    (.of_forall fun z => ?_)
  change ‖(t.profile z)⁺‖ ≤ _
  rw [Real.norm_of_nonneg (posPart_nonneg _), profile,posPart_eq_self.mpr (posPart_nonneg _)]
  by_cases hz : z ∈ half (-t.w) (-t.a)
  · rw [Set.indicator_of_mem hz]; exact max_le (t.upper z) (by linarith)
  rw [Set.indicator_of_notMem hz]
  rw [mem_half,inner_neg_left] at hz
  exact max_le ((min_le_left ..).trans (by linarith)) le_rfl

/-- Scale the intercepts but not displacements (as in passage to a ghost index). -/
def rescore (s : ℝ) (hs : 0 < s) : Apex F where
  w := t.w
  a := s * t.a
  b := s * t.b
  valid := t.valid.imp
    (fun ⟨w,a,b⟩ => by simp [w,a,b])
    (fun ⟨w,a,b⟩ => ⟨w,mul_pos hs a,mul_le_mul_of_nonneg_left b hs.le⟩)


variable (f) in
def seed (j : ℤ) (n : ℕ) (a : α) := ghosts j (f a) n

omit [Finite α] [Nonempty α] in
lemma seed_steps (j : ℤ) (n : ℕ) (a : α) :
    ((step p)^[n] (seed f j)) 0 a = W.ghost (j+n) (W.D^[n] (f a)) := by
  let φ : (α → Cp p) →ₐ[Cp p] Cp p := Pi.evalAlgHom _ _ a
  have e : φ ∘ (step p)^[n] (seed f j) = (step p)^[n] (ghosts j (f a)) :=
    Function.Semiconj.iterate_right (f:=fun h => φ ∘ h) (map_step p φ) n (seed f j)
  exact (congrFun e 0).trans (iter_ghosts ..)

variable [CellAPI]

lemma records_seed (hf : u.Held (F.site x) f)
    (j : ℤ) (hj : ∀ i : ℕ, i < k →
      scale p (j+i)*((t.b-t.a)/2) ≤ Real.log p.val) (s : Sat u) :
    (t.rescore _ (scale_pos p j)).Records x s k (s.val ∘ seed f j)
      (u.Has (digit F x f k t.profile)) := by
  let v : View F x (F.site x) := Classical.ofNonempty
  have sem := v.has_cont (k:=k) s hf t.cont t.licit

  rcases t.valid with hz|⟨hw,a,b⟩
  · refine .inl ⟨hz.1,sem.mpr ?_,?_⟩
    · rw [t.zero hz.1]
      intro U _ d hd h
      have hU : U = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz => hd.not_ge (h z hz)
      rw [hU,View.wproj_apply,Action.empty]; exact W.deep_zero
    rw [prec_steps]
    intro n _
    have e : s.val ∘ (step p)^[n] (seed f j) = (step p)^[n] (s.val ∘ seed f j) :=
      Function.Semiconj.iterate_right (f:=fun h => s.val ∘ h) (map_step p _) n _
    rw [← e,mul_zero,Function.comp_apply,
      show (step p)^[n] (seed f j) 0 = _ from funext (seed_steps (f:=f) j n)]
    exact (hf.comp (fun x => W.ghost (j+n) (W.D^[n] x))).tap s
      (fun _ => by rw [neg_zero,Real.exp_zero]; exact W.norm_ghost_le ..)
  · refine .inr ⟨hw,v,ghosts j ((v.symbol s).wval f),
      fun n => s.ghost_symbol_reads v.place hf (j+n), ghosts_prec_zero _ _ _, ?_⟩
    refine (crest_ghosts (v.model s) v.base (w:=t.w) (a:=t.a) (b:=t.b) j ((v.symbol s).wval f) hj).trans
      (Iff.trans ?_ sem.symm)

    constructor
    · exact fun h U hu d hd dom => h U hu.cell d hd fun z hz =>
        (le_max_iff.mp (dom z hz)).resolve_right hd.not_ge
    · intro h U hu d hd dom
      have away : Away U := ⟨hu, fun e => by
        have g := (le_min_iff.mp (dom _ e)).1
        rw [inner_zero_right] at g; linarith⟩
      exact h U away d hd (fun z hz => (dom z hz).trans (le_posPart _))


theorem run_seed (j : ℤ) (hj : ∀ i : ℕ, i < k →
      scale p (j+i)*((t.b-t.a)/2) ≤ Real.log p.val) :
    stamp S p (F.site x) f + run p x k (t.rescore _ (scale_pos p j)) (seed f j) =
      digit F x f k t.profile := by
  have h : (t.rescore _ (scale_pos p j)).Validates x k
      (Store.root (stamp S p (F.site x) f)) (seed f j) (digit F x f k t.profile) := by
    intro u φ e s
    have eq : φ = u.val := e.val
    subst φ
    have hf : u.Held (F.site x) f := e.free (free_refl (stamp S p (F.site x) f))
    exact t.records_seed hf j hj s
  have hc := h.eq
  rw [Store.root_val,issue_id] at hc
  refine hc.trans ((add_comm _ _).trans (Free.eq (free_iff.mpr ?_)))
  refine (stamp_le_cell (k:=k) (a:=0) Away.empty).trans ?_
  rw [← digit_on F x f k ∅ Away.empty]
  exact digit_mono_gap F x f k (Away.empty.licit _) t.licit (.of_forall fun z => by simp)
