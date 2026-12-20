module

public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Law
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Realizing stages in a run

Basic directedness, extension, lattice and length API.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Run

open OAI.NumberTheory.HeckeWeil.AR

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C} {L : Type*}
  {r : Run s Ω a L} {i j k : r.Idx}
  {S T : Stage s Ω a} {f : S.Tpl → L}

lemma Fits.refl (i : r.Idx) : r.Fits i i (.refl _) :=
  fun t => by rw [Stage.Ext.refl_lift]

lemma Fits.trans {e e'} (h : r.Fits i j e) (h' : r.Fits j k e') :
    r.Fits i k (e.trans e') :=
  fun t => by rw [e.trans_lift, h', h]

@[refl] lemma Le.refl (i : r.Idx) : r.Le i i := ⟨_, Fits.refl i⟩

lemma Le.trans (h : r.Le i j) (h' : r.Le j k) : r.Le i k :=
  let ⟨_, h⟩ := h
  let ⟨_, h'⟩ := h'
  ⟨_, h.trans h'⟩

lemma contains_eval (r : Run s Ω a L) (i : r.Idx) : r.Contains (r.stage i) (r.eval i) :=
  ⟨i, _, Fits.refl i⟩

lemma Contains.realized (h : r.Contains S f) (t) : r.Realized (f t) :=
  let ⟨i, _, h⟩ := h
  ⟨i, _, h t⟩


lemma Contains.comp (h : r.Contains S f) (e : T.Ext S) : r.Contains T (f ∘ e.lift) :=
  let ⟨i, e', he⟩ := h
  ⟨i, e.trans e', fun t => by rw [e.trans_lift, he]; rfl⟩

variable [ValLat L] [OrderBot L] [TopologicalSpace L] {R : Reading D L} {host : L}

lemma Base.extend (hr : r.Base R host) (i : r.Idx) (e : (r.stage i).Ext T) :
    ∃ g, r.Contains T g ∧ ∀ t, g (e.lift t) = r.eval i t :=
  let ⟨j, e', he⟩ := hr.cofinal i e
  ⟨_, (r.contains_eval j).comp e', fun t => by rw [← he, e.trans_lift]; rfl⟩

lemma Base.directed_finite (hr : r.Base R host) {ι : Type*} [Finite ι] (I : ι → r.Idx) :
    ∃ j, ∀ n, r.Le (I n) j := by
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ j, ∀ n ∈ s, r.Le (I n) j by simpa using this Finset.univ
  classical
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨hr.nonempty.some, by simp⟩
  | @insert n s _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hnj, hij⟩ := hr.directed (I n) i
    refine ⟨j, fun m hm => ?_⟩
    rcases Finset.mem_insert.mp hm with rfl | h
    · exact hnj
    · exact (hi m h).trans hij


lemma Base.mono (hr : r.Base R host) (i : r.Idx) : Monotone (r.eval i) :=
  fun _ _ h => inf_eq_left.mp (by rw [← hr.inf, inf_eq_left.mpr h])

lemma Base.d1_eq (hr : r.Base R host) (i : r.Idx) (t u) :
    d1 (r.eval i t) (r.eval i u) = (r.stage i).dist 0 t u := by
  rw [d1_eq_sub, ← hr.inf, ← hr.sup, hr.rank, hr.rank]; rfl

namespace Contains

variable (h : r.Contains S f) (hr : r.Law R host)
include h hr

lemma bot : f ⊥ = ⊥ := by
  obtain ⟨i, e, he⟩ := h
  rw [← he, e.lift_bot, hr.bot]

lemma top : f ⊤ = host := by
  obtain ⟨i, e, he⟩ := h
  rw [← he, e.lift_top, hr.top]

lemma sup (t u) : f (t ⊔ u) = f t ⊔ f u := by
  obtain ⟨i, e, he⟩ := h
  rw [← he, e.lift_sup, hr.sup, he, he]

lemma inf (t u) : f (t ⊓ u) = f t ⊓ f u := by
  obtain ⟨i, e, he⟩ := h
  rw [← he, e.lift_inf, hr.inf, he, he]

lemma mono : Monotone f :=
  fun _ _ hx => inf_eq_left.mp (by rw [← h.inf hr, inf_eq_left.mpr hx])

lemma visible (t) : R.Visible (f t) := by
  obtain ⟨i, e, he⟩ := h
  rw [← he]
  exact hr.visible _ _


variable [s.PPRank]

lemma rank (t) : len (f t) = S.ρ 0 t := by
  obtain ⟨i, e, he⟩ := h
  rw [← he, hr.rank, e.ρ_lift (r.stage i).zero_mem_dom]

lemma d1_eq (t u) : d1 (f t) (f u) = S.dist 0 t u := by
  rw [d1_eq_sub, ← h.inf hr, ← h.sup hr, h.rank hr, h.rank hr]; rfl

end Contains
end OAI.NumberTheory.BSD.RADCOM.C10.Run

namespace OAI.NumberTheory.BSD.RADCOM.C10.Stage
open Filter Topology

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}
  {S T : Stage s Ω a} {Z Q : HMat D} {U : S.Tpl}

lemma reached_lift (e : S.Ext T) {x : QCol D} {ω : Ω} {d : ℝ}
    (h : U.BReached (S.cov Z ω) (S.B * x) d) :
    (e.lift U).BReached (T.cov Z ω) (T.B * x) (d * e.amp.W.rk) := by
  unfold Ext.lift Term.fat
  refine .map (.amp (.lift h e.geo.free (e.geo.cov_eq Z ω) ?_) _) e.amp.f_on
  rw [← QMat.mul_assoc, e.geo.B_eq]

lemma Bare.lift (e : S.Ext T) {x : QCol D} {g : ℝ} (h : S.Bare Z U x g) :
    T.Bare Z (e.lift U) x g := by
  intro d hd
  obtain ⟨f, hc, hr, ha⟩ := h d hd
  refine ⟨fun ω => f ω * e.amp.W.rk, hc.mul continuous_const,
    fun ω => reached_lift e (hr ω), ?_⟩
  exact ha.trans_eq (e.avg_eq (fun _ => rfl)).symm

lemma Strong.lift [s.PPRank] (e : S.Ext T) (hZ : Z ∈ T.dom) (h : S.Strong Z U Q) :
    T.Strong Z (e.lift U) Q := by
  have he : (T.ρ · (e.lift U)) =ᶠ[𝓝 Z] (S.ρ · U) :=
    (T.isOpen_dom.eventually_mem hZ).mono fun _ hw => e.ρ_lift hw U

  refine ⟨h.nonpos, fun x => (h.bare x).lift e, ?_⟩
  intro Y hY c hc
  filter_upwards [h.lower hY c hc, he.eventuallyEq_nhds] with W hl he
  rw [he.differentiableAt_iff, he.fderiv_eq]
  exact hl

end OAI.NumberTheory.BSD.RADCOM.C10.Stage
