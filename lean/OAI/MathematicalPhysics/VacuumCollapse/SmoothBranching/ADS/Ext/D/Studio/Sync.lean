module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWind

/-!
# Covariance of studio outputs

In the applications to stations (ADS), a passive motion of station
inputs has to give correspondingly moved outputs; also in calls
using auxiliary variables for variations and in laws needing the
restored metric. This file sets up this property at the basic level
of the *vacuum* operation of a studio (for optics see separately).

`s.Sync a b i` is about just one move (from sky `a` to sky `b` by
spacetime isometry `i`). `s.Rotates` asks for all the pure changes
of the rotational spectators (time and axial angle).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open Rotate (Iso)

variable [Zoom] {σ : Type} [Finite σ] {s : Studio}

namespace Take

variable (t t' : s.Take σ) (i : Iso)

/-- Matching inputs, including programs. The action on slots or
stamps here is the identity. -/
structure Cov : Prop where
  g {d} : d.size ≤ s.cap → t.g d = i.pull (t'.g d)
  f (j x) : t.f j x = t'.f j (i.pos x)

/-- Matching outputs. Corresponding clocks are equal. -/
structure CovOut : Prop where
  y {d} : d.size ≤ s.cap → ∀ m θ, freeze (t.y m d) θ = i.pull (freeze (t'.y m d) θ)
  h {d} : d.size ≤ s.cap → ∀ θ, freeze (t.h d) θ = i.pull (freeze (t'.h d) θ)
  dens {d} : d.size ≤ s.cap → ∀ θ, freeze (t.dens d) θ = i.pull (freeze (t'.dens d) θ)
  eff {d} : d.size ≤ s.cap → t.eff d = i.pull (t'.eff d)
  bare {d} : d.size ≤ s.cap → t.bare d = i.pull (t'.bare d)
  corr {d} : d.size ≤ s.cap → t.corr d = i.pull (t'.corr d)

end Take

structure Sync (s : Studio) (a b : Sky) (i : Iso) : Prop where
  venue : s.venue a = i.pull (s.venue b)
  resp {σ : Type} [Finite σ] {t t' : s.Take σ} :
    t.Fine → t'.Fine → t.sky = a → t'.sky = b → t.Cov t' i → t.CovOut t' i

def Rotates (s : Studio) : Prop :=
  ∀ a b : Sky, s.Sync (still a + b) b a.turn

def Repeats (s : Studio) (d : Sky) : Prop :=
  ∀ a : Sky, s.Sync (d + a) a .ident

private theorem pull_zero (i : Iso) : i.pull 0 = 0 := by
  funext x
  rw [Iso.pull, Pi.zero_apply, ← Iso.mat_symm, Iso.mat_zero]
  rfl

private theorem pull_add (i : Iso) (f g : MF) :
    i.pull (f+g) = i.pull f + i.pull g := by
  funext x
  exact i.symm.mat_add _ _

private theorem pull_sub (i : Iso) (f g : MF) :
    i.pull (f-g) = i.pull f - i.pull g := by
  funext x
  simp only [Iso.pull, Pi.sub_apply, Iso.unmat, sub_mul, mul_sub]

private theorem pull_sum (i : Iso) {X : Type} (t : Finset X) (f : X → MF) :
    i.pull (∑ x ∈ t, f x) = ∑ x ∈ t, i.pull (f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, pull_zero]
  | @insert x t hx ih => rw [Finset.sum_insert hx, pull_add, ih, Finset.sum_insert hx]

variable {i j : Iso} {a b : Sky} {t t' t'' : s.Take σ}

private theorem back {f g : MF} (h : f = i.pull g) : g = i.symm.pull f := by
  rw [h, Iso.pull_symm_pull]

private theorem comp {f g u : MF} (h : f = i.pull g) (h' : g = j.pull u) :
    f = (i.trans j).pull u := by
  rw [Iso.pull_trans, h, h']

namespace Take

theorem Cov.refl (t : s.Take σ) : t.Cov t .ident where
  g _ := (Iso.pull_ident _).symm
  f j x := by rw [Iso.pos_ident]

theorem Cov.symm (h : t.Cov t' i) : t'.Cov t i.symm where
  g hd := back (h.g hd)
  f j x := by rw [h.f, Iso.pos_pos_symm]

theorem Cov.trans (h : t.Cov t' i) (h' : t'.Cov t'' j) : t.Cov t'' (i.trans j) where
  g hd := comp (h.g hd) (h'.g hd)
  f l x := by rw [h.f, h'.f, Iso.pos_trans]

theorem CovOut.symm (h : t.CovOut t' i) : t'.CovOut t i.symm where
  y hd n θ := back (h.y hd n θ)
  h hd θ := back (h.h hd θ)
  dens hd θ := back (h.dens hd θ)
  eff hd := back (h.eff hd)
  bare hd := back (h.bare hd)
  corr hd := back (h.corr hd)

theorem CovOut.trans (h : t.CovOut t' i) (h' : t'.CovOut t'' j) :
    t.CovOut t'' (i.trans j) where
  y hd n θ := comp (h.y hd n θ) (h'.y hd n θ)
  h hd θ := comp (h.h hd θ) (h'.h hd θ)
  dens hd θ := comp (h.dens hd θ) (h'.dens hd θ)
  eff hd := comp (h.eff hd) (h'.eff hd)
  bare hd := comp (h.bare hd) (h'.bare hd)
  corr hd := comp (h.corr hd) (h'.corr hd)

theorem CovOut.bill (h : t.CovOut t' i) {d} (hd : d.size ≤ s.cap) :
    t.bill d = i.pull (t'.bill d) := by
  by_cases hk : s.Keep d
  · rw [bill_keep _ hk, bill_keep _ hk]; exact h.corr hd
  rw [bill_kill _ hk, bill_kill _ hk, pull_zero]

private theorem eval {f g : Series (s.Tag σ) MF}
    (h : ∀ {d}, d.size ≤ s.cap → f d = i.pull (g d)) :
    f.eval s.cap = i.pull (g.eval s.cap) := by
  rw [Series.eval, Series.eval, pull_sum]
  exact Finset.sum_congr rfl fun _ hd => h (MI.mem_cap.mp hd)

theorem Cov.g0 (h : t.Cov t' i) : t.g0 = i.pull t'.g0 :=
  eval h.g

theorem CovOut.F (h : t.CovOut t' i) : t.F = i.pull t'.F :=
  eval h.eff

theorem CovOut.F1 (h : t.CovOut t' i) : t.F1 = i.pull t'.F1 := by
  apply eval
  intro d hd
  rw [Series.add_apply, Series.add_apply, pull_add, h.bare hd, h.bill hd]

theorem CovOut.E (h : t.CovOut t' i) (θ) :
    freeze t.E θ = i.pull (freeze t'.E θ) := by
  have aux (v : s.Take σ) :
      freeze v.E θ = ∑ d ∈ MI.cap s.cap, freeze (v.dens d) θ := by
    funext x
    rw [Finset.sum_apply, freeze, Take.E, Series.eval, Finset.sum_apply]
    rfl
  rw [aux, aux, pull_sum]
  exact Finset.sum_congr rfl fun _ hd => h.dens (MI.mem_cap.mp hd) θ

end Take

namespace Sync

theorem symm (h : s.Sync a b i) : s.Sync b a i.symm where
  venue := back h.venue
  resp ht ht' hb ha c := (h.resp ht' ht ha hb (i.symm_symm ▸ c.symm)).symm

variable (h : s.Sync a b i)
include h

theorem cov_single {g g' : MF} {f f' : s.Program}
    (hg : g = i.pull g') (hf : ∀ l x, f l x = f' l (i.pos x)) :
    (s.single a g f).Cov (s.single b g' f') i where
  g {d} _ := by
    by_cases hd : d = 0
    · rw [hd, single_head, single_head]; exact h.venue
    by_cases he : d = MI.basis (.inl ())
    · rw [he, single_entry, single_entry, hg, h.venue, pull_sub]
    rw [single_other _ _ _ _ hd he, single_other _ _ _ _ hd he, pull_zero]
  f := hf

theorem single {g g' : MF} {f f' : s.Program}
    (ht : (s.single a g f).Fine) (ht' : (s.single b g' f').Fine)
    (hg : g = i.pull g') (hf : ∀ l x, f l x = f' l (i.pos x)) :
    (s.single a g f).CovOut (s.single b g' f') i :=
  h.resp ht ht' rfl rfl (h.cov_single hg hf)

end Sync

namespace Rotates

private theorem sum (a : Sky) : still a + Sky.rest (a 2) = a := by
  funext x
  simp only [Pi.add_apply, still, Sky.rest]
  split
  · rename_i hx
    rw [hx, zero_add]
  · rw [add_zero]

variable (h : s.Rotates)
include h

theorem rest (a : Sky) : s.Sync a (.rest (a 2)) a.turn := by
  simpa only [sum] using h a (.rest (a 2))

theorem wind_cov (w : Wind s) (a b : Sky) :
    (w.take (still a + b)).Cov (w.take b) a.turn :=
  (h a b).cov_single (w.metric_turn ..) (w.program_turn a b)

theorem wind_rest_cov (w : Wind s) (a : Sky) :
    (w.take a).Cov (w.take (.rest (a 2))) a.turn := by
  simpa only [sum] using h.wind_cov w a (.rest (a 2))

theorem wind {w : Wind s} (ht : (w.take (still a + b)).Fine)
    (ht' : (w.take b).Fine) :
    (w.take (still a + b)).CovOut (w.take b) a.turn :=
  (h a b).resp ht ht' rfl rfl (h.wind_cov ..)

theorem wind_rest {w : Wind s} (ht : (w.take a).Fine)
    (ht' : (w.take (.rest (a 2))).Fine) :
    (w.take a).CovOut (w.take (.rest (a 2))) a.turn :=
  (h.rest a).resp ht ht' rfl rfl (h.wind_rest_cov ..)

end Rotates

theorem Sync.cov_ident {g : MF} {f : s.Program}
    (h : s.Sync a b .ident) :
    (s.single a g f).Cov (s.single b g f) .ident :=
  h.cov_single (Iso.pull_ident _).symm (fun _ _ => by rw [Iso.pos_ident])

theorem Sync.trans_ident_left {c : Sky}
    (h : s.Sync a b .ident) (h' : s.Sync b c i) : s.Sync a c i := by
  have hv : s.venue a = s.venue b := by rw [h.venue, Iso.pull_ident]
  refine ⟨hv.trans h'.venue, ?_⟩
  intro σ _ u u' hu hu' ha hc cov
  let v : s.Take σ := ⟨b,u.g,u.f⟩
  have fine : v.Fine := { hu with
    head := hu.head.trans (ha ▸ hv) }
  have step : u.Cov v .ident := ⟨(Take.Cov.refl u).g,(Take.Cov.refl u).f⟩
  have step' : v.Cov u' i := ⟨cov.g,cov.f⟩
  have res := (h.resp hu fine ha rfl step).trans (h'.resp fine hu' rfl hc step')
  have idt : Iso.ident.trans i = i := by
    apply Iso.ext
    · rw [Iso.m_trans, Iso.m_ident, mul_one]
    rw [Iso.a_trans, Iso.pos, Iso.a_ident, Matrix.mulVec_zero, zero_add]
  rwa [idt] at res

theorem Sync.trans_ident_right {c : Sky}
    (h : s.Sync a b i) (h' : s.Sync b c .ident) : s.Sync a c i := by
  have h'' := h'.symm
  rw [Iso.symm_ident] at h''
  simpa only [Iso.symm_symm] using (h''.trans_ident_left h.symm).symm

theorem Repeats.add (ha : s.Repeats a) (hb : s.Repeats b) : s.Repeats (a + b) := by
  intro c
  rw [add_assoc]
  exact (ha _).trans_ident_left (hb _)

theorem Repeats.neg (ha : s.Repeats a) : s.Repeats (-a) := by
  intro c
  simpa only [Iso.symm_ident, add_neg_cancel_left] using (ha (-a + c)).symm

theorem Rotates.repeats_zero (h : s.Rotates) : s.Repeats 0 := by
  intro a
  simpa only [still_zero, Sky.turn_zero] using h 0 a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio
