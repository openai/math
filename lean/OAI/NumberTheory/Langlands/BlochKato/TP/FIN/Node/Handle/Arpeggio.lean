module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Fog
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Octave

/-! Range detection on degree zero cochains. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function Studio Local CMP Octave
open scoped LiftChain

variable {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Ring R]
  {p : ℕ}

namespace Node.Handle
variable {N : Node K R} {T} (h : N.Handle p T)
  {i j : Holes}
include h

lemma slot_short (le : i ≤ j) (u : Tuner) {t} (ht : 0 ≤ t)
    (one : j-i = Finsupp.single u.v (t*u.gain)) (m) :
    DC.Short ((N.up le).slot.f m)
      (((N.window i u N.x t ht).comp (N.eval i u N.x)).f m) := by
  have aux {a b} (le' : a ≤ b) (eq : a = b - u.trig K N.x t) :
      DC.Short ((N.W.F m).up N.cuts le') ((N.W.F m).cut _ (u.trig K N.x t) _) := by
    subst a
    exact ((h.rad m u N.x).monic ht).short _
  have eq : (((N.window i u N.x t ht).comp (N.eval i u N.x)).f m)
      = (N.W.F m).cut _ (u.trig K N.x t) _ := DC.Hom.ext_apply
    ((N.W.F m).capEval_slot [u.trig K N.x] _ _ t ht)
  rw [eq]
  exact aux (N.anti le) (by rw [N.twist_eq j i, one, tuner_drip])


omit h in
def CapFrom (le : i ≤ j) (x : P p (N.slot i)) (u : Tuner) : Prop :=
  pp p (N.eval i u N.x) x ∈ LinearMap.range (pp p ((N.up le).cap u N.x))

lemma from_single (le : i ≤ j) (x : P p (N.slot i)) {u : Tuner}
    (one : j-i = Finsupp.single u.v (j u.v - i u.v)) (hx : CapFrom le x u) :
    x ∈ LinearMap.range (pp p (N.up le).slot) := by
  have ms := (mass u (sub_nonneg.mpr (le u.v))).symm
  have t := dnonneg u (j u.v - i u.v)
  apply (pp_exact p _ _ (h.slot_short le u t (by rw [← ms]; exact one)) x).mp
  rw [pp_comp]
  exact (pp_exact p _ _ (fun m => h.cap_short le u m t ms) _).mpr hx

omit h in
lemma cap_two {k} (a : i ≤ j) (b : j ≤ k) (u) :
    ((N.up a).cap u N.x).comp ((N.up b).cap u N.x)
      = (N.up (a.trans b)).cap u N.x :=
  congrArg (·.cap u N.x) (N.up_trans b a)

omit h in
lemma cap_first {k} (a : i ≤ j) (b : j ≤ k) {x : P p (N.slot i)} {u}
    (s : CapFrom (a.trans b) x u) : CapFrom a x u := by
  obtain ⟨y,e⟩ := s
  rw [← cap_two a b, pp_comp] at e
  exact ⟨_,e⟩


lemma cap_last {k} (a : i ≤ j) (b : j ≤ k) {x} {u}
    (s : CapFrom (a.trans b) (pp p (N.up a).slot x) u) : CapFrom b x u := by
  obtain ⟨y,e⟩ := s
  rw [← cap_two a b, pp_comp, ← pp_comp _ (N.eval ..),
      ← Beam.eval, pp_comp] at e
  exact ⟨y,pp_inj p _ (h.cap_inj a u) e⟩

lemma from_cap (le : i ≤ j) (x : P p (N.slot i)) (S : Finset VPlace)
    (off : ∀ v, j v ≠ i v → v ∈ S)
    (hx : ∀ v ∈ S, ∃ u : Tuner, u.v = v ∧ CapFrom le x u) :
    x ∈ LinearMap.range (pp p (N.up le).slot) := by
  classical
  induction S using Finset.induction_on generalizing i with
  | empty =>
    obtain rfl : j = i := by
      ext v; by_contra ne; exact Finset.notMem_empty _ (off v ne)
    rw [up_refl]
    exact ⟨x,pp_id p x⟩
  | @insert v S _ ih =>
    let k := i + Finsupp.single v (j v-i v)
    have a : i ≤ k := le_add_of_nonneg_right
      (Finsupp.single_nonneg.mpr (sub_nonneg.mpr (le v)))
    have kv : k v = j v := by simp [k]
    have kv' (w) (e : w ≠ v) : k w = i w := by simp [k,e]
    have b : k ≤ j := by
      intro w
      rcases eq_or_ne w v with rfl | e
      · exact kv.le
      · rw [kv' w e]; exact le w

    obtain ⟨u,e,f⟩ := hx v (Finset.mem_insert_self ..)
    obtain ⟨y,rfl⟩ := h.from_single a x (u:=u) (by rw [e,kv]; simp [k]) (cap_first a b f)
    have off' (w) (ne : j w ≠ k w) : w ∈ S := by
      have e' : w ≠ v := by rintro rfl; exact ne kv.symm
      rw [kv' w e'] at ne
      exact (Finset.mem_insert.mp (off w ne)).resolve_left e'
    obtain ⟨z,rfl⟩ := ih b y off' fun w hw => by
      obtain ⟨t,r,s⟩ := hx w (Finset.mem_insert_of_mem hw)
      exact ⟨t,r,h.cap_last a b s⟩
    rw [← N.up_trans b a]
    exact ⟨z, pp_comp ..⟩

end Node.Handle


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
