module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Span

/-! # Moving rectangular intertwiners -/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio REC Fabric.Op CX

variable {ep : Unit} [Epoch ep]
  {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J L : Type} [Fintype J] [Fintype L]
  {F : Fabric R (HD I K)} {D : Set (HD I K)}
  {a b r s t : HD I K}

/-- Square at operator price r. -/
private def Square (f : Mat F L D r) (g : Mat F J D r) (c : Matrix J L (F.Op F D 0)) : Prop :=
  mcompPay g c (zero_add r).le = mcompPay c f (add_zero r).le

variable {f : Mat F L D r} {g : Mat F J D r} {c : Matrix J L (F.Op F D 0)}

private theorem pay_iff (l : r ≤ t) :
    Square (mpay f l) (mpay g l) c ↔
    mpay (mcompPay g c (zero_add r).le) l = mpay (mcompPay c f (add_zero r).le) l := by
  unfold Square mcompPay
  rw [mcomp_mpay, mpay_mcomp]
  rfl

private theorem Square.carries {i : Mat F L D s} {j : Mat F J D s}
    (h : Square f g c) (hi : Same pureFees f i) (hj : Same pureFees g j)
    (m : Strong pureFees F D) (l : r ≤ t) (u : s ≤ t) (cheap : t-s ∈ pureFees) :
    Square i j c := by
  have h' := (pay_iff l).mpr (congrArg (fun v ↦ mpay v l) (show _ = _ from h))
  rw [hi.strict m l u, hj.strict m l u, pay_iff] at h'
  apply Matrix.ext; intro x y
  apply (m _ cheap (sub_nonneg.mpr u)).pay_inj u (by simp)
  exact Matrix.ext_iff.mpr h' x y

private theorem Square.onH (h : Square f g c) (p : b+r ≤ a)
    (v : L → (F.slot D b).H 1) :
    mh g 1 p (mh c 1 (add_zero _).le v) =
      mh c 1 (add_zero _).le (mh f 1 p v) := by
  unfold Square mcompPay at h
  have hh := congrArg (fun w ↦ mh w 1 p v) h
  simpa only [mh_mpay, mh_mcomp _ _ _ (add_zero b).le p,
    mh_mcomp _ _ _ p (add_zero a).le, LinearMap.comp_apply] using hh

theorem Span.tides {u : Voice F L a} {v : Voice F L b} (atLow : Span f u v)
    (ready : Ready F D r a b) (m : Strong pureFees F D)
    {c : Matrix J L (F.Op F ∅ 0)}
    (h : mcompPay g (mcut c (Set.empty_subset D)) (zero_add r).le =
      mcompPay (mcut c (Set.empty_subset D)) f (add_zero r).le) :
    Span g (mh c 1 (add_zero _).le u) (mh c 1 (add_zero _).le v) := by
  classical
  obtain ⟨e, t, i, relay, red, cheap, p⟩ := ready
  have hi := Same.relay_comp f _ relay red cheap
  have hj := Same.relay_comp g _ relay red cheap
  let c' := mcut c (Set.empty_subset D)
  have sq := (show Square f g c' from h).carries hi hj m (t := t+r)
    (le_add_of_nonneg_left relay.nonneg) (add_le_add_left relay.cost _) (by simpa)
  have cut {a} (u : Voice F L a) :
      see D (mh c 1 (add_zero _).le u) = mh c' 1 (add_zero _).le (see D u) :=
    (mh_mcut ..).symm
  apply (span_iff m hj p).mpr
  rw [cut, cut, sq.onH p, atLow _ hi p]

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
