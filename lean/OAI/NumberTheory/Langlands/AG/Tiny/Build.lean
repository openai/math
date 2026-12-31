module

public import OAI.NumberTheory.Langlands.AG.Tiny.Panel.Ready

/-! # Tiny padding works -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open Filter

variable {k : Type} [Field k] {X Y Z W : Space k}
  {I J : QIdeal X} {z : Z ⟶ X} {ι : Type}

namespace Tiny


open QIdeal hiding pull pull_comp

variable {L : ι → Line Z} {s : ∀ i, (L i).sheaf.Sec}
variable {Φ : Set (Edge I z L s)}

lemma vanishing_image (hz : Center I.vanishing z) (h : I ≤ J)
    (q : J.pull z = ⨆ i, cut (L i) (s i)) :
    J.vanishing = ptMap z '' {x | ∀ i, x ∈ (s i).zeroSet} := by
  have e (x : Z.Pt) : ptMap z x ∈ J.vanishing ↔ ∀ i, x ∈ (s i).zeroSet := by
    have d := show x ∈ (J.pull z).good ↔ ¬ ∀ i, x ∈ (s i).zeroSet by
      simp [q, good_cut]
    rw [good_pull] at d
    exact not_iff_not.mp d
  have t : J.vanishing ⊆ Set.range (ptMap z) := by
    rw [hz.range]
    exact Set.compl_subset_compl.mp (good_mono h)
  refine Set.Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨y, rfl⟩ := t hx; exact ⟨y, (e y).mp hx, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩; exact (e y).mpr hy

section

variable [ChartedAPI k] [ChartedExtra k] [CartierAPI]
variable [Fact (ringChar k).Prime] [PerfectRing k (ringChar k)]

lemma general [Finite ι] (hi : I.FG) (hz : Center I.vanishing z) (hf : Φ.Finite) :
    ∀ᶠ n in atTop, ∃ J, GeneralClip Φ (pad hz.total I n) J := by
  obtain ⟨P⟩ := panel hz.total hz.closedImm L s
  let K := ⨆ i, cut (L i) (s i)
  obtain ⟨J, hj, q⟩ := fg_lift hi hz (K := K) (fg_iSup fun _ => Stamp.fg _)
  let j := pad hz.total I
  let M n := J ⊔ j n
  have d : Lift I z K M := q ▸ lift_of_fg hi hz hj
  have eq : ∀ᶠ n in atTop, ∀ E ∈ Φ, (M n).pull E.f = (M n).pull E.g := by
    rw [eventually_all_finite hf]
    intro E _
    refine d.eq E.fg E.hv E.sf E.sg ?_
    unfold K
    rw [pull_iSup, pull_iSup]
    refine iSup_congr fun i => ?_
    rw [pull_cut, pull_cut, ← E.eq]
    exact (cut_iso ..).symm
  have cp : ∀ᶠ n in atTop, ∀ E ∈ insert (Panel.refl hz L s) Φ, ∀ i, P.Compares E i (j n) := by
    rw [eventually_all_finite (hf.insert _)]
    exact fun E _ => eventually_all.mpr fun i => P.eventually_compares E i _
  have c := P.cov.charted
  have meet := (hz.pb c P.a).merge (hj.pull P.a)
    (fg_iSup fun i => fg_spanOne (P.t i)) (by
      rw [← QIdeal.pull_comp, ← pb.condition, QIdeal.pull_comp, q]
      unfold K
      rw [pull_iSup, pull_iSup]
      exact iSup_congr fun i => P.spans i (pb.condition ..))
  filter_upwards [eq, cp, meet] with n e u v
  refine ⟨M n, Panel.Ready.clip (P := P) (hz := hz)
    ⟨⟨fg_pad _ hi n, vanishing_pad .., ?_, le_sup_right, d.fg n, d.pull n,
      vanishing_image hz (d.le n) (d.pull n), fun h => e _ h⟩, ?_, u⟩⟩
  · intro E _
    rw [pull_pad _ E.hv.total, pull_pad _ E.hv.total, ← E.fg]
  · unfold M j
    rw [pull_sup, pull_pad _ c, v, sup_comm]

end

lemma vanishing_spanOne_eq (t : (unit X).Sec) : (spanOne t).vanishing = t.zeroSet :=
  compl_injective (show (spanOne t).good = _ by rw [← cut_one, good_cut])

section

variable [ChartedAPI k]
variable [Fact (ringChar k).Prime] [PerfectRing k (ringChar k)]

lemma pad_scalar (hx : Charted X) (t : (unit X).Sec) (n : ℕ) :
    ∃ j : (unit X).Sec, pad hx (spanOne t) n = spanOne j ∧
      ∀ {R} (x : X R), (j.eval x : R) ^ (ringChar k ^ n) = t.eval x := by
  let p := ringChar k
  have := hx.isPerfect p
  induction n with
  | zero => exact ⟨t, rfl, fun x => by rw [pow_zero, pow_one]⟩
  | succ n ih =>
    obtain ⟨j, e, w⟩ := ih
    let u : (unit X).Sec := {
      eval := fun {A} x => j.eval (A := rootAlg p A) ((X.rootOne p).app x)
      naturality := by
        rintro A B x _ φ rfl
        exact j.naturality (restrictMap _ φ) ((X.rootOne p).naturality φ x).symm
    }
    refine ⟨u, ?_, ?_⟩
    · change QIdeal.rootOne p (pad hx (spanOne t) n) = _
      rw [e]
      refine QIdeal.ext fun {A} x => ?_
      rw [val_spanOne]
      exact val_spanOne j (A := rootAlg p A) _
    · intro R x
      have r : (u.eval x : R)^ringChar k = j.eval x :=
        j.naturality (rootProj p R) (Space.map_rootOne p x)
      rw [pow_succ', pow_mul, r]
      exact w x

end

set_option backward.isDefEq.respectTransparency.types false in
lemma specific [ChartedAPI k] [CartierAPI] [ChartedExtra k] [Finite ι]
    {t : (unit X).Sec} (hz : Center t.zeroSet z)
    {Ψ : Set (Edge (spanOne t) z L s)} (hf : Ψ.Finite) :
    ∀ᶠ n in atTop, ∃ j J, Clip Ψ n j J := by
  rw [← vanishing_spanOne_eq] at hz
  obtain ⟨_, _⟩ := char hz.total
  filter_upwards [general (fg_spanOne _) hz hf] with n d
  obtain ⟨J, g⟩ := d
  obtain ⟨j, e, q⟩ := pad_scalar hz.total t n
  rw [e] at g
  refine ⟨j, J, g.toLiftTuple, q, ?_⟩
  intro Y W h hd w hw H sq D eq
  have dense : Dense ((spanOne t).pull h).good := by
    rwa [good, pull_spanOne, vanishing_spanOne_eq]
  obtain ⟨U⟩ := g.ratio dense (by rwa [pull_spanOne, vanishing_spanOne_eq]) sq eq
  have le : (spanOne j).pull h ≤ D.ideal := eq.symm ▸ pull_mono h g.le
  have di : Firm D := by
    refine ⟨hw.total, dense.mono (le_trans ?_ (good_mono le))⟩
    rw [good_pull, good_pull]
    unfold good
    rw [g.small_vanishing]
  obtain ⟨c, fc⟩ := di.divide (s := j.pull h) le
  have z : U.B = cut D.L c := di.cancel (by rw [← U.fac, pull_spanOne, ← fc, cut_map])
  exact ⟨⟨U.toResidue, c, fc, fun x => by
    have t := U.cover x
    rw [z, good_cut] at t
    exact t⟩⟩

variable (k) in
lemma build [ChartedAPI k] [CartierAPI] [ChartedExtra k] : TinyAPI k where
  lift hi _ hz _ hk := ideal_lift hi hz hk
  general hi _ hz _ _ _ _ _ hf := by
    obtain ⟨_, _⟩ := char hz.total
    obtain ⟨_, J, g⟩ := (general hi hz hf).exists
    exact ⟨_, J, g⟩
  clip hz _ _ _ _ _ hf := specific hz hf

end Tiny
end OAI.NumberTheory.Langlands.AG
