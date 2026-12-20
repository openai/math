module

public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Vertical
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.UltraNet

import OAI.NumberTheory.BSD.RADCOM.C11.World.PSDTest
import OAI.NumberTheory.BSD.RADCOM.C11.World.TestPD
import OAI.NumberTheory.BSD.RADCOM.C11.World.Iso
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.UPLinkTen
import OAI.NumberTheory.BSD.RADCOM.C11.World.Coherent
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Subst
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Relax

namespace OAI.NumberTheory.BSD.RADCOM.C11.Plane

open Sheet Energy Filter
open scoped Topology

section
variable [UPTheory] {u : Ultrafilter ℕ} {β : Beta}
  {C D : Sheet}
  [C.Ab] [C.Tensor] [C.Length] [C.Complete] [C.Rectangle] [C.ProductLength] [C.Linear KB]
  [D.Tensor]
  {f : (UP u (fun _ => C)).Map D} [f.Sym]
  {l : f.UPLink} {X : ℕ → C.Ob} {w : ∀ i, Plane β (X i)}

public theorem Net.ultraNet {e E} (h : Net u w e E) (hs : l.src = X)
    (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Chart.UltraNet (l.word I) (l.tgt.word I) (fun i => (w i).chart I) where
  ends := ⟨Eventually.of_forall fun _ => by rw [l.src_word, hs], l.tgt_word _⟩
  laws := Eventually.of_forall fun i p _ hT => ⟨(h.stage i).toLaw.test p hT.nonneg,
    (h.stage i).toLaw.test_columns p hT.nonneg⟩
  trace p q := Eventually.of_forall fun i _ _ hz =>
    ((h.stage i).compatible hz).trace p q
  net ha p := ⟨_, _, h.net (fun _ => p) ha.card⟩

variable [f.PP]

private structure Candidate (l : f.UPLink) {X : ℕ → C.Ob}
    (w : ∀ i, Plane β (X i)) (v : Plane β l.tgt) : Prop where
  src : l.src = X
  stage (i) : (w i).Law
  net (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Chart.UltraNet (l.word I) (l.tgt.word I) (fun i => (w i).chart I)
  word (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Chart.UltraLink (l.word I) (fun i => (w i).chart I) (v.chart I)

namespace Candidate

variable [D.Length] [D.Complete] [f.LengthPreserving]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J]
  {v : Plane β l.tgt} (h : Candidate l w v)
include h

theorem toLink : Link l w v where
  src := h.src
  word := h.word
  phase q := (h.net _).phase (h.word _) q
  lower ha _ _ hx hxs := (h.net _).nonneg (h.word _) ha hx hxs

theorem matrixLaw (q : I → UQuat) : (v.phase q).MatrixLaw :=
  Chart.MatrixLaw.of_pd fun _ hp => (h.net I).lawPD (h.word I) q hp

theorem law (p : I → PProbe) : (v.words.chart p).Law :=
  h.matrixLaw (PProbe.qs p) (β.probe (PProbe.xs p))

theorem columns (p : I → PProbe) : (v.words.chart p).Columns := by
  change (v.probe _ _).Columns
  rw [← test_sq, ← phase_test]
  exact (h.matrixLaw _).columns_of_pd Form.pd_one
    ((h.net I).columnsPD (h.word I) _ Form.pd_one) _

section Scalars
variable [D.Linear ℂ]
  {reps : ScalarReps u KB ℂ} (hr : reps.Compatible f)
include hr

theorem cx : v.words.Scalars ℂ := by
  intro I _ _ _ p
  let q := PProbe.qs p
  change (v.probe q _).Scalars ℂ
  rw [← test_sq, ← phase_test]
  intro A _ z
  refine (h.matrixLaw q).integral_of_pd Form.pd_one ?_ _
  obtain ⟨m, ha⟩ := (h.net I).ends.exists_col A
  have arr := hr.sca m z
  rw [ha.ends.tgt] at arr
  exact ((h.net I).testPD (h.word I) q Form.pd_one).integral ha ha arr
    (ha.ends.src.mono fun i hi => by
      rw [hi]
      exact (h.stage i).test_scalars q zero_le_one trivial _)

theorem kb [D.Linear KB] [D.Tower KB ℂ] : v.words.Scalars KB := by
  intro I _ _ _ p A ok a
  simpa only [Sheet.Tower.sca] using h.cx hr p ok (algebraMap KB ℂ a)

end Scalars

section Rename
variable (e : J ≃ I)

-- Use PD tests in both words (permuting preserves PD).
theorem rename_pd (q : I → UQuat) {T : β.Form (I × Fin 2)} (hp : T.PD)
    (A : (l.tgt.word J).Col) (hi) :
    ((v.test q T).D (A.repart (l.tgt.wordRename_on e) hi)).Same
      ((v.test (q ∘ e) ((β.select (Prod.map e id)).push T)).D A) := by
  have surj : (β.select (Prod.map e (id : Fin 2 → Fin 2))).Surj := by
    rintro ⟨⟩
    change Function.Surjective (β.select (Prod.map e (id : Fin 2 → Fin 2))).act
    intro x
    refine ⟨x ∘ Prod.map e.symm id, ?_⟩
    rw [β.select_act]
    ext ⟨j, k⟩
    simp
  obtain ⟨m, ha⟩ := (h.net J).ends.exists_col A
  have arr : (l.word I).Arr (l.word J)
      (fun i => (X i).wordRename e) (l.tgt.wordRename e) := by
    rw [← h.src]
    exact Map.UPLink.Arr.reTen (fun _ => l) e
  have hb := ha.repart (fun i => (X i).wordRename_on e)
    (fun i => (X i).wordRename_iso e) (l.tgt.wordRename_on e) hi arr
  have relaxI := ((h.net I).testPD (h.word I) q hp).relax hb
  have relaxJ := ((h.net J).testPD (h.word J) (q ∘ e) (surj.push_PD hp)).relax ha
  refine (relaxI.congr ?_ (Deg.Same.refl _)).same relaxJ
  exact Eventually.of_forall fun i => (h.stage i).test_rename q hp.nonneg e _ _

theorem rename (p : I → PProbe) (A : (l.tgt.word J).Col) (hi) :
    ((v.words.chart p).D (A.repart (l.tgt.wordRename_on e) hi)).Same
      ((v.words.chart (p ∘ e)).D A) := by
  let q := PProbe.qs p
  let B := A.repart (l.tgt.wordRename_on e) hi
  refine ⟨(h.rename_pd e q Form.pd_one A hi).iff, ?_⟩
  intro x hx
  have eq : (v.phase q).deg B x =
      (β.select (Prod.map e id)).pull ((v.phase (q ∘ e)).deg A x) := by
    refine Form.ext_dot_pd fun T hp => ?_
    rw [Subst.dot_pull]
    exact (h.rename_pd e q hp A hi).eq hx
  change ((v.phase q).deg B x).quad (PProbe.xs p) = _
  rw [eq, Subst.quad_pull, β.select_act]
  rfl

end Rename

omit [D.Length] [D.Complete] [f.LengthPreserving] in
theorem compatible : v.Compatible := by
  intro I _ _ _ A x hx
  obtain ⟨m, ha⟩ := (h.net I).ends.exists_col A
  obtain ⟨xs, hxs⟩ := ((h.word I).relax ha).upper hx
  exact Coherent.of_tendsto hxs.lim (hxs.ev.mono fun i => (h.stage i).compatible)

theorem moving {q : ℕ → I → UQuat} {s} (hs : Tendsto q u (𝓝 s)) :
    Chart.UltraLink (l.word I) (fun i => (w i).phase (q i)) (v.phase s) where
  src := (h.word I).src
  tgt := (h.word I).tgt
  relax {m a A} ha := by
    have hV := (h.word I).relax ha
    constructor
    · intro xs x g hx ev hg
      let ds (i) := ((w i).chart I).deg (a i) (xs i)
      have coherent : ∀ᶠ i in u, Coherent (ds i) :=
        ev.mono fun i => (h.stage i).compatible
      let tr := (1 : β.Form (I × Fin 2)).dot
      have lim : Tendsto (fun i => tr (ds i (q i))) u (𝓝 (tr g)) :=
        (tr.continuous_of_finiteDimensional.tendsto _).comp hg
      have low : ∃ c, ∀ᶠ i in u, c ≤ tr (ds i s) := by
        obtain ⟨c, hc⟩ := exists_lt (tr g)
        refine ⟨c, ?_⟩
        filter_upwards [coherent, lim.eventually (lt_mem_nhds hc)] with i hi lt
        exact le_trans (show c < tr (ds i (q i)) from lt).le (hi.trace (q i) s).le
      obtain ⟨t, ht⟩ := (h.net I).finite_limit ha s ev low
      have eq : g = t s := tendsto_nhds_unique hg (Coherent.tendsto_apply ht coherent hs)
      obtain ⟨reg, le⟩ := hV.lower hx ev ht
      exact ⟨reg, eq.le.trans (le s)⟩
    · intro x hx
      obtain ⟨xs, hxs⟩ := hV.upper hx
      exact ⟨xs, hxs.rep, hx, hxs.ev, Coherent.tendsto_apply hxs.lim
        (hxs.ev.mono fun i => (h.stage i).compatible) hs⟩

theorem vertical [D.Linear KB] [D.Linear ℂ] [D.Tower KB ℂ]
    {reps : ScalarReps u KB ℂ} (hr : reps.Compatible f) :
    Vertical l w v where
  toLink := h.toLink
  moving := h.moving
  compatible := h.compatible
  kb := h.kb hr
  cx := h.cx hr
  law := h.law
  columns := h.columns
  rename := h.rename

end Candidate

end

public theorem verticalTask [Deg.MatrixLimitService.{0}] : VerticalTask where
  exists_vertical := by
    intro _ u hu C D
      _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _
      f _ _ _ _ _ _ reps hr β l X w e E h hs
    have : FreeUl u := FreeUl.of_nat hu
    let v : Plane β l.tgt := {
      chart I _ _ _ := (h.ultraNet hs I).exists_ultraLink.choose }
    have hc : Candidate l w v :=
      ⟨hs, fun i => (h.stage i).toLaw, h.ultraNet hs,
        fun I _ _ _ => (h.ultraNet hs I).exists_ultraLink.choose_spec⟩
    exact ⟨v, hc.vertical hr⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Plane
