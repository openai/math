module

public import OAI.NumberTheory.BSD.C03.SyncChartOps
public import OAI.NumberTheory.BSD.Prob.Label.Proj

/-! Projection criterion: the two summands of the direct sum
specialize complementarily iff the projection specializes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.SyncChart

open ShaFiniteness Stage Obj

variable {A : AC} {S : Stage} {Q : SyncChart A S} [Q.Good]
  {B : A.Bundle} {x : S.Obj} {l : Q.F.Link B.obj x}
  {U : B.Cut} {p : B.fiber ⟶ₒ B.fiber} {p' : x ⟶ₒ x}

theorem Sync.isProj' (h : Q.Sync B B l l p p') (hp : p.IsProj U) :
    p'.IsProj (Q.spec' B l U) := by
  rw [Hom.IsProj.iff]
  refine ⟨?_, fun _ ha => h.test B.id B.id l.rel_id l.rel_id
    (U := U) (fun _ hv => hp.fix hv) ha⟩
  have k := h.respect' hp.range.le
  rw [spec'_top, Hom.map_top] at k
  exact fun a => k (p'.range_mem a)

theorem sync_isProj_iff' (hp : p.IsProj U) :
    Q.Sync B B l l p p' ↔ p'.IsProj (Q.spec' B l U) ∧ p'.ker = Q.spec' B l p.ker := by
  constructor
  · intro h
    refine ⟨h.isProj' hp, ?_⟩
    exact ((h.isProj' hp).one_sub.range).symm.trans
      ((((Q.sync_id B l).sub h).isProj' hp.one_sub).range)
  · rintro ⟨hp',hk⟩
    apply sync_of_test
    intro _ _ _ W a b a' b' ha hb hab v' hv'
    have sa := Q.sync_hom a _ _ ha
    have sb := Q.sync_hom b _ _ hb
    have sb' := sb.respect' (U := W) (V := U) (Hom.map_le.mpr fun v hv => by
      rw [← hab v hv]
      exact hp.mem _)
    have s' := (sa.sub sb).respect' (U := W) (V := p.ker) (Hom.map_le.mpr fun v hv => by
      rw [Hom.sub_apply, ← hab v hv]
      exact hp.one_sub.mem _)
    rw [← hk] at s'
    have hmem := sb' (b'.map_mem hv')
    have hk' := s' ((a' - b').map_mem hv')
    rw [Hom.sub_apply, Hom.mem_ker, map_sub, hp'.fix hmem, sub_eq_zero] at hk'
    exact hk'

variable {q : Q.obj B ⟶ₒ Q.obj B}

theorem sync_isProj_iff (hp : p.IsProj U) :
    Q.Sync B B (Q.link B) (Q.link B) p q ↔
      q.IsProj (Q.spec B U) ∧ q.ker = Q.spec B p.ker := by
  rw [sync_isProj_iff' hp, spec'_link, spec'_link]

theorem sync_proj_iff (c : Cell B.Cut) :
    Q.Sync B B (Q.link B) (Q.link B) c.proj q ↔
      q.IsProj (Q.spec B c.yes) ∧ q.ker = Q.spec B c.no := by
  rw [sync_isProj_iff c.isProj, c.ker_proj]

theorem exists_sync_proj_iff (c : Cell B.Cut) :
    (∃ q, Q.Sync B B (Q.link B) (Q.link B) c.proj q) ↔
      IsCompl (Q.spec B c.yes) (Q.spec B c.no) := by
  simp only [sync_proj_iff]
  refine ⟨?_, Hom.IsProj.exists_of_isCompl⟩
  rintro ⟨p,hp,hk⟩
  rw [← hk]
  exact hp.isCompl

end OAI.NumberTheory.BSD.AC.SyncChart
