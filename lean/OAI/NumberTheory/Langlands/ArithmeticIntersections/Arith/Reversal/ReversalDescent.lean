module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorPres
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle
public import OAI.CategoryTheory.Langlands.ContraDescent

/-!
# Descending reversal to torsion objects

Present X as cokernel of a map i between bundles. The dual candidate is
the cokernel of the reversed i. A morphism of presentations induces the
contravariant arrow; lifts over the same arrow of torsion objects induce the
same, and an epic refinement of presentation induces an iso. Any arrow
lifts after such a refinement, so we use ContraDescent to produce arrows
independently of presentations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} {S : Arith} (r : Reversal R S)

variable {X Y Z : R.C} (P : TorPres X) (Q : TorPres Y)

def cok := (r.map P.A P.B P.i).range.quot

def proj : Mor (r.bundle P.A).obj (r.cok P) :=
  (r.map P.A P.B P.i).range.proj

theorem proj_short : ShortExactA (r.map P.A P.B P.i) (r.proj P) := by
  have h := R.exact P.short
  refine ⟨?_, Mor.exact_range _, Sb.proj_epic _⟩
  rw [monic_map_iff]
  have he := h.exact.epic_iff.mpr (P.isTorsion.zero.eq_to _)
  have := he.seq P.B.iso.hom_epic
  rw [← P.A.iso_seq_map P.B] at this
  exact this.of_seq

theorem proj_epic : (r.proj P).Epic := (r.proj_short P).epic

theorem proj_zero : r.map P.A P.B P.i ≫ₐ r.proj P = 0 := (r.proj_short P).exact.seq_eq_zero

theorem rk_bundle (A : R.Bundle) : S.rk (r.bundle A).obj = R.rk A.obj :=
  (S.rank_iso (r.bundle A).iso).trans
    ((r.rank_bundle A).trans (R.rank_iso A.iso).symm)

instance : IsTorsion (r.cok P) := by
  apply (S.torsion_coker_iff (r.proj_short P).monic).mpr
  rw [rk_bundle, rk_bundle, R.rk_exact P.short, R.rk_eq_zero.mpr P.isTorsion, add_zero]

theorem deg_cok : S.deg (r.cok P) = R.deg X := by
  have hp : P.B.deg = P.A.deg + R.deg X := R.deg_exact P.short
  have h : (r.bundle P.A).deg = (r.bundle P.B).deg + S.deg (r.cok P) :=
    S.deg_exact (r.proj_short P)
  rw [deg_bundle, deg_bundle, hp] at h
  rw [neg_add, add_assoc] at h
  rw [eq_comm, add_eq_left, neg_add_eq_zero] at h
  exact h.symm

def Induced (f : Mor X Y) (t : Mor (r.cok Q) (r.cok P)) : Prop :=
  ∃ a b, P.Comm Q a b f ∧ r.proj Q ≫ₐ t = r.map P.A Q.A a ≫ₐ r.proj P

variable {P Q} {a : Mor P.A.obj Q.A.obj} {b : Mor P.B.obj Q.B.obj} {f : Mor X Y}

theorem exists_induced (h : P.Comm Q a b f) :
    ∃ t, r.proj Q ≫ₐ t = r.map P.A Q.A a ≫ₐ r.proj P := by
  have hz : r.map Q.A Q.B Q.i ≫ₐ r.map P.A Q.A a ≫ₐ r.proj P = 0 := by
    rw [← Mor.seq_assoc, ← map_seq, ← h.left, map_seq _ _ P.B,
      Mor.seq_assoc, proj_zero, Mor.seq_zero]
  exact ⟨_, (r.proj_short Q).exact.seq_desc (r.proj_epic Q) _ hz⟩

private theorem induced_monic {t : Mor (r.cok Q) (r.cok P)}
    (h : P.Comm Q a b f) (hf : f.Monic) (hb : b.Epic)
    (e : r.proj Q ≫ₐ t = r.map P.A Q.A a ≫ₐ r.proj P) : t.Monic := by
  have ha := ((r.satMono_map _ _ _).mpr (h.epic_left hf hb)).monic
  let K := Bundle.of b.ker.obj
  have he := ((r.short_map K P.B Q.B b.ker.incl b).mpr
    ⟨b.ker.incl_monic, b.exact_ker, hb⟩).exact
  obtain ⟨k, hki, hka⟩ := h.ker_lift hf
  rw [Mor.monic_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := r.proj_epic Q x
  rw [← Mor.seq_apply, e, Mor.seq_apply] at hx
  obtain ⟨z, hz⟩ := (r.proj_short P).exact.exists_of_eq_zero hx
  have hz' : (r.map K P.B b.ker.incl) z = 0 := by
    rw [← hki, map_seq _ _ P.A, Mor.seq_apply, hz,
      ← Mor.seq_apply, ← map_seq, hka, map_zero]
    simp
  obtain ⟨w, rfl⟩ := he.exists_of_eq_zero hz'
  have hy : (r.map Q.A Q.B Q.i) w = y := by
    apply ha
    rw [← hz, ← Mor.seq_apply, ← Mor.seq_apply, ← map_seq, ← map_seq, h.left]
  rw [← hy]
  exact (r.proj_short Q).exact.apply_eq_zero w

@[instance_reducible]
def descent : ContraDescent (TorPres (R := R)) S.C where
  obj := r.cok
  rel := r.Induced
  unique := by
    rintro X Y P Q f t t' ⟨a, b, h, e⟩ ⟨a', b', h', e'⟩
    obtain ⟨g, hg⟩ := h.diff h'
    rw [sub_eq_iff_eq_add] at hg
    apply (r.proj_epic Q).cancel.mp
    rw [e, e', hg, map_add, Mor.add_seq, map_seq _ _ P.B, Mor.seq_assoc, proj_zero,
      Mor.seq_zero, zero_add]
  id P := ⟨_, _, P.comm_id, by rw [map_aid, Mor.seq_aid, Mor.aid_seq]⟩
  add := by
    rintro X Y P Q f f' t t' ⟨a, b, h, e⟩ ⟨a', b', h', e'⟩
    exact ⟨_, _, h.add h', by rw [Mor.seq_add, e, e', map_add, Mor.add_seq]⟩
  comp := by
    rintro X Y Z P Q U f f' t t' ⟨a, b, h, e⟩ ⟨a', b', h', e'⟩
    exact ⟨_, _, h.seq h',
      by rw [← Mor.seq_assoc, e', Mor.seq_assoc, e, map_seq _ _ Q.A, Mor.seq_assoc]⟩
  refine P Q f := by
    obtain ⟨U, _, _, _, _, h, h', hb⟩ := P.refine Q f
    obtain ⟨t, e⟩ := r.exists_induced h
    obtain ⟨u, eu⟩ := r.exists_induced h'
    refine ⟨_, _, _, ⟨_, _, h, e⟩, ⟨_, _, h', eu⟩, ?_⟩
    have hm := r.induced_monic h (Mor.IsIso.aid _).monic hb e
    exact S.isIso_of_deg hm (by simp) (by rw [deg_cok, deg_cok])

theorem proj_descent (h : P.Comm Q a b f) :
    r.proj Q ≫ₐ r.descent.map P Q f = r.map P.A Q.A a ≫ₐ r.proj P := by
  obtain ⟨t, e⟩ := r.exists_induced h
  rw [r.descent.map_eq (b := t) ⟨_, _, h, e⟩]
  exact e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
